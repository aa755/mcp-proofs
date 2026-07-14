(**
  Functional model of the active ACS/median Conductor algorithm.

  The current paper build includes [p2_conductor_proofs.tex], whose Conductor
  algorithm differs from the older deadline-agreement presentation in
  [p2_conductor_alg.tex].  This file models the active algorithm from the
  paper appendix:

  - Conductor keeps a window of scheduled slots.
  - Once all but the last [W - p] scheduled slots are complete, it proposes an
    estimate for the next window's first slot to ACS.
  - Once ACS decides a set of validator-slot estimates, Conductor chooses the
    median slot number and schedules the next window there.

  The model is still local and pure.  It emits requests to schedule an opening
  at a local-clock time; a later timed wrapper should turn those requests into
  actual [open(s)] outputs when the local timer fires.  This matches the
  paper's asynchronous [schedule_opening] helper, which returns immediately
  while the real open event happens in the background.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers sorting.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpConductorAcsProtocol.
  Context {Validator : Type}.
  Context `{!EqDecision Validator}.

  Let SlotT : Type := Slot Validator.

  (**
    Static configuration for the ACS/median Conductor.

    [acs_conductor_window_size] is the paper's [W].
    [acs_conductor_readiness_threshold] is the paper's [p]: after the first
    [p] slots of the current window, and all earlier slots, complete, the next
    window may be proposed.  Equivalently, at most [W - p] scheduled slots may
    remain incomplete.

    [acs_conductor_network_delta] is the network delay bound used by the paper
    to define a slot's starting time as [deadline - Delta].
    [acs_conductor_clock_epsilon] is the maximum local-clock skew used when
    scheduling openings: a local timer for [slot_start + epsilon] cannot fire
    before the global slot start if the local clock is at most [epsilon] fast.
    [acs_slot_at] is the public fixed slot schedule from the formal MCP
    problem definition.

    [acs_first_slot_starting_at_or_after] is the finite executable interface to
    the paper's phrase "the slot with the smallest number whose starting time
    has not yet passed."  The theorem statement file records the intended
    correctness condition for this oracle.

    Median extraction is not a configuration hook.  It is the concrete upper
    median defined by [acs_median_slot_number] below; this prevents an
    otherwise well-formed configuration from selecting an arbitrary slot.
  *)
  Record AcsConductorConfig : Type := mkAcsConductorConfig {
    acs_conductor_window_size : nat;
    acs_conductor_readiness_threshold : nat;
    acs_conductor_network_delta : GlobalTime;
    acs_conductor_clock_epsilon : GlobalTime;
    acs_slot_at : nat -> SlotT;
    acs_first_slot_starting_at_or_after : LocalTime -> nat;
  }.

  Definition acs_conductor_config_wf
      (cfg : AcsConductorConfig) : Prop :=
    0 < acs_conductor_window_size cfg /\
    acs_conductor_readiness_threshold cfg <
      acs_conductor_window_size cfg /\
    slot_schedule_wf (acs_slot_at cfg).

  Fixpoint acs_conductor_range_from
      (first count : nat) : list nat :=
    match count with
    | 0 => []
    | S count' => first :: acs_conductor_range_from (S first) count'
    end.

  Definition acs_conductor_window_slots
      (cfg : AcsConductorConfig) (first_slot : nat) : list nat :=
    acs_conductor_range_from
      first_slot (acs_conductor_window_size cfg).

  Definition acs_conductor_initial_window_slots
      (cfg : AcsConductorConfig) : list nat :=
    acs_conductor_window_slots cfg 1.

  Definition acs_conductor_slot_start
      (cfg : AcsConductorConfig) (slot_no : nat) : LocalTime :=
    slot_start
      (acs_conductor_network_delta cfg)
      (acs_slot_at cfg slot_no).

  Definition acs_conductor_schedule_time
      (cfg : AcsConductorConfig) (now : LocalTime) (slot_no : nat)
      : LocalTime :=
    Nat.max now
      (acs_conductor_slot_start cfg slot_no +
       acs_conductor_clock_epsilon cfg).

  Fixpoint acs_conductor_lookup_nat
      (key : nat) (entries : list (nat * nat)) : option nat :=
    match entries with
    | [] => None
    | (key', value) :: rest =>
        if bool_decide (key = key')
        then Some value
        else acs_conductor_lookup_nat key rest
    end.

  Definition acs_conductor_set_nat
      (key value : nat) (entries : list (nat * nat))
      : list (nat * nat) :=
    (key, value) :: entries.

  Fixpoint acs_conductor_lookup_decision
      (window : nat)
      (entries : list (nat * list (Validator * nat)))
      : option (list (Validator * nat)) :=
    match entries with
    | [] => None
    | (window', pairs) :: rest =>
        if bool_decide (window = window')
        then Some pairs
        else acs_conductor_lookup_decision window rest
    end.

  Fixpoint acs_conductor_member
      (slot_no : nat) (slots : list nat) : bool :=
    match slots with
    | [] => false
    | slot_no' :: rest =>
        bool_decide (slot_no = slot_no') ||
        acs_conductor_member slot_no rest
    end.

  Definition acs_conductor_add_slot
      (slot_no : nat) (slots : list nat) : list nat :=
    if acs_conductor_member slot_no slots
    then slots
    else slots ++ [slot_no].

  Fixpoint acs_conductor_add_slots
      (new_slots slots : list nat) : list nat :=
    match new_slots with
    | [] => slots
    | slot_no :: rest =>
        acs_conductor_add_slots
          rest (acs_conductor_add_slot slot_no slots)
    end.

  Fixpoint acs_conductor_completed_prefix_length
      (scheduled completed : list nat) : nat :=
    match scheduled with
    | [] => 0
    | slot_no :: rest =>
        if acs_conductor_member slot_no completed
        then S (acs_conductor_completed_prefix_length rest completed)
        else 0
    end.

  (**
    Local Conductor state from the active algorithm.

    [acs_current_window] is the window currently being scheduled.
    [acs_scheduled_slots] is the ordered list of slots for which
    [schedule_opening] has been invoked.  The paper calls this local set
    [opened], even though the actual open output may happen later.
    [acs_completed_slots] stores completion callbacks from Chorus.
    [acs_last_slots] maps each entered window to its last scheduled slot.
    [acs_proposed_windows] records the ACS instances this validator has already
    proposed to, enforcing the "propose at most once" guard.
    [acs_pending_decisions] stores ACS decisions that arrived before the
    readiness guard became true.
  *)
  Record AcsConductorState : Type := mkAcsConductorState {
    acs_current_window : nat;
    acs_scheduled_slots : list nat;
    acs_completed_slots : list nat;
    acs_last_slots : list (nat * nat);
    acs_proposed_windows : list nat;
    acs_pending_decisions : list (nat * list (Validator * nat));
  }.

  Definition acs_conductor_init : AcsConductorState :=
    {|
      acs_current_window := 1;
      acs_scheduled_slots := [];
      acs_completed_slots := [];
      acs_last_slots := [];
      acs_proposed_windows := [];
      acs_pending_decisions := [];
    |}.

  Inductive AcsConductorInput : Type :=
  | AcsCInputCompleted
      (completed_slot_no : nat)
      (completion_local_time : LocalTime)
  | AcsCInputAcsDecided
      (decision_window : nat)
      (decision_pairs : list (Validator * nat))
      (decision_local_time : LocalTime).

  #[global] Instance acs_conductor_input_eq_decision :
      EqDecision AcsConductorInput.
  Proof.
    intros x y.
    unfold Decision.
    decide equality;
      first [ apply list_eq_dec_of_decision | apply eq_dec_of_decision ].
  Defined.

  Inductive AcsConductorOutput : Type :=
  | AcsCOutputScheduleOpen
      (scheduled_slot : SlotT)
      (scheduled_not_before : LocalTime)
  | AcsCOutputAcsPropose
      (proposed_window : nat)
      (proposed_first_slot : nat).

  #[global] Instance acs_conductor_output_eq_decision :
      EqDecision AcsConductorOutput.
  Proof.
    intros x y.
    unfold Decision.
    decide equality;
      first [ apply list_eq_dec_of_decision | apply eq_dec_of_decision ].
  Defined.

  Definition acs_conductor_schedule_open_output
      (cfg : AcsConductorConfig) (now : LocalTime) (slot_no : nat)
      : AcsConductorOutput :=
    AcsCOutputScheduleOpen
      (acs_slot_at cfg slot_no)
      (acs_conductor_schedule_time cfg now slot_no).

  Definition acs_conductor_schedule_window_outputs
      (cfg : AcsConductorConfig) (now first_slot : nat)
      : list AcsConductorOutput :=
    List.map
      (acs_conductor_schedule_open_output cfg now)
      (acs_conductor_window_slots cfg first_slot).

  Definition acs_conductor_startup
      (cfg : AcsConductorConfig) (now : LocalTime)
      : list AcsConductorOutput * AcsConductorState :=
    let slots := acs_conductor_initial_window_slots cfg in
    (List.map (acs_conductor_schedule_open_output cfg now) slots,
     {|
       acs_current_window := 1;
       acs_scheduled_slots := slots;
       acs_completed_slots := [];
       acs_last_slots :=
         [(1, acs_conductor_window_size cfg)];
       acs_proposed_windows := [];
       acs_pending_decisions := [];
     |}).

  Definition acs_conductor_ready
      (cfg : AcsConductorConfig) (st : AcsConductorState) : bool :=
    let prefix :=
      acs_conductor_completed_prefix_length
        (acs_scheduled_slots st) (acs_completed_slots st) in
    length (acs_scheduled_slots st) - prefix <=?
      acs_conductor_window_size cfg -
      acs_conductor_readiness_threshold cfg.

  Definition acs_conductor_current_last
      (st : AcsConductorState) : nat :=
    match
      acs_conductor_lookup_nat
        (acs_current_window st) (acs_last_slots st)
    with
    | Some slot_no => slot_no
    | None => 0
    end.

  Definition acs_conductor_next_estimate
      (cfg : AcsConductorConfig)
      (st : AcsConductorState)
      (now : LocalTime) : nat :=
    let candidate := acs_first_slot_starting_at_or_after cfg now in
    let last_current := acs_conductor_current_last st in
    if bool_decide (candidate <= last_current)
    then S last_current
    else candidate.

  Definition acs_conductor_maybe_propose
      (cfg : AcsConductorConfig)
      (now : LocalTime)
      (st : AcsConductorState)
      : list AcsConductorOutput * AcsConductorState :=
    let next_window := S (acs_current_window st) in
    if acs_conductor_ready cfg st &&
       negb (acs_conductor_member next_window (acs_proposed_windows st))
    then
      let estimate := acs_conductor_next_estimate cfg st now in
      ([AcsCOutputAcsPropose next_window estimate],
       {|
         acs_current_window := acs_current_window st;
         acs_scheduled_slots := acs_scheduled_slots st;
         acs_completed_slots := acs_completed_slots st;
         acs_last_slots := acs_last_slots st;
         acs_proposed_windows :=
           acs_conductor_add_slot
             next_window (acs_proposed_windows st);
         acs_pending_decisions := acs_pending_decisions st;
       |})
    else
      ([], st).

  (**
    Upper median of a list of slot estimates.  For the paper's odd-sized
    [2f+1] ACS output this is the ordinary median.  The default [0] is reached
    only for the empty list; ACS validity requires a quorum-sized decision.
  *)
  Definition acs_median_slot_number (slots : list nat) : nat :=
    nth (length slots / 2) (merge_sort Nat.le slots) 0.

  Definition acs_conductor_decision_first_slot
      (_cfg : AcsConductorConfig)
      (pairs : list (Validator * nat)) : nat :=
    acs_median_slot_number (List.map snd pairs).

  Definition acs_conductor_enter_window
      (cfg : AcsConductorConfig)
      (now : LocalTime)
      (window : nat)
      (pairs : list (Validator * nat))
      (st : AcsConductorState)
      : list AcsConductorOutput * AcsConductorState :=
    let first_slot := acs_conductor_decision_first_slot cfg pairs in
    let slots := acs_conductor_window_slots cfg first_slot in
    (acs_conductor_schedule_window_outputs cfg now first_slot,
     {|
       acs_current_window := window;
       acs_scheduled_slots :=
         acs_conductor_add_slots slots (acs_scheduled_slots st);
       acs_completed_slots := acs_completed_slots st;
       acs_last_slots :=
         acs_conductor_set_nat
           window
           (first_slot + acs_conductor_window_size cfg - 1)
           (acs_last_slots st);
       acs_proposed_windows := acs_proposed_windows st;
       acs_pending_decisions := acs_pending_decisions st;
     |}).

  Definition acs_conductor_maybe_enter_decided_window
      (cfg : AcsConductorConfig)
      (now : LocalTime)
      (window : nat)
      (pairs : list (Validator * nat))
      (st : AcsConductorState)
      : list AcsConductorOutput * AcsConductorState :=
    if bool_decide (window = S (acs_current_window st)) &&
       acs_conductor_ready cfg st
    then acs_conductor_enter_window cfg now window pairs st
    else ([], st).

  Definition acs_conductor_maybe_enter_pending
      (cfg : AcsConductorConfig)
      (now : LocalTime)
      (st : AcsConductorState)
      : list AcsConductorOutput * AcsConductorState :=
    let next_window := S (acs_current_window st) in
    match
      acs_conductor_lookup_decision
        next_window (acs_pending_decisions st)
    with
    | Some pairs =>
        acs_conductor_maybe_enter_decided_window
          cfg now next_window pairs st
    | None => ([], st)
    end.

  Definition acs_conductor_after_completion
      (cfg : AcsConductorConfig)
      (slot_no : nat)
      (now : LocalTime)
      (st : AcsConductorState)
      : list AcsConductorOutput * AcsConductorState :=
    let completed :=
      acs_conductor_add_slot slot_no (acs_completed_slots st) in
    let marked :=
      {|
        acs_current_window := acs_current_window st;
        acs_scheduled_slots := acs_scheduled_slots st;
        acs_completed_slots := completed;
        acs_last_slots := acs_last_slots st;
        acs_proposed_windows := acs_proposed_windows st;
        acs_pending_decisions := acs_pending_decisions st;
      |} in
    let '(proposal_outputs, proposed) :=
      acs_conductor_maybe_propose cfg now marked in
    let '(entry_outputs, entered) :=
      acs_conductor_maybe_enter_pending cfg now proposed in
    (proposal_outputs ++ entry_outputs, entered).

  Definition acs_conductor_after_decision
      (cfg : AcsConductorConfig)
      (window : nat)
      (pairs : list (Validator * nat))
      (now : LocalTime)
      (st : AcsConductorState)
      : list AcsConductorOutput * AcsConductorState :=
    let recorded :=
      {|
        acs_current_window := acs_current_window st;
        acs_scheduled_slots := acs_scheduled_slots st;
        acs_completed_slots := acs_completed_slots st;
        acs_last_slots := acs_last_slots st;
        acs_proposed_windows := acs_proposed_windows st;
        acs_pending_decisions :=
          (window, pairs) :: acs_pending_decisions st;
      |} in
    acs_conductor_maybe_enter_decided_window
      cfg now window pairs recorded.

  Definition acs_conductor_handle_input
      (cfg : AcsConductorConfig)
      (inp : AcsConductorInput)
      (st : AcsConductorState)
      : list AcsConductorOutput * AcsConductorState :=
    match inp with
    | AcsCInputCompleted slot_no now =>
        acs_conductor_after_completion cfg slot_no now st
    | AcsCInputAcsDecided window pairs now =>
        acs_conductor_after_decision cfg window pairs now st
    end.
End McpConductorAcsProtocol.
