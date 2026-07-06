(**
  Statement surface for the active ACS/median Conductor model.

  This file states the local Conductor obligations corresponding to the active
  paper appendix in [p2_conductor_proofs.tex].  The statements are deliberately
  separate from the older deadline-agreement Conductor statements: the active
  algorithm schedules windows by proposing slot estimates to ACS and selecting
  the median decided slot number.

  These are local properties of the standalone ACS/median Conductor state
  machine.  The proof file proves them directly from
  [mcp_conductor_acs_protocol.v].  The remaining composition boundary is to
  wrap these local scheduling outputs in the timed MCP execution and derive the
  [McpConductorSafetyInterface] and [McpConductorLivenessInterface] records
  consumed by the existing Chorus safety and liveness proofs.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpConductorAcsTheoremStatements.
  Context {Validator : Type}.
  Context `{!EqDecision Validator}.

  Let SlotT : Type := Slot Validator.
  Let StateT : Type := @AcsConductorState Validator.

  (**
    One local transition of the active Conductor.

    [acs_event_input = None] is startup.  Non-startup events are completion
    callbacks from Chorus or ACS decisions.  Outputs are scheduling requests:
    the actual open event is produced later by the timed wrapper when the
    local-clock deadline requested by [AcsCOutputScheduleOpen] fires.
  *)
  Record AcsConductorEvent : Type := mkAcsConductorEvent {
    (* Local state before the transition. *)
    acs_event_before : StateT;
    (* Input consumed by this transition, or [None] for startup. *)
    acs_event_input : option (@AcsConductorInput Validator);
    (* Scheduling and ACS-proposal outputs emitted by the transition. *)
    acs_event_outputs : list (@AcsConductorOutput Validator);
    (* Local state after the transition. *)
    acs_event_after : StateT;
  }.

  Definition acs_conductor_startup_event
      (cfg : @AcsConductorConfig Validator) (now : LocalTime)
      : AcsConductorEvent :=
    let '(outputs, st') := acs_conductor_startup cfg now in
    {|
      acs_event_before := acs_conductor_init;
      acs_event_input := None;
      acs_event_outputs := outputs;
      acs_event_after := st';
    |}.

  Fixpoint acs_conductor_execution_from
      (cfg : @AcsConductorConfig Validator)
      (st : StateT)
      (inputs : list (@AcsConductorInput Validator))
      : list AcsConductorEvent :=
    match inputs with
    | [] => []
    | inp :: rest =>
        let '(outputs, st') := acs_conductor_handle_input cfg inp st in
        {|
          acs_event_before := st;
          acs_event_input := Some inp;
          acs_event_outputs := outputs;
          acs_event_after := st';
        |} :: acs_conductor_execution_from cfg st' rest
    end.

  Definition acs_conductor_execution
      (cfg : @AcsConductorConfig Validator)
      (startup_time : LocalTime)
      (inputs : list (@AcsConductorInput Validator))
      : list AcsConductorEvent :=
    let '(_, st') := acs_conductor_startup cfg startup_time in
    acs_conductor_startup_event cfg startup_time ::
    acs_conductor_execution_from cfg st' inputs.

  Definition acs_conductor_event_output
      (out : @AcsConductorOutput Validator)
      (ev : AcsConductorEvent) : Prop :=
    In out (acs_event_outputs ev).

  Definition acs_conductor_scheduled_in_trace
      (tr : list AcsConductorEvent)
      (s : SlotT) (not_before : LocalTime) : Prop :=
    exists ev,
      In ev tr /\
      acs_conductor_event_output
        (AcsCOutputScheduleOpen s not_before) ev.

  Definition acs_conductor_proposed_in_trace
      (tr : list AcsConductorEvent)
      (window first_slot : nat) : Prop :=
    exists ev,
      In ev tr /\
      acs_conductor_event_output
        (@AcsCOutputAcsPropose Validator window first_slot) ev.

  (**
    Correctness of the schedule-search oracle in the executable model.

    The paper uses the mathematical phrase "the slot with the smallest number
    whose starting time has not yet passed."  Because the slot space is
    infinite, the executable model receives that search as a configuration
    hook.  This predicate states exactly what that hook must mean.
  *)
  Definition acs_conductor_first_slot_oracle_correct
      (cfg : @AcsConductorConfig Validator) : Prop :=
    forall now,
      let slot_no := acs_first_slot_starting_at_or_after cfg now in
      0 < slot_no /\
      now <= acs_conductor_slot_start cfg slot_no /\
      forall earlier,
        0 < earlier ->
        earlier < slot_no ->
        acs_conductor_slot_start cfg earlier < now.

  (**
    ACS validity/range condition needed by Conductor.

    The active paper proof uses ACS validity plus the median rule to show that
    Byzantine estimates cannot move the next window before all honest
    estimates.  The local protocol only sees the decided set, so this condition
    is stated over the decided pairs and the abstract median function.
  *)
  Definition acs_conductor_decision_range_valid
      (cfg : @AcsConductorConfig Validator)
      (Honest : Validator -> Prop)
      (pairs : list (Validator * nat)) : Prop :=
    exists low_validator low_slot high_validator high_slot,
      In (low_validator, low_slot) pairs /\
      Honest low_validator /\
      In (high_validator, high_slot) pairs /\
      Honest high_validator /\
      low_slot <= acs_conductor_decision_first_slot cfg pairs /\
      acs_conductor_decision_first_slot cfg pairs <= high_slot.

  Definition acs_conductor_all_decisions_range_valid
      (cfg : @AcsConductorConfig Validator)
      (Honest : Validator -> Prop)
      (tr : list AcsConductorEvent) : Prop :=
    forall ev window pairs now,
      In ev tr ->
      acs_event_input ev =
        Some (AcsCInputAcsDecided window pairs now) ->
      acs_conductor_decision_range_valid cfg Honest pairs.

  (**
    ACS decisions select positive slot numbers.  The MCP problem defines slots
    with positive numbers; without this well-formedness condition, an external
    ACS callback could make Conductor schedule [slot_at 0], which is outside
    the canonical paper schedule.
  *)
  Definition acs_conductor_all_decisions_positive
      (cfg : @AcsConductorConfig Validator)
      (tr : list AcsConductorEvent) : Prop :=
    forall ev window pairs now,
      In ev tr ->
      acs_event_input ev =
        Some (AcsCInputAcsDecided window pairs now) ->
      0 < acs_conductor_decision_first_slot cfg pairs.

  (**
    Non-overlap condition for ACS decisions.

    The paper proves this from correct-validator proposal discipline and ACS
    range validity.  It is the key structural fact ensuring that later windows
    schedule strictly later slots and do not reopen an earlier slot.
  *)
  Definition acs_conductor_acs_decisions_nonoverlap
      (cfg : @AcsConductorConfig Validator)
      (tr : list AcsConductorEvent) : Prop :=
    forall ev1 ev2 window1 window2 pairs1 pairs2 now1 now2,
      In ev1 tr ->
      In ev2 tr ->
      acs_event_input ev1 =
        Some (AcsCInputAcsDecided window1 pairs1 now1) ->
      acs_event_input ev2 =
        Some (AcsCInputAcsDecided window2 pairs2 now2) ->
      2 <= window1 ->
      S window1 = window2 ->
      acs_conductor_decision_first_slot cfg pairs1 +
      acs_conductor_window_size cfg <=
      acs_conductor_decision_first_slot cfg pairs2.

  (**
    Safety-side environment for the active local Conductor statements.

    These are not Chorus progress assumptions.  They describe the public slot
    schedule, the search oracle used by the handler, and the ACS median/range
    guarantees that the paper assumes from the ACS module.
  *)
  Record AcsConductorSafetyEnvironment
      (cfg : @AcsConductorConfig Validator)
      (Honest : Validator -> Prop)
      (tr : list AcsConductorEvent) : Prop := {
    acs_conductor_safety_config_wf :
      acs_conductor_config_wf cfg;
    acs_conductor_safety_oracle_correct :
      acs_conductor_first_slot_oracle_correct cfg;
    acs_conductor_safety_decisions_range_valid :
      acs_conductor_all_decisions_range_valid cfg Honest tr;
    acs_conductor_safety_decisions_positive :
      acs_conductor_all_decisions_positive cfg tr;
    acs_conductor_safety_decisions_nonoverlap :
      acs_conductor_acs_decisions_nonoverlap cfg tr;
  }.

  (**
    Every scheduled slot is the canonical slot for its slot number.

    This is the active Conductor analogue of orchestrator integrity at the
    schedule boundary: the handler cannot invent a different deadline or
    proposer set for an already-numbered slot.
  *)
  Definition acs_conductor_schedules_canonical_slots
      (cfg : @AcsConductorConfig Validator)
      (tr : list AcsConductorEvent) : Prop :=
    forall ev s not_before,
      In ev tr ->
      acs_conductor_event_output
        (AcsCOutputScheduleOpen s not_before) ev ->
      slot_in_schedule (acs_slot_at cfg) s.

  (**
    Every local open request is delayed past the official slot start by the
    configured clock-skew cushion.  This is the local scheduling fact needed by
    the future timed wrapper: if a validator's local clock is at most
    [acs_conductor_clock_epsilon] fast, then a timer scheduled at this
    [not_before] value cannot produce a globally early [MInputOpenSlot].
  *)
  Definition acs_conductor_schedules_after_slot_start
      (cfg : @AcsConductorConfig Validator)
      (tr : list AcsConductorEvent) : Prop :=
    forall ev s not_before,
      In ev tr ->
      acs_conductor_event_output
        (AcsCOutputScheduleOpen s not_before) ev ->
      slot_start (acs_conductor_network_delta cfg) s +
      acs_conductor_clock_epsilon cfg <= not_before.

  (**
    Conductor never asks ACS twice for the same next window.
  *)
  Definition acs_conductor_acs_proposal_integrity
      (tr : list AcsConductorEvent) : Prop :=
    forall ev1 ev2 window slot1 slot2,
      In ev1 tr ->
      In ev2 tr ->
      acs_conductor_event_output
        (@AcsCOutputAcsPropose Validator window slot1) ev1 ->
      acs_conductor_event_output
        (@AcsCOutputAcsPropose Validator window slot2) ev2 ->
      slot1 = slot2.

  (**
    The active Conductor safety property at the local scheduling boundary.
    Full orchestrator safety additionally requires the timed wrapper to emit
    actual opens exactly from these schedule requests.
  *)
  Definition acs_conductor_safety_property
      (cfg : @AcsConductorConfig Validator)
      (tr : list AcsConductorEvent) : Prop :=
    acs_conductor_schedules_canonical_slots cfg tr /\
    acs_conductor_schedules_after_slot_start cfg tr /\
    acs_conductor_acs_proposal_integrity tr.

  (**
    Startup schedules exactly the initial window [1..W].
  *)
  Definition acs_conductor_initial_window_scheduled
      (cfg : @AcsConductorConfig Validator)
      (tr : list AcsConductorEvent) : Prop :=
    forall slot_no,
      In slot_no (acs_conductor_initial_window_slots cfg) ->
      exists not_before,
        acs_conductor_scheduled_in_trace
          tr (acs_slot_at cfg slot_no) not_before.

  (**
    When a transition observes readiness for the next window and has not
    already proposed to that ACS instance, it emits the ACS proposal requested
    by the paper's ready handler.
  *)
  Definition acs_conductor_ready_transitions_propose
      (cfg : @AcsConductorConfig Validator)
      (tr : list AcsConductorEvent) : Prop :=
    forall ev now slot_no next_window,
      In ev tr ->
      acs_event_input ev =
        Some (AcsCInputCompleted slot_no now) ->
      next_window = S (acs_current_window (acs_event_before ev)) ->
      acs_conductor_ready
        cfg
        {|
          acs_current_window :=
            acs_current_window (acs_event_before ev);
          acs_scheduled_slots :=
            acs_scheduled_slots (acs_event_before ev);
          acs_completed_slots :=
            acs_conductor_add_slot
              slot_no (acs_completed_slots (acs_event_before ev));
          acs_last_slots :=
            acs_last_slots (acs_event_before ev);
          acs_proposed_windows :=
            acs_proposed_windows (acs_event_before ev);
          acs_pending_decisions :=
            acs_pending_decisions (acs_event_before ev);
        |} = true ->
      acs_conductor_member
        next_window
        (acs_proposed_windows (acs_event_before ev)) = false ->
      exists first_slot,
        acs_conductor_event_output
          (AcsCOutputAcsPropose next_window first_slot) ev.

  (**
    When the next ACS instance decides and the readiness guard is true,
    Conductor schedules the full median-selected window.
  *)
  Definition acs_conductor_ready_decisions_schedule_window
      (cfg : @AcsConductorConfig Validator)
      (tr : list AcsConductorEvent) : Prop :=
    forall ev window pairs now slot_no,
      In ev tr ->
      acs_event_input ev =
        Some (AcsCInputAcsDecided window pairs now) ->
      window = S (acs_current_window (acs_event_before ev)) ->
      acs_conductor_ready cfg (acs_event_before ev) = true ->
      In slot_no
        (acs_conductor_window_slots
           cfg (acs_conductor_decision_first_slot cfg pairs)) ->
      exists not_before,
        acs_conductor_event_output
          (AcsCOutputScheduleOpen
             (acs_slot_at cfg slot_no) not_before) ev.

  (**
    If the ACS decision for the next window arrived before readiness, then the
    completion transition that first observes readiness must consume that
    buffered decision and schedule the median-selected window.  This is the
    executable version of the paper's conjunctive trigger: the handler must
    work regardless of whether "ACS decided" or "ready" becomes true first.
  *)
  Definition acs_conductor_ready_completion_with_pending_decision_schedules_window
      (cfg : @AcsConductorConfig Validator)
      (tr : list AcsConductorEvent) : Prop :=
    forall ev now slot_no next_window pairs scheduled_slot_no,
      In ev tr ->
      acs_event_input ev =
        Some (AcsCInputCompleted slot_no now) ->
      next_window = S (acs_current_window (acs_event_before ev)) ->
      let marked :=
        {|
          acs_current_window :=
            acs_current_window (acs_event_before ev);
          acs_scheduled_slots :=
            acs_scheduled_slots (acs_event_before ev);
          acs_completed_slots :=
            acs_conductor_add_slot
              slot_no (acs_completed_slots (acs_event_before ev));
          acs_last_slots :=
            acs_last_slots (acs_event_before ev);
          acs_proposed_windows :=
            acs_proposed_windows (acs_event_before ev);
          acs_pending_decisions :=
            acs_pending_decisions (acs_event_before ev);
        |} in
      acs_conductor_ready cfg marked = true ->
      acs_conductor_lookup_decision
        next_window (acs_pending_decisions (acs_event_before ev)) =
        Some pairs ->
      In scheduled_slot_no
        (acs_conductor_window_slots
           cfg (acs_conductor_decision_first_slot cfg pairs)) ->
      exists not_before,
        acs_conductor_event_output
          (AcsCOutputScheduleOpen
             (acs_slot_at cfg scheduled_slot_no) not_before) ev.

  (**
    Local liveness obligations for the active Conductor.

    This is still a finite-trace statement: it says the local handler emits
    the expected scheduling/proposal outputs whenever the trace contains the
    triggering startup, completion, or ACS-decision transition.
  *)
  Definition acs_conductor_liveness_property
      (cfg : @AcsConductorConfig Validator)
      (tr : list AcsConductorEvent) : Prop :=
    acs_conductor_initial_window_scheduled cfg tr /\
    acs_conductor_ready_transitions_propose cfg tr /\
    acs_conductor_ready_decisions_schedule_window cfg tr /\
    acs_conductor_ready_completion_with_pending_decision_schedules_window
      cfg tr.

  Definition acs_conductor_safety_statement : Prop :=
    forall
      (cfg : @AcsConductorConfig Validator)
      (Honest : Validator -> Prop)
      (startup_time : LocalTime)
      (inputs : list (@AcsConductorInput Validator)),
      let tr := acs_conductor_execution cfg startup_time inputs in
      AcsConductorSafetyEnvironment cfg Honest tr ->
      acs_conductor_safety_property cfg tr.

  Definition acs_conductor_liveness_statement : Prop :=
    forall
      (cfg : @AcsConductorConfig Validator)
      (startup_time : LocalTime)
      (inputs : list (@AcsConductorInput Validator)),
      let tr := acs_conductor_execution cfg startup_time inputs in
      acs_conductor_liveness_property cfg tr.

  Definition acs_conductor_correctness_statement : Prop :=
    acs_conductor_safety_statement /\
    acs_conductor_liveness_statement.
End McpConductorAcsTheoremStatements.
