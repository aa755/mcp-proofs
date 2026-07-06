(**
  Functional model of the MCP/Cadence Conductor loop.

  The Chorus model in [mcp_protocol.v] treats Conductor actions as external
  inputs, especially [MInputOpenSlot].  This file starts closing that gap by
  modeling the Conductor main loop from [p2_conductor_alg.tex] as ordinary pure
  state transitions.

  The model is deliberately smaller than the Chorus timed-network model:
  deadline agreement remains an external module, represented by an input
  carrying [OnDecided(t_next, anchor_slot)].  A completion at the synchronization
  boundary emits [COutputDeadlinePropose]; a later deadline-agreement decision
  emits [COutputOpenSlot] events for the decided window.  This nonblocking
  event decomposition is the direct functional analogue of the paper line that
  waits for deadline agreement before opening the next window.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpConductorProtocol.
  Context {Validator Payload : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let SlotT : Type := Slot Validator.

  (**
    Static Conductor configuration.

    [conductor_window_size] is the paper's [ell].  [conductor_slot_interval]
    is [tau], the spacing between consecutive slot deadlines inside a window.
    [conductor_sync_boundary_offset] is the number of completed slots in a
    window required before proposing the next window's first deadline; it
    corresponds to [ceil(p * ell)].  [conductor_genesis_deadline] is
    [D_first(1)].  [conductor_slot_proposers_at] supplies the proposer set for
    each slot number.
  *)
  Record ConductorConfig : Type := mkConductorConfig {
    conductor_window_size : nat;
    conductor_slot_interval : nat;
    conductor_sync_boundary_offset : nat;
    conductor_genesis_deadline : nat;
    conductor_slot_proposers_at : nat -> list Validator;
  }.

  (**
    Basic well-formedness for the arithmetic parameters.  Deadline-agreement
    safety and liveness are module properties and are intentionally not folded
    into this syntactic configuration predicate.
  *)
  Definition conductor_config_wf (cfg : ConductorConfig) : Prop :=
    0 < conductor_window_size cfg /\
    0 < conductor_sync_boundary_offset cfg /\
    conductor_sync_boundary_offset cfg <= conductor_window_size cfg.

  Definition conductor_first_slot
      (cfg : ConductorConfig) (window : nat) : nat :=
    (window - 1) * conductor_window_size cfg + 1.

  Definition conductor_window_of_slot
      (cfg : ConductorConfig) (slot_no : nat) : nat :=
    (slot_no - 1) / conductor_window_size cfg + 1.

  Definition conductor_sync_boundary_slot
      (cfg : ConductorConfig) (window : nat) : nat :=
    conductor_first_slot cfg window +
    conductor_sync_boundary_offset cfg - 1.

  Fixpoint conductor_range_from (first count : nat) : list nat :=
    match count with
    | 0 => []
    | S count' => first :: conductor_range_from (S first) count'
    end.

  Definition conductor_window_slots
      (cfg : ConductorConfig) (window : nat) : list nat :=
    conductor_range_from
      (conductor_first_slot cfg window)
      (conductor_window_size cfg).

  (**
    Deadline arithmetic relative to an anchor slot [anchor_slot] whose deadline
    is known.  Handler F in the paper receives a decided anchor slot and opens
    every slot in the containing window with deadlines offset from that anchor.
  *)
  Definition conductor_deadline_from_anchor
      (cfg : ConductorConfig)
      (anchor_slot anchor_deadline slot_no : nat) : nat :=
    if bool_decide (slot_no <= anchor_slot) then
      anchor_deadline -
        ((anchor_slot - slot_no) * conductor_slot_interval cfg)
    else
      anchor_deadline +
        ((slot_no - anchor_slot) * conductor_slot_interval cfg).

  Definition conductor_slot_from_anchor
      (cfg : ConductorConfig)
      (anchor_slot anchor_deadline slot_no : nat) : SlotT :=
    {|
      slot_number := slot_no;
      slot_deadline :=
        conductor_deadline_from_anchor
          cfg anchor_slot anchor_deadline slot_no;
      slot_proposers := conductor_slot_proposers_at cfg slot_no;
    |}.

  Fixpoint conductor_lookup_deadline
      (slot_no : nat) (deadlines : list (nat * nat)) : option nat :=
    match deadlines with
    | [] => None
    | (slot_no', deadline) :: rest =>
        if bool_decide (slot_no = slot_no')
        then Some deadline
        else conductor_lookup_deadline slot_no rest
    end.

  Definition conductor_set_deadline
      (slot_no deadline : nat) (deadlines : list (nat * nat))
      : list (nat * nat) :=
    (slot_no, deadline) :: deadlines.

  Fixpoint conductor_slot_completed
      (slot_no : nat) (completed : list nat) : bool :=
    match completed with
    | [] => false
    | slot_no' :: rest =>
        bool_decide (slot_no = slot_no') || conductor_slot_completed slot_no rest
    end.

  (**
    Local Conductor state from the paper's main loop.

    [conductor_deadlines] stores known deadline anchors, including
    [D_first(1)] at genesis and later deadline-agreement decisions.  The
    current window is [conductor_window].  [conductor_completed] is the paper's
    [terminated] bitset represented extensionally as a list of slot numbers.
    [conductor_prefix_end] is the largest contiguous completed prefix.
  *)
  Record ConductorState : Type := mkConductorState {
    conductor_window : nat;
    conductor_deadlines : list (nat * nat);
    conductor_completed : list nat;
    conductor_prefix_end : nat;
  }.

  Definition conductor_init (cfg : ConductorConfig) : ConductorState :=
    {|
      conductor_window := 1;
      conductor_deadlines :=
        [(conductor_first_slot cfg 1, conductor_genesis_deadline cfg)];
      conductor_completed := [];
      conductor_prefix_end := 0;
    |}.

  Inductive ConductorInput : Type :=
  | CInputDeadlineDecided
      (decided_anchor_slot : nat)
      (decided_anchor_deadline : nat)
  | CInputSlotCompleted
      (completed_slot_no : nat)
      (completion_local_time : LocalTime).

  Inductive ConductorOutput : Type :=
  | COutputOpenSlot
      (opened_slot : SlotT)
  | COutputDeadlinePropose
      (proposed_anchor_deadline : nat)
      (proposed_anchor_slot : nat).

  Definition conductor_open_window_outputs
      (cfg : ConductorConfig)
      (anchor_slot anchor_deadline window : nat)
      : list ConductorOutput :=
    List.map
      (fun slot_no =>
         COutputOpenSlot
           (conductor_slot_from_anchor
              cfg anchor_slot anchor_deadline slot_no))
      (conductor_window_slots cfg window).

  Definition conductor_startup_outputs
      (cfg : ConductorConfig) : list ConductorOutput :=
    conductor_open_window_outputs
      cfg
      (conductor_first_slot cfg 1)
      (conductor_genesis_deadline cfg)
      1.

  Fixpoint conductor_advance_prefix_from
      (fuel prefix : nat) (completed : list nat) : nat :=
    match fuel with
    | 0 => prefix
    | S fuel' =>
        if conductor_slot_completed (S prefix) completed
        then conductor_advance_prefix_from fuel' (S prefix) completed
        else prefix
    end.

  Definition conductor_advance_prefix
      (completed : list nat) (prefix : nat) : nat :=
    conductor_advance_prefix_from
      (length completed + 1) prefix completed.

  Definition conductor_mark_completed
      (slot_no : nat) (st : ConductorState) : ConductorState :=
    let completed :=
      if conductor_slot_completed slot_no (conductor_completed st)
      then conductor_completed st
      else slot_no :: conductor_completed st in
    {|
      conductor_window := conductor_window st;
      conductor_deadlines := conductor_deadlines st;
      conductor_completed := completed;
      conductor_prefix_end :=
        conductor_advance_prefix completed (conductor_prefix_end st);
    |}.

  Definition conductor_window_end
      (cfg : ConductorConfig) (first_deadline : nat) : nat :=
    first_deadline +
    (conductor_window_size cfg - 1) * conductor_slot_interval cfg.

  Definition conductor_next_window_proposal
      (cfg : ConductorConfig) (local_time : LocalTime)
      (st : ConductorState) : option ConductorOutput :=
    let current_window := conductor_window st in
    let next_anchor := conductor_first_slot cfg (S current_window) in
    if bool_decide
         (conductor_prefix_end st =
          conductor_sync_boundary_slot cfg current_window)
    then
      match conductor_lookup_deadline next_anchor (conductor_deadlines st) with
      | Some _ => None
      | None =>
          let current_anchor := conductor_first_slot cfg current_window in
          match
            conductor_lookup_deadline
              current_anchor (conductor_deadlines st)
          with
          | None => None
          | Some current_anchor_deadline =>
              let window_end :=
                conductor_window_end cfg current_anchor_deadline in
              let proposal_deadline :=
                if bool_decide (local_time <= window_end)
                then window_end + conductor_slot_interval cfg
                else local_time in
              Some (COutputDeadlinePropose proposal_deadline next_anchor)
          end
      end
    else None.

  Definition conductor_handle_input
      (cfg : ConductorConfig) (inp : ConductorInput)
      (st : ConductorState)
      : list ConductorOutput * ConductorState :=
    match inp with
    | CInputDeadlineDecided anchor_slot anchor_deadline =>
        if bool_decide (conductor_first_slot cfg (conductor_window st) < anchor_slot)
        then
          let window := conductor_window_of_slot cfg anchor_slot in
          let st' :=
            {|
              conductor_window := window;
              conductor_deadlines :=
                conductor_set_deadline
                  anchor_slot anchor_deadline (conductor_deadlines st);
              conductor_completed := conductor_completed st;
              conductor_prefix_end := conductor_prefix_end st;
            |} in
          (conductor_open_window_outputs
             cfg anchor_slot anchor_deadline window,
           st')
        else ([], st)
    | CInputSlotCompleted slot_no local_time =>
        let st' := conductor_mark_completed slot_no st in
        let outs :=
          match conductor_next_window_proposal cfg local_time st' with
          | Some out => [out]
          | None => []
          end in
        (outs, st')
    end.
End McpConductorProtocol.
