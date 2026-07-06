(**
  Basic proof facts for the MCP/Cadence Conductor model.

  The executable Conductor loop in [mcp_conductor_protocol.v] is intended to
  replace, piece by piece, the Conductor assumptions currently exposed by
  [mcp_conductor_interface.v].  This file proves local structural facts about
  that loop: which slots are opened, how deadline-agreement decisions update
  the current window, and how completion callbacks are recorded.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_conductor_protocol.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpConductorProtocolProofs.
  Context {Validator Payload : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let SlotT : Type := Slot Validator.

  Lemma conductor_range_from_length first count :
    length (conductor_range_from first count) = count.
  Proof.
    revert first.
    induction count as [| count IH]; intros first; simpl.
    {
      reflexivity.
    }
    {
      rewrite IH.
      reflexivity.
    }
  Qed.

  Lemma conductor_range_from_in_bounds first count slot_no :
    In slot_no (conductor_range_from first count) ->
    first <= slot_no < first + count.
  Proof.
    revert first slot_no.
    induction count as [| count IH]; intros first slot_no Hin; simpl in Hin.
    {
      contradiction.
    }
    {
      destruct Hin as [Heq | Hin].
      {
        subst.
        lia.
      }
      {
        specialize (IH (S first) slot_no Hin).
        lia.
      }
    }
  Qed.

  Lemma conductor_window_slots_length
      (cfg : @ConductorConfig Validator) window :
    length (conductor_window_slots cfg window) =
    conductor_window_size cfg.
  Proof.
    unfold conductor_window_slots.
    apply conductor_range_from_length.
  Qed.

  Lemma conductor_window_slots_in_bounds
      (cfg : @ConductorConfig Validator) window slot_no :
    In slot_no (conductor_window_slots cfg window) ->
    conductor_first_slot cfg window <= slot_no <
    conductor_first_slot cfg window + conductor_window_size cfg.
  Proof.
    unfold conductor_window_slots.
    apply conductor_range_from_in_bounds.
  Qed.

  Lemma conductor_open_window_outputs_in
      (cfg : @ConductorConfig Validator)
      anchor_slot anchor_deadline window out :
    In out
      (conductor_open_window_outputs
         cfg anchor_slot anchor_deadline window) ->
    exists slot_no,
      In slot_no (conductor_window_slots cfg window) /\
      out =
        COutputOpenSlot
          (conductor_slot_from_anchor
             cfg anchor_slot anchor_deadline slot_no).
  Proof.
    unfold conductor_open_window_outputs.
    intro Hin.
    apply in_map_iff in Hin.
    destruct Hin as [slot_no [Hout Hin]].
    exists slot_no.
    split.
    {
      exact Hin.
    }
    {
      symmetry.
      exact Hout.
    }
  Qed.

  Lemma conductor_open_window_outputs_in_bounds
      (cfg : @ConductorConfig Validator)
      anchor_slot anchor_deadline window out s :
    In out
      (conductor_open_window_outputs
         cfg anchor_slot anchor_deadline window) ->
    out = COutputOpenSlot s ->
    conductor_first_slot cfg window <= slot_number s <
    conductor_first_slot cfg window + conductor_window_size cfg.
  Proof.
    intros Hin Hout.
    apply conductor_open_window_outputs_in in Hin.
    destruct Hin as [slot_no [Hin Hout']].
    rewrite Hout in Hout'.
    inversion Hout'; subst; clear Hout'.
    simpl.
    apply conductor_window_slots_in_bounds.
    exact Hin.
  Qed.

  Lemma conductor_startup_outputs_in
      (cfg : @ConductorConfig Validator) out :
    In out (conductor_startup_outputs cfg) ->
    exists slot_no,
      In slot_no (conductor_window_slots cfg 1) /\
      out =
        COutputOpenSlot
          (conductor_slot_from_anchor
             cfg
             (conductor_first_slot cfg 1)
             (conductor_genesis_deadline cfg)
             slot_no).
  Proof.
    unfold conductor_startup_outputs.
    apply conductor_open_window_outputs_in.
  Qed.

  Lemma conductor_deadline_from_anchor_at_anchor
      (cfg : @ConductorConfig Validator) anchor_slot anchor_deadline :
    conductor_deadline_from_anchor
      cfg anchor_slot anchor_deadline anchor_slot =
    anchor_deadline.
  Proof.
    unfold conductor_deadline_from_anchor.
    case_bool_decide; lia.
  Qed.

  Lemma conductor_slot_completed_cons_same slot_no completed :
    conductor_slot_completed
      slot_no (slot_no :: completed) = true.
  Proof.
    simpl.
    case_bool_decide.
    {
      reflexivity.
    }
    {
      congruence.
    }
  Qed.

  Lemma conductor_mark_completed_records_slot
      (slot_no : nat) (st : ConductorState) :
    conductor_slot_completed
      slot_no (conductor_completed (conductor_mark_completed slot_no st)) =
    true.
  Proof.
    unfold conductor_mark_completed.
    destruct
      (conductor_slot_completed slot_no (conductor_completed st)) eqn:Hseen.
    {
      exact Hseen.
    }
    {
      apply conductor_slot_completed_cons_same.
    }
  Qed.

  Lemma conductor_mark_completed_preserves_window
      (slot_no : nat) (st : ConductorState) :
    conductor_window (conductor_mark_completed slot_no st) =
    conductor_window st.
  Proof.
    unfold conductor_mark_completed.
    destruct (conductor_slot_completed slot_no (conductor_completed st));
      reflexivity.
  Qed.

  Lemma conductor_mark_completed_preserves_deadlines
      (slot_no : nat) (st : ConductorState) :
    conductor_deadlines (conductor_mark_completed slot_no st) =
    conductor_deadlines st.
  Proof.
    unfold conductor_mark_completed.
    destruct (conductor_slot_completed slot_no (conductor_completed st));
      reflexivity.
  Qed.

  Lemma conductor_advance_prefix_from_ge fuel prefix completed :
    prefix <=
    conductor_advance_prefix_from
      fuel prefix completed.
  Proof.
    revert prefix.
    induction fuel as [| fuel IH]; intros prefix; simpl.
    {
      lia.
    }
    {
      destruct (conductor_slot_completed (S prefix) completed) eqn:_Hseen.
      {
        specialize (IH (S prefix)).
        lia.
      }
      {
        lia.
      }
    }
  Qed.

  Lemma conductor_advance_prefix_ge completed prefix :
    prefix <= conductor_advance_prefix
      completed prefix.
  Proof.
    unfold conductor_advance_prefix.
    apply conductor_advance_prefix_from_ge.
  Qed.

  Lemma conductor_mark_completed_prefix_monotone
      (slot_no : nat) (st : ConductorState) :
    conductor_prefix_end st <=
    conductor_prefix_end (conductor_mark_completed slot_no st).
  Proof.
    unfold conductor_mark_completed.
    destruct (conductor_slot_completed slot_no (conductor_completed st));
      simpl;
      apply conductor_advance_prefix_ge.
  Qed.

  Lemma conductor_handle_deadline_decided_future
      (cfg : @ConductorConfig Validator)
      (st : ConductorState) anchor_slot anchor_deadline :
    conductor_first_slot cfg (conductor_window st) < anchor_slot ->
    conductor_handle_input
      cfg (CInputDeadlineDecided anchor_slot anchor_deadline) st =
    (conductor_open_window_outputs
       cfg anchor_slot anchor_deadline
       (conductor_window_of_slot cfg anchor_slot),
     {|
       conductor_window := conductor_window_of_slot cfg anchor_slot;
       conductor_deadlines :=
         conductor_set_deadline
           anchor_slot anchor_deadline (conductor_deadlines st);
       conductor_completed := conductor_completed st;
       conductor_prefix_end := conductor_prefix_end st;
     |}).
  Proof.
    intro Hfuture.
    unfold conductor_handle_input.
    case_bool_decide.
    {
      reflexivity.
    }
    {
      lia.
    }
  Qed.

  Lemma conductor_handle_deadline_decided_stale
      (cfg : @ConductorConfig Validator)
      (st : ConductorState) anchor_slot anchor_deadline :
    ~ conductor_first_slot cfg (conductor_window st) < anchor_slot ->
    conductor_handle_input
      cfg (CInputDeadlineDecided anchor_slot anchor_deadline) st =
    ([], st).
  Proof.
    intro Hstale.
    unfold conductor_handle_input.
    case_bool_decide.
    {
      contradiction.
    }
    {
      reflexivity.
    }
  Qed.

  Lemma conductor_handle_deadline_decided_outputs_are_opens
      (cfg : @ConductorConfig Validator)
      (st : ConductorState)
      anchor_slot anchor_deadline outs st' out :
    conductor_handle_input
      cfg (CInputDeadlineDecided anchor_slot anchor_deadline) st =
    (outs, st') ->
    In out outs ->
    exists opened_slot : SlotT,
      out = COutputOpenSlot opened_slot.
  Proof.
    unfold conductor_handle_input.
    case_bool_decide as Hfuture.
    {
      intros Hhandle Hin.
      inversion Hhandle; subst; clear Hhandle.
      apply conductor_open_window_outputs_in in Hin.
      destruct Hin as [slot_no [_ Hout]].
      exists
        (conductor_slot_from_anchor
           cfg anchor_slot anchor_deadline slot_no).
      exact Hout.
    }
    {
      intros Hhandle Hin.
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
  Qed.

  Lemma conductor_next_window_proposal_shape
      (cfg : @ConductorConfig Validator)
      (st : ConductorState) local_time out :
    conductor_next_window_proposal cfg local_time st = Some out ->
    exists proposed_deadline,
      out =
        COutputDeadlinePropose
          proposed_deadline
          (conductor_first_slot cfg (S (conductor_window st))).
  Proof.
    unfold conductor_next_window_proposal.
    case_bool_decide.
    {
      destruct
        (conductor_lookup_deadline
           (conductor_first_slot cfg (S (conductor_window st)))
           (conductor_deadlines st)) as [known_deadline |] eqn:_Hknown.
      {
        discriminate.
      }
      {
        destruct
          (conductor_lookup_deadline
             (conductor_first_slot cfg (conductor_window st))
             (conductor_deadlines st)) as [current_deadline |] eqn:_Hcurrent.
        {
          case_bool_decide; intros Hout; inversion Hout; subst; eauto.
        }
        {
          discriminate.
        }
      }
    }
    {
      discriminate.
    }
  Qed.

  Lemma conductor_handle_slot_completed_records_slot
      (cfg : @ConductorConfig Validator)
      slot_no local_time (st st' : ConductorState) outs :
    conductor_handle_input cfg (CInputSlotCompleted slot_no local_time) st =
    (outs, st') ->
    conductor_slot_completed slot_no (conductor_completed st') = true.
  Proof.
    unfold conductor_handle_input.
    intro Hhandle.
    inversion Hhandle; subst; clear Hhandle.
    apply conductor_mark_completed_records_slot.
  Qed.

  Lemma conductor_handle_slot_completed_prefix_monotone
      (cfg : @ConductorConfig Validator)
      slot_no local_time (st st' : ConductorState) outs :
    conductor_handle_input cfg (CInputSlotCompleted slot_no local_time) st =
    (outs, st') ->
    conductor_prefix_end st <= conductor_prefix_end st'.
  Proof.
    unfold conductor_handle_input.
    intro Hhandle.
    inversion Hhandle; subst; clear Hhandle.
    apply conductor_mark_completed_prefix_monotone.
  Qed.

  Lemma conductor_handle_slot_completed_outputs_are_deadline_proposals
      (cfg : @ConductorConfig Validator)
      slot_no local_time (st st' : ConductorState) outs out :
    conductor_handle_input cfg (CInputSlotCompleted slot_no local_time) st =
    (outs, st') ->
    In out outs ->
    exists proposed_deadline proposed_anchor_slot,
      out =
        COutputDeadlinePropose proposed_deadline proposed_anchor_slot.
  Proof.
    unfold conductor_handle_input.
    intros Hhandle Hin.
    inversion Hhandle; subst; clear Hhandle.
    destruct
      (conductor_next_window_proposal
         cfg local_time (conductor_mark_completed slot_no st))
      as [proposal |] eqn:Hproposal.
    {
      simpl in Hin.
      destruct Hin as [Hout | Hin].
      {
        subst.
        apply conductor_next_window_proposal_shape in Hproposal.
        destruct Hproposal as [proposed_deadline Hproposal].
        exists proposed_deadline,
          (conductor_first_slot
             cfg (S (conductor_window (conductor_mark_completed slot_no st)))).
        exact Hproposal.
      }
      {
        contradiction.
      }
    }
    {
      contradiction.
    }
  Qed.
End McpConductorProtocolProofs.
