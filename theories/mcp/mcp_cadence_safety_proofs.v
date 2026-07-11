(**
  Safety facts for the executable Cadence product protocol.

  The public Cadence safety statement is about visible Chorus/MCP log outputs
  surfaced through the composed Cadence node.  This file starts the direct
  composed proof path by proving that each honest Cadence handler preserves
  append-only growth of the embedded Chorus log.  Later trace-level safety
  proofs can use these facts instead of replaying a standalone MCP execution.
*)

From Stdlib Require Import Lia List.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.core_proofs.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_acs_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_trace_observations.
Require Import monad.proofs.consensus.mcp.mcp_cadence_theorem_statements.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpCadenceSafetyProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.
  Context `{!EqDecision FastCommitCert}.
  Context `{!EqDecision MvbaCert}.
  Context `{!EqDecision CadenceByzantineData}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Share Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpSlotStateT : Type :=
    @McpSlotState Validator Root Chunk MerkleProof Share Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.
  Let AcsConductorConfigT : Type := @AcsConductorConfig Validator.
  Let AcsConductorStateT : Type := @AcsConductorState Validator.
  Let AcsConductorInputT : Type := @AcsConductorInput Validator.
  Let AcsConductorOutputT : Type := @AcsConductorOutput Validator.
  Let CadenceAcsStateT : Type := @CadenceAcsState Validator.
  Let CadenceAcsOutputT : Type := @CadenceAcsOutput Validator.
  Let CadenceLocalStateT : Type :=
    @CadenceLocalState
      Validator Payload Root Chunk MerkleProof Share Sig.
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let CadenceOutputT : Type :=
    @CadenceOutput Validator Payload Root Sig.
  Let CadenceTimerT : Type := @CadenceTimer Validator.

  Variable validators : list Validator.
  Variable network_delta phase_gap clock_epsilon : nat.
  Variable proposal_root : ProposalT -> Root.
  Variable proposal_chunk : ProposalT -> Validator -> Chunk.
  Variable proposal_merkle_proof : ProposalT -> Validator -> MerkleProof.
  Variable fallback_reencoded_chunk :
    SlotT -> Validator -> Root -> Validator -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT -> ProposalVector Validator Payload.
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator ->
    list VoteMessageT -> list ChunkMessageT -> option (Root * Sig).
  Variable sign_proposal_root : Validator -> SlotT -> Root -> Sig.
  Variable sign_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.
  Variable sign_commit_entries :
    Validator -> SlotT -> list EntryT -> Sig.
  Variable valid_chunk_message : ChunkMessageT -> bool.
  Variable valid_vote_message : Validator -> VoteMessageT -> bool.
  Variable valid_fast_metablock : MetaBlockT -> bool.
  Variable valid_commit_vote : Validator -> CommitVoteRecordT -> bool.
  Variable valid_fast_commit_certificate :
    SlotT -> list EntryT -> FastCommitCert -> bool.
  Variable valid_fallback_vote : Validator -> FallbackVoteMessageT -> bool.
  Variable valid_mvba_input : MetaBlockT -> bool.
  Variable valid_mvba_certificate : MetaBlockT -> MvbaCert -> bool.
  Variable try_fast_metablock :
    SlotT -> list VoteMessageT -> option MetaBlockT.
  Variable try_fast_commit_certificate :
    SlotT -> list EntryT -> list CommitVoteRecordT ->
    option FastCommitCert.
  Variable try_fallback_metablock :
    SlotT -> list FallbackVoteMessageT -> option MetaBlockT.
  Variable conductor_config : AcsConductorConfigT.
  Variable acs_decision_delay : LocalTime.

  Ltac cadence_destruct_active_transfer Hhandler :=
    match type of Hhandler with
    | context[if ?active_transfer then _ else _] =>
        destruct active_transfer eqn:Hactive_transfer;
        cbn beta iota zeta in Hhandler
    end.

  Definition cadence_chorus_log_extends
      (st st' : CadenceLocalStateT) : Prop :=
    log_extends (mls_log (cls_chorus st)) (mls_log (cls_chorus st')).

  Definition cadence_chorus_local_state_wf
      (st : CadenceLocalStateT) : Prop :=
    mcp_local_state_wf (cls_chorus st).

  Definition cadence_chorus_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (st : CadenceLocalStateT) : Prop :=
    mcp_local_state_uses_slots slot_ok (cls_chorus st).

  Definition cadence_chorus_local_state_vectors_satisfy
      (P : ProposalVector Validator Payload -> Prop)
      (st : CadenceLocalStateT) : Prop :=
    mcp_local_state_vectors_satisfy P (cls_chorus st).

  Definition cadence_chorus_local_state_log_resolution_wf
      (st : CadenceLocalStateT) : Prop :=
    mcp_local_state_log_resolution_wf (cls_chorus st).

  Definition cadence_completed_slots_source
      (st : CadenceLocalStateT) (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      slot_number_completed
        slot_no (mls_completed_slots (cls_chorus st')) = true ->
      slot_number_completed
        slot_no (mls_completed_slots (cls_chorus st)) = true \/
      In (COutputChorus (MOutputCompleted slot_no)) outputs.

  Definition cadence_completed_slots_preserved
      (st st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      slot_number_completed
        slot_no (mls_completed_slots (cls_chorus st)) = true ->
      slot_number_completed
        slot_no (mls_completed_slots (cls_chorus st')) = true.

  Definition cadence_conductor_completed_member_preserved
      (st st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      acs_conductor_member
        slot_no (acs_completed_slots (cls_conductor st)) = true ->
      acs_conductor_member
        slot_no (acs_completed_slots (cls_conductor st')) = true.

  Definition cadence_conductor_scheduled_member_preserved
      (st st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      acs_conductor_member
        slot_no (acs_scheduled_slots (cls_conductor st)) = true ->
      acs_conductor_member
        slot_no (acs_scheduled_slots (cls_conductor st')) = true.

  Definition cadence_conductor_scheduled_member_source
      (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      acs_conductor_member
        slot_no (acs_scheduled_slots (cls_conductor st')) = true ->
      acs_conductor_member
        slot_no (acs_scheduled_slots (cls_conductor st)) = true \/
      exists deadline,
        In
          (COutputConductor
             (AcsCOutputScheduleOpen
                (acs_slot_at conductor_config slot_no) deadline))
          outputs.

  Definition cadence_opened_slots_source
      (st : CadenceLocalStateT) (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      slot_number_opened
        slot_no (mls_open_slots (cls_chorus st')) = true ->
      slot_number_opened
        slot_no (mls_open_slots (cls_chorus st)) = true \/
      exists opened,
        slot_number opened = slot_no /\
        In (COutputChorus (MOutputOpened opened)) outputs.

  Definition cadence_opened_slots_preserved
      (st st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      slot_number_opened
        slot_no (mls_open_slots (cls_chorus st)) = true ->
      slot_number_opened
        slot_no (mls_open_slots (cls_chorus st')) = true.

  Definition cadence_skipped_slots_source
      (st : CadenceLocalStateT) (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      slot_number_skipped
        slot_no (mls_skipped_slots (cls_chorus st')) = true ->
      slot_number_skipped
        slot_no (mls_skipped_slots (cls_chorus st)) = true \/
      exists opened,
        slot_no < slot_number opened /\
        slot_number_opened
          slot_no (mls_open_slots (cls_chorus st)) = false /\
        slot_number_completed
          slot_no (mls_completed_slots (cls_chorus st)) = false /\
        In (COutputChorus (MOutputOpened opened)) outputs.

  Definition cadence_skipped_slots_preserved
      (st st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      slot_number_skipped
        slot_no (mls_skipped_slots (cls_chorus st)) = true ->
      slot_number_skipped
        slot_no (mls_skipped_slots (cls_chorus st')) = true.

  Lemma active_participating_slot_number_opened
      (s : SlotT) (st : McpLocalStateT) :
    active_participating s st = true ->
    slot_number_opened (slot_number s) (mls_open_slots st) = true.
  Proof.
    unfold active_participating.
    destruct (slot_opened s st) eqn:Hopened.
    {
      intros _.
      unfold slot_opened in Hopened.
      apply List.existsb_exists in Hopened.
      destruct Hopened as [opened [Hin Hopened_eq]].
      apply decidable.bool_decide_eq_true_1 in Hopened_eq.
      subst opened.
      unfold slot_number_opened.
      apply List.existsb_exists.
      exists s.
      split.
      {
        exact Hin.
      }
      {
        apply decidable.bool_decide_eq_true_2.
        reflexivity.
      }
    }
    {
      simpl.
      discriminate.
    }
  Qed.

  Ltac cadence_solve_inactive_net_handler :=
    match goal with
    | H : ([], ?st, []) = (?outputs, ?st', ?sent) |- _ =>
        inversion H; subst; clear H; simpl in *;
        try (unfold cadence_chorus_log_extends; simpl; apply log_extends_refl);
        try (unfold cadence_chorus_local_state_wf in *; simpl in *; assumption);
        try (unfold cadence_chorus_local_state_uses_slots in *;
             simpl in *; assumption);
        try (unfold cadence_chorus_local_state_vectors_satisfy in *;
             simpl in *; assumption);
        try (unfold cadence_chorus_local_state_log_resolution_wf in *;
             simpl in *; assumption);
        try (unfold cadence_completed_slots_source; intros; left; assumption);
        try (unfold cadence_opened_slots_source; intros; left; assumption);
        try (unfold cadence_skipped_slots_source; intros; left; assumption);
        try (unfold cadence_completed_slots_preserved; intros; assumption);
        try (unfold cadence_opened_slots_preserved; intros; assumption);
        try (unfold cadence_skipped_slots_preserved; intros; assumption);
        try (unfold cadence_conductor_completed_member_preserved;
             intros; assumption);
        try (left; assumption);
        try contradiction;
        try tauto
    end.

  Ltac cadence_contradict_no_output Hno Hin :=
    exfalso;
    apply Hno;
    first
      [ exact Hin
      | match goal with
        | H : _ = _ |- _ => rewrite H in Hin; exact Hin
        end
      | match goal with
        | H : _ = _ |- _ => rewrite <- H in Hin; exact Hin
        end ].

  Definition no_cadence_chorus_outputs
      (outputs : list CadenceOutputT) : Prop :=
    forall out, ~ In (COutputChorus out) outputs.

  Lemma cadence_finish_chorus_step_opened_slots_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus' : McpLocalStateT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus' (cls_conductor st) (cls_acs st) =
      (outputs, st', sent, timers) ->
    opened_slots_source (cls_chorus st) mcp_outputs chorus' ->
    cadence_opened_slots_source st outputs st'.
  Proof.
    intros Hfinish Hsource slot_no Hopened.
    pose proof Hfinish as Hfinish_copy.
    inversion Hfinish; subst; clear Hfinish.
    simpl in Hopened.
    unfold opened_slots_source in Hsource.
    destruct (Hsource slot_no Hopened)
      as [Hold | [opened [Hslot Hout]]].
    {
      left.
      exact Hold.
    }
    {
      right.
      exists opened.
      split.
      {
        exact Hslot.
      }
      {
        eapply cadence_finish_chorus_step_preserves_mcp_output.
        {
          exact Hout.
        }
        {
          exact Hfinish_copy.
        }
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_opened_slots_preserved
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus' : McpLocalStateT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus' (cls_conductor st) (cls_acs st) =
      (outputs, st', sent, timers) ->
    opened_slots_preserved (cls_chorus st) chorus' ->
    cadence_opened_slots_preserved st st'.
  Proof.
    intros Hfinish Hpreserved slot_no Hopened.
    inversion Hfinish; subst; clear Hfinish.
    simpl.
    exact (Hpreserved slot_no Hopened).
  Qed.

  Lemma cadence_finish_chorus_step_skipped_slots_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus' : McpLocalStateT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus' (cls_conductor st) (cls_acs st) =
      (outputs, st', sent, timers) ->
    skipped_slots_source (cls_chorus st) mcp_outputs chorus' ->
    cadence_skipped_slots_source st outputs st'.
  Proof.
    intros Hfinish Hsource slot_no Hskipped.
    pose proof Hfinish as Hfinish_copy.
    inversion Hfinish; subst; clear Hfinish.
    simpl in Hskipped.
    unfold skipped_slots_source in Hsource.
    destruct (Hsource slot_no Hskipped)
      as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
    {
      left.
      exact Hold.
    }
    {
      right.
      exists opened.
      split.
      {
        exact Hlt.
      }
      split.
      {
        exact Hnot_opened.
      }
      split.
      {
        exact Hnot_completed.
      }
      {
        eapply cadence_finish_chorus_step_preserves_mcp_output.
        {
          exact Hout.
        }
        {
          exact Hfinish_copy.
        }
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_skipped_slots_preserved
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus' : McpLocalStateT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus' (cls_conductor st) (cls_acs st) =
      (outputs, st', sent, timers) ->
    skipped_slots_preserved (cls_chorus st) chorus' ->
    cadence_skipped_slots_preserved st st'.
  Proof.
    intros Hfinish Hpreserved slot_no Hskipped.
    inversion Hfinish; subst; clear Hfinish.
    simpl.
    exact (Hpreserved slot_no Hskipped).
  Qed.

  Lemma opened_slots_source_trans_app
      (st mid st' : McpLocalStateT)
      (outs1 outs2 : list McpOutputT) :
    opened_slots_source st outs1 mid ->
    opened_slots_source mid outs2 st' ->
    opened_slots_source st (outs1 ++ outs2) st'.
  Proof.
    unfold opened_slots_source.
    intros Hleft Hright slot_no Hopened.
    destruct (Hright slot_no Hopened)
      as [Hmid | [opened [Hslot Hout]]].
    {
      destruct (Hleft slot_no Hmid)
        as [Hold | [opened [Hslot Hout]]].
      {
        left.
        exact Hold.
      }
      {
        right.
        exists opened.
        split.
        {
          exact Hslot.
        }
        {
          apply in_or_app.
          left.
          exact Hout.
        }
      }
    }
    {
      right.
      exists opened.
      split.
      {
        exact Hslot.
      }
      {
        apply in_or_app.
        right.
        exact Hout.
      }
    }
  Qed.

  Lemma completed_slots_source_trans_app
      (st mid st' : McpLocalStateT)
      (outs1 outs2 : list McpOutputT) :
    completed_slots_source st outs1 mid ->
    completed_slots_source mid outs2 st' ->
    completed_slots_source st (outs1 ++ outs2) st'.
  Proof.
    unfold completed_slots_source.
    intros Hleft Hright slot_no Hcompleted.
    destruct (Hright slot_no Hcompleted) as [Hmid | Hout].
    {
      destruct (Hleft slot_no Hmid) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        apply in_or_app.
        left.
        exact Hout.
      }
    }
    {
      right.
      apply in_or_app.
      right.
      exact Hout.
    }
  Qed.

  Lemma skipped_slots_source_trans_app
      (st mid st' : McpLocalStateT)
      (outs1 outs2 : list McpOutputT) :
    completed_slots_preserved st mid ->
    opened_slots_preserved st mid ->
    skipped_slots_source st outs1 mid ->
    skipped_slots_source mid outs2 st' ->
    skipped_slots_source st (outs1 ++ outs2) st'.
  Proof.
    unfold skipped_slots_source.
    intros Hcompleted_preserved Hopened_preserved
      Hleft Hright slot_no Hskipped.
    destruct (Hright slot_no Hskipped)
      as [Hmid | [opened [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
    {
      destruct (Hleft slot_no Hmid)
        as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
      {
        left.
        exact Hold.
      }
      {
        right.
        exists opened.
        split.
        {
          exact Hlt.
        }
        split.
        {
          exact Hnot_opened.
        }
        split.
        {
          exact Hnot_completed.
        }
        {
          apply in_or_app.
          left.
          exact Hout.
        }
      }
    }
    {
      right.
      exists opened.
      split.
      {
        exact Hlt.
      }
      split.
      {
        destruct
          (slot_number_opened slot_no (mls_open_slots st))
          eqn:Hopened_st.
        {
          exfalso.
          specialize (Hopened_preserved slot_no Hopened_st).
          rewrite Hopened_preserved in Hnot_opened.
          discriminate.
        }
        {
          reflexivity.
        }
      }
      split.
      {
        destruct
          (slot_number_completed slot_no (mls_completed_slots st))
          eqn:Hcompleted_st.
        {
          exfalso.
          specialize (Hcompleted_preserved slot_no Hcompleted_st).
          rewrite Hcompleted_preserved in Hnot_completed.
          discriminate Hnot_completed.
        }
        {
          reflexivity.
        }
      }
      {
        apply in_or_app.
        right.
        exact Hout.
      }
    }
  Qed.

  Lemma mcp_outputs_without_logs_preserves_completed
      (outputs : list McpOutputT) (slot_no : nat) :
    In (MOutputCompleted slot_no) outputs ->
    In (MOutputCompleted slot_no) (mcp_outputs_without_logs outputs).
  Proof.
    induction outputs as [|output rest IH]; intros Hin.
    {
      contradiction.
    }
    {
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        subst output.
        simpl.
        left.
        reflexivity.
      }
      {
        destruct output; simpl; try right; apply IH; exact Hin.
      }
    }
  Qed.

  Lemma mcp_outputs_without_logs_completed_inv
      (outputs : list McpOutputT) (slot_no : nat) :
    In (MOutputCompleted slot_no) (mcp_outputs_without_logs outputs) ->
    In (MOutputCompleted slot_no) outputs.
  Proof.
    induction outputs as [|output rest IH]; simpl.
    {
      intros Hin.
      exact Hin.
    }
    {
      destruct output; simpl; intros Hin.
      all: try (destruct Hin as [Hin | Hin];
        [left; exact Hin | right; apply IH; exact Hin]).
      right.
      apply IH.
      exact Hin.
    }
  Qed.

  Lemma mcp_outputs_without_logs_finalized_inv
      (outputs : list McpOutputT) (pv : ProposalVectorT) :
    In (MOutputFinalized pv) (mcp_outputs_without_logs outputs) ->
    In (MOutputFinalized pv) outputs.
  Proof.
    induction outputs as [|output rest IH]; simpl.
    {
      intros Hin.
      exact Hin.
    }
    {
      destruct output; simpl; intros Hin.
      all: try (destruct Hin as [Hin | Hin];
        [left; exact Hin | right; apply IH; exact Hin]).
      right.
      apply IH.
      exact Hin.
    }
  Qed.

  Lemma mcp_outputs_without_logs_no_log
      (outputs : list McpOutputT) (log : @McpLog Validator Payload) :
    ~ In (MOutputLog log) (mcp_outputs_without_logs outputs).
  Proof.
    induction outputs as [|output rest IH]; simpl.
    {
      intros Hin.
      exact Hin.
    }
    {
      destruct output; simpl; intros Hin; try (destruct Hin as [Hin | Hin];
        [discriminate | apply IH; exact Hin]).
      apply IH.
      exact Hin.
    }
  Qed.

  Lemma mcp_outputs_have_log_app_false
      (xs ys : list McpOutputT) :
    mcp_outputs_have_log (xs ++ ys) = false ->
    mcp_outputs_have_log xs = false /\
    mcp_outputs_have_log ys = false.
  Proof.
    induction xs as [|x xs IH]; simpl.
    {
      intros H.
      split.
      {
        reflexivity.
      }
      {
        exact H.
      }
    }
    {
      destruct x; simpl; intros H; try discriminate.
      all: specialize (IH H) as [Hxs Hys];
        split; assumption.
    }
  Qed.

  Lemma mcp_outputs_have_log_app_right_true
      (xs ys : list McpOutputT) :
    mcp_outputs_have_log ys = true ->
    mcp_outputs_have_log (xs ++ ys) = true.
  Proof.
    induction xs as [|x xs IH]; simpl.
    {
      intros H.
      exact H.
    }
    {
      destruct x; simpl; intros H; try exact (IH H); reflexivity.
    }
  Qed.

  Lemma coalesce_prefix_open_outputs_nil_left
      (outputs : list McpOutputT) :
    coalesce_prefix_open_outputs [] outputs = outputs.
  Proof.
    unfold coalesce_prefix_open_outputs.
    destruct (mcp_outputs_have_log outputs); reflexivity.
  Qed.

  Lemma mcp_outputs_without_logs_preserves_opened
      (outputs : list McpOutputT) (opened : SlotT) :
    In (MOutputOpened opened) outputs ->
    In (MOutputOpened opened) (mcp_outputs_without_logs outputs).
  Proof.
    induction outputs as [|output rest IH]; intros Hin.
    {
      contradiction.
    }
    {
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        subst output.
        simpl.
        left.
        reflexivity.
      }
      {
        destruct output; simpl; try right; apply IH; exact Hin.
      }
    }
  Qed.

  Lemma completed_slots_source_without_logs
      (st st' : McpLocalStateT) (outputs : list McpOutputT) :
    completed_slots_source st outputs st' ->
    completed_slots_source st (mcp_outputs_without_logs outputs) st'.
  Proof.
    intros Hsource slot_no Hcompleted.
    destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
    {
      left.
      exact Hold.
    }
    {
      right.
      apply mcp_outputs_without_logs_preserves_completed.
      exact Hout.
    }
  Qed.

  Lemma mcp_outputs_without_logs_opened_inv
      (outputs : list McpOutputT) (opened : SlotT) :
    In (MOutputOpened opened) (mcp_outputs_without_logs outputs) ->
    In (MOutputOpened opened) outputs.
  Proof.
    induction outputs as [|output rest IH]; simpl.
    {
      intros Hin.
      exact Hin.
    }
    {
      destruct output; simpl; intros Hin.
      all: try (destruct Hin as [Hin | Hin];
        [left; exact Hin | right; apply IH; exact Hin]).
      right.
      apply IH.
      exact Hin.
    }
  Qed.

  Lemma opened_slots_source_without_logs
      (st st' : McpLocalStateT) (outputs : list McpOutputT) :
    opened_slots_source st outputs st' ->
    opened_slots_source st (mcp_outputs_without_logs outputs) st'.
  Proof.
    intros Hsource slot_no Hopened.
    destruct (Hsource slot_no Hopened)
      as [Hold | [opened [Hslot Hout]]].
    {
      left.
      exact Hold.
    }
    {
      right.
      exists opened.
      split.
      {
        exact Hslot.
      }
      {
        apply mcp_outputs_without_logs_preserves_opened.
        exact Hout.
      }
    }
  Qed.

  Lemma skipped_slots_source_without_logs
      (st st' : McpLocalStateT) (outputs : list McpOutputT) :
    skipped_slots_source st outputs st' ->
    skipped_slots_source st (mcp_outputs_without_logs outputs) st'.
  Proof.
    intros Hsource slot_no Hskipped.
    destruct (Hsource slot_no Hskipped)
      as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
    {
      left.
      exact Hold.
    }
    {
      right.
      exists opened.
      repeat split; try assumption.
      apply mcp_outputs_without_logs_preserves_opened.
      exact Hout.
    }
  Qed.

  Lemma cadence_open_chorus_slot_completed_slots_preserved
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    completed_slots_preserved chorus chorus'.
  Proof.
    intros Hopen.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen.
    {
      apply completed_slots_preserved_refl.
    }
    {
      apply open_slot_and_skip_lower_completed_slots_preserved.
    }
  Qed.

  Lemma cadence_open_chorus_slot_completed_slots_source
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    completed_slots_source chorus outputs chorus'.
  Proof.
    intros Hopen slot_no Hcompleted.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen.
    {
      left.
      exact Hcompleted.
    }
    {
      pose proof
        (open_slot_and_skip_lower_completed_slots_source
           s chorus slot_no Hcompleted)
        as Hsource.
      simpl in Hsource.
      destruct Hsource as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        contradiction.
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_completed_slots_source
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    completed_slots_source chorus outputs chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      intros slot_no Hcompleted.
      left.
      exact Hcompleted.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        unfold coalesce_prefix_open_outputs.
        destruct (mcp_outputs_have_log outputs2).
        {
          eapply completed_slots_source_trans_app.
          {
            eapply completed_slots_source_without_logs.
            eapply cadence_open_chorus_slot_completed_slots_source.
            exact Hopen.
          }
          {
            eapply IH.
            exact Hrest.
          }
        }
        {
          eapply completed_slots_source_trans_app.
          {
            eapply cadence_open_chorus_slot_completed_slots_source.
            exact Hopen.
          }
          {
            eapply IH.
            exact Hrest.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left.
        eapply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_log_extends
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    log_extends (mls_log chorus) (mls_log chorus').
  Proof.
    intros Hopen.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen.
    {
      apply log_extends_refl.
    }
    {
      apply open_slot_and_skip_lower_log_extends.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_log_extends
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    log_extends (mls_log chorus) (mls_log chorus').
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      apply log_extends_refl.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply log_extends_trans.
        {
          eapply cadence_open_chorus_slot_log_extends.
          exact Hopen.
        }
        {
          eapply IH.
          exact Hrest.
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_no_log_preserves_log
      (me : Validator) (s : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    mcp_outputs_have_log outputs = false ->
    mls_log chorus' = mls_log chorus.
  Proof.
    intros Hopen Hno_log.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen;
      simpl in Hno_log.
    {
      reflexivity.
    }
    {
      discriminate Hno_log.
    }
  Qed.

  Lemma cadence_open_chorus_slot_log_output_extends_state
      (me : Validator) (s : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT))
      (log : @McpLog Validator Payload) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputLog log) outputs ->
    log = mls_log chorus'.
  Proof.
    intros Hopen Hin.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen;
      simpl in Hin.
    {
      contradiction.
    }
    {
      destruct Hin as [Hlog | [Hlog | []]].
      {
        discriminate.
      }
      {
        inversion Hlog; subst; clear Hlog.
        reflexivity.
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_no_log_preserves_log
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    mcp_outputs_have_log outputs = false ->
    mls_log chorus' = mls_log chorus.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Hno_log.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      reflexivity.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        unfold coalesce_prefix_open_outputs in Hno_log.
        destruct (mcp_outputs_have_log outputs2) eqn:Hhas_log_rest.
        {
          change
            (mcp_outputs_have_log
               (mcp_outputs_without_logs outputs1 ++ outputs2) = false)
            in Hno_log.
          pose proof
            (mcp_outputs_have_log_app_right_true
               (mcp_outputs_without_logs outputs1) outputs2
               Hhas_log_rest) as Hhas_log.
          pose proof (eq_trans (eq_sym Hhas_log) Hno_log) as Htrue_false.
          discriminate Htrue_false.
        }
        {
          apply mcp_outputs_have_log_app_false in Hno_log.
          destruct Hno_log as [Hno_log_open Hno_log_rest].
          assert (Hsame_open : mls_log chorus1 = mls_log chorus).
          {
            eapply cadence_open_chorus_slot_no_log_preserves_log;
              eauto.
          }
          assert (Hsame_rest : mls_log chorus' = mls_log chorus1).
          {
            eapply IH; eauto.
          }
          rewrite Hsame_rest.
          exact Hsame_open.
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left in Hno_log.
        eapply IH; eauto.
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_log_output_extends_state
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT))
      (log : @McpLog Validator Payload) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputLog log) outputs ->
    log = mls_log chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Hin.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        {
          destruct (mcp_outputs_have_log outputs2) eqn:Hhas_log_rest.
          {
            exfalso.
            eapply mcp_outputs_without_logs_no_log.
            exact Hin.
          }
          assert (Hlog : log = mls_log chorus1).
          {
            eapply cadence_open_chorus_slot_log_output_extends_state.
            {
              exact Hopen.
            }
            {
              exact Hin.
            }
          }
          assert
            (Hrest_same :
              mls_log chorus' = mls_log chorus1).
          {
            eapply cadence_open_scheduled_prefix_no_log_preserves_log.
            {
              exact Hrest.
            }
            {
              exact Hhas_log_rest.
            }
          }
          rewrite Hlog.
          symmetry.
          exact Hrest_same.
        }
        {
          eapply IH; eauto.
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left in Hin.
        eapply IH; eauto.
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_local_state_wf
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    mcp_local_state_wf chorus ->
    mcp_local_state_wf chorus'.
  Proof.
    intros Hopen Hwf.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen.
    {
      exact Hwf.
    }
    {
      apply open_slot_and_skip_lower_local_state_wf.
      exact Hwf.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_local_state_wf
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    mcp_local_state_wf chorus ->
    mcp_local_state_wf chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Hwf.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      exact Hwf.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        {
          exact Hrest.
        }
        {
          eapply cadence_open_chorus_slot_local_state_wf.
          {
            exact Hopen.
          }
          {
            exact Hwf.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        {
          exact Hrest.
        }
        {
          exact Hwf.
        }
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    mcp_local_state_uses_slots slot_ok chorus ->
    mcp_local_state_uses_slots slot_ok chorus'.
  Proof.
    intros Hopen Huses.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen.
    {
      exact Huses.
    }
    {
      apply open_slot_and_skip_lower_uses_slots.
      exact Huses.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    mcp_local_state_uses_slots slot_ok chorus ->
    mcp_local_state_uses_slots slot_ok chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Huses.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      exact Huses.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        {
          exact Hrest.
        }
        {
          eapply cadence_open_chorus_slot_local_state_uses_slots.
          {
            exact Hopen.
          }
          {
            exact Huses.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        {
          exact Hrest.
        }
        {
          exact Huses.
        }
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_local_state_vectors_satisfy
      (P : ProposalVector Validator Payload -> Prop)
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    mcp_local_state_vectors_satisfy P chorus ->
    mcp_local_state_vectors_satisfy P chorus'.
  Proof.
    intros Hopen Hsatisfy.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen.
    {
      exact Hsatisfy.
    }
    {
      apply open_slot_and_skip_lower_vectors_satisfy.
      exact Hsatisfy.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_local_state_vectors_satisfy
      (P : ProposalVector Validator Payload -> Prop)
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    mcp_local_state_vectors_satisfy P chorus ->
    mcp_local_state_vectors_satisfy P chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Hsatisfy.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      exact Hsatisfy.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        {
          exact Hrest.
        }
        {
          eapply cadence_open_chorus_slot_local_state_vectors_satisfy.
          {
            exact Hopen.
          }
          {
            exact Hsatisfy.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        {
          exact Hrest.
        }
        {
          exact Hsatisfy.
        }
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_log_resolution_wf
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    mcp_local_state_log_resolution_wf chorus ->
    mcp_local_state_log_resolution_wf chorus'.
  Proof.
    intros Hopen Hresolution.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen.
    {
      exact Hresolution.
    }
    {
      apply open_slot_and_skip_lower_log_resolution_wf.
      exact Hresolution.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_log_resolution_wf
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    mcp_local_state_log_resolution_wf chorus ->
    mcp_local_state_log_resolution_wf chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Hresolution.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      exact Hresolution.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        {
          exact Hrest.
        }
        {
          eapply cadence_open_chorus_slot_log_resolution_wf.
          {
            exact Hopen.
          }
          {
            exact Hresolution.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        {
          exact Hrest.
        }
        {
          exact Hresolution.
        }
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_opened_slots_source
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    opened_slots_source chorus outputs chorus'.
  Proof.
    intros Hopen.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen.
    {
      intros slot_no Hopened.
      left.
      exact Hopened.
    }
    {
      unfold opened_slots_source.
      intros slot_no Hopened.
      pose proof
        (open_slot_and_skip_lower_opened_slots_source
           s chorus slot_no Hopened)
        as Hsource.
      simpl in Hsource.
      destruct Hsource as [Hold | [opened [Hslot Hout]]].
      {
        left.
        exact Hold.
      }
      {
        right.
        exists opened.
        split.
        {
          exact Hslot.
        }
        {
          destruct Hout as [Hout | []].
          simpl.
          left.
          exact Hout.
        }
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_opened_slots_preserved
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    opened_slots_preserved chorus chorus'.
  Proof.
    intros Hopen.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen.
    {
      apply opened_slots_preserved_refl.
    }
    {
      apply open_slot_and_skip_lower_opened_slots_preserved.
    }
  Qed.

  Lemma cadence_open_chorus_slot_skipped_slots_source
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    skipped_slots_source chorus outputs chorus'.
  Proof.
    intros Hopen.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen.
    {
      intros slot_no Hskipped.
      left.
      exact Hskipped.
    }
    {
      unfold skipped_slots_source.
      intros slot_no Hskipped.
      pose proof
        (open_slot_and_skip_lower_skipped_slots_source
           s chorus slot_no Hskipped)
        as Hsource.
      simpl in Hsource.
      destruct Hsource as
        [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
      {
        left.
        exact Hold.
      }
      {
        right.
        exists opened.
        repeat split; try assumption.
        simpl in Hout.
        destruct Hout as [Hout | []].
        left.
        exact Hout.
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_skipped_slots_preserved
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    skipped_slots_preserved chorus chorus'.
  Proof.
    intros Hopen.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen.
    {
      apply skipped_slots_preserved_refl.
    }
    {
      apply open_slot_and_skip_lower_skipped_slots_preserved.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_completed_slots_preserved
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    completed_slots_preserved chorus chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      apply completed_slots_preserved_refl.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply completed_slots_preserved_trans.
        {
          eapply cadence_open_chorus_slot_completed_slots_preserved.
          exact Hopen.
        }
        {
          eapply IH.
          exact Hrest.
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_opened_slots_source
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    opened_slots_source chorus outputs chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      intros slot_no Hopened.
      left.
      exact Hopened.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        unfold coalesce_prefix_open_outputs.
        destruct (mcp_outputs_have_log outputs2).
        {
          eapply opened_slots_source_trans_app.
          {
            eapply opened_slots_source_without_logs.
            eapply cadence_open_chorus_slot_opened_slots_source.
            exact Hopen.
          }
          {
            eapply IH.
            exact Hrest.
          }
        }
        {
          eapply opened_slots_source_trans_app.
          {
            eapply cadence_open_chorus_slot_opened_slots_source.
            exact Hopen.
          }
          {
            eapply IH.
            exact Hrest.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left.
        eapply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_opened_slots_preserved
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    opened_slots_preserved chorus chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      apply opened_slots_preserved_refl.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply opened_slots_preserved_trans.
        {
          eapply cadence_open_chorus_slot_opened_slots_preserved.
          exact Hopen.
        }
        {
          eapply IH.
          exact Hrest.
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_skipped_slots_source
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    skipped_slots_source chorus outputs chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      intros slot_no Hskipped.
      left.
      exact Hskipped.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        unfold coalesce_prefix_open_outputs.
        destruct (mcp_outputs_have_log outputs2).
        {
          eapply skipped_slots_source_trans_app.
          {
            eapply cadence_open_chorus_slot_completed_slots_preserved.
            exact Hopen.
          }
          {
            eapply cadence_open_chorus_slot_opened_slots_preserved.
            exact Hopen.
          }
          {
            eapply skipped_slots_source_without_logs.
            eapply cadence_open_chorus_slot_skipped_slots_source.
            exact Hopen.
          }
          {
            eapply IH.
            exact Hrest.
          }
        }
        {
          eapply skipped_slots_source_trans_app.
          {
            eapply cadence_open_chorus_slot_completed_slots_preserved.
            exact Hopen.
          }
          {
            eapply cadence_open_chorus_slot_opened_slots_preserved.
            exact Hopen.
          }
          {
            eapply cadence_open_chorus_slot_skipped_slots_source.
            exact Hopen.
          }
          {
            eapply IH.
            exact Hrest.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left.
        eapply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_skipped_slots_preserved
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    skipped_slots_preserved chorus chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      apply skipped_slots_preserved_refl.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply skipped_slots_preserved_trans.
        {
          eapply cadence_open_chorus_slot_skipped_slots_preserved.
          exact Hopen.
        }
        {
          eapply IH.
          exact Hrest.
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_no_completed_output
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT))
      (slot_no : nat) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    ~ In (MOutputCompleted slot_no) outputs.
  Proof.
    intros Hopen Hin.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen;
      simpl in Hin.
    {
      contradiction.
    }
    {
      destruct Hin as [Hin | [Hin | []]]; discriminate.
    }
  Qed.

  Lemma cadence_open_chorus_slot_no_finalized_output
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT))
      (pv : ProposalVectorT) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    ~ In (MOutputFinalized pv) outputs.
  Proof.
    intros Hopen Hin.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen;
      simpl in Hin.
    {
      contradiction.
    }
    {
      destruct Hin as [Hin | [Hin | []]]; discriminate.
    }
  Qed.

  Lemma cadence_open_chorus_slot_opened_output_matches_state
      (me : Validator) (s opened : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputOpened opened) outputs ->
    slot_number_opened
      (slot_number opened) (mls_open_slots chorus') = true.
  Proof.
    intros Hopen Hin.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen;
      simpl in Hin.
    {
      contradiction.
    }
    {
      destruct Hin as [Hopened | [Hopened | []]].
      {
        inversion Hopened; subst; clear Hopened.
        apply slot_number_opened_open_slot_and_skip_lower.
      }
      {
        discriminate.
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_opened_output_number
      (me : Validator) (s opened : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputOpened opened) outputs ->
    slot_number opened = slot_number s.
  Proof.
    intros Hopen Hin.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen;
      simpl in Hin.
    {
      contradiction.
    }
    {
      destruct Hin as [Hopened | [Hopened | []]].
      {
        inversion Hopened; subst; clear Hopened.
        reflexivity.
      }
      {
        discriminate.
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_opened_output_eq
      (me : Validator) (s opened : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputOpened opened) outputs ->
    opened = s.
  Proof.
    intros Hopen Hin.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen;
      simpl in Hin.
    {
      contradiction.
    }
    {
      destruct Hin as [Hopened | [Hopened | []]].
      {
        inversion Hopened; subst; clear Hopened.
        reflexivity.
      }
      {
        discriminate.
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_opened_output_source
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (opened : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputOpened opened) outputs ->
    exists slot_no,
      In slot_no scheduled_slots /\
      slot_no <= target_slot_no /\
      opened = acs_slot_at conductor_config slot_no.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Hin.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no))
        eqn:Hscheduled_le_bool.
      {
        apply bool_decide_eq_true_1 in Hscheduled_le_bool.
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        {
          assert (Hin1 : In (MOutputOpened opened) outputs1).
          {
            destruct (mcp_outputs_have_log outputs2).
            {
              apply mcp_outputs_without_logs_opened_inv.
              exact Hin.
            }
            {
              exact Hin.
            }
          }
          exists scheduled_slot_no.
          repeat split.
          {
            left.
            reflexivity.
          }
          {
            exact Hscheduled_le_bool.
          }
          {
            eapply cadence_open_chorus_slot_opened_output_eq;
              eauto.
          }
        }
        {
          destruct (IH chorus1 outputs2 chorus' sent2 timers2 Hrest Hin)
            as [slot_no [Hin_rest [Hle Hopened]]].
          exists slot_no.
          repeat split.
          {
            right.
            exact Hin_rest.
          }
          {
            exact Hle.
          }
          {
            exact Hopened.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left in Hin.
        destruct (IH chorus outputs2 chorus' sent timers Hrest Hin)
          as [slot_no [Hin_rest [Hle Hopened]]].
        exists slot_no.
        repeat split.
        {
          right.
          exact Hin_rest.
        }
        {
          exact Hle.
        }
        {
          exact Hopened.
        }
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_opened_output_in_schedule
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (opened : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    acs_conductor_config_wf conductor_config ->
    (forall slot_no,
      In slot_no scheduled_slots ->
      0 < slot_no) ->
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputOpened opened) outputs ->
    slot_in_schedule (acs_slot_at conductor_config) opened.
  Proof.
    intros Hcfg.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hpositive Hprefix Hin.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no))
        eqn:Hscheduled_le_bool.
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        {
          assert (Hin1 : In (MOutputOpened opened) outputs1).
          {
            destruct (mcp_outputs_have_log outputs2).
            {
              apply mcp_outputs_without_logs_opened_inv.
              exact Hin.
            }
            {
              exact Hin.
            }
          }
          assert
            (Hopened :
              opened = acs_slot_at conductor_config scheduled_slot_no).
          {
            eapply cadence_open_chorus_slot_opened_output_eq;
              eauto.
          }
          subst opened.
          eapply acs_conductor_slot_at_in_schedule.
          {
            exact Hcfg.
          }
          {
            apply Hpositive.
            left.
            reflexivity.
          }
        }
        {
          eapply IH.
          {
            intros slot_no Hin_rest.
            apply Hpositive.
            right.
            exact Hin_rest.
          }
          {
            exact Hrest.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left in Hin.
        eapply IH.
        {
          intros slot_no Hin_rest.
          apply Hpositive.
          right.
          exact Hin_rest.
        }
        {
          exact Hrest.
        }
        {
          exact Hin.
        }
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_opened_output_matches_state
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (opened : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputOpened opened) outputs ->
    slot_number_opened
      (slot_number opened) (mls_open_slots chorus') = true.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Hin.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        {
          assert (Hin1 : In (MOutputOpened opened) outputs1).
          {
            destruct (mcp_outputs_have_log outputs2).
            {
              apply mcp_outputs_without_logs_opened_inv.
              exact Hin.
            }
            {
              exact Hin.
            }
          }
          assert
            (Hopened :
              slot_number_opened
                (slot_number opened) (mls_open_slots chorus1) = true).
          {
            eapply cadence_open_chorus_slot_opened_output_matches_state.
            {
              exact Hopen.
            }
            {
              exact Hin1.
            }
          }
          assert (Hpreserved : opened_slots_preserved chorus1 chorus').
          {
            eapply cadence_open_scheduled_prefix_opened_slots_preserved.
            exact Hrest.
          }
          exact (Hpreserved (slot_number opened) Hopened).
        }
        {
          eapply IH; eauto.
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left in Hin.
        eapply IH; eauto.
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_opened_output_le_target
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (opened : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    (forall slot_no,
      In slot_no scheduled_slots ->
      slot_number (acs_slot_at conductor_config slot_no) = slot_no) ->
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputOpened opened) outputs ->
    slot_number opened <= target_slot_no.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hnumbers Hprefix Hin.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no))
        eqn:Hscheduled_le_bool.
      {
        apply bool_decide_eq_true_1 in Hscheduled_le_bool.
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        {
          assert (Hin1 : In (MOutputOpened opened) outputs1).
          {
            destruct (mcp_outputs_have_log outputs2).
            {
              apply mcp_outputs_without_logs_opened_inv.
              exact Hin.
            }
            {
              exact Hin.
            }
          }
          pose proof
            (@cadence_open_chorus_slot_opened_output_number
               me (acs_slot_at conductor_config scheduled_slot_no) opened
               chorus chorus1 outputs1 sent1 timers1 Hopen Hin1)
            as Hopened_number.
          rewrite (Hnumbers scheduled_slot_no (or_introl eq_refl))
            in Hopened_number.
          lia.
        }
        {
          eapply IH.
          {
            intros slot_no Hin_rest.
            apply Hnumbers.
            right.
            exact Hin_rest.
          }
          {
            exact Hrest.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left in Hin.
        eapply IH.
        {
          intros slot_no Hin_rest.
          apply Hnumbers.
          right.
          exact Hin_rest.
        }
        {
          exact Hrest.
        }
        {
          exact Hin.
        }
      }
    }
  Qed.

  Lemma slot_number_skipped_false_of_no_member
      (slot_no : nat) (skipped : list nat) :
    (forall n, In n skipped -> n <> slot_no) ->
    slot_number_skipped slot_no skipped = false.
  Proof.
    intros Hno_member.
    destruct (slot_number_skipped slot_no skipped) eqn:Hskipped.
    {
      apply slot_number_skipped_true_in in Hskipped.
      specialize (Hno_member slot_no Hskipped).
      contradiction.
    }
    {
      reflexivity.
    }
  Qed.

  Lemma implicit_skipped_numbers_self_false
      (s : SlotT) (opened : list SlotT) (completed : list nat) :
    slot_number_skipped
      (slot_number s)
      (implicit_skipped_numbers s opened completed) = false.
  Proof.
    apply slot_number_skipped_false_of_no_member.
    intros slot_no Hin Heq.
    subst slot_no.
    pose proof
      (implicit_skipped_numbers_lt
         s opened completed (slot_number s) Hin) as Hlt.
    lia.
  Qed.

  Lemma slot_resolved_false_not_skipped
      (s : SlotT) (st : McpLocalStateT) :
    slot_resolved s st = false ->
    slot_number_skipped
      (slot_number s) (mls_skipped_slots st) = false.
  Proof.
    intros Hresolved.
    unfold slot_resolved, slot_number_resolved in Hresolved.
    apply Bool.orb_false_iff in Hresolved as [_ Hskipped].
    exact Hskipped.
  Qed.

  Lemma open_slot_and_skip_lower_opened_slot_not_skipped
      (s : SlotT) (st : McpLocalStateT) :
    slot_number_skipped
      (slot_number s) (mls_skipped_slots st) = false ->
    slot_number_skipped
      (slot_number s)
      (mls_skipped_slots (open_slot_and_skip_lower s st)) = false.
  Proof.
    intros Hnot_skipped.
    unfold open_slot_and_skip_lower, mark_skipped_many.
    simpl.
    apply slot_number_skipped_app_false.
    {
      apply implicit_skipped_numbers_self_false.
    }
    {
      unfold add_open_slot.
      destruct (slot_opened s st);
        simpl;
        exact Hnot_skipped.
    }
  Qed.

  Lemma cadence_open_chorus_slot_opened_output_not_skipped
      (me : Validator) (s opened : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputOpened opened) outputs ->
    slot_number_skipped
      (slot_number opened) (mls_skipped_slots chorus') = false.
  Proof.
    intros Hopen Hin.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus)
      eqn:Hguard;
      inversion Hopen; subst; clear Hopen;
      simpl in Hin.
    {
      contradiction.
    }
    {
      destruct Hin as [Hopened | [Hopened | []]].
      {
        inversion Hopened; subst opened; clear Hopened.
        apply Bool.orb_false_iff in Hguard as [_ Hresolved].
        apply open_slot_and_skip_lower_opened_slot_not_skipped.
        apply slot_resolved_false_not_skipped.
        exact Hresolved.
      }
      {
        discriminate.
      }
    }
  Qed.

  Lemma skipped_slots_source_preserves_not_skipped_opened
      (slot_no : nat) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) :
    skipped_slots_source st outputs st' ->
    slot_number_opened slot_no (mls_open_slots st) = true ->
    slot_number_skipped slot_no (mls_skipped_slots st) = false ->
    slot_number_skipped slot_no (mls_skipped_slots st') = false.
  Proof.
    intros Hsource Hopened Hnot_skipped.
    destruct (slot_number_skipped slot_no (mls_skipped_slots st'))
      eqn:Hskipped'.
    {
      destruct (Hsource slot_no Hskipped')
        as [Hskipped_old
           | [opened [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
      {
        rewrite Hnot_skipped in Hskipped_old.
        discriminate.
      }
      {
        rewrite Hopened in Hnot_opened.
        discriminate.
      }
    }
    {
      reflexivity.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_preserves_not_skipped_opened
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT))
      (slot_no : nat) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    slot_number_opened slot_no (mls_open_slots chorus) = true ->
    slot_number_skipped slot_no (mls_skipped_slots chorus) = false ->
    slot_number_skipped slot_no (mls_skipped_slots chorus') = false.
  Proof.
    intros Hprefix Hopened Hnot_skipped.
    eapply skipped_slots_source_preserves_not_skipped_opened.
    {
      eapply cadence_open_scheduled_prefix_skipped_slots_source.
      exact Hprefix.
    }
    {
      exact Hopened.
    }
    {
      exact Hnot_skipped.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_opened_output_not_skipped
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (opened : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputOpened opened) outputs ->
    slot_number_skipped
      (slot_number opened) (mls_skipped_slots chorus') = false.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Hin.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        {
          assert (Hin1 : In (MOutputOpened opened) outputs1).
          {
            destruct (mcp_outputs_have_log outputs2).
            {
              apply mcp_outputs_without_logs_opened_inv.
              exact Hin.
            }
            {
              exact Hin.
            }
          }
          assert
            (Hnot_skipped1 :
              slot_number_skipped
                (slot_number opened)
                (mls_skipped_slots chorus1) = false).
          {
            eapply cadence_open_chorus_slot_opened_output_not_skipped.
            {
              exact Hopen.
            }
            {
              exact Hin1.
            }
          }
          assert
            (Hopened1 :
              slot_number_opened
                (slot_number opened) (mls_open_slots chorus1) = true).
          {
            eapply cadence_open_chorus_slot_opened_output_matches_state.
            {
              exact Hopen.
            }
            {
              exact Hin1.
            }
          }
          eapply cadence_open_scheduled_prefix_preserves_not_skipped_opened.
          {
            exact Hrest.
          }
          {
            exact Hopened1.
          }
          {
            exact Hnot_skipped1.
          }
        }
        {
          eapply IH.
          {
            exact Hrest.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left in Hin.
        eapply IH; eauto.
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_opened_output_skips_lower_unresolved
      (me : Validator) (s opened : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT))
      (slot_no : nat) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputOpened opened) outputs ->
    1 <= slot_no ->
    slot_no < slot_number opened ->
    slot_number_opened slot_no (mls_open_slots chorus) = false ->
    slot_number_completed slot_no (mls_completed_slots chorus) = false ->
    slot_number_skipped slot_no (mls_skipped_slots chorus') = true.
  Proof.
    intros Hopen Hin Hlower Hupper Hnot_opened Hnot_completed.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen;
      simpl in Hin.
    {
      contradiction.
    }
    {
      destruct Hin as [Hopened | [Hopened | []]].
      {
        inversion Hopened; subst; clear Hopened.
        eapply open_slot_and_skip_lower_skips_lower_unopened_uncompleted;
          eauto.
      }
      {
        discriminate.
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_completed_false_preserved
      (me : Validator) (s : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT))
      (slot_no : nat) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    slot_number_completed slot_no (mls_completed_slots chorus) = false ->
    slot_number_completed slot_no (mls_completed_slots chorus') = false.
  Proof.
    intros Hopen Hnot_completed.
    destruct
      (slot_number_completed slot_no (mls_completed_slots chorus'))
      eqn:Hcompleted.
    {
      assert
        (Hsource : completed_slots_source chorus outputs chorus').
      {
        eapply cadence_open_chorus_slot_completed_slots_source.
        exact Hopen.
      }
      destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
      {
        rewrite Hnot_completed in Hold.
        discriminate.
      }
      {
        exfalso.
        eapply cadence_open_chorus_slot_no_completed_output; eauto.
      }
    }
    {
      reflexivity.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_opened_output_skips_lower_unresolved
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (opened : SlotT)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT))
      (slot_no : nat) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputOpened opened) outputs ->
    (forall lower,
      slot_number lower = slot_no ->
      ~ In (MOutputOpened lower) outputs) ->
    1 <= slot_no ->
    slot_no < slot_number opened ->
    slot_number_opened slot_no (mls_open_slots chorus) = false ->
    slot_number_completed slot_no (mls_completed_slots chorus) = false ->
    slot_number_skipped slot_no (mls_skipped_slots chorus') = true.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Hin Hno_lower
        Hlower Hupper Hnot_opened Hnot_completed.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        {
          assert (Hin1 : In (MOutputOpened opened) outputs1).
          {
            destruct (mcp_outputs_have_log outputs2).
            {
              apply mcp_outputs_without_logs_opened_inv.
              exact Hin.
            }
            {
              exact Hin.
            }
          }
          assert
            (Hskipped1 :
              slot_number_skipped
                slot_no (mls_skipped_slots chorus1) = true).
          {
            eapply
              cadence_open_chorus_slot_opened_output_skips_lower_unresolved.
            {
              exact Hopen.
            }
            {
              exact Hin1.
            }
            {
              exact Hlower.
            }
            {
              exact Hupper.
            }
            {
              exact Hnot_opened.
            }
            {
              exact Hnot_completed.
            }
          }
          assert
            (Hskipped_preserved :
              skipped_slots_preserved chorus1 chorus').
          {
            eapply cadence_open_scheduled_prefix_skipped_slots_preserved.
            exact Hrest.
          }
          exact (Hskipped_preserved slot_no Hskipped1).
        }
        {
          assert
            (Hnot_opened1 :
              slot_number_opened slot_no (mls_open_slots chorus1) = false).
          {
            destruct
              (slot_number_opened slot_no (mls_open_slots chorus1))
              eqn:Hopened1.
            {
              assert
                (Hsource : opened_slots_source chorus outputs1 chorus1).
              {
                eapply cadence_open_chorus_slot_opened_slots_source.
                exact Hopen.
              }
              destruct (Hsource slot_no Hopened1)
                as [Hold | [lower [Hslot Hout]]].
              {
                rewrite Hnot_opened in Hold.
                discriminate.
              }
              {
                exfalso.
                specialize (Hno_lower lower Hslot).
                apply Hno_lower.
                apply in_or_app.
                left.
                destruct (mcp_outputs_have_log outputs2);
                  [apply mcp_outputs_without_logs_preserves_opened |];
                exact Hout.
              }
            }
            {
              reflexivity.
            }
          }
          assert
            (Hnot_completed1 :
              slot_number_completed
                slot_no (mls_completed_slots chorus1) = false).
          {
            eapply cadence_open_chorus_slot_completed_false_preserved;
              eauto.
          }
          eapply IH.
          {
            exact Hrest.
          }
          {
            exact Hin.
          }
          {
            intros lower Hslot Hin_lower.
            specialize (Hno_lower lower Hslot).
            apply Hno_lower.
            apply in_or_app.
            right.
            exact Hin_lower.
          }
          {
            exact Hlower.
          }
          {
            exact Hupper.
          }
          {
            exact Hnot_opened1.
          }
          {
            exact Hnot_completed1.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left in Hin.
        eapply IH; eauto.
        intros lower Hslot Hin_lower.
        apply (Hno_lower lower Hslot).
        rewrite coalesce_prefix_open_outputs_nil_left.
        exact Hin_lower.
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_no_completed_output
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT))
      (slot_no : nat) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    ~ In (MOutputCompleted slot_no) outputs.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Hin.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      simpl in Hin.
      exact Hin.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        {
          assert (Hin1 : In (MOutputCompleted slot_no) outputs1).
          {
            destruct (mcp_outputs_have_log outputs2).
            {
              apply mcp_outputs_without_logs_completed_inv.
              exact Hin.
            }
            {
              exact Hin.
            }
          }
          eapply cadence_open_chorus_slot_no_completed_output.
          {
            exact Hopen.
          }
          {
            exact Hin1.
          }
        }
        {
          eapply IH.
          {
            exact Hrest.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left in Hin.
        eapply IH.
        {
          exact Hrest.
        }
        {
          exact Hin.
        }
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_no_finalized_output
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT))
      (pv : ProposalVectorT) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    ~ In (MOutputFinalized pv) outputs.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [| scheduled_slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Hin.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      simpl in Hin.
      exact Hin.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config scheduled_slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        {
          assert (Hin1 : In (MOutputFinalized pv) outputs1).
          {
            destruct (mcp_outputs_have_log outputs2).
            {
              apply mcp_outputs_without_logs_finalized_inv.
              exact Hin.
            }
            {
              exact Hin.
            }
          }
          eapply cadence_open_chorus_slot_no_finalized_output.
          {
            exact Hopen.
          }
          {
            exact Hin1.
          }
        }
        {
          eapply IH.
          {
            exact Hrest.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left in Hin.
        eapply IH.
        {
          exact Hrest.
        }
        {
          exact Hin.
        }
      }
    }
  Qed.

  Lemma no_cadence_chorus_outputs_app
      (xs ys : list CadenceOutputT) :
    no_cadence_chorus_outputs xs ->
    no_cadence_chorus_outputs ys ->
    no_cadence_chorus_outputs (xs ++ ys).
  Proof.
    intros Hxs Hys out Hin.
    apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    {
      exact (Hxs out Hin).
    }
    {
      exact (Hys out Hin).
    }
  Qed.

  Lemma cadence_route_schedule_open_no_chorus
      (out : @AcsConductorOutput Validator) :
    no_cadence_chorus_outputs
      (fst
         (@cadence_route_schedule_open
            Validator Payload Root Sig out)).
  Proof.
    destruct out; simpl; intros chorus Hin;
      destruct Hin as [Hin | []]; inversion Hin.
  Qed.

  Lemma cadence_route_conductor_schedule_outputs_no_chorus
      (outputs : list (@AcsConductorOutput Validator)) :
    no_cadence_chorus_outputs
      (fst
         (@cadence_route_conductor_schedule_outputs
            Validator Payload Root Sig outputs)).
  Proof.
    induction outputs as [| out rest IH].
    {
      simpl; intros chorus Hin; exact Hin.
    }
    {
      simpl.
      destruct
        (@cadence_route_schedule_open
           Validator Payload Root Sig out)
        as [outs1 timers1] eqn:Hroute.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig rest)
        as [outs2 timers2] eqn:Hrest.
      apply no_cadence_chorus_outputs_app.
      {
        pose proof (cadence_route_schedule_open_no_chorus out) as Hno.
        rewrite Hroute in Hno.
        exact Hno.
      }
      {
        inversion Hrest; subst.
        exact IH.
      }
    }
  Qed.

  Lemma cadence_feed_acs_decisions_no_chorus
      (now : LocalTime)
      (outputs : list (@CadenceAcsOutput Validator))
      (conductor : @AcsConductorState Validator) :
    no_cadence_chorus_outputs
      (fst
         (fst
            (@cadence_feed_acs_decisions
               Validator Payload Root Sig conductor_config
               now outputs conductor))).
  Proof.
    revert conductor.
    induction outputs as [| acs_output rest IH]; intros conductor.
    {
      simpl; intros chorus Hin; exact Hin.
    }
    {
      destruct acs_output as [window pairs].
      simpl.
      destruct
        (@acs_conductor_after_decision
           Validator conductor_config window pairs now conductor)
        as [conductor_outputs conductor'] eqn:Hconductor.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig conductor_outputs)
        as [scheduled_outputs timer_commands] eqn:Hschedule.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now rest conductor')
        as [[rest_outputs conductor''] rest_timer_commands] eqn:Hrest.
      intros chorus Hin.
      cbn in Hin.
      apply List.in_inv in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin.
      }
      {
        apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        {
          pose proof
            (cadence_route_conductor_schedule_outputs_no_chorus
               conductor_outputs) as Hno_schedule.
          rewrite Hschedule in Hno_schedule.
          exact (Hno_schedule chorus Hin).
        }
        {
          specialize (IH conductor').
          rewrite Hrest in IH.
          exact (IH chorus Hin).
        }
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_no_chorus
      (me : Validator) (now : LocalTime)
      (outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    no_cadence_chorus_outputs
      (@cr_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay
            me now outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH]; intros conductor acs.
    {
      simpl; intros chorus Hin; exact Hin.
    }
    {
      destruct out as [s not_before | window first_slot].
      {
        simpl.
        intros chorus Hin.
        apply List.in_inv in Hin.
        destruct Hin as [Hin | Hin].
        {
          inversion Hin.
        }
        {
          exact (IH conductor acs chorus Hin).
        }
      }
      {
        cbn [cadence_route_conductor_outputs cr_outputs].
        destruct
          (@cadence_acs_handle_input
             Validator _ validators me
             (CAcsInputPropose window first_slot) acs)
          as [[acs_outputs acs'] acs_sent].
      destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig conductor_config
             now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
        intros chorus Hin.
        apply List.in_inv in Hin.
        destruct Hin as [Hin | Hin].
        {
          inversion Hin.
        }
        {
          apply in_app_or in Hin.
          destruct Hin as [Hin | Hin].
          {
            pose proof
              (cadence_feed_acs_decisions_no_chorus
                 now acs_outputs conductor) as Hno_decisions.
            rewrite Hdecisions in Hno_decisions.
            exact (Hno_decisions chorus Hin).
          }
          {
            exact (IH conductor' acs' chorus Hin).
          }
        }
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_no_chorus
      (me : Validator) (now : LocalTime)
      (outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    no_cadence_chorus_outputs
      (@cr_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_feed_chorus_completions
            validators conductor_config acs_decision_delay
            me now outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH]; intros conductor acs.
    {
      simpl; intros chorus Hin; exact Hin.
    }
    {
      destruct out as
        [pv
        | log
        | pv
        | s
        | slot_no
        | s mb];
        simpl;
        try exact (IH conductor acs).
      destruct
        (@acs_conductor_after_completion
           Validator conductor_config slot_no now conductor)
        as [conductor_outputs conductor'] eqn:Hconductor.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ validators conductor_config
           acs_decision_delay me now conductor_outputs conductor' acs)
        as routed_conductor eqn:Hrouted.
      simpl.
      apply no_cadence_chorus_outputs_app.
      {
        subst routed_conductor.
        apply cadence_route_conductor_outputs_no_chorus.
      }
      {
        exact (IH
          (@cr_conductor
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert routed_conductor)
          (@cr_acs
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert routed_conductor)).
      }
    }
  Qed.

  Lemma cadence_mapped_chorus_output_inv
      (out : McpOutputT) (outputs : list McpOutputT) :
    In (COutputChorus out) (List.map COutputChorus outputs) ->
    In out outputs.
  Proof.
    induction outputs as [| output rest IH].
    {
      simpl; intros Hin; exact Hin.
    }
    {
      simpl.
      intros Hin.
      apply List.in_inv in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin; subst.
        left; reflexivity.
      }
      {
        right.
        exact (IH Hin).
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_chorus_output_inv
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (out : McpOutputT)
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now mcp_outputs
      chorus conductor acs =
      (cadence_outputs, st', sent, timers) ->
    In (COutputChorus out) cadence_outputs ->
    In out mcp_outputs.
  Proof.
    intros Hfinish Hin.
    unfold cadence_finish_chorus_step in Hfinish.
    destruct
      (cadence_feed_chorus_completions
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timers] eqn:Hrouted.
    inversion Hfinish; subst; clear Hfinish.
    apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    {
      exact (cadence_mapped_chorus_output_inv out mcp_outputs Hin).
    }
    {
      pose proof
        (cadence_feed_chorus_completions_no_chorus
           me now mcp_outputs conductor acs) as Hno.
      rewrite Hrouted in Hno.
      exfalso.
      exact (Hno out Hin).
    }
  Qed.

  Lemma cadence_honest_open_slot_timer_opened_output_inv
      (now : LocalTime) (me : Validator)
      (s opened : SlotT) (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerOpenSlot s) st =
      (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputOpened opened)) outputs ->
    exists fired,
      CTimerOpenSlot s = CTimerOpenSlot fired.
  Proof.
    intros _ _.
    exists s.
    reflexivity.
  Qed.

  Lemma cadence_finish_acs_step_no_chorus
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (out : McpOutputT)
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (cadence_outputs, st', timers) ->
    ~ In (COutputChorus out) cadence_outputs.
  Proof.
    intros Hfinish Hin.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (cadence_feed_acs_decisions conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
    inversion Hfinish; subst; clear Hfinish.
    pose proof
      (cadence_feed_acs_decisions_no_chorus
         now acs_outputs conductor) as Hno.
    rewrite Hdecisions in Hno.
    exact (Hno out Hin).
  Qed.

  Lemma cadence_honest_net_handler_chorus_log_extends
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_chorus_log_extends st st'.
  Proof.
    intros Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
      (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_log_extends; simpl.
      pose proof
        (@honest_net_handler_log_extends
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st)) as Hextends.
      rewrite Hchorus in Hextends.
      simpl in Hextends.
      exact Hextends.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_log_extends; simpl.
      apply log_extends_refl.
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_log_extends
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_chorus_log_extends st st'.
  Proof.
    intros Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_log_extends; simpl.
      pose proof
        (@honest_input_handler_log_extends
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st)) as Hextends.
      rewrite Hchorus in Hextends.
      simpl in Hextends.
      exact Hextends.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_log_extends; simpl.
      pose proof
        (@honest_input_handler_log_extends
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st)) as Hextends.
      rewrite Hchorus in Hextends.
      simpl in Hextends.
      exact Hextends.
    }
  Qed.

  Lemma cadence_honest_startup_handler_chorus_log_extends
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_chorus_log_extends st st'.
  Proof.
    intros Hhandler.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    unfold cadence_chorus_log_extends; simpl.
    apply log_extends_refl.
  Qed.

  Lemma cadence_honest_timer_handler_chorus_log_extends
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_chorus_log_extends st st'.
  Proof.
    intros Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_log_extends; simpl.
      pose proof
        (@honest_timer_handler_preserves_log
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st)) as Hpreserves.
      rewrite Hchorus in Hpreserves.
      simpl in Hpreserves.
      rewrite Hpreserves.
      apply log_extends_refl.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_log_extends; simpl.
      eapply cadence_open_scheduled_prefix_log_extends.
      exact Hopen.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_log_extends; simpl.
      apply log_extends_refl.
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_local_state_wf
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries,
      proposal_vector_wf (recover_proposals s entries)) ->
    cadence_chorus_local_state_wf st ->
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_chorus_local_state_wf st'.
  Proof.
    intros Hrecover Hwf Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_wf in *; simpl.
      pose proof
        (@honest_net_handler_local_state_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st) Hrecover Hwf) as Hwf'.
      rewrite Hchorus in Hwf'.
      simpl in Hwf'.
      exact Hwf'.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hwf.
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_local_state_wf
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries,
      proposal_vector_wf (recover_proposals s entries)) ->
    cadence_chorus_local_state_wf st ->
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_chorus_local_state_wf st'.
  Proof.
    intros Hrecover Hwf Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_wf in *; simpl.
      pose proof
        (@honest_input_handler_local_state_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st) Hrecover Hwf) as Hwf'.
      rewrite Hchorus in Hwf'.
      simpl in Hwf'.
      exact Hwf'.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_wf in *; simpl.
      pose proof
        (@honest_input_handler_local_state_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st) Hrecover Hwf) as Hwf'.
      rewrite Hchorus in Hwf'.
      simpl in Hwf'.
      exact Hwf'.
    }
  Qed.

  Lemma cadence_honest_startup_handler_chorus_local_state_wf
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_chorus_local_state_wf st ->
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_chorus_local_state_wf st'.
  Proof.
    intros Hwf Hhandler.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    exact Hwf.
  Qed.

  Lemma cadence_honest_timer_handler_chorus_local_state_wf
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    (forall s entries,
      proposal_vector_wf (recover_proposals s entries)) ->
    cadence_chorus_local_state_wf st ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_chorus_local_state_wf st'.
  Proof.
    intros Hrecover Hwf Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_wf in *; simpl.
      pose proof
        (@honest_timer_handler_local_state_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st) Hwf) as Hwf'.
      rewrite Hchorus in Hwf'.
      simpl in Hwf'.
      exact Hwf'.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_wf in *; simpl.
      eapply cadence_open_scheduled_prefix_local_state_wf.
      {
        exact Hopen.
      }
      {
        exact Hwf.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hwf.
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    (forall s entries cert,
      valid_fast_commit_certificate s entries cert = true ->
      slot_ok s) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      slot_ok (metablock_slot mb)) ->
    cadence_chorus_local_state_uses_slots slot_ok st ->
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_chorus_local_state_uses_slots slot_ok st'.
  Proof.
    intros Hrecover_slot Hfast_slot Hmvba_slot Huses Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_uses_slots in *; simpl.
      pose proof
        (@honest_net_handler_local_state_uses_slots
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           slot_ok now me src chorus_msg (cls_chorus st)
           Hrecover_slot Hfast_slot Hmvba_slot Huses) as Huses'.
      rewrite Hchorus in Huses'.
      simpl in Huses'.
      exact Huses'.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Huses.
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      slot_ok (metablock_slot mb)) ->
    cadence_chorus_local_state_uses_slots slot_ok st ->
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_chorus_local_state_uses_slots slot_ok st'.
  Proof.
    intros Hrecover_slot Hmvba_slot Huses Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_uses_slots in *; simpl.
      pose proof
        (@honest_input_handler_local_state_uses_slots
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate slot_ok me (MInputProposal proposal)
           (cls_chorus st) Hrecover_slot Hmvba_slot Huses)
        as Huses'.
      rewrite Hchorus in Huses'.
      simpl in Huses'.
      exact Huses'.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_uses_slots in *; simpl.
      pose proof
        (@honest_input_handler_local_state_uses_slots
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate slot_ok me (MInputMvbaDecision s mb cert)
           (cls_chorus st) Hrecover_slot Hmvba_slot Huses)
        as Huses'.
      rewrite Hchorus in Huses'.
      simpl in Huses'.
      exact Huses'.
    }
  Qed.

  Lemma cadence_honest_startup_handler_chorus_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_chorus_local_state_uses_slots slot_ok st ->
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_chorus_local_state_uses_slots slot_ok st'.
  Proof.
    intros Huses Hhandler.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    exact Huses.
  Qed.

  Lemma cadence_honest_timer_handler_chorus_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      slot_ok (metablock_slot mb)) ->
    cadence_chorus_local_state_uses_slots slot_ok st ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_chorus_local_state_uses_slots slot_ok st'.
  Proof.
    intros Hrecover_slot Hmvba_slot Huses Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_uses_slots in *; simpl.
      pose proof
        (@honest_timer_handler_local_state_uses_slots
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           slot_ok me now chorus_timer (cls_chorus st) Huses)
        as Huses'.
      rewrite Hchorus in Huses'.
      simpl in Huses'.
      exact Huses'.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_uses_slots in *; simpl.
      eapply cadence_open_scheduled_prefix_local_state_uses_slots.
      {
        exact Hopen.
      }
      {
        exact Huses.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Huses.
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_local_state_vectors_satisfy
      (P : ProposalVector Validator Payload -> Prop)
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries cert,
      valid_fast_commit_certificate s entries cert = true ->
      P (recover_proposals s entries)) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      P (recover_proposals (metablock_slot mb) (metablock_entries mb))) ->
    cadence_chorus_local_state_vectors_satisfy P st ->
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_chorus_local_state_vectors_satisfy P st'.
  Proof.
    intros Hfast_vector Hmvba_vector Hsatisfy Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_vectors_satisfy in *; simpl.
      pose proof
        (@honest_net_handler_vectors_satisfy
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           P now me src chorus_msg (cls_chorus st)
           Hfast_vector Hmvba_vector Hsatisfy) as Hsatisfy'.
      rewrite Hchorus in Hsatisfy'.
      simpl in Hsatisfy'.
      exact Hsatisfy'.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hsatisfy.
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_local_state_vectors_satisfy
      (P : ProposalVector Validator Payload -> Prop)
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      P (recover_proposals (metablock_slot mb) (metablock_entries mb))) ->
    cadence_chorus_local_state_vectors_satisfy P st ->
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_chorus_local_state_vectors_satisfy P st'.
  Proof.
    intros Hmvba_vector Hsatisfy Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_vectors_satisfy in *; simpl.
      pose proof
        (@honest_input_handler_vectors_satisfy
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate P me (MInputProposal proposal)
           (cls_chorus st) Hmvba_vector Hsatisfy) as Hsatisfy'.
      rewrite Hchorus in Hsatisfy'.
      simpl in Hsatisfy'.
      exact Hsatisfy'.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_vectors_satisfy in *; simpl.
      pose proof
        (@honest_input_handler_vectors_satisfy
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate P me (MInputMvbaDecision s mb cert)
           (cls_chorus st) Hmvba_vector Hsatisfy) as Hsatisfy'.
      rewrite Hchorus in Hsatisfy'.
      simpl in Hsatisfy'.
      exact Hsatisfy'.
    }
  Qed.

  Lemma cadence_honest_startup_handler_chorus_local_state_vectors_satisfy
      (P : ProposalVector Validator Payload -> Prop)
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_chorus_local_state_vectors_satisfy P st ->
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_chorus_local_state_vectors_satisfy P st'.
  Proof.
    intros Hsatisfy Hhandler.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    exact Hsatisfy.
  Qed.

  Lemma cadence_honest_timer_handler_chorus_local_state_vectors_satisfy
      (P : ProposalVector Validator Payload -> Prop)
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      P (recover_proposals (metablock_slot mb) (metablock_entries mb))) ->
    cadence_chorus_local_state_vectors_satisfy P st ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_chorus_local_state_vectors_satisfy P st'.
  Proof.
    intros Hmvba_vector Hsatisfy Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_vectors_satisfy in *; simpl.
      pose proof
        (@honest_timer_handler_vectors_satisfy
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           P me now chorus_timer (cls_chorus st) Hsatisfy) as Hsatisfy'.
      rewrite Hchorus in Hsatisfy'.
      simpl in Hsatisfy'.
      exact Hsatisfy'.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_vectors_satisfy in *; simpl.
      eapply cadence_open_scheduled_prefix_local_state_vectors_satisfy.
      {
        exact Hopen.
      }
      {
        exact Hsatisfy.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hsatisfy.
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_log_resolution_wf
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    cadence_chorus_local_state_log_resolution_wf st ->
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_chorus_local_state_log_resolution_wf st'.
  Proof.
    intros Hrecover_slot Hresolution Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_log_resolution_wf in *; simpl.
      pose proof
        (@honest_net_handler_log_resolution_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st)
           Hrecover_slot Hresolution) as Hresolution'.
      rewrite Hchorus in Hresolution'.
      simpl in Hresolution'.
      exact Hresolution'.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hresolution.
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_log_resolution_wf
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    cadence_chorus_local_state_log_resolution_wf st ->
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_chorus_local_state_log_resolution_wf st'.
  Proof.
    intros Hrecover_slot Hresolution Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_log_resolution_wf in *; simpl.
      pose proof
        (@honest_input_handler_log_resolution_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st) Hrecover_slot Hresolution)
        as Hresolution'.
      rewrite Hchorus in Hresolution'.
      simpl in Hresolution'.
      exact Hresolution'.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_log_resolution_wf in *; simpl.
      pose proof
        (@honest_input_handler_log_resolution_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st) Hrecover_slot Hresolution)
        as Hresolution'.
      rewrite Hchorus in Hresolution'.
      simpl in Hresolution'.
      exact Hresolution'.
    }
  Qed.

  Lemma cadence_honest_startup_handler_chorus_log_resolution_wf
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_chorus_local_state_log_resolution_wf st ->
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_chorus_local_state_log_resolution_wf st'.
  Proof.
    intros Hresolution Hhandler.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    exact Hresolution.
  Qed.

  Lemma cadence_honest_timer_handler_chorus_log_resolution_wf
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    cadence_chorus_local_state_log_resolution_wf st ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_chorus_local_state_log_resolution_wf st'.
  Proof.
    intros Hrecover_slot Hresolution Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_log_resolution_wf in *; simpl.
      pose proof
        (@honest_timer_handler_log_resolution_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st) Hresolution)
        as Hresolution'.
      rewrite Hchorus in Hresolution'.
      simpl in Hresolution'.
      exact Hresolution'.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_log_resolution_wf in *; simpl.
      eapply cadence_open_scheduled_prefix_log_resolution_wf.
      {
        exact Hopen.
      }
      {
        exact Hresolution.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hresolution.
    }
  Qed.

  Lemma cadence_honest_net_handler_completed_slots_source
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_completed_slots_source st outputs st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof Hfinish as Hfinish_copy.
      inversion Hfinish; subst; clear Hfinish.
      simpl in Hcompleted.
      pose proof
        (@honest_net_handler_completed_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as Hsource.
      rewrite Hchorus in Hsource.
      simpl in Hsource.
      unfold completed_slots_source in Hsource.
      destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        eapply cadence_finish_chorus_step_preserves_mcp_output.
        {
          exact Hout.
        }
        {
          exact Hfinish_copy.
        }
      }
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      left.
      exact Hcompleted.
    }
  Qed.

  Lemma cadence_honest_net_handler_completed_slots_preserved
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_completed_slots_preserved st st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      pose proof
        (@honest_net_handler_completed_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      exact (Hpreserved slot_no Hcompleted).
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hcompleted.
    }
  Qed.

  Lemma cadence_honest_input_handler_completed_slots_source
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_completed_slots_source st outputs st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hcompleted.
      pose proof
        (@honest_input_handler_completed_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st) chorus' mcp_outputs mcp_sent
           Hchorus) as Hsource.
      unfold completed_slots_source in Hsource.
      destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        apply in_map.
        exact Hout.
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof Hfinish as Hfinish_copy.
      inversion Hfinish; subst; clear Hfinish.
      simpl in Hcompleted.
      pose proof
        (@honest_input_handler_completed_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st) chorus' mcp_outputs mcp_sent
           Hchorus) as Hsource.
      unfold completed_slots_source in Hsource.
      destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        eapply cadence_finish_chorus_step_preserves_mcp_output.
        {
          exact Hout.
        }
        {
          exact Hfinish_copy.
        }
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_completed_slots_preserved
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_completed_slots_preserved st st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      pose proof
        (@honest_input_handler_completed_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st)) as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      exact (Hpreserved slot_no Hcompleted).
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      pose proof
        (@honest_input_handler_completed_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st)) as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      exact (Hpreserved slot_no Hcompleted).
    }
  Qed.

  Lemma cadence_honest_startup_handler_completed_slots_source
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_completed_slots_source st outputs st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    left.
    exact Hcompleted.
  Qed.

  Lemma cadence_honest_startup_handler_completed_slots_preserved
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_completed_slots_preserved st st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    exact Hcompleted.
  Qed.

  Lemma cadence_honest_timer_handler_completed_slots_source
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_completed_slots_source st outputs st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof Hfinish as Hfinish_copy.
      inversion Hfinish; subst; clear Hfinish.
      simpl in Hcompleted.
      pose proof
        (@honest_timer_handler_completed_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st)) as Hsource.
      rewrite Hchorus in Hsource.
      simpl in Hsource.
      unfold completed_slots_source in Hsource.
      destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        eapply cadence_finish_chorus_step_preserves_mcp_output.
        {
          exact Hout.
        }
        {
          exact Hfinish_copy.
        }
      }
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof Hfinish as Hfinish_copy.
      inversion Hfinish; subst; clear Hfinish.
      simpl in Hcompleted.
      assert
        (Hsource :
          completed_slots_source (cls_chorus st) mcp_outputs chorus').
      {
        eapply cadence_open_scheduled_prefix_completed_slots_source.
        exact Hopen.
      }
      unfold completed_slots_source in Hsource.
      destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        eapply cadence_finish_chorus_step_preserves_mcp_output.
        {
          exact Hout.
        }
        {
          exact Hfinish_copy.
        }
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      left.
      exact Hcompleted.
    }
  Qed.

  Lemma cadence_honest_timer_handler_completed_slots_preserved
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_completed_slots_preserved st st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      pose proof
        (@honest_timer_handler_completed_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st)) as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      exact (Hpreserved slot_no Hcompleted).
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply cadence_open_scheduled_prefix_completed_slots_preserved.
      {
        exact Hopen.
      }
      {
        exact Hcompleted.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hcompleted.
    }
  Qed.

  Lemma cadence_honest_net_handler_opened_slots_source
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_opened_slots_source st outputs st'.
  Proof.
    intros Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_net_handler_opened_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as Hsource.
      rewrite Hchorus in Hsource.
      simpl in Hsource.
      eapply cadence_finish_chorus_step_opened_slots_source;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      intros slot_no Hopened.
      left.
      exact Hopened.
    }
  Qed.

  Lemma cadence_honest_net_handler_opened_slots_preserved
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_opened_slots_preserved st st'.
  Proof.
    intros Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_net_handler_opened_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      eapply cadence_finish_chorus_step_opened_slots_preserved;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      intros slot_no Hopened.
      exact Hopened.
    }
  Qed.

  Lemma cadence_honest_input_handler_opened_slots_source
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_opened_slots_source st outputs st'.
  Proof.
    intros Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_input_handler_opened_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st) chorus' mcp_outputs mcp_sent
           Hchorus) as Hsource.
      unfold cadence_opened_slots_source.
      intros slot_no Hopened.
      simpl in Hopened.
      unfold opened_slots_source in Hsource.
      destruct (Hsource slot_no Hopened)
        as [Hold | [opened [Hslot Hout]]].
      {
        left.
        exact Hold.
      }
      {
        right.
        exists opened.
        split.
        {
          exact Hslot.
        }
        {
          apply in_map.
          exact Hout.
        }
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_input_handler_opened_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st) chorus' mcp_outputs mcp_sent
           Hchorus) as Hsource.
      eapply cadence_finish_chorus_step_opened_slots_source;
        eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_opened_slots_preserved
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_opened_slots_preserved st st'.
  Proof.
    intros Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      pose proof
        (@honest_input_handler_opened_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st)) as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      exact Hpreserved.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_input_handler_opened_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st)) as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      eapply cadence_finish_chorus_step_opened_slots_preserved;
        eauto.
    }
  Qed.

  Lemma cadence_honest_startup_handler_opened_slots_source
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_opened_slots_source st outputs st'.
  Proof.
    intros Hhandler slot_no Hopened.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    left.
    exact Hopened.
  Qed.

  Lemma cadence_honest_startup_handler_opened_slots_preserved
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_opened_slots_preserved st st'.
  Proof.
    intros Hhandler slot_no Hopened.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    exact Hopened.
  Qed.

  Lemma cadence_honest_timer_handler_opened_slots_source
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_opened_slots_source st outputs st'.
  Proof.
    intros Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_timer_handler_opened_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st)) as Hsource.
      rewrite Hchorus in Hsource.
      simpl in Hsource.
      eapply cadence_finish_chorus_step_opened_slots_source;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      assert
        (Hsource :
          opened_slots_source (cls_chorus st) mcp_outputs chorus').
      {
        eapply cadence_open_scheduled_prefix_opened_slots_source.
        exact Hopen.
      }
      eapply cadence_finish_chorus_step_opened_slots_source;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      intros slot_no Hopened.
      left.
      exact Hopened.
    }
  Qed.

  Lemma cadence_honest_timer_handler_opened_slots_preserved
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_opened_slots_preserved st st'.
  Proof.
    intros Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_timer_handler_opened_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st)) as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      eapply cadence_finish_chorus_step_opened_slots_preserved;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      assert
        (Hpreserved :
          opened_slots_preserved (cls_chorus st) chorus').
      {
        eapply cadence_open_scheduled_prefix_opened_slots_preserved.
        exact Hopen.
      }
      eapply cadence_finish_chorus_step_opened_slots_preserved;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      intros slot_no Hopened.
      exact Hopened.
    }
  Qed.

  Lemma cadence_honest_net_handler_skipped_slots_source
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_skipped_slots_source st outputs st'.
  Proof.
    intros Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_net_handler_skipped_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as Hsource.
      rewrite Hchorus in Hsource.
      simpl in Hsource.
      eapply cadence_finish_chorus_step_skipped_slots_source;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      intros slot_no Hskipped.
      left.
      exact Hskipped.
    }
  Qed.

  Lemma cadence_honest_net_handler_skipped_slots_preserved
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_skipped_slots_preserved st st'.
  Proof.
    intros Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_net_handler_skipped_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      eapply cadence_finish_chorus_step_skipped_slots_preserved;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      intros slot_no Hskipped.
      exact Hskipped.
    }
  Qed.

  Lemma cadence_honest_input_handler_skipped_slots_source
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_skipped_slots_source st outputs st'.
  Proof.
    intros Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_input_handler_skipped_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st) chorus' mcp_outputs mcp_sent
           Hchorus) as Hsource.
      unfold cadence_skipped_slots_source.
      intros slot_no Hskipped.
      simpl in Hskipped.
      unfold skipped_slots_source in Hsource.
      destruct (Hsource slot_no Hskipped)
        as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
      {
        left.
        exact Hold.
      }
      {
        right.
        exists opened.
        split.
        {
          exact Hlt.
        }
        split.
        {
          exact Hnot_opened.
        }
        split.
        {
          exact Hnot_completed.
        }
        {
          apply in_map.
          exact Hout.
        }
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_input_handler_skipped_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st) chorus' mcp_outputs mcp_sent
           Hchorus) as Hsource.
      eapply cadence_finish_chorus_step_skipped_slots_source;
        eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_skipped_slots_preserved
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_skipped_slots_preserved st st'.
  Proof.
    intros Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      pose proof
        (@honest_input_handler_skipped_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st)) as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      exact Hpreserved.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_input_handler_skipped_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st)) as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      eapply cadence_finish_chorus_step_skipped_slots_preserved;
        eauto.
    }
  Qed.

  Lemma cadence_honest_startup_handler_skipped_slots_source
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_skipped_slots_source st outputs st'.
  Proof.
    intros Hhandler slot_no Hskipped.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    left.
    exact Hskipped.
  Qed.

  Lemma cadence_honest_startup_handler_skipped_slots_preserved
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_skipped_slots_preserved st st'.
  Proof.
    intros Hhandler slot_no Hskipped.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    exact Hskipped.
  Qed.

  Lemma cadence_honest_timer_handler_skipped_slots_source
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_skipped_slots_source st outputs st'.
  Proof.
    intros Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_timer_handler_skipped_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st)) as Hsource.
      rewrite Hchorus in Hsource.
      simpl in Hsource.
      eapply cadence_finish_chorus_step_skipped_slots_source;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      assert
        (Hsource :
          skipped_slots_source (cls_chorus st) mcp_outputs chorus').
      {
        eapply cadence_open_scheduled_prefix_skipped_slots_source.
        exact Hopen.
      }
      eapply cadence_finish_chorus_step_skipped_slots_source;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      intros slot_no Hskipped.
      left.
      exact Hskipped.
    }
  Qed.

  Lemma cadence_honest_timer_handler_skipped_slots_preserved
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_skipped_slots_preserved st st'.
  Proof.
    intros Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_timer_handler_skipped_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st)) as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      eapply cadence_finish_chorus_step_skipped_slots_preserved;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      assert
        (Hpreserved :
          skipped_slots_preserved (cls_chorus st) chorus').
      {
        eapply cadence_open_scheduled_prefix_skipped_slots_preserved.
        exact Hopen.
      }
      eapply cadence_finish_chorus_step_skipped_slots_preserved;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      intros slot_no Hskipped.
      exact Hskipped.
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_log_output_matches_state
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (log : @McpLog Validator Payload) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (COutputChorus (MOutputLog log)) outputs ->
    log = mls_log (cls_chorus st').
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputLog log) Hfinish Hin) as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply honest_net_handler_log_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hmcp_out.
      }
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_log_output_matches_state
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (log : @McpLog Validator Payload) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    In (COutputChorus (MOutputLog log)) outputs ->
    log = mls_log (cls_chorus st').
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      apply cadence_mapped_chorus_output_inv in Hin.
      eapply honest_input_handler_log_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputLog log) Hfinish Hin) as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply honest_input_handler_log_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hmcp_out.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_chorus_log_output_matches_state
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (log : @McpLog Validator Payload) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputLog log)) outputs ->
    log = mls_log (cls_chorus st').
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputLog log) Hfinish Hin) as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      assert
        (Hmcp_handler :
          mcp_timer_handler
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock
            valid_mvba_input try_fallback_metablock
            (fun (_ : Validator) (_ : McpTimerT)
                 (d : CadenceByzantineData) =>
               ([], d, [], []))
            now me chorus_timer (McpHonestState (cls_chorus st)) =
          (mcp_outputs, McpHonestState chorus', mcp_sent,
           mcp_timer_commands)).
      {
        unfold mcp_timer_handler.
        rewrite Hchorus.
        reflexivity.
      }
      pose proof
        (@mcp_timer_handler_honest_no_log_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           (fun (_ : Validator) (_ : McpTimerT)
                (d : CadenceByzantineData) =>
             ([], d, [], []))
           now me chorus_timer (cls_chorus st) chorus'
           mcp_outputs mcp_sent mcp_timer_commands log Hmcp_handler)
        as Hno_log.
      exfalso.
      exact (Hno_log Hmcp_out).
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputLog log) Hfinish Hin) as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply cadence_open_scheduled_prefix_log_output_extends_state;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_mcp_update_slot_state_preserves_finalized_vectors
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    mls_finalized_vectors (update_slot_state s f st) =
    mls_finalized_vectors st.
  Proof.
    reflexivity.
  Qed.

  Lemma cadence_mcp_emit_commit_outputs_finalized_output_matches_state
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (pv : ProposalVectorT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      recover_proposals s mb st = (outs, st') ->
    In (MOutputFinalized pv) outs ->
    In pv (mls_finalized_vectors st').
  Proof.
    unfold emit_commit_outputs.
    intros Hemit Hin.
    inversion Hemit; subst; clear Hemit.
    simpl in Hin.
    destruct Hin as [Hin | [Hin | [Hin | []]]].
    {
      inversion Hin; subst.
      simpl.
      left.
      reflexivity.
    }
    {
      discriminate.
    }
    {
      discriminate.
    }
  Qed.

  Lemma cadence_mcp_slot_mvba_phase_step_no_finalized_output
      (gap : nat) (now : LocalTime) (s : SlotT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (pv : ProposalVectorT) :
    let '(_, outs) :=
      @slot_mvba_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        _
        gap valid_fast_metablock
        valid_mvba_input try_fallback_metablock now s slot_state in
    In (MOutputFinalized pv) outs ->
    False.
  Proof.
    unfold slot_mvba_phase_step.
    destruct
      (bool_decide
         (slot_deadline s + 2 * gap <= now /\
          mss_mvba_invoked slot_state = false)); simpl.
    {
      destruct
        (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [mb|].
      {
        destruct
          (bool_decide
             (valid_fast_metablock mb = true /\
              valid_mvba_input mb = true)); simpl.
        {
          intros [Hin | []].
          discriminate.
        }
        destruct
          (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [fallback_mb|].
        {
          destruct
            (bool_decide
               (metablock_for_slot s fallback_mb = true /\
                valid_mvba_input fallback_mb = true)); simpl.
          {
            intros [Hin | []].
            discriminate.
          }
          contradiction.
        }
        contradiction.
      }
      destruct
        (try_fallback_metablock s (mss_fallback_votes slot_state))
        as [mb|].
      {
        destruct
          (bool_decide
             (metablock_for_slot s mb = true /\
              valid_mvba_input mb = true)); simpl.
        {
          intros [Hin | []].
          discriminate.
        }
        contradiction.
      }
      contradiction.
    }
    contradiction.
  Qed.

  Lemma cadence_mcp_slot_phase_step_no_finalized_output
      (gap : nat) (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) (pv : ProposalVectorT) :
    let '(outs, _, _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    In (MOutputFinalized pv) outs ->
    False.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (@slot_fallback_phase_step
           Validator Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      pose proof
        (cadence_mcp_slot_mvba_phase_step_no_finalized_output
           gap now s slot_state2 pv)
        as Hno_finalized.
      destruct
        (@slot_mvba_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           _
           gap valid_fast_metablock
           valid_mvba_input try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba.
      simpl in Hno_finalized.
      exact Hno_finalized.
    }
    contradiction.
  Qed.

  Lemma cadence_mcp_process_fast_metablock_no_finalized_output
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (pv : ProposalVectorT) :
    let '(_, outs, _) :=
      @process_fast_metablock
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators recover_proposals sign_commit_entries
        me s mb slot_state in
    In (MOutputFinalized pv) outs ->
    False.
  Proof.
    unfold process_fast_metablock.
    destruct (bool_decide _); simpl.
    {
      destruct (bool_decide _); simpl; intros [Hin | []];
        discriminate.
    }
    contradiction.
  Qed.

  Lemma cadence_mcp_process_fast_metablock_and_due_mvba_no_finalized_output
      (gap : nat) (me : Validator) (now : LocalTime)
      (s : SlotT) (mb : MetaBlockT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (pv : ProposalVectorT) :
    let '(_, outs, _) :=
      @process_fast_metablock_and_due_mvba
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators gap recover_proposals sign_commit_entries
        valid_fast_metablock valid_mvba_input try_fallback_metablock
        me now s mb slot_state in
    In (MOutputFinalized pv) outs ->
    False.
  Proof.
    unfold process_fast_metablock_and_due_mvba.
    pose proof
      (cadence_mcp_process_fast_metablock_no_finalized_output
         me s mb slot_state pv)
      as Hfast_no_finalized.
    destruct
      (@process_fast_metablock
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators recover_proposals sign_commit_entries
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    simpl in Hfast_no_finalized.
    pose proof
      (cadence_mcp_slot_mvba_phase_step_no_finalized_output
         gap now s slot_state1 pv)
      as Hmvba_no_finalized.
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig
         _
         gap valid_fast_metablock
         valid_mvba_input try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    simpl in Hmvba_no_finalized.
    simpl.
    rewrite List.in_app_iff.
    intros [Hin | Hin].
    {
      apply Hfast_no_finalized.
      exact Hin.
    }
    {
      apply Hmvba_no_finalized.
      exact Hin.
    }
  Qed.

  Lemma cadence_mcp_honest_input_handler_finalized_output_matches_state
      (me : Validator) (inp : @McpInput Validator Payload Root Sig MvbaCert)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (pv : ProposalVectorT) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    In (MOutputFinalized pv) outs ->
    In pv (mls_finalized_vectors st').
  Proof.
    destruct inp as [proposal|s|s mb cert]; simpl; intros Hhandler Hin.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct (slot_opened s st || slot_resolved s st);
        inversion Hhandler; subst; simpl in Hin.
      {
        contradiction.
      }
      destruct Hin as [Hin | [Hin | []]]; discriminate.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl in Hhandler.
    {
      destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals s mb st) as [outs_commit st_commit] eqn:Hemit.
      inversion Hhandler; subst; clear Hhandler.
      rewrite cadence_mcp_update_slot_state_preserves_finalized_vectors.
      eapply cadence_mcp_emit_commit_outputs_finalized_output_matches_state;
        eauto.
    }
    inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma cadence_mcp_timer_handler_honest_no_finalized_output
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT))
      (pv : ProposalVectorT) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      (fun (_ : Validator) (_ : McpTimerT)
           (d : CadenceByzantineData) =>
         ([], d, [], []))
      now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    ~ In (MOutputFinalized pv) outs.
  Proof.
    unfold mcp_timer_handler, honest_timer_handler, slot_phase_timer_step.
    destruct tm as [s|s|s|s]; simpl.
    {
      unfold slot_start_timer_step.
      destruct
        (partition_due_proposals
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof sign_proposal_root me now st
           (mls_pending_proposals st))
        as [remaining sent_proposals].
      intros Hhandler Hin.
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hin.
      exact Hin.
    }
    all:
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock me now s st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase;
      intros Hhandler Hin;
      inversion Hhandler; subst; clear Hhandler;
      pose proof
        (cadence_mcp_slot_phase_step_no_finalized_output
           phase_gap me now s st pv)
        as Hno_finalized;
      rewrite Hphase in Hno_finalized;
      simpl in Hno_finalized;
      exact (Hno_finalized Hin).
  Qed.

  Lemma cadence_mcp_honest_net_handler_finalized_output_matches_state
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (pv : ProposalVectorT) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    In (MOutputFinalized pv) outs ->
    In pv (mls_finalized_vectors st').
  Proof.
    destruct msg as
      [chunk|vote|s mb|vote|s entries cert|vote|s mb cert];
      simpl; intros Hhandler Hin.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl in Hhandler.
      {
        destruct
          (bool_decide
             (active_participating
                (chunk_header_slot (chunk_message_header chunk)) st = true /\
              chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl in Hhandler.
        {
          destruct (bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst; simpl in Hin; contradiction.
        }
        inversion Hhandler; subst; simpl in Hin; contradiction.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then slot_state0
          else record_vote vote slot_state0).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl in Hhandler.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl in Hhandler.
          {
            pose proof
              (cadence_mcp_process_fast_metablock_and_due_mvba_no_finalized_output
                 network_delta me now (vote_message_slot vote) mb
                 slot_state pv)
              as Hno_finalized.
            destruct
              (process_fast_metablock_and_due_mvba
                 validators network_delta recover_proposals sign_commit_entries
                 valid_fast_metablock valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
            simpl in Hno_finalized.
            simpl in Hhandler.
            inversion Hhandler; subst; clear Hhandler.
            cadence_contradict_no_output Hno_finalized Hin.
          }
          pose proof
            (cadence_mcp_slot_phase_step_no_finalized_output
               network_delta me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               pv) as Hno_finalized.
          destruct
            (slot_phase_step
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hno_finalized.
          simpl in Hhandler.
          inversion Hhandler; subst; clear Hhandler.
          cadence_contradict_no_output Hno_finalized Hin.
        }
        pose proof
          (cadence_mcp_slot_phase_step_no_finalized_output
             network_delta me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st)
             pv) as Hno_finalized.
        destruct
          (slot_phase_step
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hno_finalized.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        cadence_contradict_no_output Hno_finalized Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl in Hhandler.
      {
        pose proof
          (cadence_mcp_process_fast_metablock_and_due_mvba_no_finalized_output
             network_delta me now s mb (get_slot_state s st) pv)
          as Hno_finalized.
        destruct
          (process_fast_metablock_and_due_mvba
             validators network_delta recover_proposals sign_commit_entries
             valid_fast_metablock valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
        simpl in Hno_finalized.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        cadence_contradict_no_output Hno_finalized Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl in Hhandler.
        {
          set (st_before_commit :=
            put_slot_state (commit_vote_slot vote) slot_state st).
          fold st_before_commit in Hhandler.
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl in Hhandler.
          {
            destruct
              (@emit_commit_outputs
                 Validator Payload Root Chunk MerkleProof Share Sig
                 recover_proposals
                 (commit_vote_slot vote)
                 (mkMetaBlock
                    (commit_vote_slot vote)
                    (List.map
                       (fun entry =>
                         (entry_proposer entry, EvidenceFastQC entry []))
                       (commit_vote_entries vote))
                    None)
                 st_before_commit)
              as [outs_commit st_commit] eqn:Hemit.
            simpl in Hhandler.
            inversion Hhandler; subst; clear Hhandler.
            rewrite cadence_mcp_update_slot_state_preserves_finalized_vectors.
            inversion Hemit; subst; clear Hemit.
            simpl in Hin.
            destruct Hin as [Hin | [Hin | [Hin | []]]];
              try discriminate.
            inversion Hin; subst.
            simpl.
            left.
            reflexivity.
          }
          inversion Hhandler; subst; simpl in Hin; contradiction.
        }
        inversion Hhandler; subst; simpl in Hin; contradiction.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl in Hhandler.
      {
        destruct
          (@emit_commit_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             recover_proposals s
             (mkMetaBlock
                s
                (List.map
                   (fun entry =>
                     (entry_proposer entry, EvidenceFastQC entry []))
                   entries)
                None)
             st) as [outs_commit st_commit] eqn:Hemit.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        rewrite cadence_mcp_update_slot_state_preserves_finalized_vectors.
        eapply cadence_mcp_emit_commit_outputs_finalized_output_matches_state;
          eauto.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true /\
            fallback_vote_seen vote
              (mss_fallback_votes
                 (get_slot_state (fallback_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_fallback_vote vote
            (get_slot_state (fallback_vote_slot vote) st)).
        fold slot_state in Hhandler.
        pose proof
          (cadence_mcp_slot_phase_step_no_finalized_output
             network_delta me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st)
             pv) as Hno_finalized.
        destruct
          (slot_phase_step
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hno_finalized.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        cadence_contradict_no_output Hno_finalized Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          slot_finalized s st = false /\
          slot_skipped s st = false)) eqn:Hguard;
      simpl in Hhandler.
    {
      destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals s mb st) as [outs_commit st_commit] eqn:Hemit.
      simpl in Hhandler.
      inversion Hhandler; subst; clear Hhandler.
      rewrite cadence_mcp_update_slot_state_preserves_finalized_vectors.
      eapply cadence_mcp_emit_commit_outputs_finalized_output_matches_state;
        eauto.
    }
    inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma cadence_honest_net_handler_chorus_finalized_output_matches_state
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (pv : ProposalVectorT) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (COutputChorus (MOutputFinalized pv)) outputs ->
    In pv (mls_finalized_vectors (cls_chorus st')).
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputFinalized pv) Hfinish Hin) as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply cadence_mcp_honest_net_handler_finalized_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hmcp_out.
      }
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_finalized_output_matches_state
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (pv : ProposalVectorT) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    In (COutputChorus (MOutputFinalized pv)) outputs ->
    In pv (mls_finalized_vectors (cls_chorus st')).
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      apply cadence_mapped_chorus_output_inv in Hin.
      eapply cadence_mcp_honest_input_handler_finalized_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputFinalized pv) Hfinish Hin) as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply cadence_mcp_honest_input_handler_finalized_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hmcp_out.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_no_finalized_output
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (pv : ProposalVectorT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    ~ In (COutputChorus (MOutputFinalized pv)) outputs.
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputFinalized pv) Hfinish Hin)
        as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      assert
        (Hmcp_handler :
          mcp_timer_handler
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock
            valid_mvba_input try_fallback_metablock
            (fun (_ : Validator) (_ : McpTimerT)
                 (d : CadenceByzantineData) =>
               ([], d, [], []))
            now me chorus_timer (McpHonestState (cls_chorus st)) =
          (mcp_outputs, McpHonestState chorus', mcp_sent,
           mcp_timer_commands)).
      {
        unfold mcp_timer_handler.
        rewrite Hchorus.
        reflexivity.
      }
      pose proof
        (cadence_mcp_timer_handler_honest_no_finalized_output
           now me chorus_timer (cls_chorus st) pv Hmcp_handler)
        as Hno_finalized.
      exact (Hno_finalized Hmcp_out).
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputFinalized pv) Hfinish Hin)
        as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      eapply cadence_open_scheduled_prefix_no_finalized_output; eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_startup_handler_no_chorus_output
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (out : McpOutputT) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    ~ In (COutputChorus out) outputs.
  Proof.
    intros Hhandler Hin.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         (List.map
            (acs_conductor_schedule_open_output conductor_config 0)
            (acs_conductor_initial_window_slots conductor_config))
         {|
           acs_current_window := 1;
           acs_scheduled_slots :=
             acs_conductor_initial_window_slots conductor_config;
           acs_completed_slots := [];
           acs_last_slots :=
             [(1, acs_conductor_window_size conductor_config)];
           acs_proposed_windows := [];
           acs_pending_decisions := [];
         |}
         (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands] eqn:Hrouted.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (cadence_route_conductor_outputs_no_chorus
         me 0
         (List.map
            (acs_conductor_schedule_open_output conductor_config 0)
            (acs_conductor_initial_window_slots conductor_config))
         {|
           acs_current_window := 1;
           acs_scheduled_slots :=
             acs_conductor_initial_window_slots conductor_config;
           acs_completed_slots := [];
           acs_last_slots :=
             [(1, acs_conductor_window_size conductor_config)];
           acs_proposed_windows := [];
           acs_pending_decisions := [];
         |}
         (cls_acs st)) as Hno.
    rewrite Hrouted in Hno.
    rewrite Hrouted in Hin.
    exact (Hno out Hin).
  Qed.

  Lemma cadence_honest_net_handler_no_opened_output
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (opened : SlotT) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    ~ In (COutputChorus (MOutputOpened opened)) outputs.
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      pose proof
        (@honest_net_handler_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st) chorus'
           mcp_outputs mcp_sent opened Hchorus) as Hno_opened.
      exact (Hno_opened Hmcp_out).
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_no_opened_output
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (opened : SlotT) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    ~ In (COutputChorus (MOutputOpened opened)) outputs.
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hin.
      apply cadence_mapped_chorus_output_inv in Hin.
      simpl in Hchorus.
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) (cls_chorus st)));
        inversion Hchorus; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      simpl in Hchorus.
      destruct
        (bool_decide
           (valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = s /\
            active_participating s (cls_chorus st) = true /\
            mss_mvba_invoked
              (get_slot_state s (cls_chorus st)) = true /\
            slot_finalized s (cls_chorus st) = false));
        simpl in Hchorus.
      {
        destruct
          (@emit_commit_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             recover_proposals s mb (cls_chorus st))
          as [commit_outputs commit_state] eqn:Hemit.
        unfold emit_commit_outputs in Hemit.
        inversion Hemit; subst; clear Hemit.
        inversion Hchorus; subst; clear Hchorus.
        simpl in Hmcp_out.
        destruct Hmcp_out as [Hopened | [Hlog | [Hcompleted | []]]];
          discriminate.
      }
      {
        inversion Hchorus; subst; clear Hchorus.
        simpl in Hmcp_out.
        contradiction.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_opened_output_inv
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (opened : SlotT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputOpened opened)) outputs ->
    exists fired,
      tm = CTimerOpenSlot fired.
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      assert
        (Hmcp_handler :
          mcp_timer_handler
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock
            valid_mvba_input try_fallback_metablock
            (fun (_ : Validator) (_ : McpTimerT)
                 (d : CadenceByzantineData) =>
               ([], d, [], []))
            now me chorus_timer (McpHonestState (cls_chorus st)) =
          (mcp_outputs, McpHonestState chorus', mcp_sent,
           mcp_timer_commands)).
      {
        unfold mcp_timer_handler.
        rewrite Hchorus.
        reflexivity.
      }
      pose proof
        (@mcp_timer_handler_honest_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           (fun (_ : Validator) (_ : McpTimerT)
                (d : CadenceByzantineData) =>
             ([], d, [], []))
           now me chorus_timer (cls_chorus st) chorus'
           mcp_outputs mcp_sent mcp_timer_commands opened Hmcp_handler)
        as Hno_opened.
      exfalso.
      exact (Hno_opened Hmcp_out).
    }
    {
      exists s.
      reflexivity.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_opened_output_matches_state
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (opened : SlotT) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (COutputChorus (MOutputOpened opened)) outputs ->
    slot_number_opened
      (slot_number opened) (mls_open_slots (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      pose proof
        (@honest_net_handler_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st) chorus'
           mcp_outputs mcp_sent opened Hchorus) as Hno_opened.
      exfalso.
      exact (Hno_opened Hmcp_out).
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_opened_output_skips_lower_unresolved
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (opened : SlotT) (slot_no : nat) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (COutputChorus (MOutputOpened opened)) outputs ->
    1 <= slot_no ->
    slot_no < slot_number opened ->
    slot_number_opened
      slot_no (mls_open_slots (cls_chorus st)) = false ->
    slot_number_completed
      slot_no (mls_completed_slots (cls_chorus st)) = false ->
    slot_number_skipped
      slot_no (mls_skipped_slots (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hin _Hlower _Hupper _Hnot_opened _Hnot_completed.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      pose proof
        (@honest_net_handler_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st) chorus'
           mcp_outputs mcp_sent opened Hchorus) as Hno_opened.
      exfalso.
      exact (Hno_opened Hmcp_out).
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_completed_output_matches_state
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (slot_no : nat) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    slot_number_completed
      slot_no (mls_completed_slots (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply honest_net_handler_completed_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hmcp_out.
      }
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma honest_net_handler_completed_output_opened_before_with_transfer_guard
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    (forall s entries cert,
      msg = MMsgFastCommitQC s entries cert ->
      active_participating s st = true) ->
    (forall s mb cert,
      msg = MMsgCommit s mb cert ->
      active_participating s st = true) ->
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    In (MOutputCompleted slot_no) outs ->
    slot_number_opened slot_no (mls_open_slots st) = true.
  Proof.
    destruct msg as
      [chunk|vote|s mb|vote|s entries cert|vote|s mb cert];
      simpl; intros Hfast_transfer Hcommit_transfer Hhandler Hin.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl in Hhandler.
      {
        destruct
          (bool_decide
             (active_participating
                (chunk_header_slot (chunk_message_header chunk)) st = true /\
              chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl in Hhandler.
        {
          destruct (bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst; simpl in Hin; contradiction.
        }
        inversion Hhandler; subst; simpl in Hin; contradiction.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then slot_state0
          else record_vote vote slot_state0).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb0|] eqn:Hfast;
          simpl in Hhandler.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb0 = true /\
                valid_fast_metablock mb0 = true)) eqn:Hfast_valid;
            simpl in Hhandler.
          {
            pose proof
              (@process_fast_metablock_and_due_mvba_no_completed_output
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _
                 validators network_delta recover_proposals
                 sign_commit_entries valid_fast_metablock
                 valid_mvba_input try_fallback_metablock
                 me now (vote_message_slot vote) mb0 slot_state slot_no)
              as Hno_completed.
            destruct
              (process_fast_metablock_and_due_mvba
                 validators network_delta recover_proposals sign_commit_entries
                 valid_fast_metablock valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb0 slot_state)
              as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
            simpl in Hno_completed.
            simpl in Hhandler.
            inversion Hhandler; subst; clear Hhandler.
            cadence_contradict_no_output Hno_completed Hin.
          }
          pose proof
            (@slot_phase_step_no_completed_output
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               slot_no) as Hno_completed.
          destruct
            (slot_phase_step
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hno_completed.
          simpl in Hhandler.
          inversion Hhandler; subst; clear Hhandler.
          cadence_contradict_no_output Hno_completed Hin.
        }
        pose proof
          (@slot_phase_step_no_completed_output
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st)
             slot_no) as Hno_completed.
        destruct
          (slot_phase_step
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hno_completed.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        cadence_contradict_no_output Hno_completed Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl in Hhandler.
      {
        pose proof
          (@process_fast_metablock_and_due_mvba_no_completed_output
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators network_delta recover_proposals
             sign_commit_entries valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now s mb (get_slot_state s st) slot_no)
          as Hno_completed.
        destruct
          (process_fast_metablock_and_due_mvba
             validators network_delta recover_proposals sign_commit_entries
             valid_fast_metablock valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
        simpl in Hno_completed.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        cadence_contradict_no_output Hno_completed Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl in Hhandler.
      {
        apply bool_decide_eq_true_1 in Hguard.
        destruct Hguard as [_ [_ [Hactive _]]].
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl in Hhandler.
        {
          set (st_before_commit :=
            put_slot_state (commit_vote_slot vote) slot_state st).
          fold st_before_commit in Hhandler.
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl in Hhandler.
          {
            destruct
              (@emit_commit_outputs
                 Validator Payload Root Chunk MerkleProof Share Sig
                 recover_proposals
                 (commit_vote_slot vote)
                 (mkMetaBlock
                    (commit_vote_slot vote)
                    (List.map
                       (fun entry =>
                         (entry_proposer entry, EvidenceFastQC entry []))
                       (commit_vote_entries vote))
                    None)
                 st_before_commit)
              as [outs_commit st_commit] eqn:Hemit.
            simpl in Hhandler.
            inversion Hhandler; subst; clear Hhandler.
            unfold emit_commit_outputs in Hemit.
            inversion Hemit; subst; clear Hemit.
            simpl in Hin.
            destruct Hin as [Hin | [Hin | [Hin | []]]].
            { discriminate. }
            { discriminate. }
            inversion Hin; subst slot_no.
            exact
              (active_participating_slot_number_opened
                 (commit_vote_slot vote) st Hactive).
          }
          inversion Hhandler; subst; simpl in Hin; contradiction.
        }
        inversion Hhandler; subst; simpl in Hin; contradiction.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl in Hhandler.
      {
        destruct
          (@emit_commit_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             recover_proposals s
             (mkMetaBlock
                s
                (List.map
                   (fun entry =>
                     (entry_proposer entry, EvidenceFastQC entry []))
                   entries)
                None)
             st) as [outs_commit st_commit] eqn:Hemit.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        unfold emit_commit_outputs in Hemit.
        inversion Hemit; subst; clear Hemit.
        simpl in Hin.
        destruct Hin as [Hin | [Hin | [Hin | []]]].
        { discriminate. }
        { discriminate. }
        inversion Hin; subst slot_no.
        exact
          (active_participating_slot_number_opened
             s st (Hfast_transfer s entries cert eq_refl)).
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true /\
            fallback_vote_seen vote
              (mss_fallback_votes
                 (get_slot_state (fallback_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_fallback_vote vote
            (get_slot_state (fallback_vote_slot vote) st)).
        fold slot_state in Hhandler.
        pose proof
          (@slot_phase_step_no_completed_output
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st)
             slot_no) as Hno_completed.
        destruct
          (slot_phase_step
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hno_completed.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        cadence_contradict_no_output Hno_completed Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          slot_finalized s st = false /\
          slot_skipped s st = false)) eqn:Hguard;
      simpl in Hhandler.
    {
      destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals s mb st) as [outs_commit st_commit] eqn:Hemit.
      simpl in Hhandler.
      inversion Hhandler; subst; clear Hhandler.
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst; clear Hemit.
      simpl in Hin.
      destruct Hin as [Hin | [Hin | [Hin | []]]].
      { discriminate. }
      { discriminate. }
      inversion Hin; subst slot_no.
      exact
        (active_participating_slot_number_opened
           s st (Hcommit_transfer s mb cert eq_refl)).
    }
    inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma cadence_honest_net_handler_chorus_completed_output_opened_before
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (slot_no : nat) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    slot_number_opened
      slot_no (mls_open_slots (cls_chorus st)) = true.
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: {
        inversion Hhandler; subst; simpl in Hin; contradiction.
      }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      refine
        (@honest_net_handler_completed_output_opened_before_with_transfer_guard
           now me src chorus_msg (cls_chorus st) chorus'
           mcp_outputs mcp_sent slot_no _ _ Hchorus Hmcp_out).
      {
        intros s entries cert Heq.
        subst chorus_msg.
        exact Hactive_transfer.
      }
      {
        intros s mb cert Heq.
        subst chorus_msg.
        exact Hactive_transfer.
      }
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_completed_output_not_skipped_before
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (slot_no : nat) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    slot_number_skipped
      slot_no (mls_skipped_slots (cls_chorus st)) = false.
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      eapply honest_net_handler_completed_output_not_skipped_before.
      {
        exact Hchorus.
      }
      {
        exact Hmcp_out.
      }
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_opened_output_matches_state
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (opened : SlotT) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    In (COutputChorus (MOutputOpened opened)) outputs ->
    slot_number_opened
      (slot_number opened) (mls_open_slots (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      apply cadence_mapped_chorus_output_inv in Hin.
      eapply honest_input_handler_opened_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      pose proof Hfinish as Hfinish_copy.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply honest_input_handler_opened_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hmcp_out.
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_opened_output_skips_lower_unresolved
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (opened : SlotT) (slot_no : nat) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    In (COutputChorus (MOutputOpened opened)) outputs ->
    1 <= slot_no ->
    slot_no < slot_number opened ->
    slot_number_opened
      slot_no (mls_open_slots (cls_chorus st)) = false ->
    slot_number_completed
      slot_no (mls_completed_slots (cls_chorus st)) = false ->
    slot_number_skipped
      slot_no (mls_skipped_slots (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hin Hlower Hupper Hnot_opened Hnot_completed.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      apply cadence_mapped_chorus_output_inv in Hin.
      eapply honest_input_handler_opened_output_skips_lower_unresolved;
        eauto.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      pose proof Hfinish as Hfinish_copy.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply honest_input_handler_opened_output_skips_lower_unresolved;
        eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_completed_output_matches_state
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (slot_no : nat) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    slot_number_completed
      slot_no (mls_completed_slots (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      apply cadence_mapped_chorus_output_inv in Hin.
      eapply honest_input_handler_completed_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply honest_input_handler_completed_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hmcp_out.
      }
    }
  Qed.

  Lemma cadence_mcp_input_handler_completed_output_opened_before
      (me : Validator) (inp : @McpInput Validator Payload Root Sig MvbaCert)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    In (MOutputCompleted slot_no) outs ->
    slot_number_opened slot_no (mls_open_slots st) = true.
  Proof.
    destruct inp as [proposal | s | s mb cert]; simpl; intros Hhandler Hin.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct (slot_opened s st || slot_resolved s st);
        inversion Hhandler; subst; simpl in Hin.
      {
        contradiction.
      }
      {
        destruct Hin as [Hin | [Hin | []]]; discriminate.
      }
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl in Hhandler.
    {
      apply bool_decide_eq_true_1 in Hcommit_guard.
      destruct Hcommit_guard as [_ [_ [_ [Hactive _]]]].
      destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals s mb st) as [outs_commit st_commit] eqn:Hemit.
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst; clear Hemit.
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hin.
      destruct Hin as [Hin | [Hin | [Hin | []]]].
      {
        discriminate.
      }
      {
        discriminate.
      }
      {
        inversion Hin; subst slot_no.
        apply active_participating_slot_number_opened.
        exact Hactive.
      }
    }
    {
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_completed_output_opened_before
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (slot_no : nat) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    slot_number_opened
      slot_no (mls_open_slots (cls_chorus st)) = true.
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      apply cadence_mapped_chorus_output_inv in Hin.
      eapply cadence_mcp_input_handler_completed_output_opened_before.
      {
        exact Hchorus.
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      eapply cadence_mcp_input_handler_completed_output_opened_before.
      {
        exact Hchorus.
      }
      {
        exact Hmcp_out.
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_completed_output_not_skipped_before
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (slot_no : nat) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    slot_number_skipped
      slot_no (mls_skipped_slots (cls_chorus st)) = false.
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      apply cadence_mapped_chorus_output_inv in Hin.
      eapply honest_input_handler_completed_output_not_skipped_before.
      {
        exact Hchorus.
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      eapply honest_input_handler_completed_output_not_skipped_before.
      {
        exact Hchorus.
      }
      {
        exact Hmcp_out.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_chorus_opened_output_matches_state
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (opened : SlotT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputOpened opened)) outputs ->
    slot_number_opened
      (slot_number opened) (mls_open_slots (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      assert
        (Hmcp_handler :
          mcp_timer_handler
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock
            valid_mvba_input try_fallback_metablock
            (fun (_ : Validator) (_ : McpTimerT)
                 (d : CadenceByzantineData) =>
               ([], d, [], []))
            now me chorus_timer (McpHonestState (cls_chorus st)) =
          (mcp_outputs, McpHonestState chorus', mcp_sent,
           mcp_timer_commands)).
      {
        unfold mcp_timer_handler.
        rewrite Hchorus.
        reflexivity.
      }
      pose proof
        (@mcp_timer_handler_honest_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           (fun (_ : Validator) (_ : McpTimerT)
                (d : CadenceByzantineData) =>
             ([], d, [], []))
           now me chorus_timer (cls_chorus st) chorus'
           mcp_outputs mcp_sent mcp_timer_commands opened Hmcp_handler)
        as Hno_opened.
      exfalso.
      exact (Hno_opened Hmcp_out).
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      eapply cadence_open_scheduled_prefix_opened_output_matches_state;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_chorus_opened_output_le_timer_target
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (opened : SlotT) :
    (forall slot_no,
      In slot_no (acs_scheduled_slots (cls_conductor st)) ->
      slot_number (acs_slot_at conductor_config slot_no) = slot_no) ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputOpened opened)) outputs ->
    exists fired,
      tm = CTimerOpenSlot fired /\
      slot_number opened <= slot_number fired.
  Proof.
    intros Hnumbers Hhandler Hin.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      assert
        (Hmcp_handler :
          mcp_timer_handler
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock
            valid_mvba_input try_fallback_metablock
            (fun (_ : Validator) (_ : McpTimerT)
                 (d : CadenceByzantineData) =>
               ([], d, [], []))
            now me chorus_timer (McpHonestState (cls_chorus st)) =
          (mcp_outputs, McpHonestState chorus', mcp_sent,
           mcp_timer_commands)).
      {
        unfold mcp_timer_handler.
        rewrite Hchorus.
        reflexivity.
      }
      pose proof
        (@mcp_timer_handler_honest_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           (fun (_ : Validator) (_ : McpTimerT)
                (d : CadenceByzantineData) =>
             ([], d, [], []))
           now me chorus_timer (cls_chorus st) chorus'
           mcp_outputs mcp_sent mcp_timer_commands opened Hmcp_handler)
        as Hno_opened.
      exfalso.
      exact (Hno_opened Hmcp_out).
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      exists s.
      split.
      {
        reflexivity.
      }
      {
        eapply cadence_open_scheduled_prefix_opened_output_le_target.
        {
          exact Hnumbers.
        }
        {
          exact Hopen.
        }
        {
          exact Hmcp_out.
        }
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_chorus_opened_output_not_skipped
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (opened : SlotT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputOpened opened)) outputs ->
    slot_number_skipped
      (slot_number opened) (mls_skipped_slots (cls_chorus st')) = false.
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      assert
        (Hmcp_handler :
          mcp_timer_handler
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock
            valid_mvba_input try_fallback_metablock
            (fun (_ : Validator) (_ : McpTimerT)
                 (d : CadenceByzantineData) =>
               ([], d, [], []))
            now me chorus_timer (McpHonestState (cls_chorus st)) =
          (mcp_outputs, McpHonestState chorus', mcp_sent,
           mcp_timer_commands)).
      {
        unfold mcp_timer_handler.
        rewrite Hchorus.
        reflexivity.
      }
      pose proof
        (@mcp_timer_handler_honest_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           (fun (_ : Validator) (_ : McpTimerT)
                (d : CadenceByzantineData) =>
             ([], d, [], []))
           now me chorus_timer (cls_chorus st) chorus'
           mcp_outputs mcp_sent mcp_timer_commands opened Hmcp_handler)
        as Hno_opened.
      exfalso.
      exact (Hno_opened Hmcp_out).
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply cadence_open_scheduled_prefix_opened_output_not_skipped.
      {
        exact Hopen.
      }
      {
        exact Hmcp_out.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_chorus_opened_output_skips_lower_unresolved
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (opened : SlotT) (slot_no : nat) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputOpened opened)) outputs ->
    (forall lower,
      slot_number lower = slot_no ->
      ~ In (COutputChorus (MOutputOpened lower)) outputs) ->
    1 <= slot_no ->
    slot_no < slot_number opened ->
    slot_number_opened
      slot_no (mls_open_slots (cls_chorus st)) = false ->
    slot_number_completed
      slot_no (mls_completed_slots (cls_chorus st)) = false ->
    slot_number_skipped
      slot_no (mls_skipped_slots (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hin Hno_lower_output
      Hlower Hupper Hnot_opened Hnot_completed.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      assert
        (Hmcp_handler :
          mcp_timer_handler
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock
            valid_mvba_input try_fallback_metablock
            (fun (_ : Validator) (_ : McpTimerT)
                 (d : CadenceByzantineData) =>
               ([], d, [], []))
            now me chorus_timer (McpHonestState (cls_chorus st)) =
          (mcp_outputs, McpHonestState chorus', mcp_sent,
           mcp_timer_commands)).
      {
        unfold mcp_timer_handler.
        rewrite Hchorus.
        reflexivity.
      }
      pose proof
        (@mcp_timer_handler_honest_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           (fun (_ : Validator) (_ : McpTimerT)
                (d : CadenceByzantineData) =>
             ([], d, [], []))
           now me chorus_timer (cls_chorus st) chorus'
           mcp_outputs mcp_sent mcp_timer_commands opened Hmcp_handler)
        as Hno_opened.
      exfalso.
      exact (Hno_opened Hmcp_out).
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      pose proof Hfinish as Hfinish_copy.
      inversion Hfinish; subst; clear Hfinish.
      eapply cadence_open_scheduled_prefix_opened_output_skips_lower_unresolved.
      {
        exact Hopen.
      }
      {
        exact Hmcp_out.
      }
      {
        intros lower Hslot Hraw_lower.
        apply (Hno_lower_output lower Hslot).
        eapply cadence_finish_chorus_step_preserves_mcp_output.
        {
          exact Hraw_lower.
        }
        {
          exact Hfinish_copy.
        }
      }
      {
        exact Hlower.
      }
      {
        exact Hupper.
      }
      {
        exact Hnot_opened.
      }
      {
        exact Hnot_completed.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_chorus_completed_output_matches_state
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (slot_no : nat) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    slot_number_completed
      slot_no (mls_completed_slots (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      assert
        (Hmcp_handler :
          mcp_timer_handler
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock
            valid_mvba_input try_fallback_metablock
            (fun (_ : Validator) (_ : McpTimerT)
                 (d : CadenceByzantineData) =>
               ([], d, [], []))
            now me chorus_timer (McpHonestState (cls_chorus st)) =
          (mcp_outputs, McpHonestState chorus', mcp_sent,
           mcp_timer_commands)).
      {
        unfold mcp_timer_handler.
        rewrite Hchorus.
        reflexivity.
      }
      pose proof
        (@mcp_timer_handler_honest_no_completed_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           (fun (_ : Validator) (_ : McpTimerT)
                (d : CadenceByzantineData) =>
             ([], d, [], []))
           now me chorus_timer (cls_chorus st) chorus'
           mcp_outputs mcp_sent mcp_timer_commands slot_no Hmcp_handler)
        as Hno_completed.
      exfalso.
      exact (Hno_completed Hmcp_out).
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      exfalso.
      eapply cadence_open_scheduled_prefix_no_completed_output; eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_chorus_completed_output_opened_before
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (slot_no : nat) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    slot_number_opened
      slot_no (mls_open_slots (cls_chorus st)) = true.
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      assert
        (Hmcp_handler :
          mcp_timer_handler
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock
            valid_mvba_input try_fallback_metablock
            (fun (_ : Validator) (_ : McpTimerT)
                 (d : CadenceByzantineData) =>
               ([], d, [], []))
            now me chorus_timer (McpHonestState (cls_chorus st)) =
          (mcp_outputs, McpHonestState chorus', mcp_sent,
           mcp_timer_commands)).
      {
        unfold mcp_timer_handler.
        rewrite Hchorus.
        reflexivity.
      }
      pose proof
        (@mcp_timer_handler_honest_no_completed_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           (fun (_ : Validator) (_ : McpTimerT)
                (d : CadenceByzantineData) =>
             ([], d, [], []))
           now me chorus_timer (cls_chorus st) chorus'
           mcp_outputs mcp_sent mcp_timer_commands slot_no Hmcp_handler)
        as Hno_completed.
      exfalso.
      exact (Hno_completed Hmcp_out).
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      exfalso.
      eapply cadence_open_scheduled_prefix_no_completed_output; eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_chorus_completed_output_not_skipped_before
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (slot_no : nat) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    slot_number_skipped
      slot_no (mls_skipped_slots (cls_chorus st)) = false.
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      assert
        (Hmcp_handler :
          mcp_timer_handler
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock
            valid_mvba_input try_fallback_metablock
            (fun (_ : Validator) (_ : McpTimerT)
                 (d : CadenceByzantineData) =>
               ([], d, [], []))
            now me chorus_timer (McpHonestState (cls_chorus st)) =
          (mcp_outputs, McpHonestState chorus', mcp_sent,
           mcp_timer_commands)).
      {
        unfold mcp_timer_handler.
        rewrite Hchorus.
        reflexivity.
      }
      pose proof
        (@mcp_timer_handler_honest_no_completed_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           (fun (_ : Validator) (_ : McpTimerT)
                (d : CadenceByzantineData) =>
             ([], d, [], []))
           now me chorus_timer (cls_chorus st) chorus'
           mcp_outputs mcp_sent mcp_timer_commands slot_no Hmcp_handler)
        as Hno_completed.
      exfalso.
      exact (Hno_completed Hmcp_out).
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      exfalso.
      eapply cadence_open_scheduled_prefix_no_completed_output; eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_net_handler_completed_output_records_conductor
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (slot_no : nat) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    acs_conductor_member
      slot_no (acs_completed_slots (cls_conductor st')) = true.
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      eapply cadence_finish_chorus_step_completed_output_records_slot;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_completed_output_records_conductor
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (slot_no : nat) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    acs_conductor_member
      slot_no (acs_completed_slots (cls_conductor st')) = true.
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      apply cadence_mapped_chorus_output_inv in Hin.
      unfold honest_input_handler in Hchorus.
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) (cls_chorus st)));
        inversion Hchorus; subst; clear Hchorus;
        simpl in Hin;
        contradiction.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      eapply cadence_finish_chorus_step_completed_output_records_slot;
        eauto.
    }
  Qed.

  Lemma cadence_honest_timer_handler_completed_output_records_conductor
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (slot_no : nat) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    acs_conductor_member
      slot_no (acs_completed_slots (cls_conductor st')) = true.
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      eapply cadence_finish_chorus_step_completed_output_records_slot;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      exfalso.
      eapply cadence_open_scheduled_prefix_no_completed_output; eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_conductor_completed_member_preserved
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    forall slot_no,
      acs_conductor_member
        slot_no (acs_completed_slots conductor) = true ->
      acs_conductor_member
        slot_no (acs_completed_slots (cls_conductor st')) = true.
  Proof.
    intros Hfinish slot_no Hmember.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent
       routed_timers].
    inversion Hfinish; subst; clear Hfinish.
    simpl.
    pose proof
      (@cadence_feed_chorus_completions_completed_member_preserved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now mcp_outputs conductor acs slot_no Hmember)
      as Hpreserved.
    rewrite <- Hrouted in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma cadence_finish_acs_step_conductor_completed_member_preserved
      (now : LocalTime)
      (acs_outputs : list CadenceAcsOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    forall slot_no,
      acs_conductor_member
        slot_no (acs_completed_slots conductor) = true ->
      acs_conductor_member
        slot_no (acs_completed_slots (cls_conductor st')) = true.
  Proof.
    intros Hfinish slot_no Hmember.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers] eqn:Hfeed.
    inversion Hfinish; subst; clear Hfinish.
    simpl.
    eapply cadence_feed_acs_decisions_completed_member_preserved.
    {
      exact Hmember.
    }
    {
      exact Hfeed.
      }
    Qed.

  Lemma cadence_acs_conductor_member_true_in
      (slot : nat) (slots : list nat) :
    acs_conductor_member slot slots = true ->
    In slot slots.
  Proof.
    induction slots as [| head rest IH]; simpl.
    {
      intros Hmember.
      discriminate.
    }
    {
      intros Hmember.
      apply Bool.orb_true_iff in Hmember.
      destruct Hmember as [Hhead | Hrest].
      {
        apply bool_decide_eq_true_1 in Hhead.
        left.
        symmetry.
        exact Hhead.
      }
      {
        right.
        apply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_acs_conductor_member_in_true
      (slot : nat) (slots : list nat) :
    In slot slots ->
    acs_conductor_member slot slots = true.
  Proof.
    induction slots as [| head rest IH]; simpl.
    {
      intros [].
    }
    {
      intros [Hhead | Hrest].
      {
        subst head.
        apply Bool.orb_true_iff.
        left.
        apply bool_decide_eq_true_2.
        reflexivity.
      }
      {
        apply Bool.orb_true_iff.
        right.
        apply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma acs_conductor_member_add_slot_inv
      (slot added : nat) (slots : list nat) :
    acs_conductor_member
      slot (acs_conductor_add_slot added slots) = true ->
    acs_conductor_member slot slots = true \/ slot = added.
  Proof.
    unfold acs_conductor_add_slot.
    destruct (acs_conductor_member added slots) eqn:Hadded.
    {
      intros Hmember.
      left.
      exact Hmember.
    }
    {
      intros Hmember.
      apply cadence_acs_conductor_member_true_in in Hmember.
      apply in_app_or in Hmember.
      destruct Hmember as [Hin | Hin].
      {
        left.
        apply cadence_acs_conductor_member_in_true.
        exact Hin.
      }
      {
        simpl in Hin.
        destruct Hin as [Heq | []].
        right.
        symmetry.
        exact Heq.
      }
    }
  Qed.

  Lemma acs_conductor_member_add_slots_inv
      (slot : nat) (new_slots slots : list nat) :
    acs_conductor_member
      slot (acs_conductor_add_slots new_slots slots) = true ->
    acs_conductor_member slot slots = true \/ In slot new_slots.
  Proof.
    revert slots.
    induction new_slots as [| added rest IH]; intros slots Hmember.
    {
      left.
      exact Hmember.
    }
    {
      simpl in Hmember.
      destruct (IH (acs_conductor_add_slot added slots) Hmember)
        as [Hmember_added | Hin_rest].
      {
        destruct
          (acs_conductor_member_add_slot_inv
             slot added slots Hmember_added)
          as [Hold | Hadded].
        {
          left.
          exact Hold.
        }
        {
          right.
          left.
          symmetry.
          exact Hadded.
        }
      }
      {
        right.
        right.
        exact Hin_rest.
      }
    }
  Qed.

  Lemma acs_conductor_schedule_window_outputs_member
      (now first slot_no : nat) :
    In slot_no (acs_conductor_window_slots conductor_config first) ->
    exists deadline,
      In
        (AcsCOutputScheduleOpen
           (acs_slot_at conductor_config slot_no) deadline)
        (acs_conductor_schedule_window_outputs
           conductor_config now first).
  Proof.
    intros Hin.
    exists (acs_conductor_schedule_time conductor_config now slot_no).
    unfold acs_conductor_schedule_window_outputs.
    change
      (In
        (acs_conductor_schedule_open_output
           conductor_config now slot_no)
        (List.map
           (acs_conductor_schedule_open_output conductor_config now)
           (acs_conductor_window_slots conductor_config first))).
    apply in_map.
    exact Hin.
  Qed.

  Lemma acs_conductor_maybe_propose_scheduled_member_reflect
      (now : LocalTime)
      (conductor conductor' : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (slot_no : nat) :
    acs_conductor_maybe_propose
      conductor_config now conductor = (outputs, conductor') ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor') = true ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor) = true.
  Proof.
    intros Hhandle Hmember.
    unfold acs_conductor_maybe_propose in Hhandle.
    destruct
      (acs_conductor_ready conductor_config conductor &&
       negb
         (acs_conductor_member
            (S (acs_current_window conductor))
            (acs_proposed_windows conductor)));
      inversion Hhandle; subst; clear Hhandle;
      exact Hmember.
  Qed.

  Lemma acs_conductor_maybe_enter_decided_window_scheduled_member_source
      (now : LocalTime) (window : nat)
      (pairs : list (Validator * nat))
      (conductor conductor' : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (slot_no : nat) :
    acs_conductor_maybe_enter_decided_window
      conductor_config now window pairs conductor = (outputs, conductor') ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor') = true ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor) = true \/
    exists deadline,
      In
        (AcsCOutputScheduleOpen
           (acs_slot_at conductor_config slot_no) deadline)
        outputs.
  Proof.
    intros Hhandle Hmember.
    unfold acs_conductor_maybe_enter_decided_window in Hhandle.
    destruct
      (bool_decide (window = S (acs_current_window conductor)) &&
       acs_conductor_ready conductor_config conductor) eqn:_Hready.
    {
      unfold acs_conductor_enter_window in Hhandle.
      inversion Hhandle; subst outputs conductor'; clear Hhandle.
      simpl in Hmember.
      destruct
        (acs_conductor_member_add_slots_inv
           slot_no
           (acs_conductor_window_slots
              conductor_config
              (acs_conductor_decision_first_slot conductor_config pairs))
           (acs_scheduled_slots conductor)
           Hmember)
        as [Hold | Hnew].
      {
        left.
        exact Hold.
      }
      {
        right.
        eapply acs_conductor_schedule_window_outputs_member.
        exact Hnew.
      }
    }
    {
      inversion Hhandle; subst outputs conductor'; clear Hhandle.
      left.
      exact Hmember.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_pending_scheduled_member_source
      (now : LocalTime)
      (conductor conductor' : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (slot_no : nat) :
    acs_conductor_maybe_enter_pending
      conductor_config now conductor = (outputs, conductor') ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor') = true ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor) = true \/
    exists deadline,
      In
        (AcsCOutputScheduleOpen
           (acs_slot_at conductor_config slot_no) deadline)
        outputs.
  Proof.
    intros Hhandle Hmember.
    unfold acs_conductor_maybe_enter_pending in Hhandle.
    destruct
      (acs_conductor_lookup_decision
         (S (acs_current_window conductor))
         (acs_pending_decisions conductor))
      as [pairs |] eqn:_Hlookup.
    {
      eapply
        acs_conductor_maybe_enter_decided_window_scheduled_member_source.
      {
        exact Hhandle.
      }
      {
        exact Hmember.
      }
    }
    {
      inversion Hhandle; subst outputs conductor'; clear Hhandle.
      left.
      exact Hmember.
    }
  Qed.

  Lemma acs_conductor_after_completion_scheduled_member_source
      (completed_slot : nat) (now : LocalTime)
      (conductor conductor' : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (slot_no : nat) :
    acs_conductor_after_completion
      conductor_config completed_slot now conductor = (outputs, conductor') ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor') = true ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor) = true \/
    exists deadline,
      In
        (AcsCOutputScheduleOpen
           (acs_slot_at conductor_config slot_no) deadline)
        outputs.
  Proof.
    intros Hhandle Hmember.
    unfold acs_conductor_after_completion in Hhandle.
    set
      (marked :=
        {|
          acs_current_window := acs_current_window conductor;
          acs_scheduled_slots := acs_scheduled_slots conductor;
          acs_completed_slots :=
            acs_conductor_add_slot
              completed_slot (acs_completed_slots conductor);
          acs_last_slots := acs_last_slots conductor;
          acs_proposed_windows := acs_proposed_windows conductor;
          acs_pending_decisions := acs_pending_decisions conductor;
        |})
      in Hhandle.
    destruct
      (acs_conductor_maybe_propose conductor_config now marked)
      as [proposal_outputs proposed] eqn:Hpropose.
    destruct
      (acs_conductor_maybe_enter_pending conductor_config now proposed)
      as [entry_outputs entered] eqn:Henter.
    inversion Hhandle; subst outputs conductor'; clear Hhandle.
    assert
      (Henter_source :
        acs_conductor_member
          slot_no (acs_scheduled_slots proposed) = true \/
        exists deadline,
          In
            (AcsCOutputScheduleOpen
               (acs_slot_at conductor_config slot_no) deadline)
            entry_outputs).
    {
      eapply acs_conductor_maybe_enter_pending_scheduled_member_source.
      {
        exact Henter.
      }
      {
        exact Hmember.
      }
    }
    destruct Henter_source as [Hmember_proposed | Hsource].
    {
      left.
      assert
        (Hmember_marked :
          acs_conductor_member
            slot_no (acs_scheduled_slots marked) = true).
      {
        eapply acs_conductor_maybe_propose_scheduled_member_reflect.
        {
          exact Hpropose.
        }
        {
          exact Hmember_proposed.
        }
      }
      subst marked.
      simpl in Hmember_marked.
      exact Hmember_marked.
    }
    {
      right.
      destruct Hsource as [deadline Hin].
      exists deadline.
      apply in_or_app.
      right.
      exact Hin.
    }
  Qed.

  Lemma acs_conductor_after_decision_scheduled_member_source
      (window : nat) (pairs : list (Validator * nat))
      (now : LocalTime)
      (conductor conductor' : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (slot_no : nat) :
    acs_conductor_after_decision
      conductor_config window pairs now conductor = (outputs, conductor') ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor') = true ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor) = true \/
    exists deadline,
      In
        (AcsCOutputScheduleOpen
           (acs_slot_at conductor_config slot_no) deadline)
        outputs.
  Proof.
    intros Hhandle Hmember.
    unfold acs_conductor_after_decision in Hhandle.
    set
      (recorded :=
        {|
          acs_current_window := acs_current_window conductor;
          acs_scheduled_slots := acs_scheduled_slots conductor;
          acs_completed_slots := acs_completed_slots conductor;
          acs_last_slots := acs_last_slots conductor;
          acs_proposed_windows := acs_proposed_windows conductor;
          acs_pending_decisions :=
            (window, pairs) :: acs_pending_decisions conductor;
        |})
      in Hhandle.
    assert
      (Hdecided_source :
        acs_conductor_member
          slot_no (acs_scheduled_slots recorded) = true \/
        exists deadline,
          In
            (AcsCOutputScheduleOpen
               (acs_slot_at conductor_config slot_no) deadline)
            outputs).
    {
      eapply
        acs_conductor_maybe_enter_decided_window_scheduled_member_source.
      {
        exact Hhandle.
      }
      {
        exact Hmember.
      }
    }
    destruct Hdecided_source as [Hrecorded | Hsource].
    {
      left.
      subst recorded.
      simpl in Hrecorded.
      exact Hrecorded.
    }
    {
      right.
      exact Hsource.
    }
  Qed.

  Lemma acs_conductor_handle_input_scheduled_member_source
      (inp : AcsConductorInputT)
      (conductor conductor' : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (slot_no : nat) :
    acs_conductor_handle_input
      conductor_config inp conductor = (outputs, conductor') ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor') = true ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor) = true \/
    exists deadline,
      In
        (AcsCOutputScheduleOpen
           (acs_slot_at conductor_config slot_no) deadline)
        outputs.
  Proof.
    intros Hhandle Hmember.
    destruct inp as [completed_slot now | window pairs now].
    {
      eapply acs_conductor_after_completion_scheduled_member_source.
      {
        exact Hhandle.
      }
      {
        exact Hmember.
      }
    }
    {
      eapply acs_conductor_after_decision_scheduled_member_source.
      {
        exact Hhandle.
      }
      {
        exact Hmember.
      }
    }
  Qed.

  Lemma cadence_route_conductor_schedule_outputs_contains
      (conductor_outputs : list AcsConductorOutputT)
      (out : AcsConductorOutputT) :
    In out conductor_outputs ->
    In
      (COutputConductor out)
      (fst
         (@cadence_route_conductor_schedule_outputs
            Validator Payload Root Sig conductor_outputs)).
  Proof.
    induction conductor_outputs as [| head rest IH].
    {
      intros [].
    }
    {
      intros Hin.
      simpl.
      destruct
        (@cadence_route_schedule_open
           Validator Payload Root Sig head)
        as [head_outputs head_timers] eqn:Hroute.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig rest)
        as [rest_outputs rest_timers] eqn:Hrest.
      apply in_or_app.
      simpl in Hin.
      destruct Hin as [Hhead | Hrest_in].
      {
        left.
        subst head.
        destruct out; simpl in Hroute; inversion Hroute; subst;
          simpl; left; reflexivity.
      }
      {
        right.
        apply IH.
        exact Hrest_in.
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_contains
      (me : Validator) (now : LocalTime)
      (conductor_outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (out : AcsConductorOutputT) :
    In out conductor_outputs ->
    In
      (COutputConductor out)
      (cr_outputs
         (@cadence_route_conductor_outputs
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay me now
            conductor_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction conductor_outputs as [| head rest IH]; intros conductor acs Hin.
    {
      contradiction.
    }
    {
      simpl in Hin.
      destruct Hin as [Hhead | Hrest].
      {
        subst head.
        destruct out as [s not_before | window first_slot].
        {
          cbn [cadence_route_conductor_outputs cr_outputs].
          left.
          reflexivity.
        }
        {
          cbn [cadence_route_conductor_outputs cr_outputs].
          destruct
            (cadence_acs_handle_input
               validators me (CAcsInputPropose window first_slot) acs)
            as [[acs_outputs acs'] acs_sent].
          destruct
            (@cadence_feed_acs_decisions
               Validator Payload Root Sig conductor_config now acs_outputs
               conductor)
            as [[decision_outputs conductor'] decision_timers].
          left.
          reflexivity.
        }
      }
      {
        destruct head as [s not_before | window first_slot].
        {
          cbn [cadence_route_conductor_outputs cr_outputs].
          right.
          apply IH.
          exact Hrest.
        }
        {
          cbn [cadence_route_conductor_outputs cr_outputs].
          destruct
            (cadence_acs_handle_input
               validators me (CAcsInputPropose window first_slot) acs)
            as [[acs_outputs acs'] acs_sent].
          destruct
            (@cadence_feed_acs_decisions
               Validator Payload Root Sig conductor_config now acs_outputs
               conductor)
            as [[decision_outputs conductor'] decision_timers].
          simpl.
          right.
          apply in_or_app.
          right.
          apply IH.
          exact Hrest.
        }
      }
    }
  Qed.

  Lemma cadence_feed_acs_decisions_scheduled_member_source
      (now : LocalTime)
      (acs_outputs : list CadenceAcsOutputT)
      (conductor conductor' : AcsConductorStateT)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT))
      (slot_no : nat) :
    @cadence_feed_acs_decisions
      Validator Payload Root Sig conductor_config now acs_outputs conductor =
      (outputs, conductor', timer_commands) ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor') = true ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor) = true \/
    exists deadline,
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config slot_no) deadline))
        outputs.
  Proof.
    revert conductor outputs conductor' timer_commands.
    induction acs_outputs as [| acs_output rest IH];
      intros conductor outputs conductor' timer_commands Hfeed Hmember.
    {
      simpl in Hfeed.
      inversion Hfeed; subst; clear Hfeed.
      left.
      exact Hmember.
    }
    {
      destruct acs_output as [window pairs].
      simpl in Hfeed.
      destruct
        (acs_conductor_after_decision
           conductor_config window pairs now conductor)
        as [conductor_outputs conductor_after] eqn:Hdecision.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig conductor_outputs)
        as [scheduled_outputs scheduled_timers] eqn:Hschedule.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now rest conductor_after)
        as [[rest_outputs conductor_after_rest] rest_timers] eqn:Hrest.
      inversion Hfeed; subst outputs conductor' timer_commands; clear Hfeed.
      destruct
        (IH conductor_after rest_outputs conductor_after_rest rest_timers
           Hrest Hmember)
        as [Hafter | Hrest_source].
      {
        assert
          (Hdecision_source_step :
            acs_conductor_member
              slot_no (acs_scheduled_slots conductor) = true \/
            exists deadline,
              In
                (AcsCOutputScheduleOpen
                   (acs_slot_at conductor_config slot_no) deadline)
                conductor_outputs).
        {
          eapply acs_conductor_after_decision_scheduled_member_source.
          {
            exact Hdecision.
          }
          {
            exact Hafter.
          }
        }
        destruct Hdecision_source_step as [Hbefore | Hdecision_source].
        {
          left.
          exact Hbefore.
        }
        {
          right.
          destruct Hdecision_source as [deadline Hin_decision].
          exists deadline.
          simpl.
          right.
          apply in_or_app.
          left.
          change scheduled_outputs with (fst (scheduled_outputs, scheduled_timers)).
          rewrite <- Hschedule.
          eapply cadence_route_conductor_schedule_outputs_contains.
          exact Hin_decision.
        }
      }
      {
        right.
        destruct Hrest_source as [deadline Hin_rest].
        exists deadline.
        simpl.
        right.
        apply in_or_app.
        right.
        exact Hin_rest.
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_scheduled_member_source
      (me : Validator)
      (now : LocalTime)
      (conductor_outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (slot_no : nat) :
    acs_conductor_member
      slot_no
      (acs_scheduled_slots
         (cr_conductor
            (@cadence_route_conductor_outputs
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               conductor_outputs conductor acs))) = true ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor) = true \/
    exists deadline,
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config slot_no) deadline))
        (cr_outputs
           (@cadence_route_conductor_outputs
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _
              validators conductor_config acs_decision_delay me now
              conductor_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction conductor_outputs as [| output rest IH];
      intros conductor acs Hmember.
    {
      simpl in Hmember.
      left.
      exact Hmember.
    }
    {
      destruct output as [scheduled_slot scheduled_not_before
	                         | proposed_window proposed_slot].
	      {
	        simpl in Hmember |- *.
	        destruct (IH conductor acs Hmember) as [Hbefore | Hsource].
	        {
	          left.
	          exact Hbefore.
	        }
	        {
	          right.
	          destruct Hsource as [deadline Hin].
	          exists deadline.
	          right.
	          exact Hin.
	        }
	      }
      {
        cbn [cadence_route_conductor_outputs cr_conductor cr_outputs] in *.
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_slot) acs)
          as [[acs_outputs acs'] acs_sent] eqn:Hacs.
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig conductor_config now acs_outputs
             conductor)
          as [[decision_outputs conductor'] decision_timers] eqn:Hfeed.
	        specialize (IH conductor' acs' Hmember).
	        destruct IH as [Hafter_feed | Hrest_source].
	        {
	          assert
	            (Hfeed_source_step :
	              acs_conductor_member
	                slot_no (acs_scheduled_slots conductor) = true \/
	              exists deadline,
	                In
	                  (COutputConductor
	                     (AcsCOutputScheduleOpen
	                        (acs_slot_at conductor_config slot_no) deadline))
	                  decision_outputs).
	          {
	            eapply cadence_feed_acs_decisions_scheduled_member_source.
	            {
	              exact Hfeed.
	            }
	            {
	              exact Hafter_feed.
	            }
	          }
	          destruct Hfeed_source_step as [Hbefore | Hfeed_source].
	          {
	            left.
	            exact Hbefore.
          }
          {
            right.
            destruct Hfeed_source as [deadline Hin_feed].
            exists deadline.
            right.
            apply in_or_app.
            left.
            exact Hin_feed.
          }
        }
        {
          right.
          destruct Hrest_source as [deadline Hin_rest].
          exists deadline.
          right.
          apply in_or_app.
          right.
          exact Hin_rest.
        }
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_scheduled_member_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (slot_no : nat) :
    acs_conductor_member
      slot_no
      (acs_scheduled_slots
         (cr_conductor
            (@cadence_feed_chorus_completions
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               mcp_outputs conductor acs))) = true ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor) = true \/
    exists deadline,
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config slot_no) deadline))
        (cr_outputs
           (@cadence_feed_chorus_completions
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _
              validators conductor_config acs_decision_delay me now
              mcp_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction mcp_outputs as [| out rest IH]; intros conductor acs Hmember.
    {
      simpl in Hmember.
      left.
      exact Hmember.
    }
    {
      destruct out as
        [pv | log | pv | s | completed_slot | s mb];
        simpl in *;
        try (apply IH; exact Hmember).
      destruct
        (acs_conductor_after_completion
           conductor_config completed_slot now conductor)
        as [conductor_outputs conductor_after] eqn:Hhandle.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           conductor_outputs conductor_after acs)
        as routed eqn:Hrouted.
      destruct routed as
        [routed_outputs routed_conductor routed_acs routed_sent
         routed_timers].
      simpl in Hmember |- *.
      destruct
	        (IH routed_conductor routed_acs Hmember)
	        as [Hafter_routed | Hrest_source].
	      {
	        assert
	          (Hafter_route :
	            acs_conductor_member slot_no
	              (acs_scheduled_slots
	                 (cr_conductor
	                    (@cadence_route_conductor_outputs
	                       Validator Payload Root Chunk MerkleProof Share Sig
	                       FastCommitCert MvbaCert _
	                       validators conductor_config acs_decision_delay me now
	                       conductor_outputs conductor_after acs))) = true).
	        {
	          rewrite <- Hrouted.
	          simpl.
	          exact Hafter_routed.
	        }
	        assert
	          (Hrouted_source_step :
	            acs_conductor_member
	              slot_no (acs_scheduled_slots conductor_after) = true \/
	            exists deadline,
	              In
	                (COutputConductor
	                   (AcsCOutputScheduleOpen
	                      (acs_slot_at conductor_config slot_no) deadline))
	                (cr_outputs
	                   (@cadence_route_conductor_outputs
	                      Validator Payload Root Chunk MerkleProof Share Sig
	                      FastCommitCert MvbaCert _
	                      validators conductor_config acs_decision_delay me now
	                      conductor_outputs conductor_after acs))).
	        {
	          eapply cadence_route_conductor_outputs_scheduled_member_source.
	          exact Hafter_route.
	        }
	        destruct Hrouted_source_step
	          as [Hafter_completion | Hrouted_source].
	        {
	          assert
	            (Hcompletion_source_step :
	              acs_conductor_member
	                slot_no (acs_scheduled_slots conductor) = true \/
	              exists deadline,
	                In
	                  (AcsCOutputScheduleOpen
	                     (acs_slot_at conductor_config slot_no) deadline)
	                  conductor_outputs).
	          {
	            eapply acs_conductor_after_completion_scheduled_member_source.
	            {
	              exact Hhandle.
	            }
	            {
	              exact Hafter_completion.
	            }
	          }
	          destruct Hcompletion_source_step
	            as [Hbefore | Hcompletion_source].
          {
            left.
            exact Hbefore.
          }
          {
            right.
            destruct Hcompletion_source as [deadline Hin_completion].
	            exists deadline.
	            apply in_or_app.
	            left.
	            change routed_outputs with
	              (cr_outputs
	                 {|
	                   cr_outputs := routed_outputs;
	                   cr_conductor := routed_conductor;
	                   cr_acs := routed_acs;
	                   cr_sent := routed_sent;
	                   cr_timer_commands := routed_timers;
	                 |}).
	            rewrite Hrouted.
	            eapply cadence_route_conductor_outputs_contains.
	            exact Hin_completion.
	          }
	        }
	        {
          right.
          destruct Hrouted_source as [deadline Hin_routed].
	          exists deadline.
	          apply in_or_app.
	          left.
	          change routed_outputs with
	            (cr_outputs
	               {|
	                 cr_outputs := routed_outputs;
	                 cr_conductor := routed_conductor;
	                 cr_acs := routed_acs;
	                 cr_sent := routed_sent;
	                 cr_timer_commands := routed_timers;
	               |}).
	          rewrite Hrouted.
	          exact Hin_routed.
	        }
      }
      {
        right.
        destruct Hrest_source as [deadline Hin_rest].
        exists deadline.
        apply in_or_app.
        right.
        exact Hin_rest.
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_conductor_scheduled_member_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    forall slot_no,
      acs_conductor_member
        slot_no (acs_scheduled_slots (cls_conductor st')) = true ->
      acs_conductor_member
        slot_no (acs_scheduled_slots conductor) = true \/
      exists deadline,
        In
          (COutputConductor
             (AcsCOutputScheduleOpen
                (acs_slot_at conductor_config slot_no) deadline))
          outputs.
  Proof.
    intros Hfinish slot_no Hmember.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent
       routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    simpl in Hmember.
    pose proof
      (cadence_feed_chorus_completions_scheduled_member_source
         me now mcp_outputs conductor acs slot_no)
      as Hsource_step.
	    assert
	      (Hmember_routed :
	        acs_conductor_member slot_no
	          (acs_scheduled_slots
	             (cr_conductor
                (@cadence_feed_chorus_completions
                   Validator Payload Root Chunk MerkleProof Share Sig
                   FastCommitCert MvbaCert _
	                   validators conductor_config acs_decision_delay me now
	                   mcp_outputs conductor acs))) = true).
	    {
	      rewrite <- Hrouted.
	      simpl.
	      exact Hmember.
	    }
    destruct (Hsource_step Hmember_routed) as [Hbefore | Hsource].
    {
      left.
      exact Hbefore.
    }
    {
      right.
      destruct Hsource as [deadline Hin].
	      exists deadline.
	      apply in_or_app.
	      right.
	      rewrite <- Hrouted in Hin.
	      simpl in Hin.
	      exact Hin.
	    }
  Qed.

  Lemma cadence_finish_acs_step_conductor_scheduled_member_source
      (now : LocalTime)
      (acs_outputs : list CadenceAcsOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    forall slot_no,
      acs_conductor_member
        slot_no (acs_scheduled_slots (cls_conductor st')) = true ->
      acs_conductor_member
        slot_no (acs_scheduled_slots conductor) = true \/
      exists deadline,
        In
          (COutputConductor
             (AcsCOutputScheduleOpen
                (acs_slot_at conductor_config slot_no) deadline))
          outputs.
  Proof.
    intros Hfinish slot_no Hmember.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers] eqn:Hfeed.
    inversion Hfinish; subst outputs st' timers; clear Hfinish.
    simpl in Hmember.
    eapply cadence_feed_acs_decisions_scheduled_member_source.
    {
      exact Hfeed.
    }
    {
      exact Hmember.
    }
  Qed.

  Lemma cadence_route_conductor_outputs_scheduled_member_preserved
      (me : Validator)
      (now : LocalTime)
      (conductor_outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no
      (acs_scheduled_slots conductor) = true ->
    acs_conductor_member slot_no
      (acs_scheduled_slots
         (cr_conductor
            (@cadence_route_conductor_outputs
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               conductor_outputs conductor acs))) = true.
  Proof.
    revert conductor acs.
    induction conductor_outputs as [| output rest IH];
      intros conductor acs Hscheduled.
    {
      simpl.
      exact Hscheduled.
    }
    {
      destruct output as [scheduled_slot scheduled_not_before
                         | proposed_window proposed_slot].
      {
        simpl.
        apply IH.
        exact Hscheduled.
      }
      {
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_slot) acs)
          as [[acs_outputs acs'] acs_sent] eqn:Hacs.
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig conductor_config now acs_outputs
             conductor)
          as [[decision_outputs conductor'] decision_timers] eqn:Hfeed.
        cbn [cadence_route_conductor_outputs].
        rewrite Hacs.
        rewrite Hfeed.
        simpl.
        apply IH.
        eapply cadence_feed_acs_decisions_scheduled_member_preserved.
        {
          exact Hscheduled.
        }
        {
          exact Hfeed.
        }
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_scheduled_member_preserved
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no
      (acs_scheduled_slots conductor) = true ->
    acs_conductor_member slot_no
      (acs_scheduled_slots
         (cr_conductor
            (@cadence_feed_chorus_completions
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               mcp_outputs conductor acs))) = true.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [| out rest IH]; intros conductor acs Hmember.
    {
      simpl.
      exact Hmember.
    }
    {
      destruct out as
        [pv | log | pv | s | completed_slot | s mb];
        simpl;
        try (apply IH; exact Hmember).
      destruct
        (acs_conductor_after_completion
           conductor_config completed_slot now conductor)
        as [conductor_outputs conductor_after] eqn:Hhandle.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           conductor_outputs conductor_after acs)
        as routed eqn:Hrouted.
      simpl.
      apply IH.
      subst routed.
      eapply cadence_route_conductor_outputs_scheduled_member_preserved.
      eapply acs_conductor_after_completion_scheduled_member_preserved.
      {
        exact Hmember.
      }
      {
        exact Hhandle.
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_conductor_scheduled_member_preserved
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    forall slot_no,
      acs_conductor_member
        slot_no (acs_scheduled_slots conductor) = true ->
      acs_conductor_member
        slot_no (acs_scheduled_slots (cls_conductor st')) = true.
  Proof.
    intros Hfinish slot_no Hmember.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent
       routed_timers].
    inversion Hfinish; subst; clear Hfinish.
    simpl.
    pose proof
      (cadence_feed_chorus_completions_scheduled_member_preserved
         me now mcp_outputs conductor acs slot_no Hmember)
      as Hpreserved.
    rewrite <- Hrouted in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma cadence_finish_acs_step_conductor_scheduled_member_preserved
      (now : LocalTime)
      (acs_outputs : list CadenceAcsOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    forall slot_no,
      acs_conductor_member
        slot_no (acs_scheduled_slots conductor) = true ->
      acs_conductor_member
        slot_no (acs_scheduled_slots (cls_conductor st')) = true.
  Proof.
    intros Hfinish slot_no Hmember.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers] eqn:Hfeed.
    inversion Hfinish; subst; clear Hfinish.
    simpl.
    eapply cadence_feed_acs_decisions_scheduled_member_preserved.
    {
      exact Hmember.
    }
    {
      exact Hfeed.
    }
  Qed.

  Lemma cadence_honest_net_handler_conductor_completed_member_preserved
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_conductor_completed_member_preserved st st'.
  Proof.
    intros Hhandler slot_no Hmember.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_conductor_completed_member_preserved;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_conductor_completed_member_preserved;
        eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_conductor_completed_member_preserved
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_conductor_completed_member_preserved st st'.
  Proof.
    intros Hhandler slot_no Hmember.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst; clear Hhandler.
      exact Hmember.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_conductor_completed_member_preserved;
        eauto.
    }
  Qed.

  Lemma cadence_honest_timer_handler_conductor_completed_member_preserved
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_conductor_completed_member_preserved st st'.
  Proof.
    intros Hhandler slot_no Hmember.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_conductor_completed_member_preserved;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_conductor_completed_member_preserved;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_conductor_completed_member_preserved;
        eauto.
    }
  Qed.

  Lemma cadence_honest_net_handler_conductor_scheduled_member_preserved
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_conductor_scheduled_member_preserved st st'.
  Proof.
    intros Hhandler slot_no Hmember.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_conductor_scheduled_member_preserved;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_conductor_scheduled_member_preserved;
        eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_conductor_scheduled_member_preserved
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_conductor_scheduled_member_preserved st st'.
  Proof.
    intros Hhandler slot_no Hmember.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst; clear Hhandler.
      exact Hmember.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_conductor_scheduled_member_preserved;
        eauto.
    }
  Qed.

  Lemma cadence_honest_timer_handler_conductor_scheduled_member_preserved
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_conductor_scheduled_member_preserved st st'.
  Proof.
    intros Hhandler slot_no Hmember.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_conductor_scheduled_member_preserved;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_conductor_scheduled_member_preserved;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_conductor_scheduled_member_preserved;
        eauto.
    }
  Qed.

  Lemma cadence_honest_startup_handler_conductor_scheduled_member_source
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    forall slot_no,
      acs_conductor_member
        slot_no (acs_scheduled_slots (cls_conductor st')) = true ->
      exists deadline,
        In
          (COutputConductor
             (AcsCOutputScheduleOpen
                (acs_slot_at conductor_config slot_no) deadline))
          outputs.
  Proof.
    intros Hhandler slot_no Hmember.
    unfold cadence_honest_startup_handler in Hhandler.
    unfold acs_conductor_startup in Hhandler.
    remember
      (List.map
         (acs_conductor_schedule_open_output conductor_config 0)
         (acs_conductor_initial_window_slots conductor_config))
      as conductor_outputs eqn:Hconductor_outputs.
    remember
      {|
        acs_current_window := 1;
        acs_scheduled_slots :=
          acs_conductor_initial_window_slots conductor_config;
        acs_completed_slots := [];
        acs_last_slots := [(1, acs_conductor_window_size conductor_config)];
        acs_proposed_windows := [];
        acs_pending_decisions := [];
      |}
      as conductor_start eqn:Hconductor_start.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor_start (cls_acs st))
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent routed_timers].
    inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
    assert
      (Hmember_route :
        acs_conductor_member slot_no
          (acs_scheduled_slots
             (cr_conductor
                (@cadence_route_conductor_outputs
                   Validator Payload Root Chunk MerkleProof Share Sig
                   FastCommitCert MvbaCert _
                   validators conductor_config acs_decision_delay me 0
                   conductor_outputs conductor_start (cls_acs st)))) =
        true).
    {
      rewrite <- Hrouted.
      simpl.
      exact Hmember.
    }
    assert
      (Hroute_source :
        acs_conductor_member
          slot_no (acs_scheduled_slots conductor_start) = true \/
        exists deadline,
          In
            (COutputConductor
               (AcsCOutputScheduleOpen
                  (acs_slot_at conductor_config slot_no) deadline))
            (cr_outputs
               (@cadence_route_conductor_outputs
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert _
                  validators conductor_config acs_decision_delay me 0
                  conductor_outputs conductor_start (cls_acs st)))).
    {
      eapply cadence_route_conductor_outputs_scheduled_member_source.
      exact Hmember_route.
    }
    destruct Hroute_source as [Hbefore | Hsource].
    {
      subst conductor_start.
      simpl in Hbefore.
      apply cadence_acs_conductor_member_true_in in Hbefore.
      exists (acs_conductor_schedule_time conductor_config 0 slot_no).
      change routed_outputs with
        (cr_outputs
           {|
             cr_outputs := routed_outputs;
             cr_conductor := routed_conductor;
             cr_acs := routed_acs;
             cr_sent := routed_sent;
             cr_timer_commands := routed_timers;
           |}).
      rewrite Hrouted.
      eapply cadence_route_conductor_outputs_contains.
      subst conductor_outputs.
      change
        (AcsCOutputScheduleOpen
           (acs_slot_at conductor_config slot_no)
           (acs_conductor_schedule_time conductor_config 0 slot_no))
        with
        (acs_conductor_schedule_open_output conductor_config 0 slot_no).
      apply in_map.
      exact Hbefore.
    }
    {
      destruct Hsource as [deadline Hin].
      exists deadline.
      change routed_outputs with
        (cr_outputs
           {|
             cr_outputs := routed_outputs;
             cr_conductor := routed_conductor;
             cr_acs := routed_acs;
             cr_sent := routed_sent;
             cr_timer_commands := routed_timers;
           |}).
      rewrite Hrouted.
      exact Hin.
    }
  Qed.

  Lemma cadence_honest_net_handler_conductor_scheduled_member_source
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_conductor_scheduled_member_source st outputs st'.
  Proof.
    intros Hhandler slot_no Hmember.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      cadence_destruct_active_transfer Hhandler.
      2: { cadence_solve_inactive_net_handler. }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_conductor_scheduled_member_source;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_conductor_scheduled_member_source;
        eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_conductor_scheduled_member_source
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_conductor_scheduled_member_source st outputs st'.
  Proof.
    intros Hhandler slot_no Hmember.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst; clear Hhandler.
      left.
      exact Hmember.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_conductor_scheduled_member_source;
        eauto.
    }
  Qed.

  Lemma cadence_honest_timer_handler_conductor_scheduled_member_source
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_conductor_scheduled_member_source st outputs st'.
  Proof.
    intros Hhandler slot_no Hmember.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_conductor_scheduled_member_source;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_conductor_scheduled_member_source;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_conductor_scheduled_member_source;
        eauto.
    }
  Qed.

  Section TimedCadenceSafetyProofs.
    Hypothesis validators_all : forall v : Validator, In v validators.
    Hypothesis validators_nodup : List.NoDup validators.

    Variable node_is_honest : Validator -> bool.
    Variable cadence_byzantine_init :
      Validator -> CadenceByzantineData.
    Variable cadence_byzantine_net_handler :
      LocalTime -> Validator -> Validator -> CadenceMessageT ->
      CadenceByzantineData ->
      list CadenceOutputT * CadenceByzantineData *
        list (Validator * CadenceMessageT).
    Variable cadence_byzantine_input_handler :
      Validator -> @CadenceInput Validator Payload Root Sig MvbaCert ->
      CadenceByzantineData ->
      list CadenceOutputT * CadenceByzantineData *
        list (Validator * CadenceMessageT).
    Variable cadence_byzantine_startup_handler :
      Validator -> CadenceByzantineData ->
      list CadenceOutputT * CadenceByzantineData *
        list (Validator * CadenceMessageT) *
        list (timer_command CadenceTimerT).
    Variable cadence_byzantine_timer_handler :
      LocalTime -> Validator -> CadenceTimerT -> CadenceByzantineData ->
      list CadenceOutputT * CadenceByzantineData *
        list (Validator * CadenceMessageT) *
        list (timer_command CadenceTimerT).
    Variable local_clock : Validator -> GlobalTime -> LocalTime.

    Let CadenceTimedParamsT : TimedParams :=
      CadenceTimedParams
        (validators:=validators)
        validators_all validators_nodup node_is_honest
        network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries
        valid_chunk_message valid_vote_message valid_fast_metablock
        valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input valid_mvba_certificate
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        conductor_config acs_decision_delay
        cadence_byzantine_init cadence_byzantine_net_handler
        cadence_byzantine_input_handler cadence_byzantine_startup_handler
        cadence_byzantine_timer_handler local_clock.
      Let CadenceEventT : Type := @timed_event CadenceTimedParamsT.
      Let CadenceNetworkT : Type := @timed_network CadenceTimedParamsT.

      Lemma cadence_timed_net_handlers_honest_projection
          (now : LocalTime) (me src : Validator)
          (msg : CadenceMessageT) (st : CadenceLocalStateT) :
        @net_handlers (@monad.proofs.consensus.verditimed.timed_nw_semantics.timed_protocol_params CadenceTimedParamsT)
          now me src msg (CadenceHonestNodeState st) =
        let '(outputs, st', sent) :=
          cadence_honest_net_handler
            validators network_delta
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share recover_proposals fallback_decoded_root
            sign_entry sign_fallback_entry sign_fallback_slot
            sign_commit_entries
            valid_chunk_message valid_vote_message valid_fast_metablock
            valid_commit_vote valid_fast_commit_certificate
            valid_fallback_vote valid_mvba_input valid_mvba_certificate
            try_fast_metablock try_fast_commit_certificate
            try_fallback_metablock
            conductor_config acs_decision_delay
            now me src msg st in
        (outputs, CadenceHonestNodeState st', sent).
      Proof.
        reflexivity.
      Qed.

      Lemma cadence_timed_net_timer_commands_honest_projection
          (now : LocalTime) (me src : Validator)
          (msg : CadenceMessageT) (st : CadenceLocalStateT) :
        @net_timer_commands (@monad.proofs.consensus.verditimed.timed_nw_semantics.timed_protocol_params CadenceTimedParamsT)
          now me src msg (CadenceHonestNodeState st) =
        cadence_honest_net_timer_commands
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
          sign_entry sign_fallback_entry sign_fallback_slot
          sign_commit_entries
          valid_chunk_message valid_vote_message valid_fast_metablock
          valid_commit_vote valid_fast_commit_certificate
          valid_fallback_vote valid_mvba_input valid_mvba_certificate
          try_fast_metablock try_fast_commit_certificate
          try_fallback_metablock
          conductor_config acs_decision_delay
          now me src msg st.
      Proof.
        reflexivity.
      Qed.

    Lemma cadence_honest_input_handler_open_timer_canonical_local
        (me : Validator)
        (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
        (st st' : CadenceLocalStateT)
        (outputs : list CadenceOutputT)
        (sent : list (Validator * CadenceMessageT))
        (timers : list (timer_command CadenceTimerT))
        (s : SlotT) (not_before : LocalTime) :
      acs_conductor_config_wf conductor_config ->
      cadence_local_state_positive conductor_config st ->
      @cadence_honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators recover_proposals valid_mvba_input
        valid_mvba_certificate conductor_config acs_decision_delay
        me inp st = (outputs, st', sent) ->
      @cadence_honest_input_timer_commands
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators recover_proposals valid_mvba_input
        valid_mvba_certificate conductor_config acs_decision_delay
        me inp st = timers ->
      In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
      slot_in_schedule (acs_slot_at conductor_config) s.
    Proof.
      intros Hcfg Hpositive Hhandler Htimers Hin.
      destruct Hpositive as [Hpending Hacs].
      destruct inp as [proposal | now decided_slot mb cert].
      {
        cbn [cadence_honest_input_handler
             cadence_honest_input_timer_commands
             cadence_honest_input_handler_full] in Hhandler, Htimers.
        destruct
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate me
             (MInputProposal proposal) (cls_chorus st))
          as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
        inversion Hhandler; subst; clear Hhandler.
        unfold cadence_honest_input_timer_commands,
          cadence_honest_input_handler_full in Hin.
        rewrite Hmcp in Hin.
        simpl in Hin.
        contradiction.
      }
      {
        cbn [cadence_honest_input_handler
             cadence_honest_input_timer_commands
             cadence_honest_input_handler_full] in Hhandler, Htimers.
        destruct
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate me
             (MInputMvbaDecision decided_slot mb cert) (cls_chorus st))
          as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
        destruct
          (@cadence_finish_chorus_step
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay
             me now mcp_outputs chorus'
             (cls_conductor st) (cls_acs st))
          as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
        inversion Hhandler; subst; clear Hhandler.
        unfold cadence_honest_input_timer_commands,
          cadence_honest_input_handler_full in Hin.
        rewrite Hmcp in Hin.
        rewrite Hfinish in Hin.
        eapply cadence_finish_chorus_step_open_timer_canonical.
        {
          exact Hcfg.
        }
        {
          exact Hpending.
        }
        {
          exact Hacs.
        }
        {
          exact Hfinish.
        }
        {
          exact Hin.
        }
      }
    Qed.

      Ltac reduce_cadence_timed_handlers :=
        cbn
        [net_handlers input_handlers input_timer_commands startup_handler
         handle_timer local_time environment_local_time
         timed_protocol_params timed_environment_params
         CadenceTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *.

    Lemma cadence_timed_step_honest_open_timer_schedule_outputs_conductor
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT)
        (s : SlotT) (not_before : LocalTime) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_schedules_timer CadenceTimedParamsT
        v not_before (CTimerOpenSlot s) ev ->
      @event_outputs CadenceTimedParamsT
        v (COutputConductor (AcsCOutputScheduleOpen s not_before)) ev.
    Proof.
        intros Hstep Hstate Hscheduled.
        destruct Hstep as
          [ net0 event_time pre post p outputs d sent new_packets next_id'
            Htime Hpackets Hhandler Htag
          | net0 event_time h inp outputs d sent new_packets next_id'
            Htime Hhandler Htimer_commands_empty Htag
          | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
          autorewrite with timed_network_state in *;
          simpl in Hscheduled.
        {
          match type of Hscheduled with
          | context[match ?computed_commands with [] => _ | _ :: _ => _ end] =>
              destruct computed_commands as [| timer_command0 timer_commands0]
                eqn:Hnet_timer_commands
          end.
          {
            destruct Hscheduled as [commands [Hcommands _]].
            unfold event_timer_commands in Hcommands.
            simpl in Hcommands.
            exfalso.
            exact Hcommands.
          }
            destruct Hscheduled as [commands [[Hdst Hcommands] Hin]].
            subst v commands.
            rewrite Hstate in Hhandler.
          cbn in Hhandler.
          cbn in Hnet_timer_commands.
          unfold
            cadence_honest_net_handler,
            cadence_net_timer_commands,
            cadence_honest_net_timer_commands
            in Hhandler, Hnet_timer_commands.
          rewrite Hstate in Hnet_timer_commands.
          cbn in Hnet_timer_commands.
          remember
            (cadence_honest_net_handler_full
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fast_commit_certificate
             valid_fallback_vote valid_mvba_input valid_mvba_certificate
             try_fast_metablock try_fast_commit_certificate
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as full_result eqn:Hfull_result.
          destruct full_result as [[[outputs_h st_h] sent_h] timers_h].
          cbn in Hhandler.
          cbn in Hnet_timer_commands.
          subst timers_h.
          inversion Hhandler; subst; clear Hhandler.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          eapply cadence_honest_net_handler_full_open_timer_source.
          {
            symmetry.
            exact Hfull_result.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct Hscheduled as [commands [[Heq Hcommands] Hin]].
        subst h.
        rewrite <- Hcommands in Hin.
        simpl in Hin.
        contradiction.
      }
      {
        destruct Hscheduled as [commands [[Heq Hcommands] Hin]].
        subst h commands.
        rewrite Hstate in Htimer_commands.
        rewrite Hstate in Hhandler.
        simpl in Htimer_commands, Hhandler.
        remember
          (@cadence_honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             v inp st)
          as input_result eqn:Hinput_result.
        destruct input_result as [[outputs_h st_h] sent_h].
        cbn in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          eapply cadence_honest_input_handler_open_timer_source.
          {
            symmetry.
            exact Hinput_result.
          }
          {
            reflexivity.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct Hscheduled as [commands [[Heq Hcommands] Hin]].
        subst h commands.
        rewrite Hstate in Hhandler.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          eapply cadence_route_conductor_outputs_open_timer_source.
          {
            reflexivity.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct Hscheduled as [commands [[Howner Hcommands] Hin]].
        subst commands.
        subst v.
        rewrite Hstate in Hhandler.
        simpl in Hhandler.
        destruct
          (@cadence_honest_timer_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock
             valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (local_time (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outputs_h st_h] sent_h] timers_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          eapply cadence_honest_timer_handler_open_timer_source.
          {
            exact Hhonest.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct Hscheduled as [commands [Hcommands _]].
        unfold event_timer_commands in Hcommands.
        simpl in Hcommands.
        exfalso.
        exact Hcommands.
      }
      {
        destruct Hscheduled as [commands [Hcommands _]].
        unfold event_timer_commands in Hcommands.
        simpl in Hcommands.
        exfalso.
        exact Hcommands.
      }
    Qed.

    Lemma cadence_timed_step_honest_schedule_output_schedules_open_timer
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT)
        (s : SlotT) (not_before : LocalTime) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs CadenceTimedParamsT
        v (COutputConductor (AcsCOutputScheduleOpen s not_before)) ev ->
      @event_schedules_timer CadenceTimedParamsT
        v not_before (CTimerOpenSlot s) ev.
    Proof.
      intros Hstep Hstate Hout.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *;
        simpl in Hout.
      {
        remember timer_commands as computed_timer_commands
          eqn:Htimer_commands_shape.
        destruct computed_timer_commands as [| timer_command0 timers_rest].
        {
          simpl in Hout |- *.
          destruct Hout as [Hdst Hout];
          subst v;
          symmetry in Htimer_commands_shape;
          unfold timer_commands in Htimer_commands_shape.
          rewrite Hstate in Hhandler, Htimer_commands_shape.
            rewrite cadence_timed_net_handlers_honest_projection in Hhandler.
            rewrite cadence_timed_net_timer_commands_honest_projection
              in Htimer_commands_shape.
          cbv beta iota zeta delta
            [cadence_honest_net_handler cadence_honest_net_timer_commands]
            in Hhandler, Htimer_commands_shape.
          remember
            (cadence_honest_net_handler_full
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input valid_mvba_certificate
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               conductor_config acs_decision_delay
                 (local_time (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st)
            as full_result eqn:Hfull_result.
          destruct full_result as [[[outputs_h st_h] sent_h] timers_h].
          cbn in Hhandler, Htimer_commands_shape.
          inversion Hhandler; subst; clear Hhandler.
            assert
              (Hin_timer :
                 In (ScheduleTimerAt not_before (CTimerOpenSlot s)) []).
            {
              eapply cadence_honest_net_handler_full_schedule_output_timer.
              {
                symmetry.
              exact Hfull_result.
            }
            {
                exact Hout.
              }
            }
            contradiction.
        }
        {
          simpl in Hout |- *.
          destruct Hout as [Hdst Hout];
          subst v.
          symmetry in Htimer_commands_shape.
          unfold timer_commands in Htimer_commands_shape.
          rewrite Hstate in Hhandler, Htimer_commands_shape.
            rewrite cadence_timed_net_handlers_honest_projection in Hhandler.
            rewrite cadence_timed_net_timer_commands_honest_projection
              in Htimer_commands_shape.
          cbv beta iota zeta delta
            [cadence_honest_net_handler cadence_honest_net_timer_commands]
            in Hhandler, Htimer_commands_shape.
          remember
            (cadence_honest_net_handler_full
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input valid_mvba_certificate
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               conductor_config acs_decision_delay
                 (local_time (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st)
            as full_result eqn:Hfull_result.
          destruct full_result as [[[outputs_h st_h] sent_h] timers_h].
          cbn in Hhandler, Htimer_commands_shape.
          inversion Hhandler; subst; clear Hhandler.
          exists (timer_command0 :: timers_rest).
          simpl.
          split.
          {
            split; reflexivity.
          }
          {
              assert
                (Hin_timer :
                   In (ScheduleTimerAt not_before (CTimerOpenSlot s))
                     (timer_command0 :: timers_rest)).
            {
              eapply cadence_honest_net_handler_full_schedule_output_timer.
              {
                symmetry.
                exact Hfull_result.
              }
              {
                  exact Hout.
                }
              }
              exact Hin_timer.
          }
        }
      }
      {
        destruct Hout as [Heq Hout].
        subst h.
        rewrite Hstate in Hhandler.
        rewrite Hstate in Htimer_commands_empty.
        cbn in Hhandler, Htimer_commands_empty.
        remember
          (@cadence_honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             v inp st)
          as input_result eqn:Hinput_result.
        destruct input_result as [[outputs_h st_h] sent_h].
        cbn in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        assert
          (Hin_timer :
             In (ScheduleTimerAt not_before (CTimerOpenSlot s)) []).
        {
          eapply cadence_honest_input_handler_schedule_output_timer.
          {
            symmetry.
            exact Hinput_result.
          }
          {
            exact Htimer_commands_empty.
          }
          {
            exact Hout.
          }
        }
        contradiction.
      }
      {
        destruct Hout as [Heq Hout].
        subst h.
        rewrite Hstate in Hhandler.
        rewrite Hstate in Htimer_commands.
        cbn in Hhandler, Htimer_commands.
        remember
          (@cadence_honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             v inp st)
          as input_result eqn:Hinput_result.
        destruct input_result as [[outputs_h st_h] sent_h].
        cbn in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exists
          (@cadence_honest_input_timer_commands
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             v inp st).
        simpl.
        split.
        {
          split; reflexivity.
        }
        {
          eapply cadence_honest_input_handler_schedule_output_timer.
          {
            symmetry.
            exact Hinput_result.
          }
          {
            reflexivity.
          }
          {
            exact Hout.
          }
        }
      }
      {
        destruct Hout as [Heq Hout].
        subst h.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        eexists.
        simpl.
        split.
        {
          split; reflexivity.
        }
        {
          eapply cadence_honest_startup_handler_schedule_output_timer.
          {
            reflexivity.
          }
          {
            exact Hout.
          }
        }
      }
      {
        destruct Hout as [Howner Hout].
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@cadence_honest_timer_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock
             valid_mvba_input
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outputs_h st_h] sent_h] timers_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        eexists.
        simpl.
        split.
        {
          split; reflexivity.
        }
        {
          eapply cadence_honest_timer_handler_schedule_output_timer.
          {
            exact Hhonest.
          }
          {
            exact Hout.
          }
        }
      }
      {
        contradiction.
      }
      {
        contradiction.
      }
    Qed.

    Lemma cadence_timed_step_honest_open_timer_schedule_canonical
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT)
        (s : SlotT) (not_before : LocalTime) :
      acs_conductor_config_wf conductor_config ->
      cadence_acs_median_preserves_positive validators conductor_config ->
      cadence_local_state_positive conductor_config st ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_schedules_timer CadenceTimedParamsT
        v not_before (CTimerOpenSlot s) ev ->
      slot_in_schedule (acs_slot_at conductor_config) s.
    Proof.
      intros Hcfg Hmedian Hpositive Hstep Hstate Hscheduled.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *;
        simpl in Hscheduled.
      {
        match type of Hscheduled with
        | context[match ?computed_commands with [] => _ | _ :: _ => _ end] =>
            destruct computed_commands as [| timer_command0 timer_commands0]
              eqn:Hnet_timer_commands
        end.
        {
          destruct Hscheduled as [commands [Hcommands _]].
          unfold event_timer_commands in Hcommands.
          simpl in Hcommands.
          exfalso.
          exact Hcommands.
        }
        destruct Hscheduled as [commands [[Hdst Hcommands] Hin]].
        subst v commands.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        cbn in Hnet_timer_commands.
        unfold
          cadence_honest_net_handler,
          cadence_net_timer_commands,
          cadence_honest_net_timer_commands
          in Hhandler, Hnet_timer_commands.
        rewrite Hstate in Hnet_timer_commands.
        cbn in Hnet_timer_commands.
        remember
          (cadence_honest_net_handler_full
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fast_commit_certificate
             valid_fallback_vote valid_mvba_input valid_mvba_certificate
             try_fast_metablock try_fast_commit_certificate
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as full_result eqn:Hfull_result.
        destruct full_result as [[[outputs_h st_h] sent_h] timers_h].
        cbn in Hhandler.
        cbn in Hnet_timer_commands.
        subst timers_h.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_honest_net_handler_full_open_timer_canonical.
        {
          exact Hcfg.
        }
        {
          exact Hpositive.
        }
        {
          symmetry.
          exact Hfull_result.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hscheduled as [commands [[Heq Hcommands] Hin]].
        subst h commands.
        rewrite Hstate in Hhandler.
        rewrite Hstate in Htimer_commands_empty.
        cbn in Hhandler, Htimer_commands_empty.
        remember
          (@cadence_honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             v inp st)
          as input_result eqn:Hinput_result.
        destruct input_result as [[outputs_h st_h] sent_h].
        cbn in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_honest_input_handler_open_timer_canonical_local.
        {
          exact Hcfg.
        }
        {
          exact Hpositive.
        }
        {
          symmetry.
          exact Hinput_result.
        }
        {
          exact Htimer_commands_empty.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hscheduled as [commands [[Heq Hcommands] Hin]].
        subst h commands.
        rewrite Hstate in Htimer_commands.
        rewrite Hstate in Hhandler.
        cbn in Hhandler, Htimer_commands.
        remember
          (@cadence_honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             v inp st)
          as input_result eqn:Hinput_result.
        destruct input_result as [[outputs_h st_h] sent_h].
        cbn in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_honest_input_handler_open_timer_canonical_local.
        {
          exact Hcfg.
        }
        {
          exact Hpositive.
        }
        {
          symmetry.
          exact Hinput_result.
        }
        {
          reflexivity.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hscheduled as [commands [[Heq Hcommands] Hin]].
        subst h commands.
        rewrite Hstate in Hhandler.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_honest_startup_handler_open_timer_canonical.
        {
          exact Hcfg.
        }
        {
          reflexivity.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hscheduled as [commands [[Howner Hcommands] Hin]].
        subst commands.
        subst v.
        rewrite Hstate in Hhandler.
        simpl in Hhandler.
        destruct
          (@cadence_honest_timer_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock
             valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (local_time (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outputs_h st_h] sent_h] timers_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_honest_timer_handler_open_timer_canonical.
        {
          exact Hcfg.
        }
        {
          exact Hmedian.
        }
        {
          exact Hpositive.
        }
        {
          exact Hhonest.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hscheduled as [commands [Hcommands _]].
        unfold event_timer_commands in Hcommands.
        simpl in Hcommands.
        exfalso.
        exact Hcommands.
      }
      {
        destruct Hscheduled as [commands [Hcommands _]].
        unfold event_timer_commands in Hcommands.
        simpl in Hcommands.
        exfalso.
        exact Hcommands.
      }
    Qed.

    Lemma cadence_timed_step_honest_opened_output_is_open_timer
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT)
        (opened : SlotT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
    @event_outputs
      CadenceTimedParamsT v (COutputChorus (MOutputOpened opened)) ev ->
    exists fired,
      cadence_open_slot_timer_event v fired ev.
    Proof.
      intros Hstep Hstate Hout.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *;
        simpl in Hout.
        {
          match type of Hout with
          | context[match ?commands with [] => _ | _ :: _ => _ end] =>
              destruct commands as [| step_timer_command step_timer_commands]
          end.
          all: destruct Hout as [Hdst Hin].
          all: subst v.
          all: rewrite Hstate in Hhandler.
          all: simpl in Hhandler.
          all: destruct
            (@cadence_honest_net_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _ _ _
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fast_commit_certificate
             valid_fallback_vote valid_mvba_input valid_mvba_certificate
             try_fast_metablock try_fast_commit_certificate
             try_fallback_metablock
               conductor_config acs_decision_delay
               (local_time (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st)
            as [[outputs_h st_h] sent_h] eqn:Hhonest.
          all: inversion Hhandler; subst; clear Hhandler.
          all: exfalso.
          all: eapply cadence_honest_net_handler_no_opened_output;
            [ exact Hhonest | exact Hin ].
        }
      {
        destruct Hout as [Hnode Hin].
        subst v.
        rewrite Hstate in Hhandler.
        simpl in Hhandler.
        destruct
          (@cadence_honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outputs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        eapply cadence_honest_input_handler_no_opened_output.
        {
          exact Hhonest.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hout as [Hnode Hin].
        subst v.
        rewrite Hstate in Hhandler.
        simpl in Hhandler.
        destruct
          (@cadence_honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outputs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        eapply cadence_honest_input_handler_no_opened_output.
        {
          exact Hhonest.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hout as [Hnode Hin].
        subst v.
        rewrite Hstate in Hhandler.
        simpl in Hhandler.
        destruct
          (@cadence_route_conductor_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay h 0
             (List.map
                (acs_conductor_schedule_open_output conductor_config 0)
                (acs_conductor_initial_window_slots conductor_config))
             {|
               acs_current_window := 1;
               acs_scheduled_slots :=
                 acs_conductor_initial_window_slots conductor_config;
               acs_completed_slots := [];
               acs_last_slots :=
                 [(1, acs_conductor_window_size conductor_config)];
               acs_proposed_windows := [];
               acs_pending_decisions := [];
             |}
             (cls_acs st))
          as [routed_outputs routed_conductor routed_acs
              routed_sent routed_timer_commands] eqn:Hrouted.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        pose proof
          (cadence_route_conductor_outputs_no_chorus
             h 0
             (List.map
                (acs_conductor_schedule_open_output conductor_config 0)
                (acs_conductor_initial_window_slots conductor_config))
             {|
               acs_current_window := 1;
               acs_scheduled_slots :=
                 acs_conductor_initial_window_slots conductor_config;
               acs_completed_slots := [];
               acs_last_slots :=
                 [(1, acs_conductor_window_size conductor_config)];
               acs_proposed_windows := [];
               acs_pending_decisions := [];
             |}
             (cls_acs st)) as Hno.
        rewrite Hrouted in Hno.
        exact (Hno (MOutputOpened opened) Hin).
      }
      {
        destruct Hout as [Howner Hin].
        subst v.
        rewrite Hstate in Hhandler.
        simpl in Hhandler.
        destruct
          (@cadence_honest_timer_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock
             valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (local_time (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outputs_h st_h] sent_h] timers_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@cadence_honest_timer_handler_opened_output_inv
             (local_time (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled)
             st st_h outputs sent timer_commands opened
             Hhonest Hin)
        as Htimer.
      destruct Htimer as [fired Htimer].
      exists fired.
      unfold cadence_open_slot_timer_event.
      simpl.
      split.
      {
        reflexivity.
      }
        {
          exact Htimer.
        }
      }
      {
        contradiction.
      }
      {
        contradiction.
      }
    Qed.

    Lemma cadence_timed_step_honest_opened_output_le_timer_target
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT)
        (opened : SlotT) :
      (forall slot_no,
        In slot_no (acs_scheduled_slots (cls_conductor st)) ->
        slot_number (acs_slot_at conductor_config slot_no) = slot_no) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputOpened opened)) ev ->
      exists fired,
        cadence_open_slot_timer_event v fired ev /\
        slot_number opened <= slot_number fired.
    Proof.
      intros Hnumbers Hstep Hstate Hout.
      destruct
        (cadence_timed_step_honest_opened_output_is_open_timer
           (net:=net) (net':=net') (ev:=ev)
           (st:=st) v opened
           Hstep Hstate Hout)
        as [fired Htimer_event].
      exists fired.
      split.
      {
        exact Htimer_event.
      }
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *;
        unfold cadence_open_slot_timer_event in Htimer_event;
        simpl in Htimer_event.
      all:
        repeat match goal with
        | H : context[match ?commands with [] => _ | _ :: _ => _ end] |- _ =>
            destruct commands; simpl in H
        end.
      all:
        try contradiction.
      destruct Htimer_event as [Howner Htimer_eq].
      subst v.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      simpl in Hout.
      destruct Hout as [_ Hin].
      destruct
        (@cadence_honest_timer_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
           valid_fast_metablock
           valid_mvba_input
           try_fallback_metablock
           conductor_config acs_decision_delay
           (local_time (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st)
        as [[[outputs_h st_h] sent_h] timers_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      destruct
        (@cadence_honest_timer_handler_chorus_opened_output_le_timer_target
           (local_time (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled)
           st st_h outputs sent timer_commands opened
           Hnumbers Hhonest Hin)
        as [fired' [Htimer_eq' Hle]].
      rewrite Htimer_eq in Htimer_eq'.
      inversion Htimer_eq'.
      subst fired'.
      exact Hle.
    Qed.

  Lemma cadence_honest_timer_handler_chorus_opened_output_in_schedule
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (opened : SlotT) :
    acs_conductor_config_wf conductor_config ->
    (forall slot_no,
      In slot_no (acs_scheduled_slots (cls_conductor st)) ->
      0 < slot_no) ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputOpened opened)) outputs ->
    slot_in_schedule (acs_slot_at conductor_config) opened.
  Proof.
    intros Hcfg Hscheduled_positive Hhandler Hin.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      assert
        (Hmcp_handler :
          mcp_timer_handler
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock
            valid_mvba_input try_fallback_metablock
            (fun (_ : Validator) (_ : McpTimerT)
                 (d : CadenceByzantineData) =>
               ([], d, [], []))
            now me chorus_timer (McpHonestState (cls_chorus st)) =
          (mcp_outputs, McpHonestState chorus', mcp_sent,
           mcp_timer_commands)).
      {
        unfold mcp_timer_handler.
        rewrite Hchorus.
        reflexivity.
      }
      pose proof
        (@mcp_timer_handler_honest_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           (fun (_ : Validator) (_ : McpTimerT)
                (d : CadenceByzantineData) =>
             ([], d, [], []))
           now me chorus_timer (cls_chorus st) chorus'
           mcp_outputs mcp_sent mcp_timer_commands opened Hmcp_handler)
        as Hno_opened.
      exfalso.
      exact (Hno_opened Hmcp_out).
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputOpened opened) Hfinish Hin)
        as Hmcp_out.
      eapply cadence_open_scheduled_prefix_opened_output_in_schedule.
      {
        exact Hcfg.
      }
      {
        exact Hscheduled_positive.
      }
      {
        exact Hopen.
      }
      {
        exact Hmcp_out.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_timed_step_honest_opened_output_in_schedule
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st : CadenceLocalStateT)
      (opened : SlotT) :
    acs_conductor_config_wf conductor_config ->
    (forall slot_no,
      In slot_no (acs_scheduled_slots (cls_conductor st)) ->
      0 < slot_no) ->
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs
      CadenceTimedParamsT v (COutputChorus (MOutputOpened opened)) ev ->
    slot_in_schedule (acs_slot_at conductor_config) opened.
  Proof.
    intros Hcfg Hscheduled_positive Hstep Hstate Hout.
    destruct
      (cadence_timed_step_honest_opened_output_is_open_timer
         (net:=net) (net':=net') (ev:=ev)
         (st:=st) v opened
         Hstep Hstate Hout)
      as [fired Htimer_event].
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      reduce_cadence_timed_handlers;
      autorewrite with timed_network_state in *;
      unfold cadence_open_slot_timer_event in Htimer_event;
      simpl in Htimer_event.
    all:
      repeat match goal with
      | H : context[match ?commands with [] => _ | _ :: _ => _ end] |- _ =>
          destruct commands; simpl in H
      end.
    all:
      try contradiction.
    destruct Htimer_event as [Howner Htimer].
    subst v.
    rewrite Hstate in Hhandler.
    simpl in Hhandler.
    simpl in Hout.
    destruct Hout as [_ Hin].
    destruct
      (@cadence_honest_timer_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock
         valid_mvba_input
         try_fallback_metablock
         conductor_config acs_decision_delay
         (local_time (st_owner scheduled) event_time)
         (st_owner scheduled) (st_timer scheduled) st)
      as [[[outputs_h st_h] sent_h] timers_h] eqn:Hhonest.
    inversion Hhandler; subst; clear Hhandler.
    eapply cadence_honest_timer_handler_chorus_opened_output_in_schedule.
    {
      exact Hcfg.
    }
    {
      exact Hscheduled_positive.
    }
    {
      exact Hhonest.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_timed_step_opened_output_no_completed_output
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st : CadenceLocalStateT)
      (opened : SlotT) (slot_no : nat) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputOpened opened)) ev ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputCompleted slot_no)) ev ->
      False.
    Proof.
      intros Hstep Hstate Hopened Hcompleted.
      pose proof
        (cadence_timed_step_honest_opened_output_is_open_timer
           (net:=net) (net':=net') (ev:=ev)
           (st:=st) v opened
           Hstep Hstate Hopened)
        as Htimer_event.
      destruct Htimer_event as [fired Htimer_event].
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *;
        unfold cadence_open_slot_timer_event in Htimer_event;
        simpl in Htimer_event.
      all:
        repeat match goal with
        | H : context[match ?commands with [] => _ | _ :: _ => _ end] |- _ =>
            destruct commands; simpl in H
        end.
      all: try contradiction.
      destruct Htimer_event as [Howner Htimer].
      subst v.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      destruct
        (@cadence_honest_timer_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
           valid_fast_metablock
           valid_mvba_input
      try_fallback_metablock
           conductor_config acs_decision_delay
           (local_time (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st)
        as [[[outputs_h st_h] sent_h] timers_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      destruct Hcompleted as [_ Hcompleted].
      subst.
      rewrite Htimer in Hhonest.
      cbn [cadence_honest_timer_handler] in Hhonest.
      destruct
        ((cadence_open_scheduled_prefix
            network_delta phase_gap clock_epsilon conductor_config
            (st_owner scheduled) (slot_number fired)
            (acs_scheduled_slots (cls_conductor st))
            (cls_chorus st))
         : list McpOutputT * McpLocalStateT *
           list (Validator * McpMessageT) *
           list (timer_command McpTimerT))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           (st_owner scheduled)
           (local_time (st_owner scheduled) event_time)
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      cbn in Hhonest.
      inversion Hhonest; subst; clear Hhonest.
      unfold cadence_finish_chorus_step in Hfinish.
      cbn [local_time] in Hfinish.
      destruct
        ((cadence_feed_chorus_completions
            validators conductor_config acs_decision_delay
            (st_owner scheduled)
            (local_clock (st_owner scheduled) event_time)
            mcp_outputs (cls_conductor st) (cls_acs st))
         : @CadenceRoutingState
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert)
        as [routed_outputs routed_conductor routed_acs
            routed_sent0 routed_timers0] eqn:Hrouted.
      inversion Hfinish; subst; clear Hfinish.
      assert
        (Hcompleted_routed :
           In (COutputChorus (MOutputCompleted slot_no))
             (List.map COutputChorus mcp_outputs ++ routed_outputs)).
      {
        change
          (local_time (st_owner scheduled) event_time)
          with
            (local_clock (st_owner scheduled) event_time)
          in Hcompleted.
        rewrite Hrouted in Hcompleted.
        exact Hcompleted.
      }
      assert
        (Hmcp_completed :
           In (MOutputCompleted slot_no) mcp_outputs).
      {
        apply in_app_or in Hcompleted_routed.
        destruct Hcompleted_routed as [Hcompleted_mapped | Hcompleted_routed].
        {
          exact
            (cadence_mapped_chorus_output_inv
               (MOutputCompleted slot_no) mcp_outputs Hcompleted_mapped).
        }
        {
          pose proof
            (cadence_feed_chorus_completions_no_chorus
               (st_owner scheduled)
               (local_clock (st_owner scheduled) event_time)
               mcp_outputs (cls_conductor st) (cls_acs st)) as Hno.
          rewrite Hrouted in Hno.
          exfalso.
          exact (Hno (MOutputCompleted slot_no) Hcompleted_routed).
        }
      }
      eapply cadence_open_scheduled_prefix_no_completed_output.
      {
        exact Hopen.
      }
      {
        exact Hmcp_completed.
      }
    Qed.

    Lemma cadence_event_opened_output_no_completed_output
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (ev : CadenceEventT) (v : Validator)
        (opened : SlotT) (slot_no : nat) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      In ev tr ->
      cadence_chorus_event_outputs v (MOutputOpened opened) ev ->
      cadence_chorus_event_outputs v (MOutputCompleted slot_no) ev ->
      False.
    Proof.
      intros Hexec Hhonest Hin Hopened Hcompleted.
      unfold initialized_timed_execution in Hexec.
      destruct
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState
            (@cadence_initial_local_state
               Validator Payload Root Chunk MerkleProof Share Sig)).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hprefix Hinit_state)
        as [st_before Hstate_before].
      change
        (@event_outputs
           CadenceTimedParamsT v
           (COutputChorus (MOutputOpened opened)) ev) in Hopened.
      change
        (@event_outputs
           CadenceTimedParamsT v
           (COutputChorus (MOutputCompleted slot_no)) ev) in Hcompleted.
      eapply cadence_timed_step_opened_output_no_completed_output.
      {
        exact Hstep.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hopened.
      }
      {
        exact Hcompleted.
      }
    Qed.

    Theorem cadence_open_slot_timer_firing_has_prior_conductor_output
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (ev_fire : CadenceEventT)
        (v : Validator) (s : SlotT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      In ev_fire tr ->
      cadence_open_slot_timer_event v s ev_fire ->
      exists deadline ev_sched,
        In ev_sched tr /\
        @event_schedules_timer
          CadenceTimedParamsT v deadline (CTimerOpenSlot s) ev_sched /\
        @event_outputs
          CadenceTimedParamsT v
          (COutputConductor (AcsCOutputScheduleOpen s deadline))
          ev_sched /\
        te_time ev_sched < te_time ev_fire.
    Proof.
      intros Hexec Hhonest Hin_fire Htimer_fire.
      destruct
        (cadence_open_slot_timer_scheduled_before
           ev_fire v s (tr:=tr) (net:=net)
           Hexec Hin_fire Htimer_fire)
        as [deadline [ev_sched
          [Hin_sched [Hschedules Hsched_before_fire]]]].
      unfold initialized_timed_execution in Hexec.
      destruct
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev_sched
           Hexec Hin_sched)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hprefix Hinit_state)
        as [st_before Hstate_before].
      exists deadline, ev_sched.
      repeat split.
      {
        exact Hin_sched.
      }
      {
        exact Hschedules.
      }
      {
        eapply cadence_timed_step_honest_open_timer_schedule_outputs_conductor.
        {
          exact Hstep.
        }
        {
          exact Hstate_before.
        }
        {
          exact Hschedules.
        }
      }
      {
        exact Hsched_before_fire.
      }
    Qed.

    Theorem cadence_scheduled_open_timer_in_schedule
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (ev_sched : CadenceEventT)
        (v : Validator) (opened : SlotT) (deadline : LocalTime) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceInternalSafetyEnvironment tr ->
      node_is_honest v = true ->
      In ev_sched tr ->
      @event_schedules_timer
        CadenceTimedParamsT v deadline (CTimerOpenSlot opened) ev_sched ->
      slot_in_schedule (acs_slot_at conductor_config) opened.
    Proof.
      intros Hexec Henv Hhonest Hin_sched Hscheduled.
      unfold initialized_timed_execution in Hexec.
      destruct
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev_sched
           Hexec Hin_sched)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hprefix Hinit_state)
        as [st_before Hstate_before].
      assert
        (Hnetwork_positive :
          cadence_network_state_positive net_before).
      {
        eapply cadence_timed_step_star_state_positive.
        {
          exact (cadence_safety_environment_median_positive Henv).
        }
        {
          exact Hprefix.
        }
        {
          apply cadence_timed_init_network_state_positive.
        }
      }
      specialize (Hnetwork_positive v).
      rewrite Hstate_before in Hnetwork_positive.
      simpl in Hnetwork_positive.
      eapply cadence_timed_step_honest_open_timer_schedule_canonical.
      {
        exact
          (cadence_slot_schedule_config_wf
             (cadence_safety_slot_schedule Henv)).
      }
      {
        exact (cadence_safety_environment_median_positive Henv).
      }
      {
        exact Hnetwork_positive.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hscheduled.
      }
    Qed.

    Lemma cadence_honest_timer_handler_open_timer_canonical_from_public_outputs
        (now : LocalTime) (me : Validator)
        (tm : CadenceTimerT)
        (st : CadenceLocalStateT)
        (outputs : list CadenceOutputT)
        (st' : CadenceLocalStateT)
        (sent : list (Validator * CadenceMessageT))
        (timers : list (timer_command CadenceTimerT))
        (s : SlotT) (not_before : LocalTime) :
      acs_conductor_config_wf conductor_config ->
      (forall window pairs,
        In (COutputAcs (CAcsOutputDecided window pairs)) outputs ->
        0 < acs_conductor_decision_first_slot conductor_config pairs) ->
      cadence_local_state_positive conductor_config st ->
      @cadence_honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry
        sign_fallback_slot
        valid_fast_metablock
        valid_mvba_input
        try_fallback_metablock
        conductor_config acs_decision_delay
        now me tm st =
        (outputs, st', sent, timers) ->
      In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
      slot_in_schedule (acs_slot_at conductor_config) s.
    Proof.
      intros Hcfg Houtputs_positive [Hpending Hacs] Hhandler Hin.
      destruct tm as [chorus_timer | open_slot | window].
      {
        cbn [cadence_honest_timer_handler] in Hhandler.
        destruct
          (honest_timer_handler
             validators network_delta phase_gap
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock valid_mvba_input
             try_fallback_metablock
             now me chorus_timer (cls_chorus st))
          as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
          eqn:Hmcp.
        destruct
          (cadence_finish_chorus_step
             validators conductor_config acs_decision_delay me now
             mcp_outputs chorus' (cls_conductor st) (cls_acs st))
          as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
        inversion Hhandler; subst; clear Hhandler.
        apply in_app_iff in Hin.
        destruct Hin as [Hin | Hin].
        {
          exfalso.
          eapply wrap_mcp_timer_commands_no_open_slot.
          exact Hin.
        }
        {
          eapply cadence_finish_chorus_step_open_timer_canonical.
          {
            exact Hcfg.
          }
          {
            exact Hpending.
          }
          {
            exact Hacs.
          }
          {
            exact Hfinish.
          }
          {
            exact Hin.
          }
        }
      }
      {
        cbn [cadence_honest_timer_handler] in Hhandler.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me (slot_number open_slot)
             (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
          as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
        destruct
          (cadence_finish_chorus_step
             (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
             validators conductor_config acs_decision_delay me now
             mcp_outputs chorus' (cls_conductor st) (cls_acs st))
          as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
        inversion Hhandler; subst; clear Hhandler.
        apply in_app_iff in Hin.
        destruct Hin as [Hin | Hin].
        {
          exfalso.
          eapply wrap_mcp_timer_commands_no_open_slot.
          exact Hin.
        }
        {
          eapply cadence_finish_chorus_step_open_timer_canonical.
          {
            exact Hcfg.
          }
          {
            exact Hpending.
          }
          {
            exact Hacs.
          }
          {
            exact Hfinish.
          }
          {
            exact Hin.
          }
        }
      }
      {
        cbn [cadence_honest_timer_handler] in Hhandler.
        destruct
          (@cadence_acs_handle_decide_timer
             Validator validators window (cls_acs st))
          as [acs_outputs acs'] eqn:Hacs_timer.
        destruct
          (cadence_finish_acs_step
             conductor_config now acs_outputs (cls_chorus st)
             (cls_conductor st) acs')
          as [[outputs0 st0] timer_commands] eqn:Hfinish.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_finish_acs_step_open_timer_canonical.
        {
          exact Hcfg.
        }
        {
          exact Hpending.
        }
        {
          intros decision_window pairs Hin_output.
          eapply Houtputs_positive.
          eapply cadence_finish_acs_step_preserves_acs_output.
          {
            exact Hin_output.
          }
          {
            exact Hfinish.
          }
        }
        {
          exact Hfinish.
        }
        {
          exact Hin.
        }
      }
    Qed.

    Lemma cadence_timed_step_honest_open_timer_schedule_canonical_public
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT)
        (s : SlotT) (not_before : LocalTime) :
      acs_conductor_config_wf conductor_config ->
      (forall window pairs,
        @event_outputs CadenceTimedParamsT
          v (COutputAcs (CAcsOutputDecided window pairs)) ev ->
        0 < acs_conductor_decision_first_slot conductor_config pairs) ->
      cadence_local_state_positive conductor_config st ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_schedules_timer CadenceTimedParamsT
        v not_before (CTimerOpenSlot s) ev ->
      slot_in_schedule (acs_slot_at conductor_config) s.
    Proof.
      intros Hcfg Houtputs_positive Hpositive Hstep Hstate Hscheduled.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *;
        simpl in Hscheduled.
      {
        match type of Hscheduled with
        | context[match ?computed_commands with [] => _ | _ :: _ => _ end] =>
            destruct computed_commands as [| timer_command0 timer_commands0]
              eqn:Hnet_timer_commands
        end.
        {
          destruct Hscheduled as [commands [Hcommands _]].
          unfold event_timer_commands in Hcommands.
          simpl in Hcommands.
          exfalso.
          exact Hcommands.
        }
        destruct Hscheduled as [commands [[Hdst Hcommands] Hin]].
        subst v commands.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        cbn in Hnet_timer_commands.
        unfold
          cadence_honest_net_handler,
          cadence_net_timer_commands,
          cadence_honest_net_timer_commands
          in Hhandler, Hnet_timer_commands.
        rewrite Hstate in Hnet_timer_commands.
        cbn in Hnet_timer_commands.
        remember
          (cadence_honest_net_handler_full
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fast_commit_certificate
             valid_fallback_vote valid_mvba_input valid_mvba_certificate
             try_fast_metablock try_fast_commit_certificate
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as full_result eqn:Hfull_result.
        destruct full_result as [[[outputs_h st_h] sent_h] timers_h].
        cbn in Hhandler.
        cbn in Hnet_timer_commands.
        subst timers_h.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_honest_net_handler_full_open_timer_canonical.
        {
          exact Hcfg.
        }
        {
          exact Hpositive.
        }
        {
          symmetry.
          exact Hfull_result.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hscheduled as [commands [[Heq Hcommands] Hin]].
        subst h commands.
        rewrite Hstate in Htimer_commands_empty.
        simpl in Htimer_commands_empty.
        try rewrite Htimer_commands_empty in Hin.
        simpl in Hin.
        contradiction.
      }
      {
        destruct Hscheduled as [commands [[Heq Hcommands] Hin]].
        subst h commands.
        rewrite Hstate in Htimer_commands.
        rewrite Hstate in Hhandler.
        simpl in Hhandler, Htimer_commands.
        remember
          (@cadence_honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             v inp st)
          as handler_result eqn:Hhandler_result.
        destruct handler_result as [[outputs_h st_h] sent_h].
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        {
          eapply cadence_honest_input_handler_open_timer_canonical_local.
          {
            exact Hcfg.
          }
          {
            exact Hpositive.
          }
          {
            symmetry.
            exact Hhandler_result.
          }
          {
            reflexivity.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct Hscheduled as [commands [[Heq Hcommands] Hin]].
        subst h commands.
        rewrite Hstate in Hhandler.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_honest_startup_handler_schedule_open_canonical.
        {
          exact Hcfg.
        }
        {
          reflexivity.
        }
        {
          eapply cadence_route_conductor_outputs_open_timer_source.
          {
            reflexivity.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct Hscheduled as [commands [[Howner Hcommands] Hin]].
        subst commands.
        subst v.
        rewrite Hstate in Hhandler.
        simpl in Hhandler.
        destruct
          (@cadence_honest_timer_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock
             valid_mvba_input
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_time (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outputs_h st_h] sent_h] timers_h] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        eapply
          cadence_honest_timer_handler_open_timer_canonical_from_public_outputs.
        {
          exact Hcfg.
        }
        {
          intros window pairs Hout.
          eapply Houtputs_positive.
          unfold event_outputs.
          simpl.
          split.
          {
            reflexivity.
          }
          {
            exact Hout.
          }
        }
        {
          exact Hpositive.
        }
        {
          exact Hhonest_handler.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hscheduled as [commands [Hcommands _]].
        unfold event_timer_commands in Hcommands.
        simpl in Hcommands.
        exfalso.
        exact Hcommands.
      }
      {
        destruct Hscheduled as [commands [Hcommands _]].
        unfold event_timer_commands in Hcommands.
        simpl in Hcommands.
        exfalso.
        exact Hcommands.
      }
    Qed.

    Lemma cadence_honest_timer_handler_state_positive_from_public_outputs
        (now : LocalTime)
        (me : Validator)
        (tm : CadenceTimerT)
        (st st' : CadenceLocalStateT)
        (outputs : list CadenceOutputT)
        (sent : list (Validator * CadenceMessageT))
        (timers : list (timer_command CadenceTimerT)) :
      (forall window pairs,
        In (COutputAcs (CAcsOutputDecided window pairs)) outputs ->
        0 < acs_conductor_decision_first_slot conductor_config pairs) ->
      cadence_local_state_positive conductor_config st ->
      @cadence_honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry
        sign_fallback_slot
        valid_fast_metablock
        valid_mvba_input
        try_fallback_metablock
        conductor_config acs_decision_delay
        now me tm st =
        (outputs, st', sent, timers) ->
      cadence_local_state_positive conductor_config st'.
    Proof.
      intros Houtputs_positive [Hpending Hacs] Hhandler.
      destruct tm as [chorus_timer | open_slot | window].
      {
        cbn [cadence_honest_timer_handler] in Hhandler.
        destruct
          (honest_timer_handler
             validators network_delta phase_gap
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock valid_mvba_input
             try_fallback_metablock
             now me chorus_timer (cls_chorus st))
          as [[[mcp_outputs chorus'] mcp_sent] mcp_timers].
        destruct
          (cadence_finish_chorus_step
             (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
             validators conductor_config acs_decision_delay me now
             mcp_outputs chorus' (cls_conductor st) (cls_acs st))
          as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_finish_chorus_step_state_positive.
        {
          exact Hpending.
        }
        {
          exact Hacs.
        }
        {
          exact Hfinish.
        }
      }
      {
        cbn [cadence_honest_timer_handler] in Hhandler.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me (slot_number open_slot)
             (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
          as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
        destruct
          (cadence_finish_chorus_step
             (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
             validators conductor_config acs_decision_delay me now
             mcp_outputs chorus' (cls_conductor st) (cls_acs st))
          as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_finish_chorus_step_state_positive.
        {
          exact Hpending.
        }
        {
          exact Hacs.
        }
        {
          exact Hfinish.
        }
      }
      {
        cbn [cadence_honest_timer_handler] in Hhandler.
        destruct
          (@cadence_acs_handle_decide_timer
             Validator validators window (cls_acs st))
          as [acs_outputs acs'] eqn:Hacs_timer.
        destruct
          (cadence_finish_acs_step
             conductor_config now acs_outputs (cls_chorus st)
             (cls_conductor st) acs')
          as [[outputs0 st0] timer_commands] eqn:Hfinish.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_finish_acs_step_state_positive.
        {
          exact Hpending.
        }
        {
          eapply cadence_acs_handle_decide_timer_state_positive.
          {
            exact Hacs.
          }
          {
            exact Hacs_timer.
          }
        }
        {
          intros decision_window pairs Hin.
          eapply Houtputs_positive.
          eapply cadence_finish_acs_step_preserves_acs_output.
          {
            exact Hin.
          }
          {
            exact Hfinish.
          }
        }
        {
          exact Hfinish.
        }
      }
    Qed.

    Lemma cadence_timed_step_honest_node_state_positive_from_public_event
        (tr : list CadenceEventT)
        (net net' : CadenceNetworkT)
        (ev : CadenceEventT)
        (v : Validator)
        (st : CadenceLocalStateT) :
      CadenceSafetyPublicEnvironment tr ->
      In ev tr ->
      @cadence_honest_node Validator node_is_honest v ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_local_state_positive conductor_config st ->
      exists st' : CadenceLocalStateT,
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_local_state_positive conductor_config st'.
    Proof.
      intros Henv Hin_ev Hhonest Hstep Hstate Hpositive.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        destruct net0 as
          [net_time net_state net_packets net_timers net_started net_next_id];
        simpl in *.
      {
        destruct (decide (v = tp_dst p)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          simpl in Hhandler.
          destruct
            (@cadence_honest_net_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _ _ _
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input valid_mvba_certificate
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               conductor_config acs_decision_delay
               (local_time (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st)
            as [[outputs_h st_h] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply cadence_honest_net_handler_state_positive.
            {
              exact Hpositive.
            }
            {
              exact Hhonest_handler.
            }
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split.
          {
            exact Hstate.
          }
          {
            exact Hpositive.
          }
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          simpl in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outputs_h st_h] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply cadence_honest_input_handler_state_positive.
            {
              exact Hpositive.
            }
            {
              exact Hhonest_handler.
            }
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split.
          {
            exact Hstate.
          }
          {
            exact Hpositive.
          }
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          simpl in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outputs_h st_h] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply cadence_honest_input_handler_state_positive.
            {
              exact Hpositive.
            }
            {
              exact Hhonest_handler.
            }
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split.
          {
            exact Hstate.
          }
          {
            exact Hpositive.
          }
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          simpl in Hhandler.
          inversion Hhandler; subst; clear Hhandler.
          eexists.
          split.
          {
            reflexivity.
          }
          {
            eapply cadence_honest_startup_handler_state_positive.
            {
              exact Hpositive.
            }
            {
              reflexivity.
            }
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split.
          {
            exact Hstate.
          }
          {
            exact Hpositive.
          }
        }
      }
      {
        destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          simpl in Hhandler.
          destruct
            (@cadence_honest_timer_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators network_delta phase_gap clock_epsilon
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot
               valid_fast_metablock
               valid_mvba_input
               try_fallback_metablock
               conductor_config acs_decision_delay
               (local_time (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) st)
            as [[[outputs_h st_h] sent_h] timers_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply
              cadence_honest_timer_handler_state_positive_from_public_outputs.
            {
              intros window pairs Hout.
              eapply (cadence_public_safety_acs_decisions_positive Henv).
              {
                exact Hhonest.
              }
              {
                exact Hin_ev.
              }
              {
                unfold event_outputs.
                simpl.
                split.
                {
                  reflexivity.
                }
                {
                  exact Hout.
                }
              }
            }
            {
              exact Hpositive.
            }
            {
              exact Hhonest_handler.
            }
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split.
          {
            exact Hstate.
          }
          {
            exact Hpositive.
          }
        }
      }
      {
        exists st.
        split.
        {
          exact Hstate.
        }
        {
          exact Hpositive.
        }
      }
      {
        exists st.
        split.
        {
          exact Hstate.
        }
        {
          exact Hpositive.
        }
      }
    Qed.

    Lemma cadence_timed_step_star_honest_node_state_positive_from_public_trace
        (tr full_tr : list CadenceEventT)
        (net net' : CadenceNetworkT)
        (v : Validator)
        (st : CadenceLocalStateT) :
      CadenceSafetyPublicEnvironment full_tr ->
      (forall ev, In ev tr -> In ev full_tr) ->
      @cadence_honest_node Validator node_is_honest v ->
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_local_state_positive conductor_config st ->
      exists st' : CadenceLocalStateT,
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_local_state_positive conductor_config st'.
    Proof.
      intros Henv Hsub Hhonest Hstar.
      revert st Hsub.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st Hsub Hstate Hpositive.
      {
        exists st.
        split.
        {
          exact Hstate.
        }
        {
          exact Hpositive.
        }
      }
      {
        destruct
          (cadence_timed_step_honest_node_state_positive_from_public_event
             (tr:=full_tr) (net:=net1) (net':=net2)
             (ev:=ev) (v:=v) (st:=st)
             Henv (Hsub ev (or_introl eq_refl)) Hhonest Hstep
             Hstate Hpositive)
          as [st2 [Hstate2 Hpositive2]].
        eapply IH.
        {
          intros ev' Hin.
          apply Hsub.
          right.
          exact Hin.
        }
        {
          exact Hstate2.
        }
        {
          exact Hpositive2.
        }
      }
    Qed.

    Definition acs_conductor_scheduled_slots_positive
        (conductor : AcsConductorStateT) : Prop :=
      forall slot_no,
        In slot_no (acs_scheduled_slots conductor) ->
        0 < slot_no.

    Definition cadence_scheduled_slots_positive
        (st : CadenceLocalStateT) : Prop :=
      acs_conductor_scheduled_slots_positive (cls_conductor st).

    Lemma acs_conductor_add_slot_scheduled_positive
        (added_slot : nat) (slots : list nat) :
      0 < added_slot ->
      (forall slot_no, In slot_no slots -> 0 < slot_no) ->
      forall slot_no,
        In slot_no (acs_conductor_add_slot added_slot slots) ->
        0 < slot_no.
    Proof.
      intros Hadded Hslots slot_no Hin.
      unfold acs_conductor_add_slot in Hin.
      destruct (acs_conductor_member added_slot slots) eqn:_Hmember.
      {
        exact (Hslots slot_no Hin).
      }
      {
        apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        {
          exact (Hslots slot_no Hin).
        }
        {
          simpl in Hin.
          destruct Hin as [Heq | []].
          subst slot_no.
          exact Hadded.
        }
      }
    Qed.

    Lemma acs_conductor_add_slots_scheduled_positive
        (added_slots slots : list nat) :
      (forall slot_no, In slot_no added_slots -> 0 < slot_no) ->
      (forall slot_no, In slot_no slots -> 0 < slot_no) ->
      forall slot_no,
        In slot_no (acs_conductor_add_slots added_slots slots) ->
        0 < slot_no.
    Proof.
      revert slots.
      induction added_slots as [| added rest IH]; intros slots Hadded Hslots.
      {
        exact Hslots.
      }
      {
        simpl.
        eapply IH.
        {
          intros slot_no Hin.
          apply Hadded.
          right.
          exact Hin.
        }
        {
          eapply acs_conductor_add_slot_scheduled_positive.
          {
            apply Hadded.
            left.
            reflexivity.
          }
          {
            exact Hslots.
          }
        }
      }
    Qed.

    Lemma acs_conductor_maybe_propose_scheduled_positive
        (now : LocalTime)
        (conductor conductor' : AcsConductorStateT)
        (outputs : list AcsConductorOutputT) :
      acs_conductor_scheduled_slots_positive conductor ->
      acs_conductor_maybe_propose
        conductor_config now conductor = (outputs, conductor') ->
      acs_conductor_scheduled_slots_positive conductor'.
    Proof.
      intros Hscheduled Hhandle.
      unfold acs_conductor_maybe_propose in Hhandle.
      destruct
        (acs_conductor_ready conductor_config conductor &&
         negb
           (acs_conductor_member
              (S (acs_current_window conductor))
              (acs_proposed_windows conductor)));
        inversion Hhandle; subst; clear Hhandle;
        exact Hscheduled.
    Qed.

    Lemma acs_conductor_maybe_enter_decided_window_scheduled_positive
        (now : LocalTime) (window : nat)
        (pairs : list (Validator * nat))
        (conductor conductor' : AcsConductorStateT)
        (outputs : list AcsConductorOutputT) :
      acs_conductor_scheduled_slots_positive conductor ->
      0 < acs_conductor_decision_first_slot conductor_config pairs ->
      acs_conductor_maybe_enter_decided_window
        conductor_config now window pairs conductor =
        (outputs, conductor') ->
      acs_conductor_scheduled_slots_positive conductor'.
    Proof.
      intros Hscheduled Hfirst Hhandle.
      unfold acs_conductor_maybe_enter_decided_window in Hhandle.
      destruct
        (bool_decide (window = S (acs_current_window conductor)) &&
         acs_conductor_ready conductor_config conductor) eqn:_Hready.
      {
        unfold acs_conductor_enter_window in Hhandle.
        inversion Hhandle; subst; clear Hhandle.
        unfold acs_conductor_scheduled_slots_positive.
        simpl.
        eapply acs_conductor_add_slots_scheduled_positive.
        {
          intros slot_no Hin.
          eapply acs_conductor_window_slots_positive.
          {
            exact Hfirst.
          }
          {
            exact Hin.
          }
        }
        {
          exact Hscheduled.
        }
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        exact Hscheduled.
      }
    Qed.

    Lemma acs_conductor_maybe_enter_pending_scheduled_positive
        (now : LocalTime)
        (conductor conductor' : AcsConductorStateT)
        (outputs : list AcsConductorOutputT) :
      acs_conductor_pending_decisions_positive
        conductor_config conductor ->
      acs_conductor_scheduled_slots_positive conductor ->
      acs_conductor_maybe_enter_pending
        conductor_config now conductor = (outputs, conductor') ->
      acs_conductor_scheduled_slots_positive conductor'.
    Proof.
      intros Hpending Hscheduled Hhandle.
      unfold acs_conductor_maybe_enter_pending in Hhandle.
      destruct
        (acs_conductor_lookup_decision
           (S (acs_current_window conductor))
           (acs_pending_decisions conductor))
        as [pairs |] eqn:Hlookup.
      {
        eapply acs_conductor_maybe_enter_decided_window_scheduled_positive.
        {
          exact Hscheduled.
        }
        {
          exact (Hpending _ _ Hlookup).
        }
        {
          exact Hhandle.
        }
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        exact Hscheduled.
      }
    Qed.

    Lemma acs_conductor_after_completion_scheduled_positive
        (slot_no : nat) (now : LocalTime)
        (conductor conductor' : AcsConductorStateT)
        (outputs : list AcsConductorOutputT) :
      acs_conductor_pending_decisions_positive
        conductor_config conductor ->
      acs_conductor_scheduled_slots_positive conductor ->
      acs_conductor_after_completion
        conductor_config slot_no now conductor =
        (outputs, conductor') ->
      acs_conductor_scheduled_slots_positive conductor'.
    Proof.
      intros Hpending Hscheduled Hhandle.
      unfold acs_conductor_after_completion in Hhandle.
      set
        (marked :=
          {|
            acs_current_window := acs_current_window conductor;
            acs_scheduled_slots := acs_scheduled_slots conductor;
            acs_completed_slots :=
              acs_conductor_add_slot
                slot_no (acs_completed_slots conductor);
            acs_last_slots := acs_last_slots conductor;
            acs_proposed_windows := acs_proposed_windows conductor;
            acs_pending_decisions := acs_pending_decisions conductor;
          |})
        in Hhandle.
      destruct
        (acs_conductor_maybe_propose conductor_config now marked)
        as [proposal_outputs proposed] eqn:Hpropose.
      destruct
        (acs_conductor_maybe_enter_pending conductor_config now proposed)
        as [entry_outputs entered] eqn:Henter.
      inversion Hhandle; subst; clear Hhandle.
      eapply
        (@acs_conductor_maybe_enter_pending_scheduled_positive
           now proposed conductor' entry_outputs).
      {
        assert
          (Hproposed_pending :
             acs_pending_decisions proposed =
             acs_pending_decisions marked).
        {
          unfold acs_conductor_maybe_propose in Hpropose.
          destruct
            (acs_conductor_ready conductor_config marked &&
             negb
               (acs_conductor_member
                  (S (acs_current_window marked))
                  (acs_proposed_windows marked)));
            inversion Hpropose; reflexivity.
        }
        unfold acs_conductor_pending_decisions_positive in *.
        intros window pairs Hlookup.
        rewrite Hproposed_pending in Hlookup.
        subst marked.
        simpl in Hlookup.
        exact (Hpending window pairs Hlookup).
      }
      {
        eapply
          (@acs_conductor_maybe_propose_scheduled_positive
             now marked proposed proposal_outputs).
        {
          subst marked.
          unfold acs_conductor_scheduled_slots_positive in *.
          simpl.
          exact Hscheduled.
        }
        {
          exact Hpropose.
        }
      }
      {
        exact Henter.
      }
    Qed.

    Lemma acs_conductor_after_decision_scheduled_positive
        (window : nat) (pairs : list (Validator * nat))
        (now : LocalTime)
        (conductor conductor' : AcsConductorStateT)
        (outputs : list AcsConductorOutputT) :
      acs_conductor_scheduled_slots_positive conductor ->
      0 < acs_conductor_decision_first_slot conductor_config pairs ->
      acs_conductor_after_decision
        conductor_config window pairs now conductor =
        (outputs, conductor') ->
      acs_conductor_scheduled_slots_positive conductor'.
    Proof.
      intros Hscheduled Hfirst Hhandle.
      unfold acs_conductor_after_decision in Hhandle.
      set
        (recorded :=
          {|
            acs_current_window := acs_current_window conductor;
            acs_scheduled_slots := acs_scheduled_slots conductor;
            acs_completed_slots := acs_completed_slots conductor;
            acs_last_slots := acs_last_slots conductor;
            acs_proposed_windows := acs_proposed_windows conductor;
            acs_pending_decisions :=
              (window, pairs) :: acs_pending_decisions conductor;
          |})
        in Hhandle.
      eapply
        (@acs_conductor_maybe_enter_decided_window_scheduled_positive
           now window pairs recorded conductor' outputs).
      {
        subst recorded.
        unfold acs_conductor_scheduled_slots_positive in *.
        simpl.
        exact Hscheduled.
      }
      {
        exact Hfirst.
      }
      {
        exact Hhandle.
      }
    Qed.

    Lemma cadence_feed_acs_decisions_scheduled_positive
        (now : LocalTime)
        (acs_outputs : list CadenceAcsOutputT)
        (conductor conductor' : AcsConductorStateT)
        (outputs : list CadenceOutputT)
        (timer_commands : list (timer_command CadenceTimerT)) :
      acs_conductor_pending_decisions_positive
        conductor_config conductor ->
      acs_conductor_scheduled_slots_positive conductor ->
      cadence_acs_outputs_positive_first_slots
        conductor_config acs_outputs ->
      cadence_feed_acs_decisions
        conductor_config now acs_outputs conductor =
        (outputs, conductor', timer_commands) ->
      acs_conductor_scheduled_slots_positive conductor'.
    Proof.
      revert conductor outputs conductor' timer_commands.
      induction acs_outputs as [| acs_output rest IH];
        intros conductor outputs conductor' timer_commands
          Hpending Hscheduled Hpositive Hfeed.
      {
        simpl in Hfeed.
        inversion Hfeed; subst; clear Hfeed.
        exact Hscheduled.
      }
      {
        destruct acs_output as [window pairs].
        simpl in Hfeed.
        destruct
          (acs_conductor_after_decision
             conductor_config window pairs now conductor)
          as [conductor_outputs conductor_after_decision]
          eqn:Hdecision.
        destruct
          (@cadence_route_conductor_schedule_outputs
             Validator Payload Root Sig conductor_outputs)
          as [scheduled_outputs scheduled_timers].
        destruct
          (cadence_feed_acs_decisions
             conductor_config now rest conductor_after_decision)
          as [[rest_outputs conductor_after_rest] rest_timers]
          eqn:Hrest.
        inversion Hfeed; subst; clear Hfeed.
        eapply IH.
        {
          eapply acs_conductor_after_decision_pending_positive.
          {
            exact Hpending.
          }
          {
            apply (Hpositive window pairs).
            left.
            reflexivity.
          }
          {
            exact Hdecision.
          }
        }
        {
          eapply acs_conductor_after_decision_scheduled_positive.
          {
            exact Hscheduled.
          }
          {
            apply (Hpositive window pairs).
            left.
            reflexivity.
          }
          {
            exact Hdecision.
          }
        }
        {
          eapply cadence_acs_outputs_positive_first_slots_tail.
          exact Hpositive.
        }
        {
          exact Hrest.
        }
      }
    Qed.

    Lemma cadence_route_conductor_outputs_scheduled_positive_fun
        (now : LocalTime)
        (me : Validator)
        (conductor_outputs : list AcsConductorOutputT)
        (conductor : AcsConductorStateT)
        (acs : CadenceAcsStateT) :
      acs_conductor_pending_decisions_positive
        conductor_config conductor ->
      acs_conductor_scheduled_slots_positive conductor ->
      cadence_acs_state_positive acs ->
      acs_conductor_scheduled_slots_positive
        (cr_conductor
           (@cadence_route_conductor_outputs
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _
              validators conductor_config acs_decision_delay me now
              conductor_outputs conductor acs)).
    Proof.
      intros Hpending Hscheduled Hacs.
      revert conductor acs Hpending Hscheduled Hacs.
      induction conductor_outputs as [| conductor_output rest IH];
        intros conductor acs Hpending Hscheduled Hacs.
      {
        simpl.
        exact Hscheduled.
      }
      {
        destruct conductor_output as [s not_before | window first_slot].
        {
          cbn [cadence_route_conductor_outputs cr_conductor].
          eapply IH; eauto.
        }
        {
          cbn [cadence_route_conductor_outputs cr_conductor].
          destruct
            (cadence_acs_handle_input
               validators me (CAcsInputPropose window first_slot) acs)
            as [[acs_outputs acs'] acs_sent] eqn:Hacs_input.
          destruct
            (cadence_feed_acs_decisions
               conductor_config now acs_outputs conductor)
            as [[decision_outputs conductor'] decision_timers]
            eqn:Hdecisions.
          remember
            (@cadence_route_conductor_outputs
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               rest conductor' acs') as routed_rest eqn:Hrouted_rest.
          destruct routed_rest as
            [rest_outputs rest_conductor rest_acs rest_sent rest_timers].
          specialize
            (IH conductor' acs').
          assert
            (Hpending' :
               acs_conductor_pending_decisions_positive
                 conductor_config conductor').
          {
            eapply cadence_feed_acs_decisions_pending_positive.
            {
              exact Hpending.
            }
            {
              eapply cadence_acs_handle_input_outputs_positive.
              exact Hacs_input.
            }
            {
              exact Hdecisions.
            }
          }
          assert
            (Hscheduled' :
               acs_conductor_scheduled_slots_positive conductor').
          {
            eapply cadence_feed_acs_decisions_scheduled_positive.
            {
              exact Hpending.
            }
            {
              exact Hscheduled.
            }
            {
              eapply cadence_acs_handle_input_outputs_positive.
              exact Hacs_input.
            }
            {
              exact Hdecisions.
            }
          }
          assert (Hacs' : cadence_acs_state_positive acs').
          {
            eapply cadence_acs_handle_input_state_positive.
            {
              exact Hacs.
            }
            {
              exact Hacs_input.
            }
          }
          specialize (IH Hpending' Hscheduled' Hacs').
          rewrite <- Hrouted_rest in IH.
          simpl in IH.
          simpl.
          exact IH.
        }
      }
    Qed.

    Lemma cadence_route_conductor_outputs_scheduled_positive
        (now : LocalTime)
        (me : Validator)
        (conductor_outputs : list AcsConductorOutputT)
        (conductor : AcsConductorStateT)
        (acs : CadenceAcsStateT)
        (routed : CadenceRoutingState) :
      acs_conductor_pending_decisions_positive
        conductor_config conductor ->
      acs_conductor_scheduled_slots_positive conductor ->
      cadence_acs_state_positive acs ->
      @cadence_route_conductor_outputs
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators conductor_config acs_decision_delay me now
        conductor_outputs conductor acs = routed ->
      acs_conductor_scheduled_slots_positive (cr_conductor routed).
    Proof.
      intros Hpending Hscheduled Hacs Hroute.
      rewrite <- Hroute.
      eapply cadence_route_conductor_outputs_scheduled_positive_fun;
        eauto.
    Qed.

    Lemma cadence_feed_chorus_completions_scheduled_positive
        (now : LocalTime)
        (me : Validator)
        (mcp_outputs : list McpOutputT)
        (conductor : AcsConductorStateT)
        (acs : CadenceAcsStateT)
        (routed : CadenceRoutingState) :
      acs_conductor_pending_decisions_positive
        conductor_config conductor ->
      acs_conductor_scheduled_slots_positive conductor ->
      cadence_acs_state_positive acs ->
      @cadence_feed_chorus_completions
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators conductor_config acs_decision_delay me now
        mcp_outputs conductor acs = routed ->
      acs_conductor_scheduled_slots_positive (cr_conductor routed).
    Proof.
      revert conductor acs routed.
      induction mcp_outputs as [| mcp_output rest IH];
        intros conductor acs routed Hpending Hscheduled Hacs Hroute.
      {
        simpl in Hroute.
        subst routed.
        exact Hscheduled.
      }
      destruct mcp_output as
        [finalized_vector
        | current_log
        | speculative_vector
        | opened_slot
        | completed_slot
        | mvba_slot mvba_block].
      all:
        simpl in Hroute.
      all:
        try (eapply IH; eauto; fail).
      {
        pose proof Hroute as Hroute_result.
        destruct
          (acs_conductor_handle_input
             conductor_config (AcsCInputCompleted completed_slot now)
             conductor)
          as [conductor_outputs conductor'] eqn:Hconductor.
        change
          (acs_conductor_after_completion
             conductor_config completed_slot now conductor =
           (conductor_outputs, conductor'))
          in Hconductor.
        remember
          (@cadence_route_conductor_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay me now
             conductor_outputs conductor' acs) as routed_conductor
          eqn:Hrouted_conductor.
        remember
          (@cadence_feed_chorus_completions
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay me now
             rest (cr_conductor routed_conductor)
             (cr_acs routed_conductor)) as routed_rest
          eqn:Hrouted_rest.
        inversion Hroute_result; subst routed; clear Hroute_result.
        rewrite Hconductor.
        rewrite <- Hrouted_conductor.
        rewrite <- Hrouted_rest.
        simpl.
        assert
          (Hconductor_pending :
             acs_conductor_pending_decisions_positive
               conductor_config conductor').
        {
          eapply
            (@acs_conductor_after_completion_pending_positive
               Validator conductor_config completed_slot now conductor
               conductor_outputs conductor').
          {
            exact Hpending.
          }
          {
            exact Hconductor.
          }
        }
        assert
          (Hconductor_scheduled :
             acs_conductor_scheduled_slots_positive conductor').
        {
          eapply acs_conductor_after_completion_scheduled_positive.
          {
            exact Hpending.
          }
          {
            exact Hscheduled.
          }
          {
            exact Hconductor.
          }
        }
        eapply IH.
        {
          pose proof
            (@cadence_route_conductor_outputs_state_positive
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ validators conductor_config
               acs_decision_delay me now conductor_outputs conductor'
                 acs routed_conductor)
            as Hroute_positive.
          destruct
            (Hroute_positive
                 Hconductor_pending
                 Hacs (eq_sym Hrouted_conductor))
            as [Hrouted_pending _Hrouted_acs].
          exact Hrouted_pending.
        }
        {
          eapply cadence_route_conductor_outputs_scheduled_positive.
          {
            exact Hconductor_pending.
          }
          {
            exact Hconductor_scheduled.
          }
          {
            exact Hacs.
          }
          {
            symmetry.
            exact Hrouted_conductor.
          }
        }
        {
          pose proof
            (@cadence_route_conductor_outputs_state_positive
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ validators conductor_config
               acs_decision_delay me now conductor_outputs conductor'
                 acs routed_conductor)
            as Hroute_positive.
          destruct
            (Hroute_positive
                 Hconductor_pending
                 Hacs (eq_sym Hrouted_conductor))
            as [_Hrouted_pending Hrouted_acs].
          exact Hrouted_acs.
        }
        {
          symmetry.
          exact Hrouted_rest.
        }
      }
    Qed.

    Lemma cadence_finish_chorus_step_scheduled_positive
        (now : LocalTime)
        (me : Validator)
        (mcp_outputs : list McpOutputT)
        (chorus : McpLocalStateT)
        (conductor : AcsConductorStateT)
        (acs : CadenceAcsStateT)
        (outputs : list CadenceOutputT)
        (st' : CadenceLocalStateT)
        (sent : list (Validator * CadenceMessageT))
        (timer_commands : list (timer_command CadenceTimerT)) :
      acs_conductor_pending_decisions_positive
        conductor_config conductor ->
      acs_conductor_scheduled_slots_positive conductor ->
      cadence_acs_state_positive acs ->
      @cadence_finish_chorus_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators conductor_config acs_decision_delay me now
        mcp_outputs chorus conductor acs =
        (outputs, st', sent, timer_commands) ->
      cadence_scheduled_slots_positive st'.
    Proof.
      intros Hpending Hscheduled Hacs Hfinish.
      unfold cadence_finish_chorus_step in Hfinish.
      destruct
        (@cadence_feed_chorus_completions
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs conductor acs)
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers] eqn:Hrouted.
      inversion Hfinish; subst; clear Hfinish.
      unfold cadence_scheduled_slots_positive.
      simpl.
      change routed_conductor with
        (cr_conductor
           {|
             cr_outputs := routed_outputs;
             cr_conductor := routed_conductor;
             cr_acs := routed_acs;
             cr_sent := sent;
             cr_timer_commands := timer_commands;
           |}).
      eapply
        (@cadence_feed_chorus_completions_scheduled_positive
           now me mcp_outputs conductor acs
           {|
             cr_outputs := routed_outputs;
             cr_conductor := routed_conductor;
             cr_acs := routed_acs;
             cr_sent := sent;
             cr_timer_commands := timer_commands;
           |}).
      {
        exact Hpending.
      }
      {
        exact Hscheduled.
      }
      {
        exact Hacs.
      }
      {
        exact Hrouted.
      }
    Qed.

    Lemma cadence_finish_acs_step_scheduled_positive
        (now : LocalTime)
        (acs_outputs : list CadenceAcsOutputT)
        (chorus : McpLocalStateT)
        (conductor : AcsConductorStateT)
        (acs : CadenceAcsStateT)
        (outputs : list CadenceOutputT)
        (st' : CadenceLocalStateT)
        (timer_commands : list (timer_command CadenceTimerT)) :
      acs_conductor_pending_decisions_positive
        conductor_config conductor ->
      acs_conductor_scheduled_slots_positive conductor ->
      cadence_acs_outputs_positive_first_slots
        conductor_config acs_outputs ->
      cadence_finish_acs_step
        conductor_config now acs_outputs chorus conductor acs =
        (outputs, st', timer_commands) ->
      cadence_scheduled_slots_positive st'.
    Proof.
      intros Hpending Hscheduled Hpositive Hfinish.
      unfold cadence_finish_acs_step in Hfinish.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs conductor)
        as [[decision_outputs conductor'] decision_timers] eqn:Hfeed.
      inversion Hfinish; subst; clear Hfinish.
      unfold cadence_scheduled_slots_positive.
      simpl.
      eapply cadence_feed_acs_decisions_scheduled_positive.
      {
        exact Hpending.
      }
      {
        exact Hscheduled.
      }
      {
        exact Hpositive.
      }
      {
        exact Hfeed.
      }
    Qed.

    Lemma cadence_honest_net_handler_scheduled_positive
        (now : LocalTime) (me src : Validator)
        (msg : CadenceMessageT)
        (st st' : CadenceLocalStateT)
        (outputs : list CadenceOutputT)
        (sent : list (Validator * CadenceMessageT)) :
      cadence_local_state_positive conductor_config st ->
      cadence_scheduled_slots_positive st ->
      @cadence_honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _
        validators network_delta
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries
        valid_chunk_message valid_vote_message valid_fast_metablock
        valid_commit_vote valid_fast_commit_certificate
        valid_fallback_vote valid_mvba_input valid_mvba_certificate
        try_fast_metablock try_fast_commit_certificate
        try_fallback_metablock
        conductor_config acs_decision_delay
        now me src msg st = (outputs, st', sent) ->
      cadence_scheduled_slots_positive st'.
    Proof.
      intros [Hpending Hacs] Hscheduled Hhandler.
      destruct msg as [chorus_msg | acs_msg].
      {
        unfold cadence_honest_net_handler, cadence_honest_net_handler_full
          in Hhandler.
        cadence_destruct_active_transfer Hhandler.
        {
            destruct
              (honest_net_handler
                 validators network_delta
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share recover_proposals fallback_decoded_root
                 sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
                 valid_fallback_vote valid_mvba_input valid_mvba_certificate
                 try_fast_metablock try_fast_commit_certificate
                 try_fallback_metablock
                 now me src chorus_msg (cls_chorus st))
            as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
          destruct
            (@cadence_finish_chorus_step
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               mcp_outputs chorus' (cls_conductor st) (cls_acs st))
            as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_finish_chorus_step_scheduled_positive;
            eauto.
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          exact Hscheduled.
        }
      }
      {
        unfold cadence_honest_net_handler, cadence_honest_net_handler_full
          in Hhandler.
        destruct
            (cadence_acs_handle_message
               validators me src acs_msg (cls_acs st))
            as [[acs_outputs acs'] acs_sent]
            eqn:Hacs_msg.
        destruct
            (cadence_finish_acs_step
               conductor_config now acs_outputs
               (cls_chorus st) (cls_conductor st) acs')
          as [[outputs0 st0] timer_commands0] eqn:Hfinish.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_finish_acs_step_scheduled_positive.
        {
          exact Hpending.
        }
        {
          exact Hscheduled.
        }
        {
          eapply cadence_acs_handle_message_outputs_positive.
          exact Hacs_msg.
        }
        {
          exact Hfinish.
        }
      }
    Qed.

    Lemma cadence_honest_input_handler_scheduled_positive
        (me : Validator)
        (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
        (st st' : CadenceLocalStateT)
        (outputs : list CadenceOutputT)
        (sent : list (Validator * CadenceMessageT)) :
      cadence_local_state_positive conductor_config st ->
      cadence_scheduled_slots_positive st ->
      @cadence_honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators recover_proposals valid_mvba_input
        valid_mvba_certificate conductor_config acs_decision_delay
        me inp st = (outputs, st', sent) ->
      cadence_scheduled_slots_positive st'.
    Proof.
      intros [Hpending Hacs] Hscheduled Hhandler.
      destruct inp as [proposal | now s mb cert].
      {
        cbn [cadence_honest_input_handler] in Hhandler.
        destruct
          (honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate me
             (MInputProposal proposal) (cls_chorus st))
          as [[mcp_outputs chorus'] mcp_sent] eqn:_Hmcp.
        inversion Hhandler; subst; clear Hhandler.
        exact Hscheduled.
      }
      {
        cbn [cadence_honest_input_handler] in Hhandler.
        destruct
          (honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate me
             (MInputMvbaDecision s mb cert) (cls_chorus st))
          as [[mcp_outputs chorus'] mcp_sent] eqn:_Hmcp.
        destruct
          (@cadence_finish_chorus_step
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay me now
             mcp_outputs chorus' (cls_conductor st) (cls_acs st))
          as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_finish_chorus_step_scheduled_positive;
          eauto.
      }
    Qed.

    Lemma cadence_route_conductor_schedule_open_map_scheduled_positive
        (now : LocalTime)
        (me : Validator)
        (slot_nos : list nat)
        (conductor : AcsConductorStateT)
        (acs : CadenceAcsStateT) :
      acs_conductor_scheduled_slots_positive conductor ->
      acs_conductor_scheduled_slots_positive
        (cr_conductor
           (@cadence_route_conductor_outputs
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _
              validators conductor_config acs_decision_delay me now
              (List.map
                 (acs_conductor_schedule_open_output conductor_config now)
                 slot_nos)
              conductor acs)).
    Proof.
      intros Hscheduled.
      induction slot_nos as [| slot_no rest IH].
      {
        simpl.
        exact Hscheduled.
      }
      {
        cbn [List.map acs_conductor_schedule_open_output
             cadence_route_conductor_outputs cr_conductor].
        exact IH.
      }
    Qed.

    Lemma cadence_honest_startup_handler_scheduled_positive
        (me : Validator)
        (st st' : CadenceLocalStateT)
        (outputs : list CadenceOutputT)
        (sent : list (Validator * CadenceMessageT))
        (timer_commands : list (timer_command CadenceTimerT)) :
      @cadence_honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators conductor_config acs_decision_delay me st =
        (outputs, st', sent, timer_commands) ->
      cadence_scheduled_slots_positive st'.
    Proof.
      intros Hhandler.
      unfold cadence_honest_startup_handler in Hhandler.
      unfold acs_conductor_startup in Hhandler.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me 0
           (List.map
              (acs_conductor_schedule_open_output conductor_config 0)
              (acs_conductor_initial_window_slots conductor_config))
           {|
             acs_current_window := 1;
             acs_scheduled_slots :=
               acs_conductor_initial_window_slots conductor_config;
             acs_completed_slots := [];
             acs_last_slots :=
               [(1, acs_conductor_window_size conductor_config)];
             acs_proposed_windows := [];
             acs_pending_decisions := [];
           |}
           (cls_acs st)) as routed eqn:Hrouted.
      destruct routed as
        [routed_outputs routed_conductor routed_acs routed_sent
         routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_scheduled_slots_positive.
      simpl.
      change routed_conductor with
        (cr_conductor
           {|
             cr_outputs := outputs;
             cr_conductor := routed_conductor;
             cr_acs := routed_acs;
             cr_sent := sent;
             cr_timer_commands := timer_commands;
           |}).
      rewrite Hrouted.
      eapply cadence_route_conductor_schedule_open_map_scheduled_positive.
      {
        intros slot_no Hin.
        unfold acs_conductor_initial_window_slots in Hin.
        simpl in Hin.
        eapply (acs_conductor_window_slots_positive
                  (first:=1) conductor_config slot_no).
        {
          lia.
        }
        {
          exact Hin.
        }
      }
    Qed.

    Lemma cadence_honest_timer_handler_scheduled_positive
        (now : LocalTime) (me : Validator)
        (tm : CadenceTimerT)
        (st st' : CadenceLocalStateT)
        (outputs : list CadenceOutputT)
        (sent : list (Validator * CadenceMessageT))
        (timer_commands : list (timer_command CadenceTimerT)) :
      cadence_local_state_positive conductor_config st ->
      cadence_scheduled_slots_positive st ->
      (forall window pairs,
        In (COutputAcs (CAcsOutputDecided window pairs)) outputs ->
        0 < acs_conductor_decision_first_slot conductor_config pairs) ->
      @cadence_honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
        valid_fast_metablock
        valid_mvba_input
        try_fallback_metablock
        conductor_config acs_decision_delay
        now me tm st = (outputs, st', sent, timer_commands) ->
      cadence_scheduled_slots_positive st'.
    Proof.
      intros [Hpending Hacs] Hscheduled Houtputs_positive Hhandler.
      destruct tm as [chorus_timer | open_slot | window].
      {
        cbn [cadence_honest_timer_handler] in Hhandler.
        destruct
          (honest_timer_handler
             validators network_delta phase_gap
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock valid_mvba_input
             try_fallback_metablock
             now me chorus_timer (cls_chorus st))
          as [[[mcp_outputs chorus'] mcp_sent] mcp_timers].
        destruct
          (@cadence_finish_chorus_step
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay me now
             mcp_outputs chorus' (cls_conductor st) (cls_acs st))
          as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_finish_chorus_step_scheduled_positive;
          eauto.
      }
      {
        cbn [cadence_honest_timer_handler] in Hhandler.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me (slot_number open_slot)
             (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
          as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
        destruct
          (@cadence_finish_chorus_step
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay me now
             mcp_outputs chorus' (cls_conductor st) (cls_acs st))
          as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_finish_chorus_step_scheduled_positive;
          eauto.
      }
      {
        cbn [cadence_honest_timer_handler] in Hhandler.
        destruct
          (@cadence_acs_handle_decide_timer
             Validator validators window (cls_acs st))
          as [acs_outputs acs'] eqn:Hacs_timer.
        destruct
          (cadence_finish_acs_step
             conductor_config now acs_outputs
             (cls_chorus st) (cls_conductor st) acs')
          as [[outputs0 st0] timer_commands0] eqn:Hfinish.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_finish_acs_step_scheduled_positive.
        {
          exact Hpending.
        }
        {
          exact Hscheduled.
        }
        {
          intros decision_window pairs Hin.
          eapply Houtputs_positive.
          eapply cadence_finish_acs_step_preserves_acs_output.
          {
            exact Hin.
          }
          {
            exact Hfinish.
          }
        }
        {
          exact Hfinish.
        }
      }
    Qed.

    Lemma cadence_timed_step_honest_scheduled_positive_from_public_event
        (tr : list CadenceEventT)
        (net net' : CadenceNetworkT)
        (ev : CadenceEventT)
        (v : Validator)
        (st : CadenceLocalStateT) :
      CadenceSafetyPublicEnvironment tr ->
      In ev tr ->
      @cadence_honest_node Validator node_is_honest v ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_local_state_positive conductor_config st ->
      cadence_scheduled_slots_positive st ->
      exists st' : CadenceLocalStateT,
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_scheduled_slots_positive st'.
    Proof.
      intros Henv Hin_ev Hhonest Hstep Hstate Hpositive Hscheduled.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        destruct net0 as
          [net_time net_state net_packets net_timers net_started net_next_id];
        simpl in *.
      {
        destruct (decide (v = tp_dst p)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          simpl in Hhandler.
          destruct
            (@cadence_honest_net_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _ _ _
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input valid_mvba_certificate
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               conductor_config acs_decision_delay
               (local_time (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st)
            as [[outputs_h st_h] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply cadence_honest_net_handler_scheduled_positive.
            {
              exact Hpositive.
            }
            {
              exact Hscheduled.
            }
            {
              exact Hhonest_handler.
            }
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split.
          {
            exact Hstate.
          }
          {
            exact Hscheduled.
          }
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          simpl in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outputs_h st_h] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply cadence_honest_input_handler_scheduled_positive.
            {
              exact Hpositive.
            }
            {
              exact Hscheduled.
            }
            {
              exact Hhonest_handler.
            }
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split.
          {
            exact Hstate.
          }
          {
            exact Hscheduled.
          }
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          simpl in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outputs_h st_h] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply cadence_honest_input_handler_scheduled_positive.
            {
              exact Hpositive.
            }
            {
              exact Hscheduled.
            }
            {
              exact Hhonest_handler.
            }
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split.
          {
            exact Hstate.
          }
          {
            exact Hscheduled.
          }
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          simpl in Hhandler.
          inversion Hhandler; subst; clear Hhandler.
          eexists.
          split.
          {
            reflexivity.
          }
          {
            eapply cadence_honest_startup_handler_scheduled_positive.
            {
              reflexivity.
            }
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split.
          {
            exact Hstate.
          }
          {
            exact Hscheduled.
          }
        }
      }
      {
        destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          simpl in Hhandler.
          destruct
            (@cadence_honest_timer_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators network_delta phase_gap clock_epsilon
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot
               valid_fast_metablock
               valid_mvba_input
               try_fallback_metablock
               conductor_config acs_decision_delay
               (local_time (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) st)
            as [[[outputs_h st_h] sent_h] timers_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply cadence_honest_timer_handler_scheduled_positive.
            {
              exact Hpositive.
            }
            {
              exact Hscheduled.
            }
            {
              intros window pairs Hout.
              eapply (cadence_public_safety_acs_decisions_positive Henv).
              {
                exact Hhonest.
              }
              {
                exact Hin_ev.
              }
              {
                unfold event_outputs.
                simpl.
                split.
                {
                  reflexivity.
                }
                {
                  exact Hout.
                }
              }
            }
            {
              exact Hhonest_handler.
            }
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split.
          {
            exact Hstate.
          }
          {
            exact Hscheduled.
          }
        }
      }
      {
        exists st.
        split.
        {
          exact Hstate.
        }
        {
          exact Hscheduled.
        }
      }
      {
        exists st.
        split.
        {
          exact Hstate.
        }
        {
          exact Hscheduled.
        }
      }
    Qed.

    Lemma cadence_timed_step_star_honest_scheduled_positive_from_public_trace
        (tr full_tr : list CadenceEventT)
        (net net' : CadenceNetworkT)
        (v : Validator)
        (st : CadenceLocalStateT) :
      CadenceSafetyPublicEnvironment full_tr ->
      (forall ev, In ev tr -> In ev full_tr) ->
      @cadence_honest_node Validator node_is_honest v ->
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_local_state_positive conductor_config st ->
      cadence_scheduled_slots_positive st ->
      exists st' : CadenceLocalStateT,
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_local_state_positive conductor_config st' /\
        cadence_scheduled_slots_positive st'.
    Proof.
      intros Henv Hsub Hhonest Hstar.
      revert st Hsub.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st Hsub Hstate Hpositive Hscheduled.
      {
        exists st.
        split.
        {
          exact Hstate.
        }
        split.
        {
          exact Hpositive.
        }
        {
          exact Hscheduled.
        }
      }
      {
        destruct
          (cadence_timed_step_honest_node_state_positive_from_public_event
             (tr:=full_tr) (net:=net1) (net':=net2)
             (ev:=ev) (v:=v) (st:=st)
             Henv (Hsub ev (or_introl eq_refl)) Hhonest Hstep
             Hstate Hpositive)
          as [st2 [Hstate2 Hpositive2]].
        destruct
          (cadence_timed_step_honest_scheduled_positive_from_public_event
             (tr:=full_tr) (net:=net1) (net':=net2)
             (ev:=ev) (v:=v) (st:=st)
             Henv (Hsub ev (or_introl eq_refl)) Hhonest Hstep
             Hstate Hpositive Hscheduled)
          as [st2' [Hstate2' Hscheduled2']].
        rewrite Hstate2 in Hstate2'.
        inversion Hstate2'; subst st2'.
        eapply IH.
        {
          intros ev' Hin.
          apply Hsub.
          right.
          exact Hin.
        }
        {
          exact Hstate2.
        }
        {
          exact Hpositive2.
        }
        {
          exact Hscheduled2'.
        }
      }
    Qed.

    Lemma cadence_prefix_events_in_full
        (pre post : list CadenceEventT) (ev0 ev : CadenceEventT) :
      In ev pre ->
      In ev (pre ++ ev0 :: post).
    Proof.
      intros Hin.
      apply in_or_app.
      left.
      exact Hin.
    Qed.

    Theorem cadence_scheduled_open_timer_in_schedule_public
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (ev_sched : CadenceEventT)
        (v : Validator) (opened : SlotT) (deadline : LocalTime) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      node_is_honest v = true ->
      In ev_sched tr ->
      @event_schedules_timer
        CadenceTimedParamsT v deadline (CTimerOpenSlot opened) ev_sched ->
      slot_in_schedule (acs_slot_at conductor_config) opened.
    Proof.
      intros Hexec Henv Hhonest Hin_sched Hscheduled.
      unfold initialized_timed_execution in Hexec.
      destruct
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev_sched
           Hexec Hin_sched)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinitial_positive :
          cadence_local_state_positive conductor_config
            (@cadence_initial_local_state
               Validator Payload Root Chunk MerkleProof Share Sig)).
      {
        unfold cadence_local_state_positive.
        split.
        {
          apply acs_conductor_pending_decisions_empty_positive.
          reflexivity.
        }
        {
          intros window instance Hin.
          simpl in Hin.
          contradiction.
        }
      }
      destruct
        (cadence_timed_step_star_honest_node_state_positive_from_public_trace
           (tr:=pre) (full_tr:=tr)
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (v:=v)
           (st:=@cadence_initial_local_state
                 Validator Payload Root Chunk MerkleProof Share Sig)
           Henv
           (fun ev Hin =>
              let Hfull := cadence_prefix_events_in_full pre post ev_sched ev Hin in
              eq_rect _ (fun tr0 => In ev tr0) Hfull _ (eq_sym Htr))
           Hhonest Hprefix Hinit_state Hinitial_positive)
        as [st_before [Hstate_before Hpositive_before]].
      eapply cadence_timed_step_honest_open_timer_schedule_canonical_public.
      {
        exact
          (cadence_public_slot_schedule_config_wf
             (cadence_public_safety_slot_schedule Henv)).
      }
      {
        intros window pairs Hout.
        eapply (cadence_public_safety_acs_decisions_positive Henv).
        {
          exact Hhonest.
        }
        {
          exact Hin_sched.
        }
        {
          exact Hout.
        }
      }
      {
        exact Hpositive_before.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hscheduled.
      }
    Qed.

    Lemma cadence_public_opened_slot_number_positive
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (t : GlobalTime) (slot_no : nat) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      @cadence_honest_node Validator node_is_honest v ->
      cadence_slot_number_opened_by_time tr t v slot_no ->
      0 < slot_no.
    Proof.
      intros Hexec Henv Hhonest Hopened.
      pose proof Hhonest as Hhonest_bool.
      unfold cadence_honest_node in Hhonest_bool.
      destruct Hopened as [opened [Hopened_slot_no Hopened_by_time]].
      destruct Hopened_by_time as [ev [Hin [Htime Hout]]].
      unfold initialized_timed_execution in Hexec.
      destruct
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest_bool.
        reflexivity.
      }
      assert
        (Hinitial_positive :
          cadence_local_state_positive conductor_config
            (@cadence_initial_local_state
               Validator Payload Root Chunk MerkleProof Share Sig)).
      {
        unfold cadence_local_state_positive.
        split.
        {
          apply acs_conductor_pending_decisions_empty_positive.
          reflexivity.
        }
        {
          intros window instance Hin_instance.
          simpl in Hin_instance.
          contradiction.
        }
      }
      assert
        (Hinitial_scheduled :
          cadence_scheduled_slots_positive
            (@cadence_initial_local_state
               Validator Payload Root Chunk MerkleProof Share Sig)).
      {
        unfold cadence_scheduled_slots_positive.
        unfold acs_conductor_scheduled_slots_positive.
        intros scheduled_slot Hin_scheduled.
        simpl in Hin_scheduled.
        contradiction.
      }
      destruct
        (cadence_timed_step_star_honest_scheduled_positive_from_public_trace
           (tr:=pre) (full_tr:=tr)
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (v:=v)
           (st:=@cadence_initial_local_state
                 Validator Payload Root Chunk MerkleProof Share Sig)
           Henv
           (fun ev' Hin' =>
              let Hfull := cadence_prefix_events_in_full pre post ev ev' Hin' in
              eq_rect _ (fun tr0 => In ev' tr0) Hfull _ (eq_sym Htr))
           Hhonest Hprefix Hinit_state Hinitial_positive Hinitial_scheduled)
        as [st_before
          [Hstate_before [_Hpositive_before Hscheduled_before]]].
      change
        (@event_outputs
           CadenceTimedParamsT v
           (COutputChorus (MOutputOpened opened)) ev) in Hout.
      assert
        (Hin_schedule :
          slot_in_schedule (acs_slot_at conductor_config) opened).
      {
        eapply cadence_timed_step_honest_opened_output_in_schedule.
        {
          exact
            (cadence_public_slot_schedule_config_wf
               (cadence_public_safety_slot_schedule Henv)).
        }
        {
          exact Hscheduled_before.
        }
        {
          exact Hstep.
        }
        {
          exact Hstate_before.
        }
        {
          exact Hout.
        }
      }
      unfold slot_in_schedule in Hin_schedule.
      destruct Hin_schedule as [Hpositive _Hcanonical].
      rewrite <- Hopened_slot_no.
      exact Hpositive.
    Qed.

    Lemma cadence_public_opened_observation_timer_source
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (t : GlobalTime) (slot_no : nat) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      @cadence_honest_node Validator node_is_honest v ->
      cadence_slot_number_opened_by_time tr t v slot_no ->
      exists opened ev fired,
        slot_number opened = slot_no /\
        In ev tr /\
        te_time ev <= t /\
        @event_outputs
          CadenceTimedParamsT v (COutputChorus (MOutputOpened opened)) ev /\
        cadence_open_slot_timer_event v fired ev /\
        slot_no <= slot_number fired.
    Proof.
      intros Hexec Henv Hhonest Hopened.
      pose proof Hhonest as Hhonest_bool.
      unfold cadence_honest_node in Hhonest_bool.
      destruct Hopened as [opened [Hopened_slot_no Hopened_by_time]].
      destruct Hopened_by_time as [ev [Hin [Htime Hout]]].
      unfold initialized_timed_execution in Hexec.
      destruct
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest_bool.
        reflexivity.
      }
      assert
        (Hinitial_positive :
          cadence_local_state_positive conductor_config
            (@cadence_initial_local_state
               Validator Payload Root Chunk MerkleProof Share Sig)).
      {
        unfold cadence_local_state_positive.
        split.
        {
          apply acs_conductor_pending_decisions_empty_positive.
          reflexivity.
        }
        {
          intros window instance Hin_instance.
          simpl in Hin_instance.
          contradiction.
        }
      }
      assert
        (Hinitial_scheduled :
          cadence_scheduled_slots_positive
            (@cadence_initial_local_state
               Validator Payload Root Chunk MerkleProof Share Sig)).
      {
        unfold cadence_scheduled_slots_positive.
        unfold acs_conductor_scheduled_slots_positive.
        intros scheduled_slot Hin_scheduled.
        simpl in Hin_scheduled.
        contradiction.
      }
      destruct
        (cadence_timed_step_star_honest_scheduled_positive_from_public_trace
           (tr:=pre) (full_tr:=tr)
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (v:=v)
           (st:=@cadence_initial_local_state
                 Validator Payload Root Chunk MerkleProof Share Sig)
           Henv
           (fun ev' Hin' =>
              let Hfull := cadence_prefix_events_in_full pre post ev ev' Hin' in
              eq_rect _ (fun tr0 => In ev' tr0) Hfull _ (eq_sym Htr))
           Hhonest Hprefix Hinit_state Hinitial_positive Hinitial_scheduled)
        as [st_before
          [Hstate_before [_Hpositive_before Hscheduled_before]]].
      change
        (@event_outputs
           CadenceTimedParamsT v
           (COutputChorus (MOutputOpened opened)) ev) in Hout.
      assert
        (Hnumbers :
          forall scheduled_slot_no,
            In scheduled_slot_no
              (acs_scheduled_slots (cls_conductor st_before)) ->
            slot_number (acs_slot_at conductor_config scheduled_slot_no) =
            scheduled_slot_no).
      {
        intros scheduled_slot_no Hin_scheduled.
        pose proof
          (Hscheduled_before scheduled_slot_no Hin_scheduled)
          as Hpositive.
        destruct
          (cadence_public_slot_schedule_wf
             (cadence_public_safety_slot_schedule Henv))
          as [Hslot_numbers _].
        exact (Hslot_numbers scheduled_slot_no Hpositive).
      }
      destruct
        (cadence_timed_step_honest_opened_output_le_timer_target
           (net:=net_before) (net':=net_after) (ev:=ev)
           v (st:=st_before) opened
           Hnumbers Hstep Hstate_before Hout)
        as [fired [Htimer_event Hopened_le_fired]].
      exists opened, ev, fired.
      repeat split.
      {
        exact Hopened_slot_no.
      }
      {
        exact Hin.
      }
      {
        exact Htime.
      }
      {
        exact Hout.
      }
      {
        exact Htimer_event.
      }
      {
        rewrite <- Hopened_slot_no.
        exact Hopened_le_fired.
      }
    Qed.

    Lemma cadence_public_skipped_observation_timer_source
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (t : GlobalTime) (slot_no : nat) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      @cadence_honest_node Validator node_is_honest v ->
      cadence_slot_skipped_by_time tr t v slot_no ->
      exists higher ev fired,
        slot_no < slot_number higher /\
        In ev tr /\
        te_time ev <= t /\
        @event_outputs
          CadenceTimedParamsT v (COutputChorus (MOutputOpened higher)) ev /\
        cadence_open_slot_timer_event v fired ev /\
        slot_number higher <= slot_number fired.
    Proof.
      intros Hexec Henv Hhonest Hskipped.
      pose proof Hhonest as Hhonest_bool.
      unfold cadence_honest_node in Hhonest_bool.
      destruct Hskipped as [higher [ev
        [Hlt [Hin [Htime [Hout _Hnot_prior]]]]]].
      unfold initialized_timed_execution in Hexec.
      destruct
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep _Hsuffix]]]]]]].
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest_bool.
        reflexivity.
      }
      assert
        (Hinitial_positive :
          cadence_local_state_positive conductor_config
            (@cadence_initial_local_state
               Validator Payload Root Chunk MerkleProof Share Sig)).
      {
        unfold cadence_local_state_positive.
        split.
        {
          apply acs_conductor_pending_decisions_empty_positive.
          reflexivity.
        }
        {
          intros window instance Hin_instance.
          simpl in Hin_instance.
          contradiction.
        }
      }
      assert
        (Hinitial_scheduled :
          cadence_scheduled_slots_positive
            (@cadence_initial_local_state
               Validator Payload Root Chunk MerkleProof Share Sig)).
      {
        unfold cadence_scheduled_slots_positive.
        unfold acs_conductor_scheduled_slots_positive.
        intros scheduled_slot Hin_scheduled.
        simpl in Hin_scheduled.
        contradiction.
      }
      destruct
        (cadence_timed_step_star_honest_scheduled_positive_from_public_trace
           (tr:=pre) (full_tr:=tr)
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (v:=v)
           (st:=@cadence_initial_local_state
                 Validator Payload Root Chunk MerkleProof Share Sig)
           Henv
           (fun ev' Hin' =>
              let Hfull := cadence_prefix_events_in_full pre post ev ev' Hin' in
              eq_rect _ (fun tr0 => In ev' tr0) Hfull _ (eq_sym Htr))
           Hhonest Hprefix Hinit_state Hinitial_positive Hinitial_scheduled)
        as [st_before
          [Hstate_before [_Hpositive_before Hscheduled_before]]].
      change
        (@event_outputs
           CadenceTimedParamsT v
           (COutputChorus (MOutputOpened higher)) ev) in Hout.
      assert
        (Hnumbers :
          forall scheduled_slot_no,
            In scheduled_slot_no
              (acs_scheduled_slots (cls_conductor st_before)) ->
            slot_number (acs_slot_at conductor_config scheduled_slot_no) =
            scheduled_slot_no).
      {
        intros scheduled_slot_no Hin_scheduled.
        pose proof
          (Hscheduled_before scheduled_slot_no Hin_scheduled)
          as Hpositive.
        destruct
          (cadence_public_slot_schedule_wf
             (cadence_public_safety_slot_schedule Henv))
          as [Hslot_numbers _].
        exact (Hslot_numbers scheduled_slot_no Hpositive).
      }
      destruct
        (cadence_timed_step_honest_opened_output_le_timer_target
           (net:=net_before) (net':=net_after) (ev:=ev)
           v (st:=st_before) higher
           Hnumbers Hstep Hstate_before Hout)
        as [fired [Htimer_event Hopened_le_fired]].
      exists higher, ev, fired.
      repeat split.
      {
        exact Hlt.
      }
      {
        exact Hin.
      }
      {
        exact Htime.
      }
      {
        exact Hout.
      }
      {
        exact Htimer_event.
      }
      {
        exact Hopened_le_fired.
      }
    Qed.

    Lemma cadence_public_opened_observation_schedule_source
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (t : GlobalTime) (slot_no : nat) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      @cadence_honest_node Validator node_is_honest v ->
      cadence_slot_number_opened_by_time tr t v slot_no ->
      exists opened ev_fire fired deadline ev_sched,
        slot_number opened = slot_no /\
        In ev_fire tr /\
        te_time ev_fire <= t /\
        @event_outputs
          CadenceTimedParamsT v (COutputChorus (MOutputOpened opened))
          ev_fire /\
        cadence_open_slot_timer_event v fired ev_fire /\
        slot_no <= slot_number fired /\
        In ev_sched tr /\
        @event_schedules_timer
          CadenceTimedParamsT v deadline (CTimerOpenSlot fired) ev_sched /\
        @event_outputs
          CadenceTimedParamsT v
          (COutputConductor (AcsCOutputScheduleOpen fired deadline))
          ev_sched /\
        te_time ev_sched < te_time ev_fire.
    Proof.
      intros Hexec Henv Hhonest Hopened.
      pose proof Hhonest as Hhonest_bool.
      unfold cadence_honest_node in Hhonest_bool.
      destruct
        (cadence_public_opened_observation_timer_source
           (tr:=tr) (net:=net) (v:=v) (t:=t) (slot_no:=slot_no)
           Hexec Henv Hhonest Hopened)
        as [opened [ev_fire [fired
          [Hslot [Hin_fire [Htime [Hout [Htimer Hle]]]]]]]].
      destruct
        (cadence_open_slot_timer_firing_has_prior_conductor_output
           (tr:=tr) (net:=net) (v:=v)
           ev_fire
           fired Hexec Hhonest_bool Hin_fire Htimer)
        as [deadline [ev_sched
          [Hin_sched [Hschedules [Hschedule_output Hsched_before]]]]].
      exists opened, ev_fire, fired, deadline, ev_sched.
      repeat split; assumption.
    Qed.

    Lemma cadence_public_skipped_observation_schedule_source
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (t : GlobalTime) (slot_no : nat) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      @cadence_honest_node Validator node_is_honest v ->
      cadence_slot_skipped_by_time tr t v slot_no ->
      exists higher ev_fire fired deadline ev_sched,
        slot_no < slot_number higher /\
        In ev_fire tr /\
        te_time ev_fire <= t /\
        @event_outputs
          CadenceTimedParamsT v (COutputChorus (MOutputOpened higher))
          ev_fire /\
        cadence_open_slot_timer_event v fired ev_fire /\
        slot_number higher <= slot_number fired /\
        In ev_sched tr /\
        @event_schedules_timer
          CadenceTimedParamsT v deadline (CTimerOpenSlot fired) ev_sched /\
        @event_outputs
          CadenceTimedParamsT v
          (COutputConductor (AcsCOutputScheduleOpen fired deadline))
          ev_sched /\
        te_time ev_sched < te_time ev_fire.
    Proof.
      intros Hexec Henv Hhonest Hskipped.
      pose proof Hhonest as Hhonest_bool.
      unfold cadence_honest_node in Hhonest_bool.
      destruct
        (cadence_public_skipped_observation_timer_source
           (tr:=tr) (net:=net) (v:=v) (t:=t) (slot_no:=slot_no)
           Hexec Henv Hhonest Hskipped)
        as [higher [ev_fire [fired
          [Hlt [Hin_fire [Htime [Hout [Htimer Hle]]]]]]]].
      destruct
        (cadence_open_slot_timer_firing_has_prior_conductor_output
           (tr:=tr) (net:=net) (v:=v)
           ev_fire
           fired Hexec Hhonest_bool Hin_fire Htimer)
        as [deadline [ev_sched
          [Hin_sched [Hschedules [Hschedule_output Hsched_before]]]]].
      exists higher, ev_fire, fired, deadline, ev_sched.
      repeat split; assumption.
    Qed.

    Lemma cadence_public_lower_open_timer_fired_before_higher
        (tr : list CadenceEventT)
        (v : Validator)
        (lower higher : SlotT)
        (deadline : LocalTime)
        (ev_sched ev_higher : CadenceEventT) :
      CadenceSafetyPublicEnvironment tr ->
      @cadence_honest_node Validator node_is_honest v ->
      In ev_sched tr ->
      In ev_higher tr ->
      @event_schedules_timer
        CadenceTimedParamsT v deadline (CTimerOpenSlot lower) ev_sched ->
      cadence_open_slot_timer_event v higher ev_higher ->
      te_time ev_sched < te_time ev_higher ->
      slot_number lower < slot_number higher ->
      exists ev_lower,
        In ev_lower tr /\
        cadence_open_slot_timer_event v lower ev_lower /\
        te_time ev_lower <= te_time ev_higher.
    Proof.
      intros Henv Hhonest Hin_sched Hin_higher Hscheduled Hhigher_timer
        Hsched_before_higher Hlower_lt_higher.
      assert
        (Hhigher_event :
          @event_timer CadenceTimedParamsT
            v (CTimerOpenSlot higher) ev_higher).
      {
        unfold event_timer, cadence_open_slot_timer_event in *.
        exact Hhigher_timer.
      }
      destruct
        ((cadence_public_safety_open_slot_timers_no_overtake Henv)
           v lower higher ev_sched ev_higher
           Hhonest Hin_sched Hin_higher
           (ex_intro _ deadline Hscheduled)
           Hhigher_event Hsched_before_higher Hlower_lt_higher)
        as [ev_lower [Hin_lower [Hlower_timer Htime]]].
      exists ev_lower.
      split.
      {
        exact Hin_lower.
      }
      split.
      {
        unfold event_timer, cadence_open_slot_timer_event in *.
        exact Hlower_timer.
      }
      {
        exact Htime.
      }
    Qed.

    Lemma cadence_public_schedule_output_lower_timer_fired_before_higher
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator)
        (lower higher : SlotT)
        (deadline : LocalTime)
        (ev_sched ev_higher : CadenceEventT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      @cadence_honest_node Validator node_is_honest v ->
      In ev_sched tr ->
      In ev_higher tr ->
      @event_outputs
        CadenceTimedParamsT v
        (COutputConductor (AcsCOutputScheduleOpen lower deadline))
        ev_sched ->
      cadence_open_slot_timer_event v higher ev_higher ->
      te_time ev_sched < te_time ev_higher ->
      slot_number lower < slot_number higher ->
      exists ev_lower,
        In ev_lower tr /\
        cadence_open_slot_timer_event v lower ev_lower /\
        te_time ev_lower <= te_time ev_higher.
    Proof.
      intros Hexec Henv Hhonest Hin_sched Hin_higher Hschedule_output
        Hhigher_timer Hsched_before_higher Hlower_lt_higher.
      pose proof Hhonest as Hhonest_bool.
      unfold cadence_honest_node in Hhonest_bool.
      unfold initialized_timed_execution in Hexec.
      destruct
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev_sched
           Hexec Hin_sched)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep _Hsuffix]]]]]]].
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest_bool.
        reflexivity.
      }
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hprefix Hinit_state)
        as [st_before Hstate_before].
      eapply cadence_public_lower_open_timer_fired_before_higher.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        exact Hin_sched.
      }
      {
        exact Hin_higher.
      }
      {
        eapply cadence_timed_step_honest_schedule_output_schedules_open_timer.
        {
          exact Hstep.
        }
        {
          exact Hstate_before.
        }
        {
          exact Hschedule_output.
        }
      }
      {
        exact Hhigher_timer.
      }
      {
        exact Hsched_before_higher.
      }
      {
        exact Hlower_lt_higher.
      }
    Qed.

    Lemma cadence_timed_step_honest_chorus_property_for_node
        (P : CadenceLocalStateT -> Prop)
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall (now : LocalTime) (me src : Validator)
          (msg : CadenceMessageT)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT)),
        P st0 ->
        @cadence_honest_net_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _ _ _ _ _
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
          sign_commit_entries
          valid_chunk_message valid_vote_message valid_fast_metablock
          valid_commit_vote valid_fast_commit_certificate
          valid_fallback_vote valid_mvba_input valid_mvba_certificate
          try_fast_metablock try_fast_commit_certificate
          try_fallback_metablock
          conductor_config acs_decision_delay
          now me src msg st0 = (outputs, st1, sent) ->
        P st1) ->
      (forall (me : Validator)
          (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT)),
        P st0 ->
        @cadence_honest_input_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate conductor_config acs_decision_delay
          me inp st0 = (outputs, st1, sent) ->
        P st1) ->
      (forall (me : Validator)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT))
          (timer_commands : list (timer_command CadenceTimerT)),
        P st0 ->
        @cadence_honest_startup_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators conductor_config acs_decision_delay me st0 =
          (outputs, st1, sent, timer_commands) ->
        P st1) ->
      (forall (now : LocalTime) (me : Validator)
          (tm : CadenceTimerT)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT))
          (timer_commands : list (timer_command CadenceTimerT)),
        P st0 ->
        @cadence_honest_timer_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators network_delta phase_gap clock_epsilon
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
          valid_fast_metablock
          valid_mvba_input
      try_fallback_metablock
          conductor_config acs_decision_delay
          now me tm st0 = (outputs, st1, sent, timer_commands) ->
        P st1) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      P st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        P st'.
    Proof.
      intros Hnet Hinput Hstartup Htimer Hstep Hstate HP.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *.
      {
        destruct (decide (v = tp_dst p)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_net_handler
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input valid_mvba_certificate
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply Hnet.
            {
              exact HP.
            }
            {
              exact Hhonest.
            }
          }
        }
          {
            rewrite update_node_state_neq by exact Hneq.
            exists st.
            split; assumption.
          }
        }
        {
          destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply Hinput.
            {
              exact HP.
            }
            {
              exact Hhonest.
            }
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split; assumption.
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply Hinput.
            {
              exact HP.
            }
            {
              exact Hhonest.
            }
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split; assumption.
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (@cadence_honest_startup_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay h st)
            as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
          pose proof
            (Hstartup
               h st st_h outs_h sent_h timer_commands_h HP Hhonest)
            as HP'.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            cbn in Hhonest.
            inversion Hhonest; subst; clear Hhonest.
            reflexivity.
          }
          {
            exact HP'.
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split; assumption.
        }
      }
      {
        destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_timer_handler
               validators network_delta phase_gap clock_epsilon
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot
               valid_fast_metablock valid_mvba_input
      try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) st)
            as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply Htimer.
            {
              exact HP.
            }
            {
              exact Hhonest.
            }
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split; assumption.
        }
      }
      all:
        exists st;
        split; assumption.
    Qed.

    Lemma cadence_timed_step_honest_chorus_local_state_wf_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries,
        proposal_vector_wf (recover_proposals s entries)) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_wf st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_wf st'.
    Proof.
      intros Hrecover Hstep Hstate Hwf.
      eapply cadence_timed_step_honest_chorus_property_for_node;
        eauto.
      {
        intros now me src msg st0 st1 outputs sent Hwf0 Hhandler.
        eapply cadence_honest_net_handler_chorus_local_state_wf;
          eauto.
      }
      {
        intros me inp st0 st1 outputs sent Hwf0 Hhandler.
        eapply cadence_honest_input_handler_chorus_local_state_wf;
          eauto.
      }
      {
        intros me st0 st1 outputs sent timer_commands Hwf0 Hhandler.
        eapply cadence_honest_startup_handler_chorus_local_state_wf;
          eauto.
      }
      {
        intros now me tm st0 st1 outputs sent timer_commands Hwf0 Hhandler.
        eapply cadence_honest_timer_handler_chorus_local_state_wf;
          eauto.
      }
    Qed.

    Lemma cadence_timed_step_star_honest_chorus_local_state_wf_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries,
        proposal_vector_wf (recover_proposals s entries)) ->
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_wf st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_wf st'.
    Proof.
      intros Hrecover Hstar.
      revert st.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 Hstate Hwf.
      {
        exists st0.
        split; assumption.
      }
      {
        destruct
          (cadence_timed_step_honest_chorus_local_state_wf_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) v Hrecover Hstep Hstate Hwf)
          as [st2 [Hstate2 Hwf2]].
        eapply IH; eauto.
      }
    Qed.

    Lemma cadence_timed_step_honest_chorus_local_state_uses_slots_for_node
        (slot_ok : SlotT -> Prop)
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        slot_ok s) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        slot_ok (metablock_slot mb)) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_uses_slots slot_ok st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_uses_slots slot_ok st'.
    Proof.
      intros Hrecover_slot Hfast_slot Hmvba_slot Hstep Hstate Huses.
      eapply cadence_timed_step_honest_chorus_property_for_node;
        eauto.
      {
        intros now me src msg st0 st1 outputs sent Huses0 Hhandler.
        eapply cadence_honest_net_handler_chorus_local_state_uses_slots;
          eauto.
      }
      {
        intros me inp st0 st1 outputs sent Huses0 Hhandler.
        eapply cadence_honest_input_handler_chorus_local_state_uses_slots;
          eauto.
      }
      {
        intros me st0 st1 outputs sent timer_commands Huses0 Hhandler.
        eapply cadence_honest_startup_handler_chorus_local_state_uses_slots;
          eauto.
      }
      {
        intros now me tm st0 st1 outputs sent timer_commands Huses0 Hhandler.
        eapply cadence_honest_timer_handler_chorus_local_state_uses_slots;
          eauto.
      }
    Qed.

    Lemma cadence_timed_step_star_honest_chorus_local_state_uses_slots_for_node
        (slot_ok : SlotT -> Prop)
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        slot_ok s) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        slot_ok (metablock_slot mb)) ->
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_uses_slots slot_ok st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_uses_slots slot_ok st'.
    Proof.
      intros Hrecover_slot Hfast_slot Hmvba_slot Hstar.
      revert st.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 Hstate Huses.
      {
        exists st0.
        split; assumption.
      }
      {
        destruct
          (cadence_timed_step_honest_chorus_local_state_uses_slots_for_node
             (slot_ok:=slot_ok)
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) v Hrecover_slot Hfast_slot Hmvba_slot
             Hstep Hstate Huses)
          as [st2 [Hstate2 Huses2]].
        eapply IH; eauto.
      }
    Qed.

    Lemma cadence_timed_step_honest_chorus_local_state_vectors_satisfy_for_node
        (P : ProposalVector Validator Payload -> Prop)
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        P (recover_proposals s entries)) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        P (recover_proposals (metablock_slot mb) (metablock_entries mb))) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_vectors_satisfy P st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_vectors_satisfy P st'.
    Proof.
      intros Hfast_vector Hmvba_vector Hstep Hstate Hsatisfy.
      eapply cadence_timed_step_honest_chorus_property_for_node;
        eauto.
      {
        intros now me src msg st0 st1 outputs sent Hsatisfy0 Hhandler.
        eapply cadence_honest_net_handler_chorus_local_state_vectors_satisfy;
          eauto.
      }
      {
        intros me inp st0 st1 outputs sent Hsatisfy0 Hhandler.
        eapply cadence_honest_input_handler_chorus_local_state_vectors_satisfy;
          eauto.
      }
      {
        intros me st0 st1 outputs sent timer_commands Hsatisfy0 Hhandler.
        eapply cadence_honest_startup_handler_chorus_local_state_vectors_satisfy;
          eauto.
      }
      {
        intros now me tm st0 st1 outputs sent timer_commands
          Hsatisfy0 Hhandler.
        eapply cadence_honest_timer_handler_chorus_local_state_vectors_satisfy;
          eauto.
      }
    Qed.

    Lemma cadence_timed_step_star_honest_chorus_local_state_vectors_satisfy_for_node
        (P : ProposalVector Validator Payload -> Prop)
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        P (recover_proposals s entries)) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        P (recover_proposals (metablock_slot mb) (metablock_entries mb))) ->
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_vectors_satisfy P st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_vectors_satisfy P st'.
    Proof.
      intros Hfast_vector Hmvba_vector Hstar.
      revert st.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 Hstate Hsatisfy.
      {
        exists st0.
        split; assumption.
      }
      {
        destruct
          (cadence_timed_step_honest_chorus_local_state_vectors_satisfy_for_node
             (P:=P)
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) v Hfast_vector Hmvba_vector
             Hstep Hstate Hsatisfy)
          as [st2 [Hstate2 Hsatisfy2]].
        eapply IH; eauto.
    }
    Qed.

    Lemma cadence_timed_step_honest_chorus_log_resolution_wf_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_log_resolution_wf st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_log_resolution_wf st'.
    Proof.
      intros Hrecover_slot Hstep Hstate Hresolution.
      eapply cadence_timed_step_honest_chorus_property_for_node;
        eauto.
      {
        intros now me src msg st0 st1 outputs sent
          Hresolution0 Hhandler.
        eapply cadence_honest_net_handler_chorus_log_resolution_wf;
          eauto.
      }
      {
        intros me inp st0 st1 outputs sent Hresolution0 Hhandler.
        eapply cadence_honest_input_handler_chorus_log_resolution_wf;
          eauto.
      }
      {
        intros me st0 st1 outputs sent timer_commands
          Hresolution0 Hhandler.
        eapply cadence_honest_startup_handler_chorus_log_resolution_wf;
          eauto.
      }
      {
        intros now me tm st0 st1 outputs sent timer_commands
          Hresolution0 Hhandler.
        eapply cadence_honest_timer_handler_chorus_log_resolution_wf;
          eauto.
      }
    Qed.

    Lemma cadence_timed_step_star_honest_chorus_log_resolution_wf_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_log_resolution_wf st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_log_resolution_wf st'.
    Proof.
      intros Hrecover_slot Hstar.
      revert st.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 Hstate Hresolution.
      {
        exists st0.
        split; assumption.
      }
      {
        destruct
          (cadence_timed_step_honest_chorus_log_resolution_wf_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) v Hrecover_slot Hstep Hstate Hresolution)
          as [st2 [Hstate2 Hresolution2]].
        eapply IH; eauto.
      }
    Qed.

    Lemma cadence_timed_step_completed_slots_source_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      forall slot_no,
        slot_number_completed
          slot_no (mls_completed_slots (cls_chorus st')) = true ->
        slot_number_completed
          slot_no (mls_completed_slots (cls_chorus st)) = true \/
        @event_outputs
          CadenceTimedParamsT v
          (COutputChorus (MOutputCompleted slot_no)) ev.
    Proof.
      intros Hstep Hstate Hstate_after slot_no Hcompleted.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *.
      {
        destruct (decide (v = tp_dst p)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_net_handler
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input valid_mvba_certificate
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          pose proof
            (@cadence_honest_net_handler_completed_slots_source
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p)
               st st_h outs_h sent_h
               Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          unfold cadence_completed_slots_source in Hsource.
          destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
          {
            left.
            exact Hold.
          }
            {
              right.
              simpl.
                match goal with
                | |- context[match ?commands with [] => _ | _ :: _ => _ end] =>
                    destruct commands
                end.
                all: simpl.
                all: split; [reflexivity|exact Hout].
              }
          }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
            exact Hcompleted.
          }
        }
        {
          destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          pose proof
            (@cadence_honest_input_handler_completed_slots_source
               h inp st st_h outs_h sent_h
               Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          unfold cadence_completed_slots_source in Hsource.
          destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
          {
            left.
            exact Hold.
          }
          {
            right.
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
          exact Hcompleted.
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          pose proof
            (@cadence_honest_input_handler_completed_slots_source
               h inp st st_h outs_h sent_h
               Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          unfold cadence_completed_slots_source in Hsource.
          destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
          {
            left.
            exact Hold.
          }
          {
            right.
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
          exact Hcompleted.
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (@cadence_honest_startup_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay h st)
            as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
          pose proof
            (@cadence_honest_startup_handler_completed_slots_source
               h st st_h outs_h sent_h timer_commands_h
               Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          inversion Hhonest; subst; clear Hhonest.
          unfold cadence_completed_slots_source in Hsource.
          destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
          {
            left.
            exact Hold.
          }
          {
            right.
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
          exact Hcompleted.
        }
      }
      {
        destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_timer_handler
               validators network_delta phase_gap clock_epsilon
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot
               valid_fast_metablock valid_mvba_input
      try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) st)
            as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
          pose proof
            (@cadence_honest_timer_handler_completed_slots_source
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled)
               st st_h outs_h sent_h timer_commands_h
               Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          unfold cadence_completed_slots_source in Hsource.
          destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
          {
            left.
            exact Hold.
          }
          {
            right.
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
          exact Hcompleted.
        }
      }
      all:
        rewrite Hstate in Hstate_after;
        inversion Hstate_after; subst st';
        left;
        exact Hcompleted.
    Qed.

    Lemma cadence_timed_step_completed_slots_preserved_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_completed_slots_preserved st st'.
    Proof.
      intros Hstep Hstate Hstate_after slot_no Hcompleted.
      destruct Hstep as
          [ net0 event_time pre post p outputs d sent new_packets next_id'
            Htime Hpackets Hhandler Htag
          | net0 event_time h inp outputs d sent new_packets next_id'
            Htime Hhandler Htimer_commands_empty Htag
          | net0 event_time h inp outputs d sent timer_commands
            new_packets next_id' Htime Hhandler Htimer_commands Htag
          | net0 event_time h outputs d sent timer_commands
            new_packets next_id' Htime Hnot_started Hhandler Htag
          | net0 event_time pre post scheduled outputs d sent timer_commands
            new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
          | net0 event_time pre post p Htime Hpackets
          | net0 event_time Htime ];
          reduce_cadence_timed_handlers;
          autorewrite with timed_network_state in *.
        {
          destruct (decide (v = tp_dst p)) as [Heq | Hneq].
          {
            subst v.
            rewrite update_node_state_eq in Hstate_after.
            rewrite Hstate in Hhandler.
            cbn in Hhandler.
            destruct
              (cadence_honest_net_handler
                 validators network_delta
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
                 sign_commit_entries
                 valid_chunk_message valid_vote_message valid_fast_metablock
                 valid_commit_vote valid_fast_commit_certificate
                 valid_fallback_vote valid_mvba_input valid_mvba_certificate
                 try_fast_metablock try_fast_commit_certificate
                 try_fallback_metablock
                 conductor_config acs_decision_delay
                 (local_clock (tp_dst p) event_time)
                 (tp_dst p) (tp_src p) (tp_body p) st)
              as [[outs_h st_h] sent_h] eqn:Hhonest.
            pose proof
              (@cadence_honest_net_handler_completed_slots_preserved
                 (local_clock (tp_dst p) event_time)
                 (tp_dst p) (tp_src p) (tp_body p)
                 st st_h outs_h sent_h
                 Hhonest) as Hpreserved.
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hcompleted).
          }
            {
              rewrite update_node_state_neq in Hstate_after by exact Hneq.
              rewrite Hstate in Hstate_after.
              inversion Hstate_after; subst st'.
              exact Hcompleted.
            }
          }
          {
            destruct (decide (v = h)) as [Heq | Hneq].
          {
            subst v.
            rewrite update_node_state_eq in Hstate_after.
            rewrite Hstate in Hhandler.
            cbn in Hhandler.
            destruct
              (cadence_honest_input_handler
                 validators recover_proposals valid_mvba_input
                 valid_mvba_certificate conductor_config acs_decision_delay
                 h inp st)
              as [[outs_h st_h] sent_h] eqn:Hhonest.
            pose proof
              (@cadence_honest_input_handler_completed_slots_preserved
                 h inp st st_h outs_h sent_h
                 Hhonest) as Hpreserved.
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hcompleted).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hcompleted.
          }
        }
        {
          destruct (decide (v = h)) as [Heq | Hneq].
          {
            subst v.
            rewrite update_node_state_eq in Hstate_after.
            rewrite Hstate in Hhandler.
            cbn in Hhandler.
            destruct
              (cadence_honest_input_handler
                 validators recover_proposals valid_mvba_input
                 valid_mvba_certificate conductor_config acs_decision_delay
                 h inp st)
              as [[outs_h st_h] sent_h] eqn:Hhonest.
            pose proof
              (@cadence_honest_input_handler_completed_slots_preserved
                 h inp st st_h outs_h sent_h
                 Hhonest) as Hpreserved.
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hcompleted).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hcompleted.
          }
        }
        {
          destruct (decide (v = h)) as [Heq | Hneq].
          {
            subst v.
            rewrite update_node_state_eq in Hstate_after.
            rewrite Hstate in Hhandler.
            cbn in Hhandler.
            destruct
              (@cadence_honest_startup_handler
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _
                 validators conductor_config acs_decision_delay h st)
              as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
            pose proof
              (@cadence_honest_startup_handler_completed_slots_preserved
                 h st st_h outs_h sent_h timer_commands_h
                 Hhonest) as Hpreserved.
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            inversion Hhonest; subst; clear Hhonest.
            exact (Hpreserved slot_no Hcompleted).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hcompleted.
          }
        }
        {
          destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
          {
            subst v.
            rewrite update_node_state_eq in Hstate_after.
            rewrite Hstate in Hhandler.
            cbn in Hhandler.
            destruct
              (cadence_honest_timer_handler
                 validators network_delta phase_gap clock_epsilon
                 proposal_root proposal_chunk proposal_merkle_proof
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 sign_proposal_root sign_entry sign_fallback_entry
                 sign_fallback_slot
                 valid_fast_metablock valid_mvba_input
      try_fallback_metablock
                 conductor_config acs_decision_delay
                 (local_clock (st_owner scheduled) event_time)
                 (st_owner scheduled) (st_timer scheduled) st)
              as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
            pose proof
              (@cadence_honest_timer_handler_completed_slots_preserved
                 (local_clock (st_owner scheduled) event_time)
                 (st_owner scheduled) (st_timer scheduled)
                 st st_h outs_h sent_h timer_commands_h
                 Hhonest) as Hpreserved.
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hcompleted).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hcompleted.
          }
        }
        all:
          rewrite Hstate in Hstate_after;
          inversion Hstate_after; subst st';
          exact Hcompleted.
    Qed.

    Lemma cadence_timed_step_star_completed_slots_source_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      forall slot_no,
        slot_number_completed
          slot_no (mls_completed_slots (cls_chorus st')) = true ->
        slot_number_completed
          slot_no (mls_completed_slots (cls_chorus st)) = true \/
        exists ev,
          In ev tr /\
          @event_outputs
            CadenceTimedParamsT v
            (COutputChorus (MOutputCompleted slot_no)) ev.
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstate0 Hstate3 slot_no Hcompleted.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst st3.
        left.
        exact Hcompleted.
      }
      {
        destruct
          (cadence_timed_step_preserves_honest_state_shape_for_node
             (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
             v Hstep Hstate0)
          as [st2 Hstate2].
        destruct (IH st2 st3 Hstate2 Hstate3 slot_no Hcompleted)
          as [Hcompleted_mid | [ev_done [Hin_done Hout_done]]].
        {
          destruct
            (cadence_timed_step_completed_slots_source_for_node
               (net:=net1) (net':=net2) (ev:=ev)
               (st:=st0) (st':=st2)
               v Hstep Hstate0 Hstate2 slot_no Hcompleted_mid)
            as [Hcompleted_initial | Hout_step].
          {
            left.
            exact Hcompleted_initial.
          }
          {
            right.
            exists ev.
            split.
            {
              simpl.
              left.
              reflexivity.
            }
            {
              exact Hout_step.
            }
          }
        }
        {
          right.
          exists ev_done.
          split.
          {
            simpl.
            right.
            exact Hin_done.
          }
          {
            exact Hout_done.
          }
        }
      }
    Qed.

    Lemma cadence_timed_step_star_completed_slots_preserved_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_completed_slots_preserved st st'.
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstate0 Hstate3 slot_no Hcompleted.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst st3.
        exact Hcompleted.
      }
      {
        destruct
          (cadence_timed_step_preserves_honest_state_shape_for_node
             (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
             v Hstep Hstate0)
          as [st2 Hstate2].
        apply (IH st2 st3 Hstate2 Hstate3).
        eapply cadence_timed_step_completed_slots_preserved_for_node;
          eauto.
      }
    Qed.

    Lemma cadence_timed_step_slot_source_for_node
        (marked : CadenceLocalStateT -> nat -> bool)
        (source_output :
          CadenceLocalStateT -> nat -> CadenceOutputT -> Prop)
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      (forall now me src msg st0 st1 outputs sent,
        @cadence_honest_net_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _ _ _ _ _
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
          sign_commit_entries
          valid_chunk_message valid_vote_message valid_fast_metablock
          valid_commit_vote valid_fast_commit_certificate
          valid_fallback_vote valid_mvba_input valid_mvba_certificate
          try_fast_metablock try_fast_commit_certificate
          try_fallback_metablock
          conductor_config acs_decision_delay
          now me src msg st0 = (outputs, st1, sent) ->
        forall slot_no,
          marked st1 slot_no = true ->
          marked st0 slot_no = true \/
          exists out,
            source_output st0 slot_no out /\
            In out outputs) ->
      (forall me inp st0 st1 outputs sent,
        @cadence_honest_input_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate conductor_config acs_decision_delay
          me inp st0 = (outputs, st1, sent) ->
        forall slot_no,
          marked st1 slot_no = true ->
          marked st0 slot_no = true \/
          exists out,
            source_output st0 slot_no out /\
            In out outputs) ->
      (forall me st0 st1 outputs sent timer_commands,
        @cadence_honest_startup_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators conductor_config acs_decision_delay me st0 =
          (outputs, st1, sent, timer_commands) ->
        forall slot_no,
          marked st1 slot_no = true ->
          marked st0 slot_no = true \/
          exists out,
            source_output st0 slot_no out /\
            In out outputs) ->
      (forall now me tm st0 st1 outputs sent timer_commands,
        @cadence_honest_timer_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators network_delta phase_gap clock_epsilon
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
          valid_fast_metablock
          valid_mvba_input
      try_fallback_metablock
          conductor_config acs_decision_delay
          now me tm st0 = (outputs, st1, sent, timer_commands) ->
        forall slot_no,
          marked st1 slot_no = true ->
          marked st0 slot_no = true \/
          exists out,
            source_output st0 slot_no out /\
            In out outputs) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      forall slot_no,
        marked st' slot_no = true ->
        marked st slot_no = true \/
        exists out,
          source_output st slot_no out /\
          @event_outputs CadenceTimedParamsT v out ev.
    Proof.
      intros Hnet Hinput Hstartup Htimer
        Hstep Hstate Hstate_after slot_no Hmarked.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *.
      {
        destruct (decide (v = tp_dst p)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_net_handler
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input valid_mvba_certificate
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          pose proof
            (Hnet
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p)
               st st_h outs_h sent_h Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          destruct (Hsource slot_no Hmarked) as [Hold | [out [Hout Hin]]].
          {
            left.
            exact Hold.
          }
          {
            right.
            exists out.
            split.
            {
              exact Hout.
            }
              {
                simpl.
                match goal with
                | |- context[match ?commands with [] => _ | _ :: _ => _ end] =>
                    destruct commands
                end.
                all: simpl.
                all: split; [reflexivity|exact Hin].
              }
            }
          }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
            exact Hmarked.
          }
        }
        {
          destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          pose proof
            (Hinput h inp st st_h outs_h sent_h Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          destruct (Hsource slot_no Hmarked) as [Hold | [out [Hout Hin]]].
          {
            left.
            exact Hold.
          }
          {
            right.
            exists out.
            split.
            {
              exact Hout.
            }
            {
              simpl.
              split; [reflexivity|exact Hin].
            }
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
          exact Hmarked.
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          pose proof
            (Hinput h inp st st_h outs_h sent_h Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          destruct (Hsource slot_no Hmarked) as [Hold | [out [Hout Hin]]].
          {
            left.
            exact Hold.
          }
          {
            right.
            exists out.
            split.
            {
              exact Hout.
            }
            {
              simpl.
              split; [reflexivity|exact Hin].
            }
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
          exact Hmarked.
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (@cadence_honest_startup_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay h st)
            as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
          pose proof
            (Hstartup h st st_h outs_h sent_h timer_commands_h Hhonest)
            as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          inversion Hhonest; subst; clear Hhonest.
          destruct (Hsource slot_no Hmarked) as [Hold | [out [Hout Hin]]].
          {
            left.
            exact Hold.
          }
          {
            right.
            exists out.
            split.
            {
              exact Hout.
            }
            {
              simpl.
              split; [reflexivity|exact Hin].
            }
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
          exact Hmarked.
        }
      }
      {
        destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_timer_handler
               validators network_delta phase_gap clock_epsilon
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot
               valid_fast_metablock valid_mvba_input
      try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) st)
            as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
          pose proof
            (Htimer
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled)
               st st_h outs_h sent_h timer_commands_h Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          destruct (Hsource slot_no Hmarked) as [Hold | [out [Hout Hin]]].
          {
            left.
            exact Hold.
          }
          {
            right.
            exists out.
            split.
            {
              exact Hout.
            }
            {
              simpl.
              split; [reflexivity|exact Hin].
            }
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
          exact Hmarked.
        }
      }
      all:
        rewrite Hstate in Hstate_after;
        inversion Hstate_after; subst st';
        left;
        exact Hmarked.
    Qed.

    Lemma cadence_timed_step_conductor_scheduled_member_source_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      forall slot_no,
        acs_conductor_member
          slot_no (acs_scheduled_slots (cls_conductor st')) = true ->
        acs_conductor_member
          slot_no (acs_scheduled_slots (cls_conductor st)) = true \/
        exists deadline,
          @event_outputs CadenceTimedParamsT v
            (COutputConductor
               (AcsCOutputScheduleOpen
                  (acs_slot_at conductor_config slot_no) deadline))
            ev.
    Proof.
      intros Hstep Hstate Hstate_after slot_no Hscheduled.
      pose proof Hstep as Hsource.
      eapply cadence_timed_step_slot_source_for_node
        with
          (marked := fun st0 slot0 =>
            acs_conductor_member
              slot0 (acs_scheduled_slots (cls_conductor st0)))
          (source_output := fun _ slot0 out =>
            exists deadline,
              out =
              COutputConductor
                (AcsCOutputScheduleOpen
                   (acs_slot_at conductor_config slot0) deadline))
        in Hsource.
      {
        destruct Hsource as [Hold | [out [[deadline ->] Hout]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists deadline.
          exact Hout.
        }
      }
      {
        intros now me src msg st0 st1 outputs sent Hhandler slot0 Hmark.
        pose proof
          (@cadence_honest_net_handler_conductor_scheduled_member_source
             now me src msg st0 st1 outputs sent Hhandler)
          as Hhandler_source.
        unfold cadence_conductor_scheduled_member_source in Hhandler_source.
        destruct (Hhandler_source slot0 Hmark) as [Hold | [deadline Hin]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists
            (COutputConductor
               (AcsCOutputScheduleOpen
                  (acs_slot_at conductor_config slot0) deadline)).
          split.
          {
            exists deadline.
            reflexivity.
          }
          {
            exact Hin.
          }
        }
      }
      {
        intros me inp st0 st1 outputs sent Hhandler slot0 Hmark.
        pose proof
          (@cadence_honest_input_handler_conductor_scheduled_member_source
             me inp st0 st1 outputs sent Hhandler)
          as Hhandler_source.
        unfold cadence_conductor_scheduled_member_source in Hhandler_source.
        destruct (Hhandler_source slot0 Hmark) as [Hold | [deadline Hin]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists
            (COutputConductor
               (AcsCOutputScheduleOpen
                  (acs_slot_at conductor_config slot0) deadline)).
          split.
          {
            exists deadline.
            reflexivity.
          }
          {
            exact Hin.
          }
        }
      }
      {
        intros me st0 st1 outputs sent timer_commands Hhandler slot0 Hmark.
        pose proof
          (@cadence_honest_startup_handler_conductor_scheduled_member_source
             me st0 st1 outputs sent timer_commands Hhandler slot0 Hmark)
          as Hhandler_source.
        destruct Hhandler_source as [deadline Hin].
        right.
        exists
          (COutputConductor
             (AcsCOutputScheduleOpen
                (acs_slot_at conductor_config slot0) deadline)).
        split.
        {
          exists deadline.
          reflexivity.
        }
        {
          exact Hin.
        }
      }
      {
        intros now me tm st0 st1 outputs sent timer_commands
          Hhandler slot0 Hmark.
        pose proof
          (@cadence_honest_timer_handler_conductor_scheduled_member_source
             now me tm st0 st1 outputs sent timer_commands Hhandler)
          as Hhandler_source.
        unfold cadence_conductor_scheduled_member_source in Hhandler_source.
        destruct (Hhandler_source slot0 Hmark) as [Hold | [deadline Hin]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists
            (COutputConductor
               (AcsCOutputScheduleOpen
                  (acs_slot_at conductor_config slot0) deadline)).
          split.
          {
            exists deadline.
            reflexivity.
          }
          {
            exact Hin.
          }
        }
      }
      {
        exact Hstate.
      }
      {
        exact Hstate_after.
      }
      {
        exact Hscheduled.
      }
    Qed.

    Lemma cadence_timed_step_star_conductor_scheduled_member_source_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      forall slot_no,
        acs_conductor_member
          slot_no (acs_scheduled_slots (cls_conductor st')) = true ->
        acs_conductor_member
          slot_no (acs_scheduled_slots (cls_conductor st)) = true \/
        exists ev_sched deadline,
          In ev_sched tr /\
          @event_outputs CadenceTimedParamsT v
            (COutputConductor
               (AcsCOutputScheduleOpen
                  (acs_slot_at conductor_config slot_no) deadline))
            ev_sched.
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstate0 Hstate3 slot_no Hscheduled.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst st3.
        left.
        exact Hscheduled.
      }
      {
        destruct
          (cadence_timed_step_preserves_honest_state_shape_for_node
             (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
             v Hstep Hstate0)
          as [st2 Hstate2].
        destruct (IH st2 st3 Hstate2 Hstate3 slot_no Hscheduled)
          as [Hscheduled_mid | [ev_done [deadline_done
             [Hin_done Hout_done]]]].
        {
          destruct
            (cadence_timed_step_conductor_scheduled_member_source_for_node
               (net:=net1) (net':=net2) (ev:=ev)
               (st:=st0) (st':=st2)
               v Hstep Hstate0 Hstate2 slot_no Hscheduled_mid)
            as [Hscheduled_initial | [deadline_step Hout_step]].
          {
            left.
            exact Hscheduled_initial.
          }
          {
            right.
            exists ev.
            exists deadline_step.
            split.
            {
              simpl.
              left.
              reflexivity.
            }
            {
              exact Hout_step.
            }
          }
        }
        {
          right.
          exists ev_done.
          exists deadline_done.
          split.
          {
            simpl.
            right.
            exact Hin_done.
          }
          {
            exact Hout_done.
          }
        }
      }
    Qed.

    Lemma cadence_timed_step_opened_slots_source_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      forall slot_no,
        slot_number_opened
          slot_no (mls_open_slots (cls_chorus st')) = true ->
        slot_number_opened
          slot_no (mls_open_slots (cls_chorus st)) = true \/
        exists opened,
          slot_number opened = slot_no /\
          @event_outputs
            CadenceTimedParamsT v
            (COutputChorus (MOutputOpened opened)) ev.
    Proof.
      intros Hstep Hstate Hstate_after slot_no Hopened.
      pose proof Hstep as Hsource.
      eapply cadence_timed_step_slot_source_for_node
        with
          (marked := fun st0 slot_no =>
            slot_number_opened
              slot_no (mls_open_slots (cls_chorus st0)))
          (source_output := fun _ slot_no out =>
            exists opened,
              slot_number opened = slot_no /\
              out = COutputChorus (MOutputOpened opened))
        in Hsource.
      {
        destruct Hsource as [Hold | [out [[opened [Hslot ->]] Hout]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists opened.
          split.
          {
            exact Hslot.
          }
          {
            exact Hout.
          }
        }
      }
      {
        intros now me src msg st0 st1 outputs sent Hhandler slot0 Hmark.
        pose proof
          (@cadence_honest_net_handler_opened_slots_source
             now me src msg st0 st1 outputs sent Hhandler)
          as Hhandler_source.
        unfold cadence_opened_slots_source in Hhandler_source.
        destruct (Hhandler_source slot0 Hmark)
          as [Hold | [opened [Hslot Hin]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists (COutputChorus (MOutputOpened opened)).
          split.
          {
            exists opened.
            split; [exact Hslot|reflexivity].
          }
          {
            exact Hin.
          }
        }
      }
      {
        intros me inp st0 st1 outputs sent Hhandler slot0 Hmark.
        pose proof
          (@cadence_honest_input_handler_opened_slots_source
             me inp st0 st1 outputs sent Hhandler)
          as Hhandler_source.
        unfold cadence_opened_slots_source in Hhandler_source.
        destruct (Hhandler_source slot0 Hmark)
          as [Hold | [opened [Hslot Hin]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists (COutputChorus (MOutputOpened opened)).
          split.
          {
            exists opened.
            split; [exact Hslot|reflexivity].
          }
          {
            exact Hin.
          }
        }
      }
      {
        intros me st0 st1 outputs sent timer_commands
          Hhandler slot0 Hmark.
        pose proof
          (@cadence_honest_startup_handler_opened_slots_source
             me st0 st1 outputs sent timer_commands Hhandler)
          as Hhandler_source.
        unfold cadence_opened_slots_source in Hhandler_source.
        destruct (Hhandler_source slot0 Hmark)
          as [Hold | [opened [Hslot Hin]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists (COutputChorus (MOutputOpened opened)).
          split.
          {
            exists opened.
            split; [exact Hslot|reflexivity].
          }
          {
            exact Hin.
          }
        }
      }
      {
        intros now me tm st0 st1 outputs sent timer_commands
          Hhandler slot0 Hmark.
        pose proof
          (@cadence_honest_timer_handler_opened_slots_source
             now me tm st0 st1 outputs sent timer_commands Hhandler)
          as Hhandler_source.
        unfold cadence_opened_slots_source in Hhandler_source.
        destruct (Hhandler_source slot0 Hmark)
          as [Hold | [opened [Hslot Hin]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists (COutputChorus (MOutputOpened opened)).
          split.
          {
            exists opened.
            split; [exact Hslot|reflexivity].
          }
          {
            exact Hin.
          }
        }
      }
      {
        exact Hstate.
      }
      {
        exact Hstate_after.
      }
      {
        exact Hopened.
      }
    Qed.

    Lemma cadence_timed_step_opened_slots_preserved_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_opened_slots_preserved st st'.
    Proof.
      intros Hstep Hstate Hstate_after slot_no Hopened.
      destruct
        (@cadence_timed_step_honest_chorus_property_for_node
           (fun st0 =>
             slot_number_opened
               slot_no (mls_open_slots (cls_chorus st0)) = true)
           net net' ev v st)
        as [st_after [Hstate_after' Hopened_after]].
      {
        intros now me src msg st0 st1 outputs sent Hopened0 Hhandler.
        eapply cadence_honest_net_handler_opened_slots_preserved;
          eauto.
      }
      {
        intros me inp st0 st1 outputs sent Hopened0 Hhandler.
        eapply cadence_honest_input_handler_opened_slots_preserved;
          eauto.
      }
      {
        intros me st0 st1 outputs sent timer_commands
          Hopened0 Hhandler.
        eapply cadence_honest_startup_handler_opened_slots_preserved;
          eauto.
      }
      {
        intros now me tm st0 st1 outputs sent timer_commands
          Hopened0 Hhandler.
        eapply cadence_honest_timer_handler_opened_slots_preserved;
          eauto.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hopened.
      }
      rewrite Hstate_after in Hstate_after'.
      inversion Hstate_after'; subst st_after.
      exact Hopened_after.
    Qed.

    Lemma cadence_timed_step_skipped_slots_source_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      forall slot_no,
        slot_number_skipped
          slot_no (mls_skipped_slots (cls_chorus st')) = true ->
        slot_number_skipped
          slot_no (mls_skipped_slots (cls_chorus st)) = true \/
        exists opened,
          slot_number_skipped
            slot_no (mls_skipped_slots (cls_chorus st')) = true /\
          slot_no < slot_number opened /\
          slot_number_opened
            slot_no (mls_open_slots (cls_chorus st)) = false /\
          slot_number_completed
            slot_no (mls_completed_slots (cls_chorus st)) = false /\
          @event_outputs
            CadenceTimedParamsT v
            (COutputChorus (MOutputOpened opened)) ev.
    Proof.
      intros Hstep Hstate Hstate_after slot_no Hskipped.
      pose proof Hstep as Hsource.
      eapply cadence_timed_step_slot_source_for_node
        with
          (marked := fun st0 slot_no =>
            slot_number_skipped
              slot_no (mls_skipped_slots (cls_chorus st0)))
          (source_output := fun st0 slot_no out =>
            exists opened,
              slot_no < slot_number opened /\
              slot_number_opened
                slot_no (mls_open_slots (cls_chorus st0)) = false /\
              slot_number_completed
                slot_no (mls_completed_slots (cls_chorus st0)) = false /\
              out = COutputChorus (MOutputOpened opened))
        in Hsource.
      {
        destruct Hsource as
          [Hold
          | [out [[opened [Hlt [Hnot_opened [Hnot_completed ->]]]]
             Hout]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists opened.
          split.
          {
            exact Hskipped.
          }
          split.
          {
            exact Hlt.
          }
          split.
          {
            exact Hnot_opened.
          }
          split.
          {
            exact Hnot_completed.
          }
          {
            exact Hout.
          }
        }
      }
      {
        intros now me src msg st0 st1 outputs sent Hhandler slot0 Hmark.
        pose proof
          (@cadence_honest_net_handler_skipped_slots_source
             now me src msg st0 st1 outputs sent Hhandler)
          as Hhandler_source.
        unfold cadence_skipped_slots_source in Hhandler_source.
        destruct (Hhandler_source slot0 Hmark)
          as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hin]]]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists (COutputChorus (MOutputOpened opened)).
          split.
          {
            exists opened.
            split; [exact Hlt|].
            split; [exact Hnot_opened|].
            split; [exact Hnot_completed|reflexivity].
          }
          {
            exact Hin.
          }
        }
      }
      {
        intros me inp st0 st1 outputs sent Hhandler slot0 Hmark.
        pose proof
          (@cadence_honest_input_handler_skipped_slots_source
             me inp st0 st1 outputs sent Hhandler)
          as Hhandler_source.
        unfold cadence_skipped_slots_source in Hhandler_source.
        destruct (Hhandler_source slot0 Hmark)
          as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hin]]]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists (COutputChorus (MOutputOpened opened)).
          split.
          {
            exists opened.
            split; [exact Hlt|].
            split; [exact Hnot_opened|].
            split; [exact Hnot_completed|reflexivity].
          }
          {
            exact Hin.
          }
        }
      }
      {
        intros me st0 st1 outputs sent timer_commands
          Hhandler slot0 Hmark.
        pose proof
          (@cadence_honest_startup_handler_skipped_slots_source
             me st0 st1 outputs sent timer_commands Hhandler)
          as Hhandler_source.
        unfold cadence_skipped_slots_source in Hhandler_source.
        destruct (Hhandler_source slot0 Hmark)
          as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hin]]]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists (COutputChorus (MOutputOpened opened)).
          split.
          {
            exists opened.
            split; [exact Hlt|].
            split; [exact Hnot_opened|].
            split; [exact Hnot_completed|reflexivity].
          }
          {
            exact Hin.
          }
        }
      }
      {
        intros now me tm st0 st1 outputs sent timer_commands
          Hhandler slot0 Hmark.
        pose proof
          (@cadence_honest_timer_handler_skipped_slots_source
             now me tm st0 st1 outputs sent timer_commands Hhandler)
          as Hhandler_source.
        unfold cadence_skipped_slots_source in Hhandler_source.
        destruct (Hhandler_source slot0 Hmark)
          as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hin]]]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists (COutputChorus (MOutputOpened opened)).
          split.
          {
            exists opened.
            split; [exact Hlt|].
            split; [exact Hnot_opened|].
            split; [exact Hnot_completed|reflexivity].
          }
          {
            exact Hin.
          }
        }
      }
      {
        exact Hstate.
      }
      {
        exact Hstate_after.
      }
      {
        exact Hskipped.
      }
    Qed.

    Lemma cadence_timed_step_skipped_slots_preserved_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_skipped_slots_preserved st st'.
    Proof.
      intros Hstep Hstate Hstate_after slot_no Hskipped.
      destruct
        (@cadence_timed_step_honest_chorus_property_for_node
           (fun st0 =>
             slot_number_skipped
               slot_no (mls_skipped_slots (cls_chorus st0)) = true)
           net net' ev v st)
        as [st_after [Hstate_after' Hskipped_after]].
      {
        intros now me src msg st0 st1 outputs sent Hskipped0 Hhandler.
        eapply cadence_honest_net_handler_skipped_slots_preserved;
          eauto.
      }
      {
        intros me inp st0 st1 outputs sent Hskipped0 Hhandler.
        eapply cadence_honest_input_handler_skipped_slots_preserved;
          eauto.
      }
      {
        intros me st0 st1 outputs sent timer_commands
          Hskipped0 Hhandler.
        eapply cadence_honest_startup_handler_skipped_slots_preserved;
          eauto.
      }
      {
        intros now me tm st0 st1 outputs sent timer_commands
          Hskipped0 Hhandler.
        eapply cadence_honest_timer_handler_skipped_slots_preserved;
          eauto.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hskipped.
      }
      rewrite Hstate_after in Hstate_after'.
      inversion Hstate_after'; subst st_after.
      exact Hskipped_after.
    Qed.

    Lemma cadence_timed_step_star_opened_slots_source_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      forall slot_no,
        slot_number_opened
          slot_no (mls_open_slots (cls_chorus st')) = true ->
        slot_number_opened
          slot_no (mls_open_slots (cls_chorus st)) = true \/
        exists ev_open opened,
          In ev_open tr /\
          slot_number opened = slot_no /\
          @event_outputs
            CadenceTimedParamsT v
            (COutputChorus (MOutputOpened opened)) ev_open.
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstate0 Hstate3 slot_no Hopened.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst st3.
        left.
        exact Hopened.
      }
      {
        destruct
          (cadence_timed_step_preserves_honest_state_shape_for_node
             (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
             v Hstep Hstate0)
          as [st2 Hstate2].
        destruct (IH st2 st3 Hstate2 Hstate3 slot_no Hopened)
          as [Hopened_mid | [ev_done [opened_done
             [Hin_done [Hslot_done Hout_done]]]]].
        {
          destruct
            (cadence_timed_step_opened_slots_source_for_node
               (net:=net1) (net':=net2) (ev:=ev)
               (st:=st0) (st':=st2)
               v Hstep Hstate0 Hstate2 slot_no Hopened_mid)
            as [Hopened_initial | [opened_step [Hslot_step Hout_step]]].
          {
            left.
            exact Hopened_initial.
          }
          {
            right.
            exists ev.
            exists opened_step.
            split.
            {
              simpl.
              left.
              reflexivity.
            }
            split.
            {
              exact Hslot_step.
            }
            {
              exact Hout_step.
            }
          }
        }
        {
          right.
          exists ev_done.
          exists opened_done.
          split.
          {
            simpl.
            right.
            exact Hin_done.
          }
          split.
          {
            exact Hslot_done.
          }
          {
            exact Hout_done.
          }
        }
      }
    Qed.

    Lemma cadence_timed_step_star_opened_slots_preserved_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_opened_slots_preserved st st'.
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstate0 Hstate3 slot_no Hopened.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst st3.
        exact Hopened.
      }
      {
        destruct
          (cadence_timed_step_preserves_honest_state_shape_for_node
             (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
             v Hstep Hstate0)
          as [st2 Hstate2].
        apply IH with (st:=st2); try assumption.
        eapply cadence_timed_step_opened_slots_preserved_for_node;
          eauto.
      }
    Qed.

    Lemma cadence_timed_step_star_skipped_slots_preserved_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_skipped_slots_preserved st st'.
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstate0 Hstate3 slot_no Hskipped.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst st3.
        exact Hskipped.
      }
      {
        destruct
          (cadence_timed_step_preserves_honest_state_shape_for_node
             (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
             v Hstep Hstate0)
          as [st2 Hstate2].
        apply IH with (st:=st2); try assumption.
        eapply cadence_timed_step_skipped_slots_preserved_for_node;
          eauto.
      }
    Qed.

    Lemma cadence_timed_step_star_skipped_slots_source_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      forall slot_no,
        slot_number_skipped
          slot_no (mls_skipped_slots (cls_chorus st')) = true ->
        slot_number_skipped
          slot_no (mls_skipped_slots (cls_chorus st)) = true \/
        exists pre post ev_open net_before net_after st_before opened,
          tr = pre ++ ev_open :: post /\
          @timed_step_star CadenceTimedParamsT net net_before pre /\
          @timed_step CadenceTimedParamsT net_before net_after ev_open /\
          @timed_step_star CadenceTimedParamsT net_after net' post /\
          tn_state net_before v = CadenceHonestNodeState st_before /\
          slot_number_skipped
            slot_no (mls_skipped_slots (cls_chorus st_before)) = false /\
          exists st_after,
            tn_state net_after v = CadenceHonestNodeState st_after /\
            slot_number_skipped
              slot_no (mls_skipped_slots (cls_chorus st_after)) = true /\
          slot_no < slot_number opened /\
          slot_number_opened
            slot_no (mls_open_slots (cls_chorus st_before)) = false /\
          slot_number_completed
            slot_no (mls_completed_slots (cls_chorus st_before)) = false /\
          @event_outputs
            CadenceTimedParamsT v
            (COutputChorus (MOutputOpened opened)) ev_open.
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstate0 Hstate3 slot_no Hskipped.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst st3.
        left.
        exact Hskipped.
      }
      {
        destruct
          (cadence_timed_step_preserves_honest_state_shape_for_node
             (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
             v Hstep Hstate0)
          as [st2 Hstate2].
        destruct (IH st2 st3 Hstate2 Hstate3 slot_no Hskipped)
          as [Hskipped_mid | Hskipped_event].
        {
          destruct
            (cadence_timed_step_skipped_slots_source_for_node
               (net:=net1) (net':=net2) (ev:=ev)
               (st:=st0) (st':=st2)
               v Hstep Hstate0 Hstate2 slot_no Hskipped_mid)
            as [Hskipped_initial
              | [opened_step [Hskipped_after_step [Hlt_step [Hnot_opened_step
                 [Hnot_completed_step Hout_step]]]]]].
          {
            left.
            exact Hskipped_initial.
          }
          {
            destruct
              (slot_number_skipped
                 slot_no (mls_skipped_slots (cls_chorus st0)))
              eqn:Hskipped0.
            {
              left.
              reflexivity.
            }
            right.
            exists [], tr', ev, net1, net2, st0, opened_step.
            split.
            {
              reflexivity.
            }
            split.
            {
              constructor.
            }
            split.
            {
              exact Hstep.
            }
            split.
            {
              exact Hstar.
            }
            split.
            {
              exact Hstate0.
            }
            split.
            {
              exact Hskipped0.
            }
            {
              exists st2.
              repeat split; assumption.
            }
          }
        }
        {
          destruct Hskipped_event as [pre Hskipped_event].
          destruct Hskipped_event as [post Hskipped_event].
          destruct Hskipped_event as [ev_open Hskipped_event].
          destruct Hskipped_event as [net_before Hskipped_event].
          destruct Hskipped_event as [net_after Hskipped_event].
          destruct Hskipped_event as [st_before Hskipped_event].
          destruct Hskipped_event as [opened Hskipped_event].
          destruct Hskipped_event as
            [Htr [Hpre [Hstep_open [Hpost [Hstate_before
             [Hnot_skipped_before Hafter_source]]]]]].
          destruct Hafter_source as [st_after Hafter_source].
          destruct Hafter_source as
            [Hstate_after [Hskipped_after
             [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
          right.
          exists (ev :: pre), post, ev_open, net_before, net_after,
            st_before, opened.
          split.
          {
            simpl.
            rewrite Htr.
            reflexivity.
          }
          split.
          {
            econstructor; eauto.
          }
          split.
          {
            exact Hstep_open.
          }
          split.
          {
            exact Hpost.
          }
          split.
          {
            exact Hstate_before.
          }
          split.
          {
            exact Hnot_skipped_before.
          }
          {
            exists st_after.
            repeat split; assumption.
          }
        }
      }
    Qed.

    Lemma cadence_event_strictly_before_split_in_prefix
        (tr pre post : list CadenceEventT)
        (ev_middle ev : CadenceEventT)
        (net_before_middle net_after_middle net_final : CadenceNetworkT) :
      tr = pre ++ ev_middle :: post ->
      @timed_step CadenceTimedParamsT
        net_before_middle net_after_middle ev_middle ->
      @timed_step_star CadenceTimedParamsT net_after_middle net_final post ->
      In ev tr ->
      te_time ev < te_time ev_middle ->
      In ev pre.
    Proof.
      intros Htr Hmiddle_step Hsuffix Hin Hbefore.
      rewrite Htr in Hin.
      apply in_app_iff in Hin.
      destruct Hin as [Hin_pre | Hin_middle_or_post].
      {
        exact Hin_pre.
      }
      simpl in Hin_middle_or_post.
      destruct Hin_middle_or_post as [Heq | Hin_post].
      {
        subst ev.
        lia.
      }
      pose proof
        (@event_time_in_timed_step_star_bounds
           CadenceTimedParamsT net_after_middle net_final post ev
           Hsuffix Hin_post)
        as [Hafter_middle _].
      destruct (timed_step_time Hmiddle_step) as [_ Hmiddle_time].
      lia.
    Qed.

    Lemma cadence_timed_step_star_snoc
        (net1 net2 net3 : CadenceNetworkT)
        (tr : list CadenceEventT) (ev : CadenceEventT) :
      @timed_step_star CadenceTimedParamsT net1 net2 tr ->
      @timed_step CadenceTimedParamsT net2 net3 ev ->
      @timed_step_star CadenceTimedParamsT net1 net3 (tr ++ [ev]).
    Proof.
      intros Hstar Hstep.
      induction Hstar as
        [net0
        | net_a net_b net_c ev_head tr_tail Hstep_head Htail IH ].
      {
        simpl.
        econstructor.
        {
          exact Hstep.
        }
        {
          constructor.
        }
      }
      {
        simpl.
        econstructor.
        {
          exact Hstep_head.
        }
        {
          exact (IH Hstep).
        }
      }
    Qed.

    Lemma cadence_timed_step_star_app
        (net1 net2 net3 : CadenceNetworkT)
        (tr1 tr2 : list CadenceEventT) :
      @timed_step_star CadenceTimedParamsT net1 net2 tr1 ->
      @timed_step_star CadenceTimedParamsT net2 net3 tr2 ->
      @timed_step_star CadenceTimedParamsT net1 net3 (tr1 ++ tr2).
    Proof.
      intros Hleft Hright.
      induction Hleft as
        [net0
        | net_a net_b net_c ev_head tr_tail Hstep_head Htail IH ].
      {
        simpl.
        exact Hright.
      }
      {
        simpl.
        econstructor.
        {
          exact Hstep_head.
        }
        {
          exact (IH Hright).
        }
      }
    Qed.

    Lemma cadence_timed_step_log_output_matches_post_state
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT)
        (log : @McpLog Validator Payload) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log)) ev ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        log = mls_log (cls_chorus st') /\
        cadence_chorus_log_extends st st'.
    Proof.
      intros Hstep Hstate Hout.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        destruct net0 as
          [net_time net_state net_packets net_timers net_started net_next_id];
        simpl in *;
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *;
        simpl in Hout.
        {
          match type of Hout with
          | context[match ?commands with [] => _ | _ :: _ => _ end] =>
              destruct commands
          end.
          all: simpl in Hout.
          all: destruct Hout as [Hdst Hin].
          all: subst v.
          all: rewrite Hstate in Hhandler.
          all: cbn [cadence_net_handler] in Hhandler.
          all: cbn in Hhandler.
          all: destruct
            (cadence_honest_net_handler
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fast_commit_certificate
             valid_fallback_vote valid_mvba_input valid_mvba_certificate
             try_fast_metablock try_fast_commit_certificate
             try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          all: inversion Hhandler; subst; clear Hhandler.
          all: exists st_h.
            all: split;
              [ rewrite update_node_state_eq; reflexivity
              | split;
                  [ pose proof
                      (@cadence_honest_net_handler_chorus_log_output_matches_state
                         (local_clock (tp_dst p) event_time)
                         (tp_dst p) (tp_src p) (tp_body p)
                         st st_h outputs sent log Hhonest Hin) as Hlog_eq;
                    exact Hlog_eq
                  | eapply cadence_honest_net_handler_chorus_log_extends;
                    exact Hhonest ] ].
        }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_input_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        split.
        {
          pose proof
            (@cadence_honest_input_handler_chorus_log_output_matches_state
               h inp st st_h outputs sent log Hhonest Hin) as Hlog_eq.
          exact Hlog_eq.
        }
        {
          eapply cadence_honest_input_handler_chorus_log_extends.
          {
            exact Hhonest.
          }
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_input_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        split.
        {
          pose proof
            (@cadence_honest_input_handler_chorus_log_output_matches_state
               h inp st st_h outputs sent log Hhonest Hin) as Hlog_eq.
          exact Hlog_eq.
        }
        {
          eapply cadence_honest_input_handler_chorus_log_extends.
          {
            exact Hhonest.
          }
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_startup_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        pose proof
          (cadence_route_conductor_outputs_no_chorus
             h 0
             (List.map
                (acs_conductor_schedule_open_output conductor_config 0)
                (acs_conductor_initial_window_slots conductor_config))
             {|
               acs_current_window := 1;
               acs_scheduled_slots :=
                 acs_conductor_initial_window_slots conductor_config;
               acs_completed_slots := [];
               acs_last_slots :=
                 [(1, acs_conductor_window_size conductor_config)];
               acs_proposed_windows := [];
               acs_pending_decisions := [];
             |}
             (cls_acs st)) as Hno.
        exact (Hno (MOutputLog log) Hin).
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_timer_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        split.
        {
          eapply cadence_honest_timer_handler_chorus_log_output_matches_state.
          {
            exact Hhonest.
          }
          {
            exact Hin.
          }
        }
        {
          eapply cadence_honest_timer_handler_chorus_log_extends.
          exact Hhonest.
        }
      }
      all:
        contradiction.
    Qed.

    Lemma cadence_timed_step_chorus_output_matches_post_state
        (P : CadenceLocalStateT -> Prop)
        (out : McpOutputT)
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall (now : LocalTime) (me src : Validator)
          (msg : CadenceMessageT)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT)),
        cadence_honest_net_handler
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
          sign_commit_entries
          valid_chunk_message valid_vote_message valid_fast_metablock
          valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
          valid_mvba_input valid_mvba_certificate
          try_fast_metablock try_fast_commit_certificate
          try_fallback_metablock
          conductor_config acs_decision_delay
          now me src msg st0 = (outputs, st1, sent) ->
        In (COutputChorus out) outputs ->
        P st1) ->
      (forall (me : Validator)
          (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT)),
        cadence_honest_input_handler
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate conductor_config acs_decision_delay
          me inp st0 = (outputs, st1, sent) ->
        In (COutputChorus out) outputs ->
        P st1) ->
      (forall (me : Validator)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT))
          (timers : list (timer_command CadenceTimerT)),
        cadence_honest_startup_handler
          validators conductor_config acs_decision_delay me st0 =
          (outputs, st1, sent, timers) ->
        In (COutputChorus out) outputs ->
        P st1) ->
      (forall (now : LocalTime) (me : Validator)
          (tm : CadenceTimerT)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT))
          (timers : list (timer_command CadenceTimerT)),
        cadence_honest_timer_handler
          validators network_delta phase_gap clock_epsilon
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          sign_proposal_root sign_entry sign_fallback_entry
          sign_fallback_slot
          valid_fast_metablock valid_mvba_input
      try_fallback_metablock
          conductor_config acs_decision_delay
          now me tm st0 = (outputs, st1, sent, timers) ->
        In (COutputChorus out) outputs ->
        P st1) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs CadenceTimedParamsT v (COutputChorus out) ev ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        P st'.
    Proof.
      intros Hnet Hinput Hstartup Htimer Hstep Hstate Hout.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        destruct net0 as
          [net_time net_state net_packets net_timers net_started net_next_id];
        simpl in *;
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *;
        simpl in Hout.
        {
          match type of Hout with
          | context[match ?commands with [] => _ | _ :: _ => _ end] =>
              destruct commands
          end.
          all: simpl in Hout.
          all: destruct Hout as [Hdst Hin].
          all: subst v.
          all: cbn [cadence_net_handler] in Hhandler.
          all: rewrite Hstate in Hhandler.
          all: cbn in Hhandler.
          all: destruct
            (cadence_honest_net_handler
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fast_commit_certificate
             valid_fallback_vote valid_mvba_input valid_mvba_certificate
             try_fast_metablock try_fast_commit_certificate
             try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          all: inversion Hhandler; subst; clear Hhandler.
          all: exists st_h.
          all: split;
            [ rewrite update_node_state_eq; reflexivity
            | eapply Hnet; [ exact Hhonest | exact Hin ] ].
        }
        {
          destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_input_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        eapply Hinput.
        {
          exact Hhonest.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_input_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        eapply Hinput.
        {
          exact Hhonest.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_startup_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn [cadence_startup_handler] in Hhandler.
        destruct
          (@cadence_honest_startup_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay h st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        eapply Hstartup.
        {
          exact Hhonest.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_timer_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        eapply Htimer.
        {
          exact Hhonest.
        }
        {
          exact Hin.
        }
      }
      all:
        contradiction.
    Qed.

    Lemma cadence_timed_step_finalized_output_matches_post_state
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT)
        (pv : ProposalVectorT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputFinalized pv)) ev ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        In pv (mls_finalized_vectors (cls_chorus st')).
    Proof.
      intros Hstep Hstate Hout.
      eapply cadence_timed_step_chorus_output_matches_post_state.
      {
        intros now me src msg st0 st1 outputs sent Hhandler Hin.
        eapply cadence_honest_net_handler_chorus_finalized_output_matches_state;
          eauto.
      }
      {
        intros me inp st0 st1 outputs sent Hhandler Hin.
        eapply cadence_honest_input_handler_chorus_finalized_output_matches_state;
          eauto.
      }
      {
        intros me st0 st1 outputs sent timers Hhandler Hin.
        exfalso.
        eapply cadence_honest_startup_handler_no_chorus_output.
        {
          exact Hhandler.
        }
        {
          exact Hin.
        }
      }
      {
        intros now me tm st0 st1 outputs sent timers Hhandler Hin.
        exfalso.
        eapply cadence_honest_timer_handler_no_finalized_output.
        {
          exact Hhandler.
        }
        {
          exact Hin.
        }
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hout.
      }
    Qed.

    Lemma cadence_timed_step_chorus_output_matches_pre_state
        (P : CadenceLocalStateT -> Prop)
        (out : McpOutputT)
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall (now : LocalTime) (me src : Validator)
          (msg : CadenceMessageT)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT)),
        cadence_honest_net_handler
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
          sign_commit_entries
          valid_chunk_message valid_vote_message valid_fast_metablock
          valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
          valid_mvba_input valid_mvba_certificate
          try_fast_metablock try_fast_commit_certificate
          try_fallback_metablock
          conductor_config acs_decision_delay
          now me src msg st0 = (outputs, st1, sent) ->
        In (COutputChorus out) outputs ->
        P st0) ->
      (forall (me : Validator)
          (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT)),
        cadence_honest_input_handler
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate conductor_config acs_decision_delay
          me inp st0 = (outputs, st1, sent) ->
        In (COutputChorus out) outputs ->
        P st0) ->
      (forall (me : Validator)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT))
          (timers : list (timer_command CadenceTimerT)),
        cadence_honest_startup_handler
          validators conductor_config acs_decision_delay me st0 =
          (outputs, st1, sent, timers) ->
        In (COutputChorus out) outputs ->
        P st0) ->
      (forall (now : LocalTime) (me : Validator)
          (tm : CadenceTimerT)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT))
          (timers : list (timer_command CadenceTimerT)),
        cadence_honest_timer_handler
          validators network_delta phase_gap clock_epsilon
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          sign_proposal_root sign_entry sign_fallback_entry
          sign_fallback_slot
          valid_fast_metablock valid_mvba_input
      try_fallback_metablock
          conductor_config acs_decision_delay
          now me tm st0 = (outputs, st1, sent, timers) ->
        In (COutputChorus out) outputs ->
        P st0) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs CadenceTimedParamsT v (COutputChorus out) ev ->
      P st.
    Proof.
      intros Hnet Hinput Hstartup Htimer Hstep Hstate Hout.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        destruct net0 as
          [net_time net_state net_packets net_timers net_started net_next_id];
        simpl in *;
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *;
        simpl in Hout.
      {
        match type of Hout with
        | context[match ?commands with [] => _ | _ :: _ => _ end] =>
            destruct commands
        end.
        all: simpl in Hout.
        all: destruct Hout as [Hdst Hin].
        all: subst v.
        all: cbn [cadence_net_handler] in Hhandler.
        all: rewrite Hstate in Hhandler.
        all: cbn in Hhandler.
        all: destruct
          (cadence_honest_net_handler
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fast_commit_certificate
             valid_fallback_vote valid_mvba_input valid_mvba_certificate
             try_fast_metablock try_fast_commit_certificate
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        all: inversion Hhandler; subst; clear Hhandler.
        all: eapply Hnet; [ exact Hhonest | exact Hin ].
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_input_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        eapply Hinput.
        {
          exact Hhonest.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_input_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        eapply Hinput.
        {
          exact Hhonest.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_startup_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn [cadence_startup_handler] in Hhandler.
        destruct
          (@cadence_honest_startup_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay h st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        eapply Hstartup.
        {
          exact Hhonest.
        }
        {
          exact Hin.
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_timer_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        eapply Htimer.
        {
          exact Hhonest.
        }
        {
          exact Hin.
        }
      }
      all:
        contradiction.
    Qed.

    Lemma cadence_timed_step_chorus_output_matches_pre_post_state
        (Q : CadenceLocalStateT -> CadenceLocalStateT -> Prop)
        (out : McpOutputT)
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall (now : LocalTime) (me src : Validator)
          (msg : CadenceMessageT)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT)),
        cadence_honest_net_handler
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
          sign_commit_entries
          valid_chunk_message valid_vote_message valid_fast_metablock
          valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
          valid_mvba_input valid_mvba_certificate
          try_fast_metablock try_fast_commit_certificate
          try_fallback_metablock
          conductor_config acs_decision_delay
          now me src msg st0 = (outputs, st1, sent) ->
        In (COutputChorus out) outputs ->
        Q st0 st1) ->
      (forall (me : Validator)
          (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT)),
        cadence_honest_input_handler
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate conductor_config acs_decision_delay
          me inp st0 = (outputs, st1, sent) ->
        In (COutputChorus out) outputs ->
        Q st0 st1) ->
      (forall (me : Validator)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT))
          (timers : list (timer_command CadenceTimerT)),
        cadence_honest_startup_handler
          validators conductor_config acs_decision_delay me st0 =
          (outputs, st1, sent, timers) ->
        In (COutputChorus out) outputs ->
        Q st0 st1) ->
      (forall (now : LocalTime) (me : Validator)
          (tm : CadenceTimerT)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT))
          (timers : list (timer_command CadenceTimerT)),
        cadence_honest_timer_handler
          validators network_delta phase_gap clock_epsilon
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          sign_proposal_root sign_entry sign_fallback_entry
          sign_fallback_slot
          valid_fast_metablock valid_mvba_input
      try_fallback_metablock
          conductor_config acs_decision_delay
          now me tm st0 = (outputs, st1, sent, timers) ->
        In (COutputChorus out) outputs ->
        Q st0 st1) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs CadenceTimedParamsT v (COutputChorus out) ev ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        Q st st'.
    Proof.
      intros Hnet Hinput Hstartup Htimer Hstep Hstate Hout.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        destruct net0 as
          [net_time net_state net_packets net_timers net_started net_next_id];
        simpl in *;
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *;
        simpl in Hout.
      {
        match type of Hout with
        | context[match ?commands with [] => _ | _ :: _ => _ end] =>
            destruct commands
        end.
        all: simpl in Hout.
        all: destruct Hout as [Hdst Hin].
        all: subst v.
        all: cbn [cadence_net_handler] in Hhandler.
        all: rewrite Hstate in Hhandler.
        all: cbn in Hhandler.
        all: destruct
          (cadence_honest_net_handler
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fast_commit_certificate
             valid_fallback_vote valid_mvba_input valid_mvba_certificate
             try_fast_metablock try_fast_commit_certificate
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        all: inversion Hhandler; subst; clear Hhandler.
        all: exists st_h.
        all: split;
          [ rewrite update_node_state_eq; reflexivity
          | eapply Hnet; [ exact Hhonest | exact Hin ] ].
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_input_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        {
          eapply Hinput.
          {
            exact Hhonest.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_input_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        {
          eapply Hinput.
          {
            exact Hhonest.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_startup_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn [cadence_startup_handler] in Hhandler.
        destruct
          (@cadence_honest_startup_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay h st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        {
          eapply Hstartup.
          {
            exact Hhonest.
          }
          {
            exact Hin.
          }
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_timer_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        {
          eapply Htimer.
          {
            exact Hhonest.
          }
          {
            exact Hin.
          }
        }
      }
      all:
        contradiction.
    Qed.

    Lemma cadence_timed_step_opened_output_matches_post_state
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) (opened : SlotT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputOpened opened)) ev ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        slot_number_opened
          (slot_number opened)
          (mls_open_slots (cls_chorus st')) = true.
    Proof.
      intros Hstep Hstate Hout.
      eapply cadence_timed_step_chorus_output_matches_post_state.
      {
        intros.
        eapply cadence_honest_net_handler_chorus_opened_output_matches_state;
          eauto.
      }
      {
        intros.
        eapply cadence_honest_input_handler_chorus_opened_output_matches_state;
          eauto.
      }
      {
        intros.
        exfalso.
        eapply cadence_honest_startup_handler_no_chorus_output; eauto.
      }
      {
        intros.
        eapply cadence_honest_timer_handler_chorus_opened_output_matches_state;
          eauto.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hout.
      }
    Qed.

    Lemma cadence_timed_step_opened_output_not_skipped_post_state
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) (opened : SlotT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputOpened opened)) ev ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        slot_number_skipped
          (slot_number opened)
          (mls_skipped_slots (cls_chorus st')) = false.
    Proof.
      intros Hstep Hstate Hout.
      eapply cadence_timed_step_chorus_output_matches_post_state.
      {
        intros now me src msg st0 st1 outputs sent Hhandler Hin.
        exfalso.
        eapply cadence_honest_net_handler_no_opened_output.
        {
          exact Hhandler.
        }
        {
          exact Hin.
        }
      }
      {
        intros me inp st0 st1 outputs sent Hhandler Hin.
        exfalso.
        eapply cadence_honest_input_handler_no_opened_output.
        {
          exact Hhandler.
        }
        {
          exact Hin.
        }
      }
      {
        intros.
        exfalso.
        eapply cadence_honest_startup_handler_no_chorus_output; eauto.
      }
      {
        intros.
        eapply
          cadence_honest_timer_handler_chorus_opened_output_not_skipped;
          eauto.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hout.
      }
    Qed.

    Lemma cadence_timed_step_opened_output_skips_lower_unresolved
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT)
        (opened : SlotT) (slot_no : nat) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputOpened opened)) ev ->
      (forall lower,
        slot_number lower = slot_no ->
        ~ @event_outputs
            CadenceTimedParamsT v (COutputChorus (MOutputOpened lower)) ev) ->
      1 <= slot_no ->
      slot_no < slot_number opened ->
      slot_number_opened
        slot_no (mls_open_slots (cls_chorus st)) = false ->
      slot_number_completed
        slot_no (mls_completed_slots (cls_chorus st)) = false ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        slot_number_skipped
          slot_no (mls_skipped_slots (cls_chorus st')) = true.
    Proof.
      intros Hstep Hstate Hout Hno_lower_event
        Hlower Hupper Hnot_opened Hnot_completed.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        destruct net0 as
          [net_time net_state net_packets net_timers net_started net_next_id];
        simpl in *;
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *;
        simpl in Hout.
      {
        match type of Hout with
        | context[match ?commands with [] => _ | _ :: _ => _ end] =>
            destruct commands
        end.
        all: simpl in Hout.
        all: destruct Hout as [Hdst Hin].
        all: subst v.
        all: cbn [cadence_net_handler] in Hhandler.
        all: rewrite Hstate in Hhandler.
        all: cbn in Hhandler.
        all: destruct
          (cadence_honest_net_handler
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fast_commit_certificate
             valid_fallback_vote valid_mvba_input valid_mvba_certificate
             try_fast_metablock try_fast_commit_certificate
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        all: inversion Hhandler; subst; clear Hhandler.
        all: exists st_h.
        all: split.
        all: try (rewrite update_node_state_eq; reflexivity).
        all:
          eapply
            cadence_honest_net_handler_chorus_opened_output_skips_lower_unresolved;
          eauto.
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_input_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        {
          eapply
            cadence_honest_input_handler_chorus_opened_output_skips_lower_unresolved;
            eauto.
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_input_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        {
          eapply
            cadence_honest_input_handler_chorus_opened_output_skips_lower_unresolved;
            eauto.
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_startup_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn [cadence_startup_handler] in Hhandler.
        destruct
          (@cadence_honest_startup_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay h st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        eapply cadence_honest_startup_handler_no_chorus_output;
          eauto.
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_timer_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock valid_mvba_input
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        {
          eapply
            cadence_honest_timer_handler_chorus_opened_output_skips_lower_unresolved;
            eauto.
          intros lower Hslot Hin_lower.
          apply (Hno_lower_event lower Hslot).
          simpl.
          split.
          {
            reflexivity.
          }
          {
            exact Hin_lower.
          }
        }
      }
      all:
        contradiction.
    Qed.

    Lemma cadence_timed_step_completed_output_matches_post_state
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) (slot_no : nat) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputCompleted slot_no)) ev ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        slot_number_completed
          slot_no (mls_completed_slots (cls_chorus st')) = true.
    Proof.
      intros Hstep Hstate Hout.
      eapply cadence_timed_step_chorus_output_matches_post_state.
      {
        intros.
        eapply cadence_honest_net_handler_chorus_completed_output_matches_state;
          eauto.
      }
      {
        intros.
        eapply cadence_honest_input_handler_chorus_completed_output_matches_state;
          eauto.
      }
      {
        intros.
        exfalso.
        eapply cadence_honest_startup_handler_no_chorus_output; eauto.
      }
      {
        intros.
        eapply cadence_honest_timer_handler_chorus_completed_output_matches_state;
          eauto.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hout.
    }
  Qed.

    Lemma cadence_timed_step_completed_output_opened_pre_state
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) (slot_no : nat) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputCompleted slot_no)) ev ->
      slot_number_opened
        slot_no (mls_open_slots (cls_chorus st)) = true.
    Proof.
      intros Hstep Hstate Hout.
      eapply
        (@cadence_timed_step_chorus_output_matches_pre_state
           (fun st0 =>
             slot_number_opened
               slot_no (mls_open_slots (cls_chorus st0)) = true)
           (MOutputCompleted slot_no)).
      {
        intros now me src msg st0 st1 outputs sent Hhandler Hin.
        eapply
          cadence_honest_net_handler_chorus_completed_output_opened_before;
          [ exact Hhandler | exact Hin ].
      }
      {
        intros me inp st0 st1 outputs sent Hhandler Hin.
        eapply
          cadence_honest_input_handler_chorus_completed_output_opened_before;
          [ exact Hhandler | exact Hin ].
      }
      {
        intros me st0 st1 outputs sent timers Hhandler Hin.
        exfalso.
        eapply cadence_honest_startup_handler_no_chorus_output.
        {
          exact Hhandler.
        }
        {
          exact Hin.
        }
      }
      {
        intros now me tm st0 st1 outputs sent timers Hhandler Hin.
        eapply
          cadence_honest_timer_handler_chorus_completed_output_opened_before;
          [ exact Hhandler | exact Hin ].
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hout.
      }
    Qed.

    Lemma cadence_timed_step_completed_output_not_skipped_pre_state
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) (slot_no : nat) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputCompleted slot_no)) ev ->
      slot_number_skipped
        slot_no (mls_skipped_slots (cls_chorus st)) = false.
    Proof.
      intros Hstep Hstate Hout.
      eapply
        (@cadence_timed_step_chorus_output_matches_pre_state
           (fun st0 =>
             slot_number_skipped
               slot_no (mls_skipped_slots (cls_chorus st0)) = false)
           (MOutputCompleted slot_no)).
      {
        intros now me src msg st0 st1 outputs sent Hhandler Hin.
        eapply
          cadence_honest_net_handler_chorus_completed_output_not_skipped_before;
          [ exact Hhandler | exact Hin ].
      }
      {
        intros me inp st0 st1 outputs sent Hhandler Hin.
        eapply
          cadence_honest_input_handler_chorus_completed_output_not_skipped_before;
          [ exact Hhandler | exact Hin ].
      }
      {
        intros me st0 st1 outputs sent timers Hhandler Hin.
        exfalso.
        eapply cadence_honest_startup_handler_no_chorus_output.
        {
          exact Hhandler.
        }
        {
          exact Hin.
        }
      }
      {
        intros now me tm st0 st1 outputs sent timers Hhandler Hin.
        eapply
          cadence_honest_timer_handler_chorus_completed_output_not_skipped_before;
          [ exact Hhandler | exact Hin ].
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hout.
      }
    Qed.

    Lemma cadence_timed_step_completed_output_records_conductor
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) (slot_no : nat) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputCompleted slot_no)) ev ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        acs_conductor_member
          slot_no (acs_completed_slots (cls_conductor st')) = true.
    Proof.
      intros Hstep Hstate Hout.
      eapply cadence_timed_step_chorus_output_matches_post_state.
      {
        intros.
        eapply cadence_honest_net_handler_completed_output_records_conductor;
          eauto.
      }
      {
        intros.
        eapply cadence_honest_input_handler_completed_output_records_conductor;
          eauto.
      }
      {
        intros.
        exfalso.
        eapply cadence_honest_startup_handler_no_chorus_output; eauto.
      }
      {
        intros.
        eapply cadence_honest_timer_handler_completed_output_records_conductor;
          eauto.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hout.
      }
    Qed.

    Lemma cadence_timed_step_started_preserved
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) :
      @timed_step CadenceTimedParamsT net net' ev ->
      In v (tn_started net) ->
      In v (tn_started net').
    Proof.
      intros Hstep Hstarted.
      destruct Hstep;
        autorewrite with timed_network_state;
        simpl; auto.
    Qed.

    Lemma cadence_timed_step_star_started_preserved
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) :
      @timed_step_star CadenceTimedParamsT net net' tr ->
      In v (tn_started net) ->
      In v (tn_started net').
    Proof.
      intros Hstar.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros Hstarted.
      {
        exact Hstarted.
      }
      {
        apply IH.
        eapply cadence_timed_step_started_preserved; eauto.
      }
    Qed.

    Lemma cadence_timed_step_conductor_completed_member_preserved_for_started_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      In v (tn_started net) ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_conductor_completed_member_preserved st st'.
    Proof.
      intros Hstep Hstarted Hstate Hstate_after slot_no Hmember.
      destruct Hstep as
          [ net0 event_time pre post p outputs d sent new_packets next_id'
            Htime Hpackets Hhandler Htag
          | net0 event_time h inp outputs d sent new_packets next_id'
            Htime Hhandler Htimer_commands_empty Htag
          | net0 event_time h inp outputs d sent timer_commands
            new_packets next_id' Htime Hhandler Htimer_commands Htag
          | net0 event_time h outputs d sent timer_commands
            new_packets next_id' Htime Hnot_started Hhandler Htag
          | net0 event_time pre post scheduled outputs d sent timer_commands
            new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
          | net0 event_time pre post p Htime Hpackets
          | net0 event_time Htime ];
          reduce_cadence_timed_handlers;
          autorewrite with timed_network_state in *.
        {
          destruct (decide (v = tp_dst p)) as [Heq | Hneq].
          {
            subst v.
            rewrite update_node_state_eq in Hstate_after.
            rewrite Hstate in Hhandler.
            cbn in Hhandler.
            destruct
              (cadence_honest_net_handler
                 validators network_delta
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
                 sign_commit_entries
                 valid_chunk_message valid_vote_message valid_fast_metablock
                 valid_commit_vote valid_fast_commit_certificate
                 valid_fallback_vote valid_mvba_input valid_mvba_certificate
                 try_fast_metablock try_fast_commit_certificate
                 try_fallback_metablock
                 conductor_config acs_decision_delay
                 (local_clock (tp_dst p) event_time)
                 (tp_dst p) (tp_src p) (tp_body p) st)
              as [[outs_h st_h] sent_h] eqn:Hhonest.
            assert
              (Hpreserved :
                cadence_conductor_completed_member_preserved st st_h).
            {
              eapply
                cadence_honest_net_handler_conductor_completed_member_preserved.
              exact Hhonest.
            }
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hmember).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
              exact Hmember.
            }
          }
          {
            destruct (decide (v = h)) as [Heq | Hneq].
          {
            subst v.
            rewrite update_node_state_eq in Hstate_after.
            rewrite Hstate in Hhandler.
            cbn in Hhandler.
            destruct
              (cadence_honest_input_handler
                 validators recover_proposals valid_mvba_input
                 valid_mvba_certificate conductor_config acs_decision_delay
                 h inp st)
              as [[outs_h st_h] sent_h] eqn:Hhonest.
            assert
              (Hpreserved :
                cadence_conductor_completed_member_preserved st st_h).
            {
              eapply
                cadence_honest_input_handler_conductor_completed_member_preserved.
              exact Hhonest.
            }
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hmember).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hmember.
          }
        }
        {
          destruct (decide (v = h)) as [Heq | Hneq].
          {
            subst v.
            rewrite update_node_state_eq in Hstate_after.
            rewrite Hstate in Hhandler.
            cbn in Hhandler.
            destruct
              (cadence_honest_input_handler
                 validators recover_proposals valid_mvba_input
                 valid_mvba_certificate conductor_config acs_decision_delay
                 h inp st)
              as [[outs_h st_h] sent_h] eqn:Hhonest.
            assert
              (Hpreserved :
                cadence_conductor_completed_member_preserved st st_h).
            {
              eapply
                cadence_honest_input_handler_conductor_completed_member_preserved.
              exact Hhonest.
            }
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hmember).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hmember.
          }
        }
        {
          destruct (decide (v = h)) as [Heq | Hneq].
          {
            subst v.
            contradiction.
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hmember.
          }
        }
        {
          destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
          {
            subst v.
            rewrite update_node_state_eq in Hstate_after.
            rewrite Hstate in Hhandler.
            cbn in Hhandler.
            destruct
              (cadence_honest_timer_handler
                 validators network_delta phase_gap clock_epsilon
                 proposal_root proposal_chunk proposal_merkle_proof
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 sign_proposal_root sign_entry sign_fallback_entry
                 sign_fallback_slot
                 valid_fast_metablock valid_mvba_input
      try_fallback_metablock
                 conductor_config acs_decision_delay
                 (local_clock (st_owner scheduled) event_time)
                 (st_owner scheduled) (st_timer scheduled) st)
              as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
            assert
              (Hpreserved :
                cadence_conductor_completed_member_preserved st st_h).
            {
              eapply
                cadence_honest_timer_handler_conductor_completed_member_preserved.
              exact Hhonest.
            }
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hmember).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hmember.
          }
        }
        all:
          rewrite Hstate in Hstate_after;
          inversion Hstate_after; subst st';
          exact Hmember.
    Qed.

    Lemma cadence_timed_step_star_conductor_completed_member_preserved_for_started_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step_star CadenceTimedParamsT net net' tr ->
      In v (tn_started net) ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_conductor_completed_member_preserved st st'.
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstarted Hstate0 Hstate3 slot_no Hmember.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst st3.
        exact Hmember.
      }
      {
        destruct
          (cadence_timed_step_preserves_honest_state_shape_for_node
             (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
             v Hstep Hstate0)
          as [st2 Hstate2].
        apply (IH st2 st3).
        {
          eapply cadence_timed_step_started_preserved; eauto.
        }
        {
          exact Hstate2.
        }
        {
          exact Hstate3.
        }
        {
          eapply
            cadence_timed_step_conductor_completed_member_preserved_for_started_node;
            eauto.
        }
      }
    Qed.

    Lemma cadence_timed_step_conductor_scheduled_member_preserved_for_started_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      In v (tn_started net) ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_conductor_scheduled_member_preserved st st'.
    Proof.
      intros Hstep Hstarted Hstate Hstate_after slot_no Hmember.
      destruct Hstep as
          [ net0 event_time pre post p outputs d sent new_packets next_id'
            Htime Hpackets Hhandler Htag
          | net0 event_time h inp outputs d sent new_packets next_id'
            Htime Hhandler Htimer_commands_empty Htag
          | net0 event_time h inp outputs d sent timer_commands
            new_packets next_id' Htime Hhandler Htimer_commands Htag
          | net0 event_time h outputs d sent timer_commands
            new_packets next_id' Htime Hnot_started Hhandler Htag
          | net0 event_time pre post scheduled outputs d sent timer_commands
            new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
          | net0 event_time pre post p Htime Hpackets
          | net0 event_time Htime ];
          reduce_cadence_timed_handlers;
          autorewrite with timed_network_state in *.
        {
          destruct (decide (v = tp_dst p)) as [Heq | Hneq].
          {
            subst v.
            rewrite update_node_state_eq in Hstate_after.
            rewrite Hstate in Hhandler.
            cbn in Hhandler.
            destruct
              (cadence_honest_net_handler
                 validators network_delta
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share recover_proposals fallback_decoded_root
                 sign_entry sign_fallback_entry sign_fallback_slot
                 sign_commit_entries
                 valid_chunk_message valid_vote_message valid_fast_metablock
                 valid_commit_vote valid_fast_commit_certificate
                 valid_fallback_vote valid_mvba_input valid_mvba_certificate
                 try_fast_metablock try_fast_commit_certificate
                 try_fallback_metablock
                 conductor_config acs_decision_delay
                 (local_clock (tp_dst p) event_time)
                 (tp_dst p) (tp_src p) (tp_body p) st)
              as [[outs_h st_h] sent_h] eqn:Hhonest.
            assert
              (Hpreserved :
                cadence_conductor_scheduled_member_preserved st st_h).
            {
              eapply
                cadence_honest_net_handler_conductor_scheduled_member_preserved.
              exact Hhonest.
            }
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hmember).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hmember.
          }
        }
        {
          destruct (decide (v = h)) as [Heq | Hneq].
          {
            subst v.
            rewrite update_node_state_eq in Hstate_after.
            rewrite Hstate in Hhandler.
            cbn in Hhandler.
            destruct
              (cadence_honest_input_handler
                 validators recover_proposals valid_mvba_input
                 valid_mvba_certificate conductor_config acs_decision_delay
                 h inp st)
              as [[outs_h st_h] sent_h] eqn:Hhonest.
            assert
              (Hpreserved :
                cadence_conductor_scheduled_member_preserved st st_h).
            {
              eapply
                cadence_honest_input_handler_conductor_scheduled_member_preserved.
              exact Hhonest.
            }
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hmember).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hmember.
          }
        }
        {
          destruct (decide (v = h)) as [Heq | Hneq].
          {
            subst v.
            rewrite update_node_state_eq in Hstate_after.
            rewrite Hstate in Hhandler.
            cbn in Hhandler.
            destruct
              (cadence_honest_input_handler
                 validators recover_proposals valid_mvba_input
                 valid_mvba_certificate conductor_config acs_decision_delay
                 h inp st)
              as [[outs_h st_h] sent_h] eqn:Hhonest.
            assert
              (Hpreserved :
                cadence_conductor_scheduled_member_preserved st st_h).
            {
              eapply
                cadence_honest_input_handler_conductor_scheduled_member_preserved.
              exact Hhonest.
            }
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hmember).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hmember.
          }
        }
        {
          destruct (decide (v = h)) as [Heq | Hneq].
          {
            subst v.
            contradiction.
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hmember.
          }
        }
        {
          destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
          {
            subst v.
            rewrite update_node_state_eq in Hstate_after.
            rewrite Hstate in Hhandler.
            cbn in Hhandler.
            destruct
              (cadence_honest_timer_handler
                 validators network_delta phase_gap clock_epsilon
                 proposal_root proposal_chunk proposal_merkle_proof
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 sign_proposal_root sign_entry sign_fallback_entry
                 sign_fallback_slot
                 valid_fast_metablock valid_mvba_input
                 try_fallback_metablock
                 conductor_config acs_decision_delay
                 (local_clock (st_owner scheduled) event_time)
                 (st_owner scheduled) (st_timer scheduled) st)
              as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
            assert
              (Hpreserved :
                cadence_conductor_scheduled_member_preserved st st_h).
            {
              eapply
                cadence_honest_timer_handler_conductor_scheduled_member_preserved.
              exact Hhonest.
            }
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hmember).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hmember.
          }
        }
        all:
          rewrite Hstate in Hstate_after;
          inversion Hstate_after; subst st';
          exact Hmember.
    Qed.

    Lemma cadence_timed_step_star_conductor_scheduled_member_preserved_for_started_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step_star CadenceTimedParamsT net net' tr ->
      In v (tn_started net) ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_conductor_scheduled_member_preserved st st'.
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstarted Hstate0 Hstate3 slot_no Hmember.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst st3.
        exact Hmember.
      }
      {
        destruct
          (cadence_timed_step_preserves_honest_state_shape_for_node
             (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
             v Hstep Hstate0)
          as [st2 Hstate2].
        apply (IH st2 st3).
        {
          eapply cadence_timed_step_started_preserved; eauto.
        }
        {
          exact Hstate2.
        }
        {
          exact Hstate3.
        }
        {
          eapply
            cadence_timed_step_conductor_scheduled_member_preserved_for_started_node;
            eauto.
        }
      }
    Qed.

    Lemma cadence_timed_step_honest_chorus_log_extends_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_chorus_log_extends st st'.
    Proof.
      intros Hstep Hstate Hpost.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *.
      {
        destruct (decide (v = tp_dst p)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hpost.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_net_handler
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input valid_mvba_certificate
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          inversion H1; subst; clear H1.
          eapply cadence_honest_net_handler_chorus_log_extends.
          exact Hhonest.
        }
          {
            rewrite update_node_state_neq in Hpost by exact Hneq.
            rewrite Hstate in Hpost.
            inversion Hpost; subst.
            apply log_extends_refl.
          }
        }
        {
          destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hpost.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          inversion H1; subst; clear H1.
          eapply cadence_honest_input_handler_chorus_log_extends.
          exact Hhonest.
        }
        {
          rewrite update_node_state_neq in Hpost by exact Hneq.
          rewrite Hstate in Hpost.
          inversion Hpost; subst.
          apply log_extends_refl.
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hpost.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          inversion H1; subst; clear H1.
          eapply cadence_honest_input_handler_chorus_log_extends.
          exact Hhonest.
        }
        {
          rewrite update_node_state_neq in Hpost by exact Hneq.
          rewrite Hstate in Hpost.
          inversion Hpost; subst.
          apply log_extends_refl.
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hpost.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          inversion Hhandler; subst; clear Hhandler.
          inversion H1; subst; clear H1.
          unfold cadence_chorus_log_extends; simpl.
          apply log_extends_refl.
        }
        {
          rewrite update_node_state_neq in Hpost by exact Hneq.
          rewrite Hstate in Hpost.
          inversion Hpost; subst.
          apply log_extends_refl.
        }
      }
      {
        destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hpost.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_timer_handler
               validators network_delta phase_gap clock_epsilon
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot
               valid_fast_metablock valid_mvba_input
      try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) st)
            as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          inversion H1; subst; clear H1.
          eapply cadence_honest_timer_handler_chorus_log_extends.
          exact Hhonest.
        }
        {
          rewrite update_node_state_neq in Hpost by exact Hneq.
          rewrite Hstate in Hpost.
          inversion Hpost; subst.
          apply log_extends_refl.
        }
      }
      all:
        rewrite Hstate in Hpost;
        inversion Hpost; subst;
        apply log_extends_refl.
    Qed.

    Lemma cadence_timed_step_star_honest_chorus_log_extends_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_chorus_log_extends st st'.
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstate0 Hstate3.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst; clear Hstate3.
        apply log_extends_refl.
      }
      {
        destruct
          (cadence_timed_step_preserves_honest_state_shape_for_node
             (validators:=validators)
             (validators_all:=validators_all)
             (validators_nodup:=validators_nodup)
             (network_delta:=network_delta)
             (phase_gap:=phase_gap)
             (clock_epsilon:=clock_epsilon)
             (proposal_root:=proposal_root)
             (proposal_chunk:=proposal_chunk)
             (proposal_merkle_proof:=proposal_merkle_proof)
             (fallback_reencoded_chunk:=fallback_reencoded_chunk)
             (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
             (decrypt_share:=decrypt_share)
             (recover_proposals:=recover_proposals)
             (fallback_decoded_root:=fallback_decoded_root)
             (sign_proposal_root:=sign_proposal_root)
             (sign_entry:=sign_entry)
             (sign_fallback_entry:=sign_fallback_entry)
             (sign_fallback_slot:=sign_fallback_slot)
             (sign_commit_entries:=sign_commit_entries)
             (valid_chunk_message:=valid_chunk_message)
             (valid_vote_message:=valid_vote_message)
             (valid_fast_metablock:=valid_fast_metablock)
             (valid_commit_vote:=valid_commit_vote)
             (valid_fast_commit_certificate:=valid_fast_commit_certificate)
             (valid_fallback_vote:=valid_fallback_vote)
             (valid_mvba_input:=valid_mvba_input)
             (valid_mvba_certificate:=valid_mvba_certificate)
             (try_fast_metablock:=try_fast_metablock)
             (try_fast_commit_certificate:=try_fast_commit_certificate)
             (try_fallback_metablock:=try_fallback_metablock)
             (conductor_config:=conductor_config)
             (acs_decision_delay:=acs_decision_delay)
             (node_is_honest:=node_is_honest)
             (cadence_byzantine_init:=cadence_byzantine_init)
             (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
             (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
             (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
             (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
             (local_clock:=local_clock)
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) v Hstep Hstate0)
          as [st2 Hstate2].
        pose proof
          (cadence_timed_step_honest_chorus_log_extends_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) (st':=st2) v Hstep Hstate0 Hstate2)
          as Hstep_extends.
        pose proof (IH st2 st3 Hstate2 Hstate3) as Hsuffix_extends.
        unfold cadence_chorus_log_extends in *.
        eapply log_extends_trans; eauto.
      }
    Qed.

    Theorem cadence_timed_trace_chorus_log_outputs_wf
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (ev : CadenceEventT)
        (log : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      (forall s entries,
        proposal_vector_wf (recover_proposals s entries)) ->
      In ev tr ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log)) ev ->
      log_wf log.
    Proof.
      intros Hexec Hhonest Hrecover Hin Hout.
      unfold initialized_timed_execution in Hexec.
      pose proof
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      subst tr.
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinit_wf :
          cadence_chorus_local_state_wf cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_wf,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_wf.
      }
      destruct
        (cadence_timed_step_star_honest_chorus_local_state_wf_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v Hrecover Hprefix
           Hinit_state Hinit_wf)
        as [st_before [Hstate_before Hwf_before]].
      destruct
        (cadence_timed_step_honest_chorus_local_state_wf_for_node
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v Hrecover Hstep Hstate_before Hwf_before)
        as [st_after [Hstate_after Hwf_after]].
      destruct
        (cadence_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v log Hstep Hstate_before Hout)
        as [st_after_log [Hstate_after_log [Hlog _]]].
      rewrite Hstate_after in Hstate_after_log.
      injection Hstate_after_log as Hstate_after_log_eq.
      subst st_after_log.
      rewrite Hlog.
      unfold cadence_chorus_local_state_wf in Hwf_after.
      exact (proj1 Hwf_after).
    Qed.

    Theorem cadence_timed_trace_chorus_log_outputs_use_slots
        (slot_ok : SlotT -> Prop)
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (ev : CadenceEventT)
        (log : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        slot_ok s) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        slot_ok (metablock_slot mb)) ->
      In ev tr ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log)) ev ->
      log_uses_slots slot_ok log.
    Proof.
      intros Hexec Hhonest Hrecover_slot Hfast_slot Hmvba_slot Hin Hout.
      unfold initialized_timed_execution in Hexec.
      pose proof
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      subst tr.
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinit_uses :
          cadence_chorus_local_state_uses_slots
            slot_ok cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_uses_slots,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_uses_slots.
      }
      destruct
        (cadence_timed_step_star_honest_chorus_local_state_uses_slots_for_node
           (slot_ok:=slot_ok)
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hrecover_slot Hfast_slot Hmvba_slot Hprefix
           Hinit_state Hinit_uses)
        as [st_before [Hstate_before Huses_before]].
      destruct
        (cadence_timed_step_honest_chorus_local_state_uses_slots_for_node
           (slot_ok:=slot_ok)
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v
           Hrecover_slot Hfast_slot Hmvba_slot Hstep
           Hstate_before Huses_before)
        as [st_after [Hstate_after Huses_after]].
      destruct
        (cadence_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v log Hstep Hstate_before Hout)
        as [st_after_log [Hstate_after_log [Hlog _]]].
      rewrite Hstate_after in Hstate_after_log.
      injection Hstate_after_log as Hstate_after_log_eq.
      subst st_after_log.
      rewrite Hlog.
      unfold cadence_chorus_local_state_uses_slots in Huses_after.
      exact (proj1 Huses_after).
    Qed.

    Theorem cadence_timed_trace_chorus_finalized_outputs_wf
        (slot_ok : SlotT -> Prop)
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (ev : CadenceEventT)
        (pv : ProposalVectorT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      (forall s entries,
        proposal_vector_wf (recover_proposals s entries)) ->
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        slot_ok s) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        slot_ok (metablock_slot mb)) ->
      In ev tr ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputFinalized pv)) ev ->
      proposal_vector_wf pv /\ slot_ok (pv_slot pv).
    Proof.
      intros Hexec Hhonest Hrecover_wf Hrecover_slot Hfast_slot Hmvba_slot
        Hin Hout.
      unfold initialized_timed_execution in Hexec.
      pose proof
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      subst tr.
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinit_wf :
          cadence_chorus_local_state_wf cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_wf,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_wf.
      }
      assert
        (Hinit_uses :
          cadence_chorus_local_state_uses_slots
            slot_ok cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_uses_slots,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_uses_slots.
      }
      destruct
        (cadence_timed_step_star_honest_chorus_local_state_wf_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v Hrecover_wf Hprefix
           Hinit_state Hinit_wf)
        as [st_before [Hstate_before Hwf_before]].
      destruct
        (cadence_timed_step_star_honest_chorus_local_state_uses_slots_for_node
           (slot_ok:=slot_ok)
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hrecover_slot Hfast_slot Hmvba_slot Hprefix
           Hinit_state Hinit_uses)
        as [st_before_uses [Hstate_before_uses Huses_before]].
      rewrite Hstate_before in Hstate_before_uses.
      injection Hstate_before_uses as Hstate_before_uses_eq.
      subst st_before_uses.
      destruct
        (cadence_timed_step_honest_chorus_local_state_wf_for_node
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v Hrecover_wf Hstep Hstate_before Hwf_before)
        as [st_after [Hstate_after Hwf_after]].
      destruct
        (cadence_timed_step_honest_chorus_local_state_uses_slots_for_node
           (slot_ok:=slot_ok)
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v
           Hrecover_slot Hfast_slot Hmvba_slot Hstep
           Hstate_before Huses_before)
        as [st_after_uses [Hstate_after_uses Huses_after]].
      rewrite Hstate_after in Hstate_after_uses.
      injection Hstate_after_uses as Hstate_after_uses_eq.
      subst st_after_uses.
      destruct
        (cadence_timed_step_finalized_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v pv Hstep Hstate_before Hout)
        as [st_after_final [Hstate_after_final Hfinalized]].
      rewrite Hstate_after in Hstate_after_final.
      injection Hstate_after_final as Hstate_after_final_eq.
      subst st_after_final.
      split.
      {
        unfold cadence_chorus_local_state_wf in Hwf_after.
        destruct Hwf_after as [_ Hfinalized_wf].
        unfold finalized_vectors_wf in Hfinalized_wf.
        exact (Hfinalized_wf pv Hfinalized).
      }
      {
        unfold cadence_chorus_local_state_uses_slots in Huses_after.
        destruct Huses_after as [_ Hfinalized_uses].
        unfold finalized_vectors_use_slots, vectors_use_slots
          in Hfinalized_uses.
        exact (Hfinalized_uses pv Hfinalized).
      }
    Qed.

    Theorem cadence_timed_trace_chorus_log_outputs_vectors_satisfy
        (P : ProposalVector Validator Payload -> Prop)
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (ev : CadenceEventT)
        (log : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        P (recover_proposals s entries)) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        P (recover_proposals (metablock_slot mb) (metablock_entries mb))) ->
      In ev tr ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log)) ev ->
      log_vectors_satisfy P log.
    Proof.
      intros Hexec Hhonest Hfast_vector Hmvba_vector Hin Hout.
      unfold initialized_timed_execution in Hexec.
      pose proof
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      subst tr.
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinit_satisfy :
          cadence_chorus_local_state_vectors_satisfy
            P cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_vectors_satisfy,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_vectors_satisfy.
      }
      destruct
        (cadence_timed_step_star_honest_chorus_local_state_vectors_satisfy_for_node
           (P:=P)
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hfast_vector Hmvba_vector Hprefix
           Hinit_state Hinit_satisfy)
        as [st_before [Hstate_before Hsatisfy_before]].
      destruct
        (cadence_timed_step_honest_chorus_local_state_vectors_satisfy_for_node
           (P:=P)
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v Hfast_vector Hmvba_vector
           Hstep Hstate_before Hsatisfy_before)
        as [st_after [Hstate_after Hsatisfy_after]].
      destruct
        (cadence_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v log Hstep Hstate_before Hout)
        as [st_after_log [Hstate_after_log [Hlog _]]].
      rewrite Hstate_after in Hstate_after_log.
      injection Hstate_after_log as Hstate_after_log_eq.
      subst st_after_log.
      rewrite Hlog.
      unfold cadence_chorus_local_state_vectors_satisfy in Hsatisfy_after.
      exact (proj1 Hsatisfy_after).
    Qed.

    Theorem cadence_timed_trace_chorus_finalized_outputs_vectors_satisfy
        (P : ProposalVector Validator Payload -> Prop)
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (ev : CadenceEventT)
        (pv : ProposalVectorT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        P (recover_proposals s entries)) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        P (recover_proposals (metablock_slot mb) (metablock_entries mb))) ->
      In ev tr ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputFinalized pv)) ev ->
      P pv.
    Proof.
      intros Hexec Hhonest Hfast_vector Hmvba_vector Hin Hout.
      unfold initialized_timed_execution in Hexec.
      pose proof
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      subst tr.
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinit_satisfy :
          cadence_chorus_local_state_vectors_satisfy
            P cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_vectors_satisfy,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_vectors_satisfy.
      }
      destruct
        (cadence_timed_step_star_honest_chorus_local_state_vectors_satisfy_for_node
           (P:=P)
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hfast_vector Hmvba_vector Hprefix
           Hinit_state Hinit_satisfy)
        as [st_before [Hstate_before Hsatisfy_before]].
      destruct
        (cadence_timed_step_honest_chorus_local_state_vectors_satisfy_for_node
           (P:=P)
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v Hfast_vector Hmvba_vector
           Hstep Hstate_before Hsatisfy_before)
        as [st_after [Hstate_after Hsatisfy_after]].
      destruct
        (cadence_timed_step_finalized_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v pv Hstep Hstate_before Hout)
        as [st_after_final [Hstate_after_final Hfinalized]].
      rewrite Hstate_after in Hstate_after_final.
      injection Hstate_after_final as Hstate_after_final_eq.
      subst st_after_final.
      unfold cadence_chorus_local_state_vectors_satisfy in Hsatisfy_after.
      exact (proj2 Hsatisfy_after pv Hfinalized).
    Qed.

    Theorem cadence_timed_trace_chorus_log_outputs_resolution_wf
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (ev : CadenceEventT)
        (log : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      In ev tr ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log)) ev ->
      exists (completed skipped : list nat)
        (finalized : list (ProposalVector Validator Payload)),
        log_slots_resolved log completed skipped /\
        completed_slots_have_finalized_vectors completed skipped finalized.
    Proof.
      intros Hexec Hhonest Hrecover_slot Hin Hout.
      unfold initialized_timed_execution in Hexec.
      pose proof
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      subst tr.
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinit_resolution :
          cadence_chorus_local_state_log_resolution_wf
            cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_log_resolution_wf,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_log_resolution_wf.
      }
      destruct
        (cadence_timed_step_star_honest_chorus_log_resolution_wf_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hrecover_slot Hprefix Hinit_state Hinit_resolution)
        as [st_before [Hstate_before Hresolution_before]].
      destruct
        (cadence_timed_step_honest_chorus_log_resolution_wf_for_node
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v Hrecover_slot Hstep Hstate_before
           Hresolution_before)
        as [st_after [Hstate_after Hresolution_after]].
      destruct
        (cadence_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v log Hstep Hstate_before Hout)
        as [st_after_log [Hstate_after_log [Hlog _]]].
      rewrite Hstate_after in Hstate_after_log.
      injection Hstate_after_log as Hstate_after_log_eq.
      subst st_after_log.
      rewrite Hlog.
      exists (mls_completed_slots (cls_chorus st_after)).
      exists (mls_skipped_slots (cls_chorus st_after)).
      exists (mls_finalized_vectors (cls_chorus st_after)).
      exact Hresolution_after.
    Qed.

    Theorem cadence_timed_trace_chorus_log_outputs_resolution_completed_observed
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (ev : CadenceEventT)
        (log : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      In ev tr ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log)) ev ->
      exists (completed skipped : list nat)
        (finalized : list (ProposalVector Validator Payload)),
        log_slots_resolved log completed skipped /\
        completed_slots_have_finalized_vectors completed skipped finalized /\
        forall slot_no,
          slot_number_completed slot_no completed = true ->
          exists ev_completed,
            In ev_completed tr /\
            te_time ev_completed <= te_time ev /\
            @event_outputs
              CadenceTimedParamsT v
              (COutputChorus (MOutputCompleted slot_no)) ev_completed.
    Proof.
      intros Hexec Hhonest Hrecover_slot Hin Hout.
      unfold initialized_timed_execution in Hexec.
      pose proof
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      subst tr.
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinit_resolution :
          cadence_chorus_local_state_log_resolution_wf
            cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_log_resolution_wf,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_log_resolution_wf.
      }
      destruct
        (cadence_timed_step_star_honest_chorus_log_resolution_wf_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hrecover_slot Hprefix Hinit_state Hinit_resolution)
        as [st_before [Hstate_before Hresolution_before]].
      destruct
        (cadence_timed_step_honest_chorus_log_resolution_wf_for_node
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v Hrecover_slot Hstep Hstate_before
           Hresolution_before)
        as [st_after [Hstate_after Hresolution_after]].
      destruct
        (cadence_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v log Hstep Hstate_before Hout)
        as [st_after_log [Hstate_after_log [Hlog _]]].
      rewrite Hstate_after in Hstate_after_log.
      injection Hstate_after_log as Hstate_after_log_eq.
      subst st_after_log.
      rewrite Hlog.
      exists (mls_completed_slots (cls_chorus st_after)).
      exists (mls_skipped_slots (cls_chorus st_after)).
      exists (mls_finalized_vectors (cls_chorus st_after)).
      split.
      {
        exact (proj1 Hresolution_after).
      }
      split.
      {
        exact (proj2 Hresolution_after).
      }
      {
        intros slot_no Hcompleted.
        pose proof (cadence_timed_step_star_snoc Hprefix Hstep)
          as Hprefix_step.
        destruct
          (cadence_timed_step_star_completed_slots_source_for_node
             (net:=@timed_init_network CadenceTimedParamsT)
             (net':=net_after) (tr:=pre ++ [ev])
             (st:=cadence_initial_local_state) (st':=st_after)
             v Hprefix_step Hinit_state Hstate_after slot_no Hcompleted)
          as [Hinitial_completed
             | [ev_completed [Hin_completed Hout_completed]]].
        {
          cbn in Hinitial_completed.
          discriminate.
        }
        {
          exists ev_completed.
          split.
          {
            apply in_or_app.
            apply List.in_app_or in Hin_completed.
            destruct Hin_completed as [Hin_pre | Hin_here].
            {
              left.
              exact Hin_pre.
            }
            {
              simpl in Hin_here.
              destruct Hin_here as [Heq | Hin_nil].
              {
                subst ev_completed.
                right.
                simpl.
                left.
                reflexivity.
              }
              {
                contradiction.
              }
            }
          }
          split.
          {
            apply List.in_app_or in Hin_completed.
            destruct Hin_completed as [Hin_pre | Hin_here].
            {
              pose proof
                (@event_time_in_timed_step_star_bounds
                   CadenceTimedParamsT
                   (@timed_init_network CadenceTimedParamsT)
                   net_before pre ev_completed Hprefix Hin_pre)
                as [_ Htime_completed].
              destruct (timed_step_time Hstep) as [Hstep_after _].
              lia.
            }
            {
              simpl in Hin_here.
              destruct Hin_here as [Heq | Hin_nil].
              {
                subst ev_completed.
                lia.
              }
              {
                contradiction.
              }
            }
          }
          {
            exact Hout_completed.
          }
        }
      }
    Qed.

    Theorem cadence_timed_trace_chorus_log_outputs_resolution_observed
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (ev : CadenceEventT)
        (log : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      In ev tr ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log)) ev ->
      exists (completed skipped : list nat)
        (finalized : list (ProposalVector Validator Payload)),
        log_slots_resolved log completed skipped /\
        completed_slots_have_finalized_vectors completed skipped finalized /\
        (forall slot_no,
          slot_number_completed slot_no completed = true ->
          exists ev_completed,
            In ev_completed tr /\
            te_time ev_completed <= te_time ev /\
            @event_outputs
              CadenceTimedParamsT v
              (COutputChorus (MOutputCompleted slot_no)) ev_completed) /\
        forall slot_no,
          slot_number_skipped slot_no skipped = true ->
          exists (pre_open post_open : list CadenceEventT)
            (ev_opened : CadenceEventT) (opened : SlotT)
            (net_before_open net_after_open : CadenceNetworkT)
            (st_before_open st_after_open : CadenceLocalStateT),
            tr = pre_open ++ ev_opened :: post_open /\
            @timed_step_star CadenceTimedParamsT
              (@timed_init_network CadenceTimedParamsT)
              net_before_open pre_open /\
            @timed_step CadenceTimedParamsT
              net_before_open net_after_open ev_opened /\
            @timed_step_star CadenceTimedParamsT
              net_after_open net post_open /\
            te_time ev_opened <= te_time ev /\
            @tn_state CadenceTimedParamsT net_before_open v =
              CadenceHonestNodeState st_before_open /\
            @tn_state CadenceTimedParamsT net_after_open v =
              CadenceHonestNodeState st_after_open /\
            slot_number_skipped
              slot_no (mls_skipped_slots (cls_chorus st_before_open)) =
              false /\
            slot_number_skipped
              slot_no (mls_skipped_slots (cls_chorus st_after_open)) =
              true /\
            slot_no < slot_number opened /\
            slot_number_opened
              slot_no (mls_open_slots (cls_chorus st_before_open)) =
              false /\
            slot_number_completed
              slot_no (mls_completed_slots (cls_chorus st_before_open)) =
              false /\
            @event_outputs
              CadenceTimedParamsT v
              (COutputChorus (MOutputOpened opened)) ev_opened.
    Proof.
      intros Hexec Hhonest Hrecover_slot Hin Hout.
      unfold initialized_timed_execution in Hexec.
      pose proof
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      subst tr.
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinit_resolution :
          cadence_chorus_local_state_log_resolution_wf
            cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_log_resolution_wf,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_log_resolution_wf.
      }
      destruct
        (cadence_timed_step_star_honest_chorus_log_resolution_wf_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hrecover_slot Hprefix Hinit_state Hinit_resolution)
        as [st_before [Hstate_before Hresolution_before]].
      destruct
        (cadence_timed_step_honest_chorus_log_resolution_wf_for_node
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v Hrecover_slot Hstep Hstate_before
           Hresolution_before)
        as [st_after [Hstate_after Hresolution_after]].
      destruct
        (cadence_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v log Hstep Hstate_before Hout)
        as [st_after_log [Hstate_after_log [Hlog _]]].
      rewrite Hstate_after in Hstate_after_log.
      injection Hstate_after_log as Hstate_after_log_eq.
      subst st_after_log.
      rewrite Hlog.
      exists (mls_completed_slots (cls_chorus st_after)).
      exists (mls_skipped_slots (cls_chorus st_after)).
      exists (mls_finalized_vectors (cls_chorus st_after)).
      split.
      {
        exact (proj1 Hresolution_after).
      }
      split.
      {
        exact (proj2 Hresolution_after).
      }
      pose proof (cadence_timed_step_star_snoc Hprefix Hstep)
        as Hprefix_step.
      split.
      {
        intros slot_no Hcompleted.
        destruct
          (cadence_timed_step_star_completed_slots_source_for_node
             (net:=@timed_init_network CadenceTimedParamsT)
             (net':=net_after) (tr:=pre ++ [ev])
             (st:=cadence_initial_local_state) (st':=st_after)
             v Hprefix_step Hinit_state Hstate_after slot_no Hcompleted)
          as [Hinitial_completed
             | [ev_completed [Hin_completed Hout_completed]]].
        {
          cbn in Hinitial_completed.
          discriminate.
        }
        {
          exists ev_completed.
          split.
          {
            apply in_app_iff in Hin_completed.
            destruct Hin_completed as [Hin_pre | Hin_last].
            {
              apply in_app_iff.
              left.
              exact Hin_pre.
            }
            {
              apply in_app_iff.
              right.
              simpl in Hin_last.
              destruct Hin_last as [Heq | []].
              left.
              exact Heq.
            }
          }
          split.
          {
            pose proof
              (@event_time_in_timed_step_star_bounds
                 CadenceTimedParamsT
                 (@timed_init_network CadenceTimedParamsT) net_after
                 (pre ++ [ev]) ev_completed Hprefix_step
                 Hin_completed)
            as [_ Hcompleted_time].
            destruct (timed_step_time Hstep) as [_ Hev_time].
            rewrite Hev_time.
            exact Hcompleted_time.
          }
          {
            exact Hout_completed.
          }
        }
      }
      {
        intros slot_no Hskipped.
        destruct
          (cadence_timed_step_star_skipped_slots_source_for_node
             (net:=@timed_init_network CadenceTimedParamsT)
             (net':=net_after) (tr:=pre ++ [ev])
             (st:=cadence_initial_local_state) (st':=st_after)
             v Hprefix_step Hinit_state Hstate_after slot_no Hskipped)
          as [Hinitial_skipped | Hskipped_source].
        {
          cbn in Hinitial_skipped.
          discriminate.
        }
        {
          destruct Hskipped_source as [pre_open Hskipped_source].
          destruct Hskipped_source as [post_open Hskipped_source].
          destruct Hskipped_source as [ev_opened Hskipped_source].
          destruct Hskipped_source as [net_before_open Hskipped_source].
          destruct Hskipped_source as [net_after_open Hskipped_source].
          destruct Hskipped_source as [st_before_open Hskipped_source].
          destruct Hskipped_source as [opened Hskipped_source].
          destruct Hskipped_source as [Hprefix_decomp Hskipped_source].
          destruct Hskipped_source as [Hprefix_open Hskipped_source].
          destruct Hskipped_source as [Hopen_step Hskipped_source].
          destruct Hskipped_source as [Hsuffix_open Hskipped_source].
          destruct Hskipped_source as [Hstate_before_open Hskipped_source].
          destruct Hskipped_source as
            [Hnot_skipped_before_open Hskipped_source].
          destruct Hskipped_source as [st_after_open Hskipped_source].
          destruct Hskipped_source as [Hstate_after_open Hskipped_source].
          destruct Hskipped_source as [Hskipped_after_open Hskipped_source].
          destruct Hskipped_source as [Hlt Hskipped_source].
          destruct Hskipped_source as [Hnot_opened Hskipped_source].
          destruct Hskipped_source as [Hnot_completed Hout_opened].
          exists pre_open.
          exists (post_open ++ post).
          exists ev_opened.
          exists opened.
          exists net_before_open.
          exists net_after_open.
          exists st_before_open.
          exists st_after_open.
          assert
            (Hfull_decomp :
              pre ++ ev :: post =
              pre_open ++ ev_opened :: (post_open ++ post)).
          {
            replace (pre ++ ev :: post) with ((pre ++ [ev]) ++ post).
            {
              rewrite Hprefix_decomp.
              rewrite <- app_assoc.
              reflexivity.
            }
            {
              rewrite <- app_assoc.
              reflexivity.
            }
          }
          assert
            (Hsuffix_full :
              @timed_step_star CadenceTimedParamsT
                net_after_open net (post_open ++ post)).
          {
            eapply cadence_timed_step_star_app.
            {
              exact Hsuffix_open.
            }
            {
              exact Hsuffix.
            }
          }
          assert (Hin_opened_prefix : In ev_opened (pre ++ [ev])).
          {
            rewrite Hprefix_decomp.
            apply in_app_iff.
            right.
            simpl.
            left.
            reflexivity.
          }
          split.
          {
            exact Hfull_decomp.
          }
          split.
          {
            exact Hprefix_open.
          }
          split.
          {
            exact Hopen_step.
          }
          split.
          {
            exact Hsuffix_full.
          }
          split.
          {
            pose proof
              (@event_time_in_timed_step_star_bounds
                 CadenceTimedParamsT
                 (@timed_init_network CadenceTimedParamsT) net_after
                 (pre ++ [ev]) ev_opened Hprefix_step
                 Hin_opened_prefix)
            as [_ Hopened_time].
            destruct (timed_step_time Hstep) as [_ Hev_time].
            rewrite Hev_time.
            exact Hopened_time.
          }
          split.
          {
            exact Hstate_before_open.
          }
          split.
          {
            exact Hstate_after_open.
          }
          split.
          {
            exact Hnot_skipped_before_open.
          }
          split.
          {
            exact Hskipped_after_open.
          }
          split.
          {
            exact Hlt.
          }
          split.
          {
            exact Hnot_opened.
          }
          split.
          {
            exact Hnot_completed.
          }
          {
            exact Hout_opened.
          }
        }
      }
    Qed.

    Lemma cadence_skipped_observation_by_time
        (tr pre_open post_open : list CadenceEventT)
        (net : CadenceNetworkT)
        (ev_opened : CadenceEventT) (opened : SlotT)
        (net_before_open net_after_open : CadenceNetworkT)
        (st_before_open st_after_open : CadenceLocalStateT)
        (v : Validator) (slot_no t : nat) :
      node_is_honest v = true ->
      tr = pre_open ++ ev_opened :: post_open ->
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before_open
        pre_open ->
      @timed_step CadenceTimedParamsT
        net_before_open net_after_open ev_opened ->
      @timed_step_star CadenceTimedParamsT
        net_after_open net post_open ->
      te_time ev_opened <= t ->
      tn_state net_before_open v =
        CadenceHonestNodeState st_before_open ->
      tn_state net_after_open v =
        CadenceHonestNodeState st_after_open ->
      slot_number_skipped
        slot_no (mls_skipped_slots (cls_chorus st_after_open)) = true ->
      slot_no < slot_number opened ->
      slot_number_opened
        slot_no (mls_open_slots (cls_chorus st_before_open)) = false ->
      slot_number_completed
        slot_no (mls_completed_slots (cls_chorus st_before_open)) = false ->
      @event_outputs
        CadenceTimedParamsT v
        (COutputChorus (MOutputOpened opened)) ev_opened ->
      cadence_slot_skipped_by_time
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        (proposal_root:=proposal_root)
        (proposal_chunk:=proposal_chunk)
        (proposal_merkle_proof:=proposal_merkle_proof)
        (fallback_reencoded_chunk:=fallback_reencoded_chunk)
        (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
        (decrypt_share:=decrypt_share)
        (recover_proposals:=recover_proposals)
        (fallback_decoded_root:=fallback_decoded_root)
        (sign_proposal_root:=sign_proposal_root)
        (sign_entry:=sign_entry)
        (sign_fallback_entry:=sign_fallback_entry)
        (sign_fallback_slot:=sign_fallback_slot)
        (sign_commit_entries:=sign_commit_entries)
        (valid_chunk_message:=valid_chunk_message)
        (valid_vote_message:=valid_vote_message)
        (valid_fast_metablock:=valid_fast_metablock)
        (valid_commit_vote:=valid_commit_vote)
        (valid_fast_commit_certificate:=valid_fast_commit_certificate)
        (valid_fallback_vote:=valid_fallback_vote)
        (valid_mvba_input:=valid_mvba_input)
        (valid_mvba_certificate:=valid_mvba_certificate)
        (try_fast_metablock:=try_fast_metablock)
        (try_fast_commit_certificate:=try_fast_commit_certificate)
        (try_fallback_metablock:=try_fallback_metablock)
        (conductor_config:=conductor_config)
        (acs_decision_delay:=acs_decision_delay)
        (cadence_byzantine_init:=cadence_byzantine_init)
        (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
        (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
        (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
        (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
        (local_clock:=local_clock)
        tr t v slot_no.
    Proof.
      intros Hhonest Htr Hprefix_open Hopen_step Hsuffix_open Htime
        Hstate_before_open Hstate_after_open Hskipped_after_open
        Hlt Hnot_opened Hnot_completed Hout_opened.
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      exists opened, ev_opened.
      split.
      {
        exact Hlt.
      }
      split.
      {
        rewrite Htr.
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      split.
      {
        exact Htime.
      }
      split.
      {
        change
          (cadence_chorus_event_outputs
             (validators:=validators)
             (validators_all:=validators_all)
             (validators_nodup:=validators_nodup)
             (node_is_honest:=node_is_honest)
             (network_delta:=network_delta)
             (phase_gap:=phase_gap)
             (clock_epsilon:=clock_epsilon)
             (proposal_root:=proposal_root)
             (proposal_chunk:=proposal_chunk)
             (proposal_merkle_proof:=proposal_merkle_proof)
             (fallback_reencoded_chunk:=fallback_reencoded_chunk)
             (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
             (decrypt_share:=decrypt_share)
             (recover_proposals:=recover_proposals)
             (fallback_decoded_root:=fallback_decoded_root)
             (sign_proposal_root:=sign_proposal_root)
             (sign_entry:=sign_entry)
             (sign_fallback_entry:=sign_fallback_entry)
             (sign_fallback_slot:=sign_fallback_slot)
             (sign_commit_entries:=sign_commit_entries)
             (valid_chunk_message:=valid_chunk_message)
             (valid_vote_message:=valid_vote_message)
             (valid_fast_metablock:=valid_fast_metablock)
             (valid_commit_vote:=valid_commit_vote)
             (valid_fast_commit_certificate:=valid_fast_commit_certificate)
             (valid_fallback_vote:=valid_fallback_vote)
             (valid_mvba_input:=valid_mvba_input)
             (valid_mvba_certificate:=valid_mvba_certificate)
             (try_fast_metablock:=try_fast_metablock)
             (try_fast_commit_certificate:=try_fast_commit_certificate)
             (try_fallback_metablock:=try_fallback_metablock)
             (conductor_config:=conductor_config)
             (acs_decision_delay:=acs_decision_delay)
             (cadence_byzantine_init:=cadence_byzantine_init)
             (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
             (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
             (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
             (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
             (local_clock:=local_clock)
             v (MOutputOpened opened) ev_opened).
        exact Hout_opened.
      }
      split.
      {
        intros [lower [ev_lower
          [Hlower_slot [Hin_lower [Hlower_time Hout_lower]]]]].
        rewrite Htr in Hin_lower.
        apply in_app_iff in Hin_lower.
        destruct Hin_lower as [Hin_lower_pre | Hin_lower_here_post].
        {
          destruct
            (@timed_step_star_event_step
               CadenceTimedParamsT
               (@timed_init_network CadenceTimedParamsT)
               net_before_open pre_open ev_lower
               Hprefix_open Hin_lower_pre)
            as [pre_lower [post_lower [net_before_lower
              [net_after_lower
                [Hpre_decomp [Hprefix_lower
                  [Hlower_step Hsuffix_lower]]]]]]].
          destruct
            (cadence_timed_step_star_preserves_honest_state_shape_for_node
               (net:=@timed_init_network CadenceTimedParamsT)
               (net':=net_before_lower) (tr:=pre_lower)
               (st:=cadence_initial_local_state) v
               Hprefix_lower Hinit_state)
            as [st_before_lower Hstate_before_lower].
          change
            (@event_outputs CadenceTimedParamsT
               v (COutputChorus (MOutputOpened lower)) ev_lower)
            in Hout_lower.
          destruct
            (cadence_timed_step_opened_output_matches_post_state
               (net:=net_before_lower) (net':=net_after_lower)
               (ev:=ev_lower) v (st:=st_before_lower) lower
               Hlower_step Hstate_before_lower Hout_lower)
            as [st_after_lower
              [Hstate_after_lower Hopened_after_lower]].
          pose proof
            (cadence_timed_step_star_opened_slots_preserved_for_node
               (net:=net_after_lower) (net':=net_before_open)
               (tr:=post_lower) v
               (st:=st_after_lower) (st':=st_before_open)
               Hsuffix_lower Hstate_after_lower Hstate_before_open)
            as Hopened_preserved.
          unfold cadence_opened_slots_preserved in Hopened_preserved.
          rewrite Hlower_slot in Hopened_after_lower.
          specialize (Hopened_preserved slot_no Hopened_after_lower).
          rewrite Hnot_opened in Hopened_preserved.
          discriminate.
        }
        simpl in Hin_lower_here_post.
        destruct Hin_lower_here_post as [Hev_lower | Hin_lower_post].
        {
          subst ev_lower.
          change
            (@event_outputs CadenceTimedParamsT
               v (COutputChorus (MOutputOpened lower)) ev_opened)
            in Hout_lower.
          destruct
            (cadence_timed_step_opened_output_not_skipped_post_state
               (net:=net_before_open) (net':=net_after_open)
               (ev:=ev_opened) v (st:=st_before_open) lower
               Hopen_step Hstate_before_open Hout_lower)
            as [st_after_lower
              [Hstate_after_lower Hnot_skipped_after_lower]].
          rewrite Hstate_after_open in Hstate_after_lower.
          inversion Hstate_after_lower; subst st_after_lower.
          rewrite Hlower_slot in Hnot_skipped_after_lower.
          rewrite Hnot_skipped_after_lower in Hskipped_after_open.
          discriminate.
        }
        {
          pose proof
            (@event_time_in_timed_step_star_bounds
               CadenceTimedParamsT net_after_open net post_open ev_lower
               Hsuffix_open Hin_lower_post)
            as [Hpost_after_open _].
          destruct (timed_step_time Hopen_step) as [_ Hopen_time].
          rewrite <- Hopen_time in Hpost_after_open.
          exact
            (Nat.lt_irrefl
               (te_time ev_opened)
               (Nat.lt_le_trans
                  _ _ _ Hpost_after_open Hlower_time)).
        }
      }
      {
        intros [ev_completed
          [Hin_completed [Hcompleted_time Hout_completed]]].
        rewrite Htr in Hin_completed.
        apply in_app_iff in Hin_completed.
        destruct Hin_completed as [Hin_completed_pre | Hin_completed_here_post].
        {
          destruct
            (@timed_step_star_event_step
               CadenceTimedParamsT
               (@timed_init_network CadenceTimedParamsT)
               net_before_open pre_open ev_completed
               Hprefix_open Hin_completed_pre)
            as [pre_completed [post_completed [net_before_completed
              [net_after_completed
                [Hpre_decomp [Hprefix_completed
                  [Hcompleted_step Hsuffix_completed]]]]]]].
          destruct
            (cadence_timed_step_star_preserves_honest_state_shape_for_node
               (net:=@timed_init_network CadenceTimedParamsT)
               (net':=net_before_completed) (tr:=pre_completed)
               (st:=cadence_initial_local_state) v
               Hprefix_completed Hinit_state)
            as [st_before_completed Hstate_before_completed].
          change
            (@event_outputs CadenceTimedParamsT
               v (COutputChorus (MOutputCompleted slot_no)) ev_completed)
            in Hout_completed.
          destruct
            (cadence_timed_step_completed_output_matches_post_state
               (net:=net_before_completed) (net':=net_after_completed)
               (ev:=ev_completed) v (st:=st_before_completed) slot_no
               Hcompleted_step Hstate_before_completed Hout_completed)
            as [st_after_completed
              [Hstate_after_completed Hcompleted_after]].
          pose proof
            (cadence_timed_step_star_completed_slots_preserved_for_node
               (net:=net_after_completed) (net':=net_before_open)
               (tr:=post_completed) v
               (st:=st_after_completed) (st':=st_before_open)
               Hsuffix_completed Hstate_after_completed Hstate_before_open)
            as Hcompleted_preserved.
          unfold cadence_completed_slots_preserved in Hcompleted_preserved.
          specialize (Hcompleted_preserved slot_no Hcompleted_after).
          rewrite Hnot_completed in Hcompleted_preserved.
          discriminate.
        }
        simpl in Hin_completed_here_post.
        destruct Hin_completed_here_post
          as [Hev_completed | Hin_completed_post].
        {
          subst ev_completed.
          change
            (@event_outputs CadenceTimedParamsT
               v (COutputChorus (MOutputCompleted slot_no)) ev_opened)
            in Hout_completed.
          eapply cadence_timed_step_opened_output_no_completed_output.
          {
            exact Hopen_step.
          }
          {
            exact Hstate_before_open.
          }
          {
            exact Hout_opened.
          }
          {
            exact Hout_completed.
          }
        }
        {
          pose proof
            (@event_time_in_timed_step_star_bounds
               CadenceTimedParamsT net_after_open net post_open ev_completed
               Hsuffix_open Hin_completed_post)
            as [Hpost_after_open _].
          destruct (timed_step_time Hopen_step) as [_ Hopen_time].
          rewrite <- Hopen_time in Hpost_after_open.
          exact
            (Nat.lt_irrefl
               (te_time ev_opened)
               (Nat.lt_le_trans
                  _ _ _ Hpost_after_open Hcompleted_time)).
        }
      }
    Qed.

    Lemma cadence_completed_observation_records_conductor_state
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (t : GlobalTime) (slot_no : nat) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      cadence_slot_completed_by_time tr t v slot_no ->
      exists pre post ev_completed net_before net_after
        (st_before st_after : CadenceLocalStateT),
        tr = pre ++ ev_completed :: post /\
        @timed_step_star CadenceTimedParamsT
          (@timed_init_network CadenceTimedParamsT) net_before pre /\
        @timed_step CadenceTimedParamsT
          net_before net_after ev_completed /\
        @timed_step_star CadenceTimedParamsT
          net_after net post /\
        te_time ev_completed <= t /\
        tn_state net_before v = CadenceHonestNodeState st_before /\
        tn_state net_after v = CadenceHonestNodeState st_after /\
        acs_conductor_member
          slot_no (acs_completed_slots (cls_conductor st_after)) = true /\
        @event_outputs
          CadenceTimedParamsT v
          (COutputChorus (MOutputCompleted slot_no)) ev_completed.
    Proof.
      intros Hexec Hhonest Hcompleted.
      destruct Hcompleted as [ev_completed
        [Hin_completed [Htime_completed Hout_completed]]].
      change
        (@event_outputs
           CadenceTimedParamsT v
           (COutputChorus (MOutputCompleted slot_no)) ev_completed)
        in Hout_completed.
      unfold initialized_timed_execution in Hexec.
      destruct
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev_completed
           Hexec Hin_completed)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hprefix Hinit_state)
        as [st_before Hstate_before].
      destruct
        (cadence_timed_step_completed_output_records_conductor
           (net:=net_before) (net':=net_after) (ev:=ev_completed)
           v (st:=st_before) slot_no
           Hstep Hstate_before Hout_completed)
        as [st_after [Hstate_after Hrecorded]].
      exists pre, post, ev_completed, net_before, net_after.
      exists st_before, st_after.
      repeat split; assumption.
    Qed.

    Lemma cadence_completed_observation_final_conductor_state
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (t : GlobalTime) (slot_no : nat) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      cadence_slot_completed_by_time tr t v slot_no ->
      exists pre post ev_completed net_before net_after
        (st_before st_after : CadenceLocalStateT),
        tr = pre ++ ev_completed :: post /\
        @timed_step_star CadenceTimedParamsT
          (@timed_init_network CadenceTimedParamsT) net_before pre /\
        @timed_step CadenceTimedParamsT
          net_before net_after ev_completed /\
        @timed_step_star CadenceTimedParamsT
          net_after net post /\
        te_time ev_completed <= t /\
        tn_state net_before v = CadenceHonestNodeState st_before /\
        tn_state net_after v = CadenceHonestNodeState st_after /\
        acs_conductor_member
          slot_no (acs_completed_slots (cls_conductor st_after)) = true /\
        (In v (tn_started net_after) ->
         exists st_final,
           tn_state net v = CadenceHonestNodeState st_final /\
           acs_conductor_member
             slot_no (acs_completed_slots (cls_conductor st_final)) = true) /\
        @event_outputs
          CadenceTimedParamsT v
          (COutputChorus (MOutputCompleted slot_no)) ev_completed.
    Proof.
      intros Hexec Hhonest Hcompleted.
      destruct
        (cadence_completed_observation_records_conductor_state
           (tr:=tr) (net:=net) (v:=v) (t:=t) (slot_no:=slot_no)
           Hexec Hhonest Hcompleted)
        as (pre & post & ev_completed & net_before & net_after
          & st_before & st_after & Htr & Hprefix & Hstep & Hsuffix
          & Htime & Hstate_before & Hstate_after & Hmember & Hout).
      exists pre, post, ev_completed, net_before, net_after.
      exists st_before, st_after.
      repeat split; try assumption.
      intros Hstarted_after.
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
           (net:=net_after) (net':=net) (tr:=post)
           (st:=st_after) v Hsuffix Hstate_after)
        as [st_final Hstate_final].
      exists st_final.
      split.
      {
        exact Hstate_final.
      }
      {
        pose proof
          (cadence_timed_step_star_conductor_completed_member_preserved_for_started_node
             (net:=net_after) (net':=net) (tr:=post)
             v (st:=st_after) (st':=st_final)
             Hsuffix Hstarted_after Hstate_after Hstate_final)
          as Hpreserved.
        unfold cadence_conductor_completed_member_preserved in Hpreserved.
        exact (Hpreserved slot_no Hmember).
      }
    Qed.

    Lemma cadence_completed_observation_implies_opened_by_time
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (t : GlobalTime) (slot_no : nat) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      cadence_slot_completed_by_time tr t v slot_no ->
      cadence_slot_number_opened_by_time tr t v slot_no.
    Proof.
      intros Hexec Hhonest Hcompleted.
      destruct Hcompleted as [ev_completed
        [Hin_completed [Htime_completed Hout_completed]]].
      change
        (@event_outputs
           CadenceTimedParamsT v
           (COutputChorus (MOutputCompleted slot_no)) ev_completed)
        in Hout_completed.
      unfold initialized_timed_execution in Hexec.
      destruct
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev_completed
           Hexec Hin_completed)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hprefix Hinit_state)
        as [st_before Hstate_before].
      pose proof
        (cadence_timed_step_completed_output_opened_pre_state
           (net:=net_before) (net':=net_after) (ev:=ev_completed)
           v (st:=st_before) slot_no
           Hstep Hstate_before Hout_completed)
        as Hopened_before.
      destruct
        (cadence_timed_step_star_opened_slots_source_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state)
           (st':=st_before) v
           Hprefix Hinit_state Hstate_before
           slot_no Hopened_before)
        as [Hopened_initial
          | [ev_opened [opened
             [Hin_opened [Hslot_opened Hout_opened]]]]].
      {
        simpl in Hopened_initial.
        discriminate.
      }
      {
        exists opened.
        split.
        {
          exact Hslot_opened.
        }
        {
          exists ev_opened.
          split.
          {
            rewrite Htr.
            apply in_app_iff.
            left.
            exact Hin_opened.
          }
          split.
          {
            pose proof
              (@event_time_in_timed_step_star_bounds
                 CadenceTimedParamsT
                 (@timed_init_network CadenceTimedParamsT)
                 net_before pre ev_opened
                 Hprefix Hin_opened)
            as [_ Hopened_before_net].
            destruct (timed_step_time Hstep) as [Hstep_after _].
            eapply Nat.le_trans.
            {
              exact Hopened_before_net.
            }
            {
              eapply Nat.le_trans.
              {
                apply Nat.lt_le_incl.
                exact Hstep_after.
              }
              {
                exact Htime_completed.
              }
            }
          }
          {
            change
              (cadence_chorus_event_outputs
                 v (MOutputOpened opened) ev_opened).
            exact Hout_opened.
          }
        }
      }
    Qed.

    Lemma cadence_public_completed_observation_timer_source
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (t : GlobalTime) (slot_no : nat) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      @cadence_honest_node Validator node_is_honest v ->
      cadence_slot_completed_by_time tr t v slot_no ->
      exists opened ev fired,
        slot_number opened = slot_no /\
        In ev tr /\
        te_time ev <= t /\
        @event_outputs
          CadenceTimedParamsT v (COutputChorus (MOutputOpened opened)) ev /\
        cadence_open_slot_timer_event v fired ev /\
        slot_no <= slot_number fired.
    Proof.
      intros Hexec Henv Hhonest Hcompleted.
      pose proof Hhonest as Hhonest_bool.
      unfold cadence_honest_node in Hhonest_bool.
      eapply cadence_public_opened_observation_timer_source.
      {
        exact Hexec.
      }
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        eapply cadence_completed_observation_implies_opened_by_time.
        {
          exact Hexec.
        }
        {
          exact Hhonest_bool.
        }
        {
          exact Hcompleted.
        }
      }
    Qed.

    Lemma cadence_completed_skip_conflict_from_open_skip_conflict
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      (forall v_open v_skip t_open t_skip slot_no,
        @cadence_honest_node Validator node_is_honest v_open ->
        @cadence_honest_node Validator node_is_honest v_skip ->
        cadence_slot_number_opened_by_time tr t_open v_open slot_no ->
        cadence_slot_skipped_by_time tr t_skip v_skip slot_no ->
        False) ->
      forall v_complete v_skip t_complete t_skip slot_no,
        @cadence_honest_node Validator node_is_honest v_complete ->
        @cadence_honest_node Validator node_is_honest v_skip ->
        cadence_slot_completed_by_time
          tr t_complete v_complete slot_no ->
        cadence_slot_skipped_by_time
          tr t_skip v_skip slot_no ->
        False.
    Proof.
      intros Hexec Hopen_skip_conflict
        v_complete v_skip t_complete t_skip slot_no
        Hcomplete_honest Hskip_honest Hcompleted Hskipped.
      eapply Hopen_skip_conflict.
      {
        exact Hcomplete_honest.
      }
      {
        exact Hskip_honest.
      }
      {
        eapply cadence_completed_observation_implies_opened_by_time.
        {
          exact Hexec.
        }
        {
          exact Hcomplete_honest.
        }
        {
          exact Hcompleted.
        }
      }
      {
        exact Hskipped.
      }
    Qed.

    Lemma cadence_same_node_positive_completed_skipped_conflict
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (t_completed t_skipped : GlobalTime)
        (slot_no : nat) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      @cadence_honest_node Validator node_is_honest v ->
      1 <= slot_no ->
      cadence_slot_completed_by_time tr t_completed v slot_no ->
      cadence_slot_skipped_by_time tr t_skipped v slot_no ->
      False.
    Proof.
      intros Hexec Hhonest Hslot_positive Hcompleted Hskipped.
      pose proof Hhonest as Hhonest_bool.
      unfold cadence_honest_node in Hhonest_bool.
      destruct Hcompleted as [ev_completed
        [Hin_completed [Htime_completed Hout_completed]]].
      destruct Hskipped as [opened [ev_open
        [Hlt_open [Hin_open [Htime_open [Hout_open
          [Hnot_prior_open Hnot_prior_completed]]]]]]].
      destruct
        (Nat.lt_ge_cases (te_time ev_completed) (te_time ev_open))
        as [Hcompleted_before_open | Hopen_before_completed].
      {
        apply Hnot_prior_completed.
        exists ev_completed.
        repeat split; try assumption.
        lia.
      }
      unfold initialized_timed_execution in Hexec.
      destruct
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev_open
           Hexec Hin_open)
        as [pre_open [post_open [net_before_open [net_after_open
          [Htr_open [Hprefix_open [Hopen_step Hsuffix_open]]]]]]].
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest_bool.
        reflexivity.
      }
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before_open) (tr:=pre_open)
           (st:=cadence_initial_local_state) v
           Hprefix_open Hinit_state)
        as [st_before_open Hstate_before_open].
      assert
        (Hnot_opened_state :
          slot_number_opened
            slot_no
            (mls_open_slots (cls_chorus st_before_open)) = false).
      {
        destruct
          (slot_number_opened
             slot_no (mls_open_slots (cls_chorus st_before_open)))
          eqn:Hopened_state.
        {
          destruct
            (cadence_timed_step_star_opened_slots_source_for_node
               (net:=@timed_init_network CadenceTimedParamsT)
               (net':=net_before_open) (tr:=pre_open)
               (st:=cadence_initial_local_state)
               (st':=st_before_open) v
               Hprefix_open Hinit_state Hstate_before_open
               slot_no Hopened_state)
            as [Hopened_initial
              | [ev_prior [opened_prior
                 [Hin_prior [Hslot_prior Hout_prior]]]]].
          {
            simpl in Hopened_initial.
            discriminate.
          }
          {
            exfalso.
            apply Hnot_prior_open.
            exists opened_prior, ev_prior.
            split.
            {
              exact Hslot_prior.
            }
            split.
            {
              rewrite Htr_open.
              apply in_app_iff.
              left.
              exact Hin_prior.
            }
            split.
            {
              pose proof
                (@event_time_in_timed_step_star_bounds
                   CadenceTimedParamsT
                   (@timed_init_network CadenceTimedParamsT)
                   net_before_open pre_open ev_prior
                   Hprefix_open Hin_prior)
                as [_ Hprior_before_open_net].
              destruct (timed_step_time Hopen_step)
                as [Hopen_after_net _].
              apply Nat.lt_le_incl.
              eapply Nat.le_lt_trans.
              {
                exact Hprior_before_open_net.
              }
              {
                exact Hopen_after_net.
              }
            }
            {
              change
                (cadence_chorus_event_outputs
                   v (MOutputOpened opened_prior) ev_prior).
              exact Hout_prior.
            }
          }
        }
        {
          reflexivity.
        }
      }
      assert
        (Hnot_completed_state :
          slot_number_completed
            slot_no
            (mls_completed_slots (cls_chorus st_before_open)) = false).
      {
        destruct
          (slot_number_completed
             slot_no (mls_completed_slots (cls_chorus st_before_open)))
          eqn:Hcompleted_state.
        {
          destruct
            (cadence_timed_step_star_completed_slots_source_for_node
               (net:=@timed_init_network CadenceTimedParamsT)
               (net':=net_before_open) (tr:=pre_open)
               (st:=cadence_initial_local_state)
               (st':=st_before_open) v
               Hprefix_open Hinit_state Hstate_before_open
               slot_no Hcompleted_state)
            as [Hcompleted_initial
              | [ev_prior [Hin_prior Hout_prior]]].
          {
            simpl in Hcompleted_initial.
            discriminate.
          }
          {
            exfalso.
            apply Hnot_prior_completed.
            exists ev_prior.
            split.
            {
              rewrite Htr_open.
              apply in_app_iff.
              left.
              exact Hin_prior.
            }
            split.
            {
              pose proof
                (@event_time_in_timed_step_star_bounds
                   CadenceTimedParamsT
                   (@timed_init_network CadenceTimedParamsT)
                   net_before_open pre_open ev_prior
                   Hprefix_open Hin_prior)
                as [_ Hprior_before_open_net].
              destruct (timed_step_time Hopen_step)
                as [Hopen_after_net _].
              apply Nat.lt_le_incl.
              eapply Nat.le_lt_trans.
              {
                exact Hprior_before_open_net.
              }
              {
                exact Hopen_after_net.
              }
            }
            {
              change
                (cadence_chorus_event_outputs
                   v (MOutputCompleted slot_no) ev_prior).
              exact Hout_prior.
            }
          }
        }
        {
          reflexivity.
        }
      }
      change
        (@event_outputs
           CadenceTimedParamsT v
           (COutputChorus (MOutputOpened opened)) ev_open)
        in Hout_open.
      destruct
        (cadence_timed_step_opened_output_skips_lower_unresolved
           (net:=net_before_open) (net':=net_after_open)
             (ev:=ev_open) (st:=st_before_open)
             v opened (slot_no:=slot_no)
             Hopen_step Hstate_before_open Hout_open
             (fun lower Hslot Hout_lower =>
                Hnot_prior_open
                  (ex_intro _ lower
                    (ex_intro _ ev_open
                      (conj Hslot
                        (conj Hin_open
                          (conj (Nat.le_refl _)
                            Hout_lower))))))
             Hslot_positive Hlt_open Hnot_opened_state Hnot_completed_state)
          as [st_after_open [Hstate_after_open Hskipped_after_open]].
      rewrite Htr_open in Hin_completed.
      apply in_app_iff in Hin_completed.
      destruct Hin_completed as [Hin_completed_pre | Hin_completed_here_post].
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             CadenceTimedParamsT
             (@timed_init_network CadenceTimedParamsT)
             net_before_open pre_open ev_completed
             Hprefix_open Hin_completed_pre)
          as [_ Hcompleted_before_open_net].
        destruct (timed_step_time Hopen_step) as [Hopen_after_net _].
        pose proof
          (Nat.le_lt_trans
             _ _ _ Hcompleted_before_open_net Hopen_after_net)
          as Hcompleted_before_open.
        exact
          (Nat.lt_irrefl
             (te_time ev_completed)
             (Nat.lt_le_trans
                _ _ _ Hcompleted_before_open Hopen_before_completed)).
      }
      simpl in Hin_completed_here_post.
      destruct Hin_completed_here_post
        as [Hcompleted_is_open | Hin_completed_post].
      {
        subst ev_completed.
        change
          (@event_outputs
             CadenceTimedParamsT v
             (COutputChorus (MOutputCompleted slot_no)) ev_open)
          in Hout_completed.
        eapply cadence_timed_step_opened_output_no_completed_output.
        {
          exact Hopen_step.
        }
        {
          exact Hstate_before_open.
        }
        {
          exact Hout_open.
        }
        {
          exact Hout_completed.
        }
      }
      {
        destruct
          (@timed_step_star_event_step
             CadenceTimedParamsT net_after_open net post_open
             ev_completed Hsuffix_open Hin_completed_post)
          as [pre_completed [post_completed
            [net_before_completed [net_after_completed
              [Hpost_decomp [Hprefix_completed
                [Hcompleted_step Hsuffix_completed]]]]]]].
        destruct
          (cadence_timed_step_star_preserves_honest_state_shape_for_node
             (net:=net_after_open) (net':=net_before_completed)
             (tr:=pre_completed) (st:=st_after_open) v
             Hprefix_completed Hstate_after_open)
          as [st_before_completed Hstate_before_completed].
        pose proof
          (cadence_timed_step_star_skipped_slots_preserved_for_node
             (net:=net_after_open) (net':=net_before_completed)
             (tr:=pre_completed) v
             (st:=st_after_open) (st':=st_before_completed)
             Hprefix_completed Hstate_after_open Hstate_before_completed)
          as Hskipped_preserved.
        unfold cadence_skipped_slots_preserved in Hskipped_preserved.
        specialize
          (Hskipped_preserved slot_no Hskipped_after_open).
        change
          (@event_outputs
             CadenceTimedParamsT v
             (COutputChorus (MOutputCompleted slot_no)) ev_completed)
          in Hout_completed.
        pose proof
          (cadence_timed_step_completed_output_not_skipped_pre_state
             (net:=net_before_completed) (net':=net_after_completed)
             (ev:=ev_completed) (st:=st_before_completed)
             v slot_no
             Hcompleted_step Hstate_before_completed Hout_completed)
          as Hnot_skipped_before_completed.
        rewrite Hnot_skipped_before_completed in Hskipped_preserved.
        discriminate.
      }
    Qed.

    Lemma cadence_same_node_positive_opened_skipped_conflict
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (t_opened t_skipped : GlobalTime)
        (slot_no : nat) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      @cadence_honest_node Validator node_is_honest v ->
      1 <= slot_no ->
      cadence_slot_number_opened_by_time tr t_opened v slot_no ->
      cadence_slot_skipped_by_time tr t_skipped v slot_no ->
      False.
    Proof.
      intros Hexec Hhonest Hslot_positive Hopened Hskipped.
      pose proof Hhonest as Hhonest_bool.
      unfold cadence_honest_node in Hhonest_bool.
      destruct Hopened as [opened_slot [Hopened_slot_no Hopened_by_time]].
      destruct Hopened_by_time as [ev_opened
        [Hin_opened [Htime_opened Hout_opened]]].
      destruct Hskipped as [higher [ev_skip
        [Hlt_skip [Hin_skip [Htime_skip [Hout_skip
          [Hnot_prior_open Hnot_prior_completed]]]]]]].
      destruct
        (Nat.le_gt_cases (te_time ev_opened) (te_time ev_skip))
        as [Hopened_before_skip | Hskip_before_opened].
      {
        apply Hnot_prior_open.
        exists opened_slot, ev_opened.
        split.
        {
          exact Hopened_slot_no.
        }
        split.
        {
          exact Hin_opened.
        }
        split.
        {
          exact Hopened_before_skip.
        }
        {
          exact Hout_opened.
        }
      }
      unfold initialized_timed_execution in Hexec.
      destruct
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev_skip
           Hexec Hin_skip)
        as [pre_skip [post_skip [net_before_skip [net_after_skip
          [Htr_skip [Hprefix_skip [Hskip_step Hsuffix_skip]]]]]]].
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest_bool.
        reflexivity.
      }
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before_skip) (tr:=pre_skip)
           (st:=cadence_initial_local_state) v
           Hprefix_skip Hinit_state)
        as [st_before_skip Hstate_before_skip].
      assert
        (Hnot_opened_state :
          slot_number_opened
            slot_no
            (mls_open_slots (cls_chorus st_before_skip)) = false).
      {
        destruct
          (slot_number_opened
             slot_no (mls_open_slots (cls_chorus st_before_skip)))
          eqn:Hopened_state.
        {
          destruct
            (cadence_timed_step_star_opened_slots_source_for_node
               (net:=@timed_init_network CadenceTimedParamsT)
               (net':=net_before_skip) (tr:=pre_skip)
               (st:=cadence_initial_local_state)
               (st':=st_before_skip) v
               Hprefix_skip Hinit_state Hstate_before_skip
               slot_no Hopened_state)
            as [Hopened_initial
              | [ev_prior [opened_prior
                 [Hin_prior [Hslot_prior Hout_prior]]]]].
          {
            simpl in Hopened_initial.
            discriminate.
          }
          {
            exfalso.
            apply Hnot_prior_open.
            exists opened_prior, ev_prior.
            split.
            {
              exact Hslot_prior.
            }
            split.
            {
              rewrite Htr_skip.
              apply in_app_iff.
              left.
              exact Hin_prior.
            }
            split.
            {
              pose proof
                (@event_time_in_timed_step_star_bounds
                   CadenceTimedParamsT
                   (@timed_init_network CadenceTimedParamsT)
                   net_before_skip pre_skip ev_prior
                   Hprefix_skip Hin_prior)
                as [_ Hprior_before_skip_net].
              destruct (timed_step_time Hskip_step)
                as [Hskip_after_net _].
              apply Nat.lt_le_incl.
              eapply Nat.le_lt_trans.
              {
                exact Hprior_before_skip_net.
              }
              {
                exact Hskip_after_net.
              }
            }
            {
              change
                (cadence_chorus_event_outputs
                   v (MOutputOpened opened_prior) ev_prior).
              exact Hout_prior.
            }
          }
        }
        {
          reflexivity.
        }
      }
      assert
        (Hnot_completed_state :
          slot_number_completed
            slot_no
            (mls_completed_slots (cls_chorus st_before_skip)) = false).
      {
        destruct
          (slot_number_completed
             slot_no (mls_completed_slots (cls_chorus st_before_skip)))
          eqn:Hcompleted_state.
        {
          destruct
            (cadence_timed_step_star_completed_slots_source_for_node
               (net:=@timed_init_network CadenceTimedParamsT)
               (net':=net_before_skip) (tr:=pre_skip)
               (st:=cadence_initial_local_state)
               (st':=st_before_skip) v
               Hprefix_skip Hinit_state Hstate_before_skip
               slot_no Hcompleted_state)
            as [Hcompleted_initial
              | [ev_prior [Hin_prior Hout_prior]]].
          {
            simpl in Hcompleted_initial.
            discriminate.
          }
          {
            exfalso.
            apply Hnot_prior_completed.
            exists ev_prior.
            split.
            {
              rewrite Htr_skip.
              apply in_app_iff.
              left.
              exact Hin_prior.
            }
            split.
            {
              pose proof
                (@event_time_in_timed_step_star_bounds
                   CadenceTimedParamsT
                   (@timed_init_network CadenceTimedParamsT)
                   net_before_skip pre_skip ev_prior
                   Hprefix_skip Hin_prior)
                as [_ Hprior_before_skip_net].
              destruct (timed_step_time Hskip_step)
                as [Hskip_after_net _].
              apply Nat.lt_le_incl.
              eapply Nat.le_lt_trans.
              {
                exact Hprior_before_skip_net.
              }
              {
                exact Hskip_after_net.
              }
            }
            {
              change
                (cadence_chorus_event_outputs
                   v (MOutputCompleted slot_no) ev_prior).
              exact Hout_prior.
            }
          }
        }
        {
          reflexivity.
        }
      }
      change
        (@event_outputs
           CadenceTimedParamsT v
           (COutputChorus (MOutputOpened higher)) ev_skip)
        in Hout_skip.
      destruct
        (cadence_timed_step_opened_output_skips_lower_unresolved
           (net:=net_before_skip) (net':=net_after_skip)
           (ev:=ev_skip) (st:=st_before_skip)
           v higher (slot_no:=slot_no)
           Hskip_step Hstate_before_skip Hout_skip
           (fun lower Hslot Hout_lower =>
              Hnot_prior_open
                (ex_intro _ lower
                  (ex_intro _ ev_skip
                    (conj Hslot
                      (conj Hin_skip
                        (conj (Nat.le_refl _)
                          Hout_lower))))))
           Hslot_positive Hlt_skip Hnot_opened_state
           Hnot_completed_state)
        as [st_after_skip [Hstate_after_skip Hskipped_after_skip]].
      rewrite Htr_skip in Hin_opened.
      apply in_app_iff in Hin_opened.
      destruct Hin_opened as [Hin_opened_pre | Hin_opened_here_post].
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             CadenceTimedParamsT
             (@timed_init_network CadenceTimedParamsT)
             net_before_skip pre_skip ev_opened
             Hprefix_skip Hin_opened_pre)
          as [_ Hopened_before_skip_net].
        destruct (timed_step_time Hskip_step) as [Hskip_after_net _].
        pose proof
          (Nat.le_lt_trans
             _ _ _ Hopened_before_skip_net Hskip_after_net)
          as Hopened_before_skip.
        exact
          (Nat.lt_irrefl
             (te_time ev_opened)
             (Nat.lt_trans
                _ _ _ Hopened_before_skip Hskip_before_opened)).
      }
      simpl in Hin_opened_here_post.
      destruct Hin_opened_here_post
        as [Hopened_is_skip | Hin_opened_post].
      {
        subst ev_opened.
        lia.
      }
      {
        destruct
          (@timed_step_star_event_step
             CadenceTimedParamsT net_after_skip net post_skip
             ev_opened Hsuffix_skip Hin_opened_post)
          as [pre_opened [post_opened
            [net_before_opened [net_after_opened
              [Hpost_decomp [Hprefix_opened
                [Hopened_step Hsuffix_opened]]]]]]].
        destruct
          (cadence_timed_step_star_preserves_honest_state_shape_for_node
             (net:=net_after_skip) (net':=net_before_opened)
             (tr:=pre_opened) (st:=st_after_skip) v
             Hprefix_opened Hstate_after_skip)
          as [st_before_opened Hstate_before_opened].
        pose proof
          (cadence_timed_step_star_skipped_slots_preserved_for_node
             (net:=net_after_skip) (net':=net_before_opened)
             (tr:=pre_opened) v
             (st:=st_after_skip) (st':=st_before_opened)
             Hprefix_opened Hstate_after_skip Hstate_before_opened)
          as Hskipped_preserved_before_opened.
        unfold cadence_skipped_slots_preserved
          in Hskipped_preserved_before_opened.
        specialize
          (Hskipped_preserved_before_opened
             slot_no Hskipped_after_skip).
        change
          (@event_outputs
             CadenceTimedParamsT v
             (COutputChorus (MOutputOpened opened_slot)) ev_opened)
          in Hout_opened.
        destruct
          (cadence_timed_step_opened_output_not_skipped_post_state
             (net:=net_before_opened) (net':=net_after_opened)
             (ev:=ev_opened) v (st:=st_before_opened)
             opened_slot
             Hopened_step Hstate_before_opened Hout_opened)
          as [st_after_opened
            [Hstate_after_opened Hnot_skipped_after_opened]].
        pose proof
          (cadence_timed_step_skipped_slots_preserved_for_node
             (net:=net_before_opened) (net':=net_after_opened)
             (ev:=ev_opened) v
             (st:=st_before_opened) (st':=st_after_opened)
             Hopened_step Hstate_before_opened Hstate_after_opened
             slot_no Hskipped_preserved_before_opened)
          as Hopened_step_preserves_skipped.
        rewrite <- Hopened_slot_no in Hopened_step_preserves_skipped.
        rewrite Hnot_skipped_after_opened
          in Hopened_step_preserves_skipped.
        discriminate.
      }
    Qed.

    Lemma cadence_log_resolution_sources_observed_by_time
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (t : GlobalTime)
        (log : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      @cadence_honest_node Validator node_is_honest v ->
      cadence_log_output_by_time tr t v log ->
      exists (completed skipped : list nat)
        (finalized : list (ProposalVector Validator Payload)),
        log_slots_resolved log completed skipped /\
        completed_slots_have_finalized_vectors completed skipped finalized /\
        (forall slot_no,
          slot_number_completed slot_no completed = true ->
          cadence_slot_completed_by_time tr t v slot_no) /\
        forall slot_no,
          slot_number_skipped slot_no skipped = true ->
          exists (pre_open post_open : list CadenceEventT)
            (ev_opened : CadenceEventT) (opened : SlotT)
            (net_before_open net_after_open : CadenceNetworkT)
            (st_before_open st_after_open : CadenceLocalStateT),
            tr = pre_open ++ ev_opened :: post_open /\
            @timed_step_star CadenceTimedParamsT
              (@timed_init_network CadenceTimedParamsT)
              net_before_open pre_open /\
            @timed_step CadenceTimedParamsT
              net_before_open net_after_open ev_opened /\
            @timed_step_star CadenceTimedParamsT
              net_after_open net post_open /\
            te_time ev_opened <= t /\
            @tn_state CadenceTimedParamsT net_before_open v =
              CadenceHonestNodeState st_before_open /\
            @tn_state CadenceTimedParamsT net_after_open v =
              CadenceHonestNodeState st_after_open /\
            slot_number_skipped
              slot_no (mls_skipped_slots (cls_chorus st_before_open)) =
              false /\
            slot_number_skipped
              slot_no (mls_skipped_slots (cls_chorus st_after_open)) =
              true /\
            slot_no < slot_number opened /\
            slot_number_opened
              slot_no (mls_open_slots (cls_chorus st_before_open)) =
              false /\
            slot_number_completed
              slot_no (mls_completed_slots (cls_chorus st_before_open)) =
              false /\
            @event_outputs
              CadenceTimedParamsT v
              (COutputChorus (MOutputOpened opened)) ev_opened.
    Proof.
      intros Hexec Hrecover_slot Hhonest Hlog_by_time.
      destruct Hlog_by_time as [ev [Hin [Htime Hout]]].
      pose proof Hhonest as Hhonest_bool.
      unfold cadence_honest_node in Hhonest_bool.
      unfold cadence_chorus_event_outputs, cadence_event_outputs in Hout.
      destruct
        (cadence_timed_trace_chorus_log_outputs_resolution_observed
           (tr:=tr) (net:=net) (v:=v) ev log
           Hexec Hhonest_bool
           Hrecover_slot Hin Hout)
        as [completed [skipped [finalized
          [Hresolved [Hcompleted_finalized
            [Hcompleted_observed Hskipped_observed]]]]]].
      exists completed, skipped, finalized.
      split.
      {
        exact Hresolved.
      }
      split.
      {
        exact Hcompleted_finalized.
      }
      split.
      {
        intros slot_no Hcompleted.
        destruct (Hcompleted_observed slot_no Hcompleted)
          as [ev_completed [Hin_completed
            [Hcompleted_time Hout_completed]]].
        exists ev_completed.
        split.
        {
          exact Hin_completed.
        }
        split.
        {
          etransitivity.
          {
            exact Hcompleted_time.
          }
          {
            exact Htime.
          }
        }
        {
          unfold cadence_chorus_event_outputs, cadence_event_outputs.
          exact Hout_completed.
        }
      }
      {
        intros slot_no Hskipped.
        destruct (Hskipped_observed slot_no Hskipped)
          as [pre_open Hskipped_source].
        destruct Hskipped_source as [post_open Hskipped_source].
        destruct Hskipped_source as [ev_opened Hskipped_source].
        destruct Hskipped_source as [opened Hskipped_source].
        destruct Hskipped_source as [net_before_open Hskipped_source].
        destruct Hskipped_source as [net_after_open Hskipped_source].
        destruct Hskipped_source as [st_before_open Hskipped_source].
        destruct Hskipped_source as [st_after_open Hskipped_source].
        destruct Hskipped_source as [Htr_open Hskipped_source].
        destruct Hskipped_source as [Hprefix_open Hskipped_source].
        destruct Hskipped_source as [Hopen_step Hskipped_source].
        destruct Hskipped_source as [Hsuffix_open Hskipped_source].
        destruct Hskipped_source as [Hopened_time Hskipped_source].
        destruct Hskipped_source as [Hstate_before_open Hskipped_source].
        destruct Hskipped_source as [Hstate_after_open Hskipped_source].
        destruct Hskipped_source as [Hnot_skipped_before_open Hskipped_source].
        destruct Hskipped_source as [Hskipped_after_open Hskipped_source].
        destruct Hskipped_source as [Hlt Hskipped_source].
        destruct Hskipped_source as [Hnot_opened Hskipped_source].
        destruct Hskipped_source as [Hnot_completed Hout_opened].
        exists pre_open, post_open, ev_opened, opened.
        exists net_before_open, net_after_open.
        exists st_before_open, st_after_open.
        repeat split; try assumption.
        etransitivity.
        {
          exact Hopened_time.
        }
        {
          exact Htime.
        }
      }
    Qed.

    Lemma cadence_log_resolution_observed_by_time
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (t : GlobalTime)
        (log : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      @cadence_honest_node Validator node_is_honest v ->
      cadence_log_output_by_time tr t v log ->
      exists (completed skipped : list nat)
        (finalized : list (ProposalVector Validator Payload)),
        log_slots_resolved log completed skipped /\
        completed_slots_have_finalized_vectors completed skipped finalized /\
        (forall slot_no,
          slot_number_completed slot_no completed = true ->
          cadence_slot_completed_by_time tr t v slot_no) /\
        forall slot_no,
          slot_number_skipped slot_no skipped = true ->
          cadence_slot_skipped_by_time tr t v slot_no.
    Proof.
      intros Hexec Hrecover_slot Hhonest Hlog_by_time.
      destruct Hlog_by_time as [ev [Hin [Htime Hout]]].
      pose proof Hhonest as Hhonest_bool.
      unfold cadence_honest_node in Hhonest_bool.
      unfold cadence_chorus_event_outputs, cadence_event_outputs in Hout.
      destruct
        (cadence_timed_trace_chorus_log_outputs_resolution_observed
           (tr:=tr) (net:=net) (v:=v) ev log
           Hexec Hhonest_bool
           Hrecover_slot Hin Hout)
        as [completed [skipped [finalized
          [Hresolved [Hcompleted_finalized
            [Hcompleted_observed Hskipped_observed]]]]]].
      exists completed, skipped, finalized.
      split.
      {
        exact Hresolved.
      }
      split.
      {
        exact Hcompleted_finalized.
      }
      split.
      {
        intros slot_no Hcompleted.
        destruct (Hcompleted_observed slot_no Hcompleted)
          as [ev_completed [Hin_completed
            [Hcompleted_time Hout_completed]]].
        exists ev_completed.
        split.
        {
          exact Hin_completed.
        }
        split.
        {
          etransitivity.
          {
            exact Hcompleted_time.
          }
          {
            exact Htime.
          }
        }
        {
          unfold cadence_chorus_event_outputs, cadence_event_outputs.
          exact Hout_completed.
        }
      }
      {
        intros slot_no Hskipped.
        destruct (Hskipped_observed slot_no Hskipped)
          as [pre_open Hskipped_source].
        destruct Hskipped_source as [post_open Hskipped_source].
        destruct Hskipped_source as [ev_opened Hskipped_source].
        destruct Hskipped_source as [opened Hskipped_source].
        destruct Hskipped_source as [net_before_open Hskipped_source].
        destruct Hskipped_source as [net_after_open Hskipped_source].
        destruct Hskipped_source as [st_before_open Hskipped_source].
        destruct Hskipped_source as [st_after_open Hskipped_source].
        destruct Hskipped_source as [Htr_open Hskipped_source].
        destruct Hskipped_source as [Hprefix_open Hskipped_source].
        destruct Hskipped_source as [Hopen_step Hskipped_source].
        destruct Hskipped_source as [Hsuffix_open Hskipped_source].
        destruct Hskipped_source as [Hopened_time Hskipped_source].
        destruct Hskipped_source as [Hstate_before_open Hskipped_source].
        destruct Hskipped_source as [Hstate_after_open Hskipped_source].
        destruct Hskipped_source as [_Hnot_skipped_before_open Hskipped_source].
        destruct Hskipped_source as [Hskipped_after_open Hskipped_source].
        destruct Hskipped_source as [Hlt Hskipped_source].
        destruct Hskipped_source as [Hnot_opened Hskipped_source].
        destruct Hskipped_source as [Hnot_completed Hout_opened].
        refine
          (cadence_skipped_observation_by_time
             (tr:=tr) (pre_open:=pre_open) (post_open:=post_open)
             (net:=net) (ev_opened:=ev_opened) opened
             (net_before_open:=net_before_open)
             (net_after_open:=net_after_open)
             (st_before_open:=st_before_open)
             (st_after_open:=st_after_open)
             (v:=v) (slot_no:=slot_no) (t:=t)
             Hhonest_bool Htr_open Hprefix_open Hopen_step Hsuffix_open
             _ Hstate_before_open Hstate_after_open Hskipped_after_open
             Hlt Hnot_opened Hnot_completed
             Hout_opened).
        etransitivity.
        {
          exact Hopened_time.
        }
        {
          exact Htime.
        }
      }
    Qed.

    Theorem cadence_timed_trace_chorus_log_outputs_append_only
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator)
        (ev_earlier ev_later : CadenceEventT)
        (log_earlier log_later : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      In ev_earlier tr ->
      In ev_later tr ->
      te_time ev_earlier <= te_time ev_later ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log_earlier))
        ev_earlier ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log_later))
        ev_later ->
      log_extends log_earlier log_later.
    Proof.
      intros Hexec Hhonest Hin_earlier Hin_later Htime
        Hout_earlier Hout_later.
      unfold initialized_timed_execution in Hexec.
      pose proof
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev_earlier
           Hexec Hin_earlier)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep_earlier Hsuffix]]]]]]].
      subst tr.
      assert
        (Hinit_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
           (validators:=validators)
           (validators_all:=validators_all)
           (validators_nodup:=validators_nodup)
           (network_delta:=network_delta)
           (phase_gap:=phase_gap)
           (clock_epsilon:=clock_epsilon)
           (proposal_root:=proposal_root)
           (proposal_chunk:=proposal_chunk)
           (proposal_merkle_proof:=proposal_merkle_proof)
           (fallback_reencoded_chunk:=fallback_reencoded_chunk)
           (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
           (decrypt_share:=decrypt_share)
           (recover_proposals:=recover_proposals)
           (fallback_decoded_root:=fallback_decoded_root)
           (sign_proposal_root:=sign_proposal_root)
           (sign_entry:=sign_entry)
           (sign_fallback_entry:=sign_fallback_entry)
           (sign_fallback_slot:=sign_fallback_slot)
           (sign_commit_entries:=sign_commit_entries)
           (valid_chunk_message:=valid_chunk_message)
           (valid_vote_message:=valid_vote_message)
           (valid_fast_metablock:=valid_fast_metablock)
           (valid_commit_vote:=valid_commit_vote)
           (valid_fast_commit_certificate:=valid_fast_commit_certificate)
           (valid_fallback_vote:=valid_fallback_vote)
           (valid_mvba_input:=valid_mvba_input)
           (valid_mvba_certificate:=valid_mvba_certificate)
           (try_fast_metablock:=try_fast_metablock)
           (try_fast_commit_certificate:=try_fast_commit_certificate)
           (try_fallback_metablock:=try_fallback_metablock)
           (conductor_config:=conductor_config)
           (acs_decision_delay:=acs_decision_delay)
           (node_is_honest:=node_is_honest)
           (cadence_byzantine_init:=cadence_byzantine_init)
           (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
           (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
           (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
           (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
           (local_clock:=local_clock)
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v Hprefix Hinit_state)
        as [st_before_earlier Hstate_before_earlier].
      destruct
        (cadence_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev_earlier)
           (st:=st_before_earlier)
           v log_earlier Hstep_earlier Hstate_before_earlier
           Hout_earlier)
        as [st_after_earlier
          [Hstate_after_earlier [Hlog_earlier Hstep_log_extends]]].
      apply List.in_app_or in Hin_later.
      destruct Hin_later as [Hin_later_pre | Hin_later_here_or_post].
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             CadenceTimedParamsT
             (@timed_init_network CadenceTimedParamsT) net_before
             pre ev_later Hprefix Hin_later_pre)
          as [_ Hlater_before].
        destruct (timed_step_time Hstep_earlier)
          as [Hearlier_after _].
        lia.
      }
      simpl in Hin_later_here_or_post.
      destruct Hin_later_here_or_post as [Heq_later | Hin_later_post].
      {
        subst ev_later.
        destruct
          (cadence_timed_step_log_output_matches_post_state
             (net:=net_before) (net':=net_after) (ev:=ev_earlier)
             (st:=st_before_earlier)
             v log_later Hstep_earlier Hstate_before_earlier Hout_later)
          as [st_after_later
            [Hstate_after_later [Hlog_later _]]].
        rewrite Hlog_earlier, Hlog_later.
        rewrite Hstate_after_earlier in Hstate_after_later.
        inversion Hstate_after_later; subst; clear Hstate_after_later.
        apply log_extends_refl.
      }
      {
        pose proof
          (@timed_step_star_event_step
             CadenceTimedParamsT net_after net post ev_later
             Hsuffix Hin_later_post)
          as [mid [post' [net_before_later [net_after_later
            [Hpost [Hmiddle [Hstep_later Hsuffix_later]]]]]]].
        destruct
          (cadence_timed_step_star_preserves_honest_state_shape_for_node
             (validators:=validators)
             (validators_all:=validators_all)
             (validators_nodup:=validators_nodup)
             (network_delta:=network_delta)
             (phase_gap:=phase_gap)
             (clock_epsilon:=clock_epsilon)
             (proposal_root:=proposal_root)
             (proposal_chunk:=proposal_chunk)
             (proposal_merkle_proof:=proposal_merkle_proof)
             (fallback_reencoded_chunk:=fallback_reencoded_chunk)
             (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
             (decrypt_share:=decrypt_share)
             (recover_proposals:=recover_proposals)
             (fallback_decoded_root:=fallback_decoded_root)
             (sign_proposal_root:=sign_proposal_root)
             (sign_entry:=sign_entry)
             (sign_fallback_entry:=sign_fallback_entry)
             (sign_fallback_slot:=sign_fallback_slot)
             (sign_commit_entries:=sign_commit_entries)
             (valid_chunk_message:=valid_chunk_message)
             (valid_vote_message:=valid_vote_message)
             (valid_fast_metablock:=valid_fast_metablock)
             (valid_commit_vote:=valid_commit_vote)
             (valid_fast_commit_certificate:=valid_fast_commit_certificate)
             (valid_fallback_vote:=valid_fallback_vote)
             (valid_mvba_input:=valid_mvba_input)
             (valid_mvba_certificate:=valid_mvba_certificate)
             (try_fast_metablock:=try_fast_metablock)
             (try_fast_commit_certificate:=try_fast_commit_certificate)
             (try_fallback_metablock:=try_fallback_metablock)
             (conductor_config:=conductor_config)
             (acs_decision_delay:=acs_decision_delay)
             (node_is_honest:=node_is_honest)
             (cadence_byzantine_init:=cadence_byzantine_init)
             (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
             (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
             (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
             (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
             (local_clock:=local_clock)
             (net:=net_after) (net':=net_before_later) (tr:=mid)
             (st:=st_after_earlier)
             v Hmiddle Hstate_after_earlier)
          as [st_before_later Hstate_before_later].
        pose proof
          (cadence_timed_step_star_honest_chorus_log_extends_for_node
             (net:=net_after) (net':=net_before_later) (tr:=mid)
             (st:=st_after_earlier) (st':=st_before_later)
             v
             Hmiddle Hstate_after_earlier Hstate_before_later)
          as Hmiddle_extends.
        destruct
          (cadence_timed_step_log_output_matches_post_state
             (net:=net_before_later) (net':=net_after_later) (ev:=ev_later)
             (st:=st_before_later)
             v log_later
             Hstep_later Hstate_before_later Hout_later)
          as [st_after_later
            [Hstate_after_later [Hlog_later Hlater_extends]]].
        rewrite Hlog_earlier, Hlog_later.
        unfold cadence_chorus_log_extends in Hmiddle_extends, Hlater_extends.
        eapply log_extends_trans.
        {
          exact Hmiddle_extends.
        }
        {
          exact Hlater_extends.
        }
      }
    Qed.

    Theorem cadence_log_append_only_property_holds
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      cadence_log_append_only_property
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        (proposal_root:=proposal_root)
        (proposal_chunk:=proposal_chunk)
        (proposal_merkle_proof:=proposal_merkle_proof)
        (fallback_reencoded_chunk:=fallback_reencoded_chunk)
        (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
        (decrypt_share:=decrypt_share)
        (recover_proposals:=recover_proposals)
        (fallback_decoded_root:=fallback_decoded_root)
        (sign_proposal_root:=sign_proposal_root)
        (sign_entry:=sign_entry)
        (sign_fallback_entry:=sign_fallback_entry)
        (sign_fallback_slot:=sign_fallback_slot)
        (sign_commit_entries:=sign_commit_entries)
        (valid_chunk_message:=valid_chunk_message)
        (valid_vote_message:=valid_vote_message)
        (valid_fast_metablock:=valid_fast_metablock)
        (valid_commit_vote:=valid_commit_vote)
        (valid_fast_commit_certificate:=valid_fast_commit_certificate)
        (valid_fallback_vote:=valid_fallback_vote)
        (valid_mvba_input:=valid_mvba_input)
        (valid_mvba_certificate:=valid_mvba_certificate)
        (try_fast_metablock:=try_fast_metablock)
        (try_fast_commit_certificate:=try_fast_commit_certificate)
        (try_fallback_metablock:=try_fallback_metablock)
        (conductor_config:=conductor_config)
        (acs_decision_delay:=acs_decision_delay)
        (cadence_byzantine_init:=cadence_byzantine_init)
        (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
        (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
        (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
        (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
        (local_clock:=local_clock)
        tr.
    Proof.
      intros Hexec v ev_earlier ev_later log_earlier log_later
        Hhonest Hin_earlier Hin_later Htime Hout_earlier Hout_later.
      unfold cadence_honest_node in Hhonest.
      unfold cadence_chorus_event_outputs, cadence_event_outputs in *.
      eapply
        (cadence_timed_trace_chorus_log_outputs_append_only
           (tr:=tr) (net:=net) (v:=v)
           ev_earlier ev_later log_earlier log_later);
        eauto.
    Qed.

    Theorem cadence_log_vectors_certified_property_holds
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      forall (v : Validator) (t : GlobalTime)
        (log : @McpLog Validator Payload),
        @cadence_honest_node Validator node_is_honest v ->
        cadence_log_output_by_time tr t v log ->
        log_vectors_satisfy
          (recovered_vector_certified
             recover_proposals valid_fast_commit_certificate
             valid_mvba_certificate)
          log.
    Proof.
      intros Hexec v t log Hhonest Hlog_by_time.
      destruct Hlog_by_time as [ev [Hin [_ Hout]]].
      unfold cadence_honest_node in Hhonest.
      unfold cadence_chorus_event_outputs, cadence_event_outputs in Hout.
      eapply
        (@cadence_timed_trace_chorus_log_outputs_vectors_satisfy
           (recovered_vector_certified
              recover_proposals valid_fast_commit_certificate
              valid_mvba_certificate)
           tr net v ev log Hexec Hhonest).
      {
        intros s entries cert Hcert.
        econstructor 1.
        exact Hcert.
      }
      {
        intros mb cert Hcert.
        econstructor 2.
        exact Hcert.
      }
      {
        exact Hin.
      }
      {
        exact Hout.
      }
    Qed.

    Theorem cadence_log_wf_property_holds
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceInternalSafetyEnvironment
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        (proposal_root:=proposal_root)
        (proposal_chunk:=proposal_chunk)
        (proposal_merkle_proof:=proposal_merkle_proof)
        (fallback_reencoded_chunk:=fallback_reencoded_chunk)
        (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
        (decrypt_share:=decrypt_share)
        (recover_proposals:=recover_proposals)
        (fallback_decoded_root:=fallback_decoded_root)
        (sign_proposal_root:=sign_proposal_root)
        (sign_entry:=sign_entry)
        (sign_fallback_entry:=sign_fallback_entry)
        (sign_fallback_slot:=sign_fallback_slot)
        (sign_commit_entries:=sign_commit_entries)
        (valid_chunk_message:=valid_chunk_message)
        (valid_vote_message:=valid_vote_message)
        (valid_fast_metablock:=valid_fast_metablock)
        (valid_commit_vote:=valid_commit_vote)
        (valid_fast_commit_certificate:=valid_fast_commit_certificate)
        (valid_fallback_vote:=valid_fallback_vote)
        (valid_mvba_input:=valid_mvba_input)
        (valid_mvba_certificate:=valid_mvba_certificate)
        (try_fast_metablock:=try_fast_metablock)
        (try_fast_commit_certificate:=try_fast_commit_certificate)
        (try_fallback_metablock:=try_fallback_metablock)
        (conductor_config:=conductor_config)
        (acs_decision_delay:=acs_decision_delay)
        (cadence_byzantine_init:=cadence_byzantine_init)
        (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
        (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
        (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
        (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
        (local_clock:=local_clock)
        tr ->
      cadence_log_wf_property
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        (proposal_root:=proposal_root)
        (proposal_chunk:=proposal_chunk)
        (proposal_merkle_proof:=proposal_merkle_proof)
        (fallback_reencoded_chunk:=fallback_reencoded_chunk)
        (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
        (decrypt_share:=decrypt_share)
        (recover_proposals:=recover_proposals)
        (fallback_decoded_root:=fallback_decoded_root)
        (sign_proposal_root:=sign_proposal_root)
        (sign_entry:=sign_entry)
        (sign_fallback_entry:=sign_fallback_entry)
        (sign_fallback_slot:=sign_fallback_slot)
        (sign_commit_entries:=sign_commit_entries)
        (valid_chunk_message:=valid_chunk_message)
        (valid_vote_message:=valid_vote_message)
        (valid_fast_metablock:=valid_fast_metablock)
        (valid_commit_vote:=valid_commit_vote)
        (valid_fast_commit_certificate:=valid_fast_commit_certificate)
        (valid_fallback_vote:=valid_fallback_vote)
        (valid_mvba_input:=valid_mvba_input)
        (valid_mvba_certificate:=valid_mvba_certificate)
        (try_fast_metablock:=try_fast_metablock)
        (try_fast_commit_certificate:=try_fast_commit_certificate)
        (try_fallback_metablock:=try_fallback_metablock)
        (conductor_config:=conductor_config)
        (acs_decision_delay:=acs_decision_delay)
        (cadence_byzantine_init:=cadence_byzantine_init)
        (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
        (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
        (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
        (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
        (local_clock:=local_clock)
        tr.
    Proof.
      intros Hexec Henv v t log Hhonest Hlog_output.
      destruct Hlog_output as [ev [Hin [_ Hout]]].
      unfold cadence_honest_node in Hhonest.
      unfold cadence_chorus_event_outputs, cadence_event_outputs in Hout.
      split.
      {
        eapply cadence_timed_trace_chorus_log_outputs_wf;
          eauto.
        exact (cadence_recover_proposals_wf Henv).
      }
      {
        unfold cadence_log_uses_scheduled_slots.
        eapply cadence_timed_trace_chorus_log_outputs_use_slots;
          eauto.
        {
          exact (cadence_recover_proposals_slot Henv).
        }
        {
          exact (cadence_fast_commit_certificate_scheduled Henv).
        }
        {
          exact (cadence_mvba_certificate_scheduled Henv).
        }
      }
    Qed.

    Theorem cadence_finalization_wf_property_holds
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceInternalSafetyEnvironment tr ->
      cadence_finalization_wf_property tr.
    Proof.
      intros Hexec Henv v t pv Hhonest Hfinalized.
      destruct Hfinalized as [ev [Hin [_ Hout]]].
      unfold cadence_honest_node in Hhonest.
      unfold cadence_chorus_event_outputs, cadence_event_outputs in Hout.
      unfold cadence_slot_in_schedule.
      eapply cadence_timed_trace_chorus_finalized_outputs_wf;
        eauto.
      {
        exact (cadence_recover_proposals_wf Henv).
      }
      {
        exact (cadence_recover_proposals_slot Henv).
      }
      {
        exact (cadence_fast_commit_certificate_scheduled Henv).
      }
      {
        exact (cadence_mvba_certificate_scheduled Henv).
      }
    Qed.

    Theorem cadence_finalization_consistency_property_holds
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceInternalSafetyEnvironment tr ->
      cadence_finalization_consistency_property tr.
    Proof.
      intros Hexec Henv v1 v2 t1 t2 pv1 pv2
        Hhonest1 Hhonest2 Hfinalized1 Hfinalized2 Hsame_number.
      destruct Hfinalized1 as [ev1 [Hin1 [_ Hout1]]].
      destruct Hfinalized2 as [ev2 [Hin2 [_ Hout2]]].
      unfold cadence_honest_node in Hhonest1, Hhonest2.
      unfold cadence_chorus_event_outputs, cadence_event_outputs in Hout1, Hout2.
      pose proof
        (@cadence_timed_trace_chorus_finalized_outputs_wf
           (slot_in_schedule (acs_slot_at conductor_config))
           tr net v1 ev1 pv1 Hexec Hhonest1
           (cadence_recover_proposals_wf Henv)
           (cadence_recover_proposals_slot Henv)
           (cadence_fast_commit_certificate_scheduled Henv)
           (cadence_mvba_certificate_scheduled Henv)
           Hin1 Hout1)
        as [_ Hslot1].
      pose proof
        (@cadence_timed_trace_chorus_finalized_outputs_wf
           (slot_in_schedule (acs_slot_at conductor_config))
           tr net v2 ev2 pv2 Hexec Hhonest2
           (cadence_recover_proposals_wf Henv)
           (cadence_recover_proposals_slot Henv)
           (cadence_fast_commit_certificate_scheduled Henv)
           (cadence_mvba_certificate_scheduled Henv)
           Hin2 Hout2)
        as [_ Hslot2].
      assert
        (Hcert1 :
          recovered_vector_certified
            recover_proposals valid_fast_commit_certificate
            valid_mvba_certificate pv1).
      {
        refine
          (@cadence_timed_trace_chorus_finalized_outputs_vectors_satisfy
             (fun pv =>
                recovered_vector_certified
                  recover_proposals valid_fast_commit_certificate
                  valid_mvba_certificate pv)
             tr net v1 ev1 pv1 Hexec Hhonest1 _ _ Hin1 Hout1).
        {
          intros s entries cert Hcert.
          econstructor 1.
          exact Hcert.
        }
        {
          intros mb cert Hcert.
          econstructor 2.
          exact Hcert.
        }
      }
      assert
        (Hcert2 :
          recovered_vector_certified
            recover_proposals valid_fast_commit_certificate
            valid_mvba_certificate pv2).
      {
        refine
          (@cadence_timed_trace_chorus_finalized_outputs_vectors_satisfy
             (fun pv =>
                recovered_vector_certified
                  recover_proposals valid_fast_commit_certificate
                  valid_mvba_certificate pv)
             tr net v2 ev2 pv2 Hexec Hhonest2 _ _ Hin2 Hout2).
        {
          intros s entries cert Hcert.
          econstructor 1.
          exact Hcert.
        }
        {
          intros mb cert Hcert.
          econstructor 2.
          exact Hcert.
        }
      }
      assert (Hsame_slot : pv_slot pv1 = pv_slot pv2).
      {
        unfold slot_in_schedule in Hslot1, Hslot2.
        destruct Hslot1 as [_ Hslot1].
        destruct Hslot2 as [_ Hslot2].
        rewrite <- Hslot1.
        rewrite <- Hslot2.
        rewrite Hsame_number.
        reflexivity.
      }
      eapply recovered_vector_certified_same_slot_identical; eauto.
      {
        exact (cadence_fast_commit_certificate_agreement Henv).
      }
      {
        exact (cadence_mvba_certificate_agreement Henv).
      }
      {
        exact (cadence_fast_mvba_certificate_agreement Henv).
      }
      {
        exact (cadence_recover_proposals_slot Henv).
      }
    Qed.

    Theorem cadence_log_consistency_property_holds_from_no_complete_skip_conflict
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceInternalSafetyEnvironment tr ->
      (forall v_complete v_skip t_complete t_skip slot_no,
        @cadence_honest_node Validator node_is_honest v_complete ->
        @cadence_honest_node Validator node_is_honest v_skip ->
        cadence_slot_completed_by_time
          tr t_complete v_complete slot_no ->
        cadence_slot_skipped_by_time
          tr t_skip v_skip slot_no ->
        False) ->
      cadence_log_consistency_property tr.
    Proof.
      intros Hexec Henv Hcomplete_skip_conflict.
      pose proof (cadence_fast_commit_certificate_agreement Henv)
        as Hfast_agree.
      pose proof (cadence_mvba_certificate_agreement Henv)
        as Hmvba_agree.
      pose proof (cadence_fast_mvba_certificate_agreement Henv)
        as Hfast_mvba_agree.
      pose proof (cadence_recover_proposals_slot Henv)
        as Hrecover_slot.
      unfold cadence_log_consistency_property.
      intros v1 v2 t1 t2 log1 log2
        Hhonest1 Hhonest2 Hlog_by_time1 Hlog_by_time2.
      destruct
        (cadence_log_resolution_observed_by_time
           (tr:=tr) (net:=net) (v:=v1) (t:=t1) (log:=log1)
           Hexec Hrecover_slot Hhonest1 Hlog_by_time1)
        as [completed1 [skipped1 [finalized1
          [Hresolved1 [Hcompleted_finalized1
            [Hcompleted_observed1 Hskipped_observed1]]]]]].
      destruct
        (cadence_log_resolution_observed_by_time
           (tr:=tr) (net:=net) (v:=v2) (t:=t2) (log:=log2)
           Hexec Hrecover_slot Hhonest2 Hlog_by_time2)
        as [completed2 [skipped2 [finalized2
          [Hresolved2 [Hcompleted_finalized2
            [Hcompleted_observed2 Hskipped_observed2]]]]]].
      pose proof
        (cadence_log_wf_property_holds
           (tr:=tr) (net:=net) Hexec Henv)
        as Hwf_property.
      destruct
        (Hwf_property v1 t1 log1 Hhonest1 Hlog_by_time1)
        as [Hwf1 Huses1].
      destruct
        (Hwf_property v2 t2 log2 Hhonest2 Hlog_by_time2)
        as [Hwf2 Huses2].
      unfold cadence_log_uses_scheduled_slots in Huses1, Huses2.
      pose proof
        (cadence_log_vectors_certified_property_holds
           (tr:=tr) (net:=net) (v:=v1) (t:=t1) (log:=log1)
           Hexec Hhonest1 Hlog_by_time1)
        as Hcert1.
      pose proof
        (cadence_log_vectors_certified_property_holds
           (tr:=tr) (net:=net) (v:=v2) (t:=t2) (log:=log2)
           Hexec Hhonest2 Hlog_by_time2)
        as Hcert2.
      assert
        (Hcross12 :
          completed_skipped_cross_conflict_free completed1 skipped2).
      {
        unfold completed_skipped_cross_conflict_free.
        intros slot_no Hcompleted Hskipped.
        eapply Hcomplete_skip_conflict.
        {
          exact Hhonest1.
        }
        {
          exact Hhonest2.
        }
        {
          exact (Hcompleted_observed1 slot_no Hcompleted).
        }
        {
          exact (Hskipped_observed2 slot_no Hskipped).
        }
      }
      assert
        (Hcross21 :
          completed_skipped_cross_conflict_free completed2 skipped1).
      {
        unfold completed_skipped_cross_conflict_free.
        intros slot_no Hcompleted Hskipped.
        eapply Hcomplete_skip_conflict.
        {
          exact Hhonest2.
        }
        {
          exact Hhonest1.
        }
        {
          exact (Hcompleted_observed2 slot_no Hcompleted).
        }
        {
          exact (Hskipped_observed1 slot_no Hskipped).
        }
      }
      refine
        (@logs_consistent_from_resolved_certified
           Validator Payload Root Sig FastCommitCert MvbaCert _
           recover_proposals valid_fast_commit_certificate
           valid_mvba_certificate
           (slot_in_schedule (acs_slot_at conductor_config))
           _ Hfast_agree Hmvba_agree Hfast_mvba_agree Hrecover_slot
           log1 log2 completed1 skipped1 completed2 skipped2
           Hresolved1 Hresolved2 Hwf1 Hwf2 Huses1 Huses2
           Hcert1 Hcert2 Hcross12 Hcross21).
      intros s s' Hs Hs' Hnum.
      unfold slot_in_schedule in Hs, Hs'.
      destruct Hs as [_ Hs].
      destruct Hs' as [_ Hs'].
      rewrite <- Hs.
      rewrite <- Hs'.
      rewrite Hnum.
      reflexivity.
    Qed.

    Theorem cadence_safety_property_holds_from_no_complete_skip_conflict
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceInternalSafetyEnvironment tr ->
      (forall v_complete v_skip t_complete t_skip slot_no,
        @cadence_honest_node Validator node_is_honest v_complete ->
        @cadence_honest_node Validator node_is_honest v_skip ->
        cadence_slot_completed_by_time
          tr t_complete v_complete slot_no ->
        cadence_slot_skipped_by_time
          tr t_skip v_skip slot_no ->
        False) ->
      cadence_safety_property tr.
    Proof.
      intros Hexec Henv Hcomplete_skip_conflict.
      unfold cadence_safety_property.
      split.
      {
        eapply cadence_log_wf_property_holds; eauto.
      }
      {
        split.
        {
          eapply cadence_log_append_only_property_holds; eauto.
        }
        {
          eapply cadence_log_consistency_property_holds_from_no_complete_skip_conflict;
            eauto.
        }
      }
    Qed.

    Theorem cadence_public_safety_property_holds_from_no_complete_skip_conflict
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceInternalSafetyEnvironment tr ->
      (forall v_complete v_skip t_complete t_skip slot_no,
        @cadence_honest_node Validator node_is_honest v_complete ->
        @cadence_honest_node Validator node_is_honest v_skip ->
        cadence_slot_completed_by_time
          tr t_complete v_complete slot_no ->
        cadence_slot_skipped_by_time
          tr t_skip v_skip slot_no ->
        False) ->
      cadence_public_safety_property tr.
    Proof.
      intros Hexec Henv Hcomplete_skip_conflict.
      unfold cadence_public_safety_property.
      split.
      {
        eapply cadence_safety_property_holds_from_no_complete_skip_conflict;
          eauto.
      }
      {
        split.
        {
          eapply cadence_finalization_wf_property_holds; eauto.
        }
        {
          eapply cadence_finalization_consistency_property_holds; eauto.
        }
      }
    Qed.

    Theorem cadence_log_wf_property_holds_from_public_environment
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      cadence_log_wf_property tr.
    Proof.
      intros Hexec Henv v t log Hhonest Hlog_output.
      destruct Hlog_output as [ev [Hin [_ Hout]]].
      unfold cadence_honest_node in Hhonest.
      unfold cadence_chorus_event_outputs, cadence_event_outputs in Hout.
      split.
      {
        eapply cadence_timed_trace_chorus_log_outputs_wf;
          eauto.
        exact (cadence_public_recover_proposals_wf Henv).
      }
      {
        unfold cadence_log_uses_scheduled_slots.
        eapply cadence_timed_trace_chorus_log_outputs_use_slots;
          eauto.
        {
          exact (cadence_public_recover_proposals_slot Henv).
        }
        {
          exact (cadence_public_fast_commit_certificate_scheduled Henv).
        }
        {
          exact (cadence_public_mvba_certificate_scheduled Henv).
        }
      }
    Qed.

    Theorem cadence_finalization_wf_property_holds_from_public_environment
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      cadence_finalization_wf_property tr.
    Proof.
      intros Hexec Henv v t pv Hhonest Hfinalized.
      destruct Hfinalized as [ev [Hin [_ Hout]]].
      unfold cadence_honest_node in Hhonest.
      unfold cadence_chorus_event_outputs, cadence_event_outputs in Hout.
      unfold cadence_slot_in_schedule.
      eapply cadence_timed_trace_chorus_finalized_outputs_wf;
        eauto.
      {
        exact (cadence_public_recover_proposals_wf Henv).
      }
      {
        exact (cadence_public_recover_proposals_slot Henv).
      }
      {
        exact (cadence_public_fast_commit_certificate_scheduled Henv).
      }
      {
        exact (cadence_public_mvba_certificate_scheduled Henv).
      }
    Qed.

    Theorem cadence_finalization_consistency_property_holds_from_public_environment
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      cadence_finalization_consistency_property tr.
    Proof.
      intros Hexec Henv v1 v2 t1 t2 pv1 pv2
        Hhonest1 Hhonest2 Hfinalized1 Hfinalized2 Hsame_number.
      destruct Hfinalized1 as [ev1 [Hin1 [_ Hout1]]].
      destruct Hfinalized2 as [ev2 [Hin2 [_ Hout2]]].
      unfold cadence_honest_node in Hhonest1, Hhonest2.
      unfold cadence_chorus_event_outputs, cadence_event_outputs in Hout1, Hout2.
      pose proof
        (@cadence_timed_trace_chorus_finalized_outputs_wf
           (slot_in_schedule (acs_slot_at conductor_config))
           tr net v1 ev1 pv1 Hexec Hhonest1
           (cadence_public_recover_proposals_wf Henv)
           (cadence_public_recover_proposals_slot Henv)
           (cadence_public_fast_commit_certificate_scheduled Henv)
           (cadence_public_mvba_certificate_scheduled Henv)
           Hin1 Hout1)
        as [_ Hslot1].
      pose proof
        (@cadence_timed_trace_chorus_finalized_outputs_wf
           (slot_in_schedule (acs_slot_at conductor_config))
           tr net v2 ev2 pv2 Hexec Hhonest2
           (cadence_public_recover_proposals_wf Henv)
           (cadence_public_recover_proposals_slot Henv)
           (cadence_public_fast_commit_certificate_scheduled Henv)
           (cadence_public_mvba_certificate_scheduled Henv)
           Hin2 Hout2)
        as [_ Hslot2].
      assert
        (Hcert1 :
          recovered_vector_certified
            recover_proposals valid_fast_commit_certificate
            valid_mvba_certificate pv1).
      {
        refine
          (@cadence_timed_trace_chorus_finalized_outputs_vectors_satisfy
             (fun pv =>
                recovered_vector_certified
                  recover_proposals valid_fast_commit_certificate
                  valid_mvba_certificate pv)
             tr net v1 ev1 pv1 Hexec Hhonest1 _ _ Hin1 Hout1).
        {
          intros s entries cert Hcert.
          econstructor 1.
          exact Hcert.
        }
        {
          intros mb cert Hcert.
          econstructor 2.
          exact Hcert.
        }
      }
      assert
        (Hcert2 :
          recovered_vector_certified
            recover_proposals valid_fast_commit_certificate
            valid_mvba_certificate pv2).
      {
        refine
          (@cadence_timed_trace_chorus_finalized_outputs_vectors_satisfy
             (fun pv =>
                recovered_vector_certified
                  recover_proposals valid_fast_commit_certificate
                  valid_mvba_certificate pv)
             tr net v2 ev2 pv2 Hexec Hhonest2 _ _ Hin2 Hout2).
        {
          intros s entries cert Hcert.
          econstructor 1.
          exact Hcert.
        }
        {
          intros mb cert Hcert.
          econstructor 2.
          exact Hcert.
        }
      }
      assert (Hsame_slot : pv_slot pv1 = pv_slot pv2).
      {
        unfold slot_in_schedule in Hslot1, Hslot2.
        destruct Hslot1 as [_ Hslot1].
        destruct Hslot2 as [_ Hslot2].
        rewrite <- Hslot1.
        rewrite <- Hslot2.
        rewrite Hsame_number.
        reflexivity.
      }
      eapply recovered_vector_certified_same_slot_identical; eauto.
      {
        exact (cadence_public_fast_commit_certificate_agreement Henv).
      }
      {
        exact (cadence_public_mvba_certificate_agreement Henv).
      }
      {
        exact (cadence_public_fast_mvba_certificate_agreement Henv).
      }
      {
        exact (cadence_public_recover_proposals_slot Henv).
      }
    Qed.

    Theorem cadence_log_consistency_property_holds_from_public_environment_and_no_complete_skip_conflict
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      (forall v_complete v_skip t_complete t_skip slot_no,
        @cadence_honest_node Validator node_is_honest v_complete ->
        @cadence_honest_node Validator node_is_honest v_skip ->
        cadence_slot_completed_by_time
          tr t_complete v_complete slot_no ->
        cadence_slot_skipped_by_time
          tr t_skip v_skip slot_no ->
        False) ->
      cadence_log_consistency_property tr.
    Proof.
      intros Hexec Henv Hcomplete_skip_conflict.
      pose proof (cadence_public_fast_commit_certificate_agreement Henv)
        as Hfast_agree.
      pose proof (cadence_public_mvba_certificate_agreement Henv)
        as Hmvba_agree.
      pose proof (cadence_public_fast_mvba_certificate_agreement Henv)
        as Hfast_mvba_agree.
      pose proof (cadence_public_recover_proposals_slot Henv)
        as Hrecover_slot.
      unfold cadence_log_consistency_property.
      intros v1 v2 t1 t2 log1 log2
        Hhonest1 Hhonest2 Hlog_by_time1 Hlog_by_time2.
      destruct
        (cadence_log_resolution_observed_by_time
           (tr:=tr) (net:=net) (v:=v1) (t:=t1) (log:=log1)
           Hexec Hrecover_slot Hhonest1 Hlog_by_time1)
        as [completed1 [skipped1 [finalized1
          [Hresolved1 [Hcompleted_finalized1
            [Hcompleted_observed1 Hskipped_observed1]]]]]].
      destruct
        (cadence_log_resolution_observed_by_time
           (tr:=tr) (net:=net) (v:=v2) (t:=t2) (log:=log2)
           Hexec Hrecover_slot Hhonest2 Hlog_by_time2)
        as [completed2 [skipped2 [finalized2
          [Hresolved2 [Hcompleted_finalized2
            [Hcompleted_observed2 Hskipped_observed2]]]]]].
      pose proof
        (cadence_log_wf_property_holds_from_public_environment
           (tr:=tr) (net:=net) Hexec Henv)
        as Hwf_property.
      destruct
        (Hwf_property v1 t1 log1 Hhonest1 Hlog_by_time1)
        as [Hwf1 Huses1].
      destruct
        (Hwf_property v2 t2 log2 Hhonest2 Hlog_by_time2)
        as [Hwf2 Huses2].
      unfold cadence_log_uses_scheduled_slots in Huses1, Huses2.
      pose proof
        (cadence_log_vectors_certified_property_holds
           (tr:=tr) (net:=net) (v:=v1) (t:=t1) (log:=log1)
           Hexec Hhonest1 Hlog_by_time1)
        as Hcert1.
      pose proof
        (cadence_log_vectors_certified_property_holds
           (tr:=tr) (net:=net) (v:=v2) (t:=t2) (log:=log2)
           Hexec Hhonest2 Hlog_by_time2)
        as Hcert2.
      assert
        (Hcross12 :
          completed_skipped_cross_conflict_free completed1 skipped2).
      {
        unfold completed_skipped_cross_conflict_free.
        intros slot_no Hcompleted Hskipped.
        eapply Hcomplete_skip_conflict.
        {
          exact Hhonest1.
        }
        {
          exact Hhonest2.
        }
        {
          exact (Hcompleted_observed1 slot_no Hcompleted).
        }
        {
          exact (Hskipped_observed2 slot_no Hskipped).
        }
      }
      assert
        (Hcross21 :
          completed_skipped_cross_conflict_free completed2 skipped1).
      {
        unfold completed_skipped_cross_conflict_free.
        intros slot_no Hcompleted Hskipped.
        eapply Hcomplete_skip_conflict.
        {
          exact Hhonest2.
        }
        {
          exact Hhonest1.
        }
        {
          exact (Hcompleted_observed2 slot_no Hcompleted).
        }
        {
          exact (Hskipped_observed1 slot_no Hskipped).
        }
      }
      refine
        (@logs_consistent_from_resolved_certified
           Validator Payload Root Sig FastCommitCert MvbaCert _
           recover_proposals valid_fast_commit_certificate
           valid_mvba_certificate
           (slot_in_schedule (acs_slot_at conductor_config))
           _ Hfast_agree Hmvba_agree Hfast_mvba_agree Hrecover_slot
           log1 log2 completed1 skipped1 completed2 skipped2
           Hresolved1 Hresolved2 Hwf1 Hwf2 Huses1 Huses2
           Hcert1 Hcert2 Hcross12 Hcross21).
      intros s s' Hs Hs' Hnum.
      unfold slot_in_schedule in Hs, Hs'.
      destruct Hs as [_ Hs].
      destruct Hs' as [_ Hs'].
      rewrite <- Hs.
      rewrite <- Hs'.
      rewrite Hnum.
      reflexivity.
    Qed.

    Theorem cadence_public_safety_property_holds_from_public_environment_and_no_complete_skip_conflict
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      (forall v_complete v_skip t_complete t_skip slot_no,
        @cadence_honest_node Validator node_is_honest v_complete ->
        @cadence_honest_node Validator node_is_honest v_skip ->
        cadence_slot_completed_by_time
          tr t_complete v_complete slot_no ->
        cadence_slot_skipped_by_time
          tr t_skip v_skip slot_no ->
        False) ->
      cadence_public_safety_property tr.
    Proof.
      intros Hexec Henv Hcomplete_skip_conflict.
      unfold cadence_public_safety_property.
      split.
      {
        unfold cadence_safety_property.
        split.
        {
          eapply cadence_log_wf_property_holds_from_public_environment;
            eauto.
        }
        {
          split.
          {
            eapply cadence_log_append_only_property_holds; eauto.
          }
          {
            eapply cadence_log_consistency_property_holds_from_public_environment_and_no_complete_skip_conflict;
              eauto.
          }
        }
      }
      {
        split.
        {
          eapply cadence_finalization_wf_property_holds_from_public_environment;
            eauto.
        }
        {
          eapply cadence_finalization_consistency_property_holds_from_public_environment;
            eauto.
        }
      }
    Qed.

    Theorem cadence_public_safety_property_holds_from_public_environment_and_no_open_skip_conflict
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      (forall v_open v_skip t_open t_skip slot_no,
        @cadence_honest_node Validator node_is_honest v_open ->
        @cadence_honest_node Validator node_is_honest v_skip ->
        cadence_slot_number_opened_by_time tr t_open v_open slot_no ->
        cadence_slot_skipped_by_time tr t_skip v_skip slot_no ->
        False) ->
      cadence_public_safety_property tr.
    Proof.
      intros Hexec Henv Hopen_skip_conflict.
      eapply cadence_public_safety_property_holds_from_public_environment_and_no_complete_skip_conflict.
      {
        exact Hexec.
      }
      {
        exact Henv.
      }
      {
        eapply cadence_completed_skip_conflict_from_open_skip_conflict.
        {
          exact Hexec.
        }
        {
          exact Hopen_skip_conflict.
        }
      }
    Qed.

    Theorem cadence_public_safety_property_holds_from_public_environment_and_open_skip_residual
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyPublicEnvironment tr ->
      (forall v_open v_skip t_open t_skip slot_no,
        @cadence_honest_node Validator node_is_honest v_open ->
        @cadence_honest_node Validator node_is_honest v_skip ->
        v_open <> v_skip ->
        cadence_slot_number_opened_by_time tr t_open v_open slot_no ->
        cadence_slot_skipped_by_time tr t_skip v_skip slot_no ->
        False) ->
      cadence_public_safety_property tr.
    Proof.
      intros Hexec Henv Hresidual_open_skip.
      eapply cadence_public_safety_property_holds_from_public_environment_and_no_open_skip_conflict.
      {
        exact Hexec.
      }
      {
        exact Henv.
      }
      {
        intros v_open v_skip t_open t_skip slot_no
          Hopen_honest Hskip_honest Hopened Hskipped.
        destruct (decide (v_open = v_skip)) as [Heq | Hneq].
        {
          subst v_skip.
          destruct slot_no as [| slot_no'].
          {
            pose proof
              (cadence_public_opened_slot_number_positive
                 (tr:=tr) (net:=net) (v:=v_open) (t:=t_open)
                 (slot_no:=0)
                 Hexec Henv Hopen_honest Hopened) as Hpositive.
            lia.
          }
          {
            eapply
              (cadence_same_node_positive_opened_skipped_conflict
                 (slot_no:=S slot_no')).
            {
              exact Hexec.
            }
            {
              exact Hopen_honest.
            }
            {
              apply le_n_S.
              apply Nat.le_0_l.
            }
            {
              exact Hopened.
            }
            {
              exact Hskipped.
            }
          }
        }
        {
          exact
            (Hresidual_open_skip
               v_open v_skip t_open t_skip slot_no
               Hopen_honest Hskip_honest Hneq Hopened Hskipped).
        }
      }
    Qed.

    Lemma cadence_liveness_environment_median_positive
        (GST ell conductor_open_lag timer_lag mvba_latency
         active_slot_bound queue_capacity : nat)
        (watched_slots : list SlotT)
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      CadenceInternalLivenessEnvironment
        GST ell conductor_open_lag timer_lag mvba_latency
        active_slot_bound queue_capacity watched_slots tr net ->
      cadence_acs_median_preserves_positive
        validators conductor_config.
    Proof.
      intros Henv pairs Hpositive Hquorum.
      eapply
        (cadence_conductor_median_positive
           (cadence_liveness_conductor_implementation Henv)).
      {
        intros origin first_slot Hin.
        unfold cadence_acs_pairs_positive in Hpositive.
        specialize (Hpositive (origin, first_slot) Hin).
        simpl in Hpositive.
        exact Hpositive.
      }
      {
        exact Hquorum.
      }
    Qed.

    Lemma cadence_liveness_environment_no_early_open
        (GST ell conductor_open_lag timer_lag mvba_latency
         active_slot_bound queue_capacity : nat)
        (watched_slots : list SlotT)
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (s : SlotT) (v : Validator) (ev : CadenceEventT) :
      CadenceInternalLivenessEnvironment
        GST ell conductor_open_lag timer_lag mvba_latency
        active_slot_bound queue_capacity watched_slots tr net ->
      In s watched_slots ->
      @cadence_liveness_slot_eligible Validator
        network_delta GST ell s ->
      @cadence_honest_node Validator node_is_honest v ->
      In ev tr ->
      @event_outputs CadenceTimedParamsT
        v (COutputChorus (MOutputOpened s)) ev ->
      slot_start network_delta s <= te_time ev.
    Proof.
      intros Henv Hin Heligible Hhonest Hin_ev Hopened.
      exact
        (cadence_liveness_conductor_no_early_open
           Henv (s:=s) (v:=v) ev
           Hin Heligible Hhonest Hin_ev Hopened).
    Qed.

    Lemma cadence_liveness_environment_no_honest_open_skip_conflict
        (GST ell conductor_open_lag timer_lag mvba_latency
         active_slot_bound queue_capacity : nat)
        (watched_slots : list SlotT)
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceInternalLivenessEnvironment
        GST ell conductor_open_lag timer_lag mvba_latency
        active_slot_bound queue_capacity watched_slots tr net ->
      forall v_open v_skip t_open t_skip slot_no,
        @cadence_honest_node Validator node_is_honest v_open ->
        @cadence_honest_node Validator node_is_honest v_skip ->
        cadence_slot_number_opened_by_time tr t_open v_open slot_no ->
        cadence_slot_skipped_by_time tr t_skip v_skip slot_no ->
        False.
    Proof.
      intros Hexec Henv v_open v_skip t_open t_skip slot_no
        Hopen_honest Hskip_honest Hopened Hskipped.
      destruct (decide (v_open = v_skip)) as [Heq | Hneq].
      {
        subst v_skip.
        destruct slot_no as [|slot_no'].
        {
          eapply cadence_liveness_conductor_no_honest_open_skip_conflict.
          {
            exact Henv.
          }
          {
            exact Hopen_honest.
          }
          {
            exact Hopen_honest.
          }
          {
            left.
            reflexivity.
          }
          {
            exact Hopened.
          }
          {
            exact Hskipped.
          }
        }
        {
          eapply
            (cadence_same_node_positive_opened_skipped_conflict
               (slot_no:=S slot_no')).
          {
            exact Hexec.
          }
          {
            exact Hopen_honest.
          }
          {
            apply le_n_S.
            apply Nat.le_0_l.
          }
          {
            exact Hopened.
          }
          {
            exact Hskipped.
          }
        }
      }
      {
        eapply cadence_liveness_conductor_no_honest_open_skip_conflict.
        {
          exact Henv.
        }
        {
          exact Hopen_honest.
        }
        {
          exact Hskip_honest.
        }
        {
          right.
          exact Hneq.
        }
        {
          exact Hopened.
        }
        {
          exact Hskipped.
        }
      }
    Qed.

    Lemma cadence_liveness_environment_resolves_prefix_by_deadline
        (GST ell conductor_open_lag timer_lag mvba_latency
         active_slot_bound queue_capacity : nat)
        (watched_slots : list SlotT)
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (s : SlotT) (v : Validator) (slot_no : nat) :
      CadenceInternalLivenessEnvironment
        GST ell conductor_open_lag timer_lag mvba_latency
        active_slot_bound queue_capacity watched_slots tr net ->
      In s watched_slots ->
      @cadence_liveness_slot_eligible Validator
        network_delta GST ell s ->
      @cadence_honest_node Validator node_is_honest v ->
      0 < slot_no ->
      slot_no < slot_number s ->
      cadence_slot_resolved_by_time
        tr
          (@cadence_liveness_observation_deadline Validator
             network_delta phase_gap
             conductor_open_lag mvba_latency s)
        v slot_no.
    Proof.
      intros Henv Hin Heligible Hhonest Hpositive Hlt.
      exact
        (cadence_liveness_conductor_resolves_prefix
           Henv (s:=s) (v:=v)
           Hin Heligible Hhonest Hpositive Hlt).
    Qed.

    Theorem cadence_internal_safety_adapter_holds :
      forall (tr : list CadenceEventT) (net : CadenceNetworkT),
        @initialized_timed_execution CadenceTimedParamsT tr net ->
        CadenceInternalSafetyEnvironment tr ->
        cadence_safety_property tr.
    Proof.
      intros tr net Hexec Henv.
      pose proof (cadence_safety_conductor_prefix_agreement Henv)
        as Hprefix_agreement.
      eapply cadence_safety_property_holds_from_no_complete_skip_conflict;
        eauto.
      intros v_complete v_skip t_complete t_skip slot_no
        Hcomplete_honest Hskip_honest Hcompleted Hskipped.
      destruct (decide (v_complete = v_skip)) as [Heq | Hneq].
      {
        subst v_skip.
        destruct slot_no as [|slot_no'].
        {
          exact
            (Hprefix_agreement
               v_complete v_complete t_complete t_skip 0
               Hcomplete_honest Hcomplete_honest
               (or_introl eq_refl) Hcompleted Hskipped).
        }
        {
          eapply
            (cadence_same_node_positive_completed_skipped_conflict
               (slot_no:=S slot_no')).
          {
            exact Hexec.
          }
          {
            exact Hcomplete_honest.
          }
          {
            apply le_n_S.
            apply Nat.le_0_l.
          }
          {
            exact Hcompleted.
          }
          {
            exact Hskipped.
          }
        }
      }
      {
        exact
          (Hprefix_agreement
             v_complete v_skip t_complete t_skip slot_no
             Hcomplete_honest Hskip_honest
             (or_intror Hneq) Hcompleted Hskipped).
      }
    Qed.

    Theorem cadence_internal_public_safety_adapter_holds :
      forall (tr : list CadenceEventT) (net : CadenceNetworkT),
        @initialized_timed_execution CadenceTimedParamsT tr net ->
        CadenceInternalSafetyEnvironment tr ->
        cadence_public_safety_property tr.
    Proof.
      intros tr net Hexec Henv.
      pose proof (cadence_safety_conductor_prefix_agreement Henv)
        as Hprefix_agreement.
      eapply cadence_public_safety_property_holds_from_no_complete_skip_conflict;
        eauto.
      intros v_complete v_skip t_complete t_skip slot_no
        Hcomplete_honest Hskip_honest Hcompleted Hskipped.
      destruct (decide (v_complete = v_skip)) as [Heq | Hneq].
      {
        subst v_skip.
        destruct slot_no as [|slot_no'].
        {
          exact
            (Hprefix_agreement
               v_complete v_complete t_complete t_skip 0
               Hcomplete_honest Hcomplete_honest
               (or_introl eq_refl) Hcompleted Hskipped).
        }
        {
          eapply
            (cadence_same_node_positive_completed_skipped_conflict
               (slot_no:=S slot_no')).
          {
            exact Hexec.
          }
          {
            exact Hcomplete_honest.
          }
          {
            apply le_n_S.
            apply Nat.le_0_l.
          }
          {
            exact Hcompleted.
          }
          {
            exact Hskipped.
          }
        }
      }
      {
        exact
          (Hprefix_agreement
             v_complete v_skip t_complete t_skip slot_no
             Hcomplete_honest Hskip_honest
             (or_intror Hneq) Hcompleted Hskipped).
      }
    Qed.

  End TimedCadenceSafetyProofs.
End McpCadenceSafetyProofs.
