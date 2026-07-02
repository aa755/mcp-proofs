(**
  Local proof facts about the executable MCP/Cadence handlers.

  This file starts with the log-flushing code because that is the first
  protocol-level ingredient needed for safety: a handler may reveal additional
  completed proposal vectors, but it must not rewrite an already emitted log
  prefix.
*)

From Stdlib Require Import Arith List Lia.
From stdpp Require Import base decidable.
Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.core_proofs.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpProtocolProofs.
  Context {Validator Payload : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let McpLogT : Type := McpLog Validator Payload.

  Lemma flush_completed_log_from_appends
      (fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    exists suffix,
      flush_completed_log_from
        fuel next_slot completed skipped finalized log =
      log ++ suffix.
  Proof.
    revert next_slot log.
    induction fuel as [|fuel IH]; intros next_slot log; simpl.
    { exists [].
      rewrite List.app_nil_r.
      reflexivity. }
    destruct (slot_number_resolved next_slot completed skipped) eqn:Hresolved.
    { destruct (slot_number_skipped next_slot skipped) eqn:Hskipped.
      { apply IH. }
      destruct (finalized_vector_for_slot next_slot finalized) as [pv|]
        eqn:Hfinalized.
      { destruct (IH (S next_slot) (log ++ [pv])) as [suffix Hsuffix].
        exists (pv :: suffix).
        rewrite Hsuffix.
        rewrite <- List.app_assoc.
        reflexivity. }
      apply IH. }
    exists [].
    rewrite List.app_nil_r.
    reflexivity.
  Qed.

  Lemma flush_completed_log_from_extends
      (fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_extends log
      (flush_completed_log_from
         fuel next_slot completed skipped finalized log).
  Proof.
    destruct (flush_completed_log_from_appends
                fuel next_slot completed skipped finalized log)
      as [suffix Hflush].
    rewrite Hflush.
    apply log_extends_app_right.
  Qed.

  Lemma flush_completed_log_extends
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_extends log
      (flush_completed_log completed skipped finalized log).
  Proof.
    unfold flush_completed_log.
    apply flush_completed_log_from_extends.
  Qed.
End McpProtocolProofs.

Section McpLocalStateProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let McpSlotStateT : Type :=
    @McpSlotState Validator Root Chunk MerkleProof Share Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.

  Lemma put_slot_state_preserves_log
      (s : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    mls_log (put_slot_state s slot_state st) = mls_log st.
  Proof.
    reflexivity.
  Qed.

  Lemma update_slot_state_preserves_log
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    mls_log (update_slot_state s f st) = mls_log st.
  Proof.
    reflexivity.
  Qed.

  Lemma set_pending_proposals_preserves_log
      (pending : list ProposalT) (st : McpLocalStateT) :
    mls_log (set_pending_proposals pending st) = mls_log st.
  Proof.
    reflexivity.
  Qed.

  Lemma add_pending_proposal_preserves_log
      (proposal : ProposalT) (st : McpLocalStateT) :
    mls_log (add_pending_proposal proposal st) = mls_log st.
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st));
      reflexivity.
  Qed.

  Lemma mark_completed_log_extends
      (slot_no : nat) (st : McpLocalStateT) :
    log_extends (mls_log st) (mls_log (mark_completed slot_no st)).
  Proof.
    unfold mark_completed.
    simpl.
    apply flush_completed_log_extends.
  Qed.

  Lemma mark_skipped_many_log_extends
      (slot_nos : list nat) (st : McpLocalStateT) :
    log_extends (mls_log st) (mls_log (mark_skipped_many slot_nos st)).
  Proof.
    unfold mark_skipped_many.
    simpl.
    apply flush_completed_log_extends.
  Qed.

  Lemma add_open_slot_preserves_log
      (s : SlotT) (st : McpLocalStateT) :
    mls_log (add_open_slot s st) = mls_log st.
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st); reflexivity.
  Qed.

  Lemma open_slot_and_skip_lower_log_extends
      (s : SlotT) (st : McpLocalStateT) :
    log_extends
      (mls_log st)
      (mls_log (open_slot_and_skip_lower s st)).
  Proof.
    unfold open_slot_and_skip_lower.
    pose proof
      (mark_skipped_many_log_extends
         (implicit_skipped_numbers
            s
            (mls_open_slots (add_open_slot s st))
            (mls_completed_slots (add_open_slot s st)))
         (add_open_slot s st)) as Hextends.
    rewrite add_open_slot_preserves_log in Hextends.
    exact Hextends.
  Qed.
End McpLocalStateProofs.

Section McpCommitOutputProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let SlotT : Type := Slot Validator.
  Let EntryT : Type := @Entry Validator Root.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.

  Variable recover_proposals :
    SlotT -> list EntryT -> ProposalVectorT.

  Lemma emit_commit_outputs_log_extends
      (s : SlotT) (mb : MetaBlockT) (st : McpLocalStateT) :
    log_extends
      (mls_log st)
      (mls_log
         (snd
            (@emit_commit_outputs
               Validator Payload Root Chunk MerkleProof Share Sig
               recover_proposals s mb st))).
  Proof.
    unfold emit_commit_outputs.
    simpl.
    apply flush_completed_log_extends.
  Qed.
End McpCommitOutputProofs.

Section McpTimerHandlerProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Share Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.

  Variable validators : list Validator.
  Variable network_delta phase_gap : nat.
  Variable proposal_root : ProposalT -> Root.
  Variable proposal_chunk : ProposalT -> Validator -> Chunk.
  Variable proposal_merkle_proof : ProposalT -> Validator -> MerkleProof.
  Variable fallback_reencoded_chunk :
    SlotT -> Validator -> Root -> Validator -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator ->
    list VoteMessageT -> list ChunkMessageT -> option (Root * Sig).
  Variable sign_proposal_root : Validator -> SlotT -> Root -> Sig.
  Variable sign_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.
  Variable valid_fast_metablock : MetaBlockT -> bool.
  Variable valid_mvba_input : MetaBlockT -> bool.
  Variable try_fallback_metablock :
    SlotT -> list FallbackVoteMessageT -> option MetaBlockT.

  Lemma slot_phase_step_preserves_log
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    let '(_, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    mls_log st' = mls_log st.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive.
    { destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      reflexivity. }
    reflexivity.
  Qed.

  Lemma slot_start_timer_step_preserves_log
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    mls_log st' = mls_log st.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (partition_due_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now st
         (mls_pending_proposals st)) as [remaining sent].
    simpl.
    reflexivity.
  Qed.

  Lemma slot_phase_timer_step_preserves_log
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now tm st in
    mls_log st' = mls_log st.
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    { apply slot_start_timer_step_preserves_log. }
    all:
      pose proof
        (slot_phase_step_preserves_log me now s st) as Hpreserves;
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent];
      simpl in *;
      exact Hpreserves.
  Qed.

  Lemma honest_timer_handler_preserves_log
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock now me tm st in
    mls_log st' = mls_log st.
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_preserves_log.
  Qed.
End McpTimerHandlerProofs.

Section McpInputHandlerProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let SlotT : Type := Slot Validator.
  Let EntryT : Type := @Entry Validator Root.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpInputT : Type :=
    @McpInput Validator Payload Root Sig MvbaCert.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.

  Variable validators : list Validator.
  Variable recover_proposals :
    SlotT -> list EntryT -> ProposalVectorT.
  Variable valid_mvba_input : MetaBlockT -> bool.
  Variable valid_mvba_certificate : MetaBlockT -> MvbaCert -> bool.

  Lemma honest_input_handler_log_extends
      (me : Validator) (inp : McpInputT) (st : McpLocalStateT) :
    let '(_, st', _) :=
      @honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators recover_proposals valid_mvba_input
        valid_mvba_certificate me inp st in
    log_extends (mls_log st) (mls_log st').
  Proof.
    destruct inp as [proposal|s|s mb cert]; simpl.
    { destruct
        (own_slot_proposal me proposal && negb (slot_resolved (proposal_slot proposal) st));
        simpl.
      { unfold add_pending_proposal.
        destruct (pending_proposal_seen proposal (mls_pending_proposals st));
        simpl.
        { apply log_extends_refl. }
        { apply log_extends_refl. } }
      apply log_extends_refl. }
    { destruct (slot_opened s st || slot_resolved s st); simpl.
      { apply log_extends_refl. }
      apply open_slot_and_skip_lower_log_extends. }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl.
    { destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals s mb st) as [outs st_commit] eqn:Hcommit.
      simpl.
      apply flush_completed_log_extends. }
    apply log_extends_refl.
  Qed.
End McpInputHandlerProofs.

Section McpStartupHandlerProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert : Type}.

  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.

  Lemma honest_startup_handler_preserves_log
      (me : Validator) (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert me st in
    mls_log st' = mls_log st.
  Proof.
    reflexivity.
  Qed.
End McpStartupHandlerProofs.
