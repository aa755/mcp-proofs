(**
  Pending-proposal list facts for the executable MCP model.

  The liveness proof sizes sender-fair network queues from the protocol's
  executable traffic bounds.  The slot-start timer can disseminate every due
  pending proposal, so the proof needs a small invariant: for an honest node,
  pending proposals are deduplicated by [(slot, proposer)].  This file contains
  the pure list facts behind that invariant, separated from the large liveness
  proof so they can be checked and reused independently.
*)

From Stdlib Require Import List Lia.
From stdpp Require Import base.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpPendingProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Sig}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let McpSlotStateT : Type :=
    @McpSlotState Validator Root Chunk MerkleProof Share Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.

  Variable validators : list Validator.
  Variable network_delta : nat.
  Variable proposal_root : ProposalT -> Root.
  Variable proposal_chunk : ProposalT -> Validator -> Chunk.
  Variable proposal_merkle_proof : ProposalT -> Validator -> MerkleProof.
  Variable sign_proposal_root : Validator -> SlotT -> Root -> Sig.

  Definition pending_proposal_key (proposal : ProposalT)
      : SlotT * Validator :=
    (proposal_slot proposal, proposal_proposer proposal).

  Definition pending_proposals_keys_nodup
      (pending : list ProposalT) : Prop :=
    List.NoDup (List.map pending_proposal_key pending).

  Definition mcp_pending_proposal_due_for_dissemination
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (proposal : ProposalT) : bool :=
    negb (slot_resolved (proposal_slot proposal) st) &&
    own_slot_proposal me proposal &&
    active_participating (proposal_slot proposal) st &&
    decidable.bool_decide
      (slot_start network_delta (proposal_slot proposal) <= now).

  Lemma pending_proposal_key_eq_same_pending_true
      (left right : ProposalT) :
    pending_proposal_key left = pending_proposal_key right ->
    same_pending_proposal_key left right = true.
  Proof.
    intros Hkey.
    unfold same_pending_proposal_key.
    apply decidable.bool_decide_eq_true_2.
    unfold pending_proposal_key in Hkey.
    injection Hkey as Hslot Hproposer.
    split; assumption.
  Qed.

  Lemma same_pending_proposal_key_true_pending_key_eq
      (left right : ProposalT) :
    same_pending_proposal_key left right = true ->
    pending_proposal_key left = pending_proposal_key right.
  Proof.
    intros Hsame.
    unfold same_pending_proposal_key in Hsame.
    apply decidable.bool_decide_eq_true_1 in Hsame.
    destruct Hsame as [Hslot Hproposer].
    unfold pending_proposal_key.
    f_equal; assumption.
  Qed.

  Lemma pending_proposal_seen_false_key_not_in
      (proposal : ProposalT) (pending : list ProposalT) :
    pending_proposal_seen proposal pending = false ->
    ~ In (pending_proposal_key proposal)
        (List.map pending_proposal_key pending).
  Proof.
    unfold pending_proposal_seen.
    induction pending as [| head rest IH]; simpl.
    {
      intros _ Hin.
      exact Hin.
    }
    destruct (same_pending_proposal_key proposal head) eqn:Hsame.
    {
      discriminate.
    }
    intros Hseen Hin.
    destruct Hin as [Hhead | Htail].
    {
      assert
        (Hsame_true :
          same_pending_proposal_key proposal head = true).
      {
        apply pending_proposal_key_eq_same_pending_true.
        symmetry.
        exact Hhead.
      }
      rewrite Hsame_true in Hsame.
      discriminate.
    }
    {
      apply (IH Hseen).
      exact Htail.
    }
  Qed.

  Lemma add_pending_proposal_preserves_keys_nodup
      (proposal : ProposalT) (st : McpLocalStateT) :
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup
      (mls_pending_proposals (add_pending_proposal proposal st)).
  Proof.
    unfold pending_proposals_keys_nodup.
    unfold add_pending_proposal.
    destruct
      (pending_proposal_seen proposal (mls_pending_proposals st))
      eqn:Hseen.
    {
      exact (fun Hnodup => Hnodup).
    }
    {
      intros Hnodup.
      cbn [set_pending_proposals mls_pending_proposals].
      constructor.
      {
        apply pending_proposal_seen_false_key_not_in.
        exact Hseen.
      }
      {
        exact Hnodup.
      }
    }
  Qed.

  Lemma partition_due_proposals_remaining_key_in
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (pending remaining : list ProposalT)
      (sent : list (Validator * McpMessageT))
      (key : SlotT * Validator) :
    partition_due_proposals
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root
      me now st pending = (remaining, sent) ->
    In key (List.map pending_proposal_key remaining) ->
    In key (List.map pending_proposal_key pending).
  Proof.
    revert remaining sent key.
    induction pending as [| head rest IH];
      intros remaining sent key Hpartition Hin.
    {
      simpl in Hpartition.
      inversion Hpartition; subst.
      exact Hin.
    }
    simpl in Hpartition.
    destruct
      (partition_due_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now st rest) as [remaining_rest sent_rest] eqn:Hrest.
    destruct
      (decidable.bool_decide
         (slot_resolved (proposal_slot head) st = true)).
    {
      inversion Hpartition; subst.
      simpl.
      right.
      eapply IH; eauto.
    }
    destruct
      (decidable.bool_decide
         (own_slot_proposal me head = true /\
          active_participating (proposal_slot head) st = true /\
          slot_start network_delta (proposal_slot head) <= now)).
    {
      inversion Hpartition; subst.
      simpl.
      right.
      eapply IH; eauto.
    }
    {
      inversion Hpartition; subst.
      simpl in Hin |- *.
      destruct Hin as [Hin | Hin].
      {
        left.
        exact Hin.
      }
      {
        right.
        eapply IH; eauto.
      }
    }
  Qed.

  Lemma partition_due_proposals_preserves_remaining_keys_nodup
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (pending remaining : list ProposalT)
      (sent : list (Validator * McpMessageT)) :
    partition_due_proposals
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root
      me now st pending = (remaining, sent) ->
    pending_proposals_keys_nodup pending ->
    pending_proposals_keys_nodup remaining.
  Proof.
    revert remaining sent.
    induction pending as [| head rest IH];
      intros remaining sent Hpartition Hnodup.
    {
      simpl in Hpartition.
      inversion Hpartition; subst.
      exact Hnodup.
    }
    simpl in Hpartition.
    inversion Hnodup as [| key_head keys_rest Hnotin Hnodup_rest];
      subst key_head keys_rest.
    destruct
      (partition_due_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now st rest) as [remaining_rest sent_rest] eqn:Hrest.
    destruct
      (decidable.bool_decide
         (slot_resolved (proposal_slot head) st = true)).
    {
      inversion Hpartition; subst.
      eapply IH; eauto.
    }
    destruct
      (decidable.bool_decide
         (own_slot_proposal me head = true /\
          active_participating (proposal_slot head) st = true /\
          slot_start network_delta (proposal_slot head) <= now)).
    {
      inversion Hpartition; subst.
      eapply IH; eauto.
    }
    {
      inversion Hpartition; subst.
      unfold pending_proposals_keys_nodup.
      simpl.
      constructor.
      {
        intros Hin_remaining.
        apply Hnotin.
        eapply partition_due_proposals_remaining_key_in.
        {
          exact Hrest.
        }
        {
          exact Hin_remaining.
        }
      }
      {
        eapply IH; eauto.
      }
    }
  Qed.

  Lemma own_slot_proposal_true_proposer
      (me : Validator) (proposal : ProposalT) :
    own_slot_proposal me proposal = true ->
    proposal_proposer proposal = me.
  Proof.
    unfold own_slot_proposal.
    intros Hown.
    apply decidable.bool_decide_eq_true_1 in Hown.
    exact (proj1 Hown).
  Qed.

  Lemma pending_proposal_due_true_proposer
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (proposal : ProposalT) :
    mcp_pending_proposal_due_for_dissemination
      me now st proposal = true ->
    proposal_proposer proposal = me.
  Proof.
    unfold mcp_pending_proposal_due_for_dissemination.
    intros Hdue.
    repeat rewrite Bool.andb_true_iff in Hdue.
    destruct Hdue as [[[ _ Hown] _] _].
    apply own_slot_proposal_true_proposer.
    exact Hown.
  Qed.

  Lemma pending_proposal_due_not_resolved
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (proposal : ProposalT) :
    mcp_pending_proposal_due_for_dissemination
      me now st proposal = true ->
    slot_resolved (proposal_slot proposal) st = false.
  Proof.
    unfold mcp_pending_proposal_due_for_dissemination.
    intros Hdue.
    repeat rewrite Bool.andb_true_iff in Hdue.
    destruct Hdue as [[[Hnot_resolved _] _] _].
    apply Bool.negb_true_iff in Hnot_resolved.
    exact Hnot_resolved.
  Qed.

  Lemma pending_proposal_due_active_participating
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (proposal : ProposalT) :
    mcp_pending_proposal_due_for_dissemination
      me now st proposal = true ->
    active_participating (proposal_slot proposal) st = true.
  Proof.
    unfold mcp_pending_proposal_due_for_dissemination.
    intros Hdue.
    repeat rewrite Bool.andb_true_iff in Hdue.
    destruct Hdue as [[[_ _] Hactive] _].
    exact Hactive.
  Qed.

  Lemma pending_proposal_due_slot_start_le
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (proposal : ProposalT) :
    mcp_pending_proposal_due_for_dissemination
      me now st proposal = true ->
    slot_start network_delta (proposal_slot proposal) <= now.
  Proof.
    unfold mcp_pending_proposal_due_for_dissemination.
    intros Hdue.
    repeat rewrite Bool.andb_true_iff in Hdue.
    destruct Hdue as [[[_ _] _] Hstarted].
    apply decidable.bool_decide_eq_true_1 in Hstarted.
    exact Hstarted.
  Qed.

  Lemma pending_proposal_due_proposer_member
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (proposal : ProposalT) :
    mcp_pending_proposal_due_for_dissemination
      me now st proposal = true ->
    slot_proposer_member me (proposal_slot proposal) = true.
  Proof.
    unfold mcp_pending_proposal_due_for_dissemination.
    intros Hdue.
    repeat rewrite Bool.andb_true_iff in Hdue.
    destruct Hdue as [[[_ Hown] _] _].
    unfold own_slot_proposal in Hown.
    apply decidable.bool_decide_eq_true_1 in Hown.
    exact (proj2 Hown).
  Qed.

  Lemma pending_due_slot_active_participating
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (pending : list ProposalT) (s : SlotT) :
    In s
      (List.map proposal_slot
         (List.filter
            (mcp_pending_proposal_due_for_dissemination me now st)
            pending)) ->
    active_participating s st = true.
  Proof.
    intros Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [proposal [Hslot Hin_filter]].
    apply List.filter_In in Hin_filter.
    destruct Hin_filter as [_ Hdue].
    subst s.
    eapply pending_proposal_due_active_participating.
    exact Hdue.
  Qed.

  Lemma pending_due_slots_nodup
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (pending : list ProposalT) :
    pending_proposals_keys_nodup pending ->
    List.NoDup
      (List.map proposal_slot
         (List.filter
            (mcp_pending_proposal_due_for_dissemination me now st)
            pending)).
  Proof.
    unfold pending_proposals_keys_nodup.
    induction pending as [| head rest IH]; simpl.
    {
      intros _.
      constructor.
    }
    intros Hnodup.
    inversion Hnodup as [| key_head keys_rest Hnotin Hnodup_rest];
      subst key_head keys_rest.
    destruct
      (mcp_pending_proposal_due_for_dissemination me now st head)
      eqn:Hdue_head.
    {
      simpl.
      constructor.
      {
        intros Hin_slot.
        apply List.in_map_iff in Hin_slot.
        destruct Hin_slot as [proposal [Hslot Hin_filter]].
        apply List.filter_In in Hin_filter.
        destruct Hin_filter as [Hin_rest Hdue_proposal].
        apply Hnotin.
        apply List.in_map_iff.
        exists proposal.
        split.
        {
          unfold pending_proposal_key.
          rewrite <- Hslot.
          f_equal.
          {
            rewrite
              (pending_proposal_due_true_proposer
                 me now st head Hdue_head).
            rewrite
              (pending_proposal_due_true_proposer
                 me now st proposal Hdue_proposal).
            reflexivity.
          }
        }
        {
          exact Hin_rest.
        }
      }
      {
        exact (IH Hnodup_rest).
      }
    }
    {
      exact (IH Hnodup_rest).
    }
  Qed.

  Lemma pending_due_proposals_length_le_active_slot_bound
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (pending : list ProposalT) (bound : nat) :
    pending_proposals_keys_nodup pending ->
    (forall active_slots : list SlotT,
      List.NoDup active_slots ->
      (forall s,
        In s active_slots ->
        active_participating s st = true) ->
      length active_slots <= bound) ->
    length
      (List.filter
         (mcp_pending_proposal_due_for_dissemination me now st)
         pending) <= bound.
  Proof.
    intros Hnodup Hactive_bound.
    replace
      (length
         (List.filter
            (mcp_pending_proposal_due_for_dissemination me now st)
            pending))
      with
      (length
         (List.map proposal_slot
            (List.filter
               (mcp_pending_proposal_due_for_dissemination me now st)
               pending))).
    {
      apply Hactive_bound.
      {
        apply pending_due_slots_nodup.
        exact Hnodup.
      }
      {
        intros s Hin.
        eapply pending_due_slot_active_participating.
        exact Hin.
      }
    }
    {
      rewrite List.map_length.
      reflexivity.
    }
  Qed.

  Lemma initial_mcp_local_state_pending_keys_nodup :
    pending_proposals_keys_nodup
      (mls_pending_proposals
         (@initial_mcp_local_state
            Validator Payload Root Chunk MerkleProof Share Sig)).
  Proof.
    unfold pending_proposals_keys_nodup.
    simpl.
    constructor.
  Qed.

  Lemma set_pending_proposals_preserves_keys_nodup
      (pending : list ProposalT) (st : McpLocalStateT) :
    pending_proposals_keys_nodup pending ->
    pending_proposals_keys_nodup
      (mls_pending_proposals (set_pending_proposals pending st)).
  Proof.
    simpl.
    exact (fun Hnodup => Hnodup).
  Qed.

  Lemma put_slot_state_preserves_pending_keys_nodup
      (s : SlotT) (slot_state : McpSlotStateT) (st : McpLocalStateT) :
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup
      (mls_pending_proposals (put_slot_state s slot_state st)).
  Proof.
    simpl.
    exact (fun Hnodup => Hnodup).
  Qed.

  Lemma update_slot_state_preserves_pending_keys_nodup
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup
      (mls_pending_proposals (update_slot_state s f st)).
  Proof.
    unfold update_slot_state.
    apply put_slot_state_preserves_pending_keys_nodup.
  Qed.

  Lemma add_open_slot_preserves_pending_keys_nodup
      (s : SlotT) (st : McpLocalStateT) :
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup
      (mls_pending_proposals (add_open_slot s st)).
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st); simpl; auto.
  Qed.

  Lemma mark_skipped_many_preserves_pending_keys_nodup
      (slot_nos : list nat) (st : McpLocalStateT) :
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup
      (mls_pending_proposals (mark_skipped_many slot_nos st)).
  Proof.
    simpl.
    exact (fun Hnodup => Hnodup).
  Qed.

  Lemma open_slot_and_skip_lower_preserves_pending_keys_nodup
      (s : SlotT) (st : McpLocalStateT) :
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup
      (mls_pending_proposals (open_slot_and_skip_lower s st)).
  Proof.
    unfold open_slot_and_skip_lower.
    intros Hnodup.
    apply mark_skipped_many_preserves_pending_keys_nodup.
    apply add_open_slot_preserves_pending_keys_nodup.
    exact Hnodup.
  Qed.

  Lemma emit_commit_outputs_preserves_pending_keys_nodup
      (recover_proposals :
         SlotT -> list (@Entry Validator Root) ->
         ProposalVector Validator Payload)
      (s : SlotT) (mb : @MetaBlock Validator Root Sig)
      (st st' : McpLocalStateT) (outs : list (@McpOutput Validator Payload Root Sig)) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig recover_proposals
      s mb st = (outs, st') ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold emit_commit_outputs.
    intros Hemit Hnodup.
    inversion Hemit; subst; clear Hemit.
    exact Hnodup.
  Qed.

  Lemma honest_input_handler_preserves_pending_keys_nodup
      (recover_proposals :
         SlotT -> list (@Entry Validator Root) ->
         ProposalVector Validator Payload)
      (valid_mvba_input : @MetaBlock Validator Root Sig -> bool)
      (valid_mvba_certificate :
         @MetaBlock Validator Root Sig -> MvbaCert -> bool)
      (me : Validator)
      (inp : @McpInput Validator Payload Root Sig MvbaCert)
      (st st' : McpLocalStateT)
      (outs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      me inp st = (outs, st', sent) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    destruct inp as [proposal|s|s mb cert]; simpl.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)).
      {
        intros Hhandler Hnodup.
        inversion Hhandler; subst; clear Hhandler.
        apply add_pending_proposal_preserves_keys_nodup.
        exact Hnodup.
      }
      {
        intros Hhandler Hnodup.
        inversion Hhandler; subst; clear Hhandler.
        exact Hnodup.
      }
    }
    {
      destruct (slot_opened s st || slot_resolved s st).
      {
        intros Hhandler Hnodup.
        inversion Hhandler; subst; clear Hhandler.
        exact Hnodup.
      }
      {
        intros Hhandler Hnodup.
        inversion Hhandler; subst; clear Hhandler.
        apply open_slot_and_skip_lower_preserves_pending_keys_nodup.
        exact Hnodup.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = s /\
            active_participating s st = true /\
            mss_mvba_invoked (get_slot_state s st) = true /\
            slot_finalized s st = false)) eqn:Hcommit_guard.
      {
        destruct
          (@emit_commit_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             recover_proposals s mb st)
          as [outs_commit st_commit] eqn:Hemit.
        intros Hhandler Hnodup.
        inversion Hhandler; subst; clear Hhandler.
        apply update_slot_state_preserves_pending_keys_nodup.
        unfold emit_commit_outputs in Hemit.
        inversion Hemit; subst; clear Hemit.
        exact Hnodup.
      }
      {
        intros Hhandler Hnodup.
        inversion Hhandler; subst; clear Hhandler.
        exact Hnodup.
      }
    }
  Qed.

  Lemma slot_phase_step_preserves_pending_keys_nodup
      (phase_gap : nat)
      (fallback_reencoded_chunk :
         SlotT -> Validator -> Root -> Validator -> Chunk)
      (fallback_reencoded_merkle_proof :
         SlotT -> Validator -> Root -> Validator -> MerkleProof)
      (decrypt_share : Validator -> SlotT -> Share)
      (fallback_decoded_root :
         Validator -> SlotT -> Validator ->
         list (@VoteMessage Validator Root Chunk MerkleProof Share Sig) ->
         list (@ChunkMessage Validator Root Chunk MerkleProof Sig) ->
         option (Root * Sig))
      (sign_entry : Validator -> @Entry Validator Root -> Sig)
      (sign_fallback_entry : Validator -> @Entry Validator Root -> Sig)
      (sign_fallback_slot : Validator -> SlotT -> Sig)
      (valid_fast_metablock : @MetaBlock Validator Root Sig -> bool)
      (valid_mvba_input : @MetaBlock Validator Root Sig -> bool)
      (try_fallback_metablock :
         SlotT -> list (@FallbackVoteMessage Validator Root Sig) ->
         option (@MetaBlock Validator Root Sig))
      (me : Validator) (now : nat) (s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator * McpMessageT)) :
    @slot_phase_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (@slot_vote_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert _ validators decrypt_share sign_entry
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote].
      destruct
        (@slot_fallback_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert _ validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (@slot_mvba_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig _
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      intros Hstep Hnodup.
      inversion Hstep; subst; clear Hstep.
      apply put_slot_state_preserves_pending_keys_nodup.
      exact Hnodup.
    }
    {
      intros Hstep Hnodup.
      inversion Hstep; subst; clear Hstep.
      exact Hnodup.
    }
  Qed.

  Lemma slot_start_timer_step_preserves_pending_keys_nodup
      (me : Validator) (now : nat) (s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    @slot_start_timer_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root
      me now s st = (outs, st', sent, timer_commands) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold slot_start_timer_step.
    destruct
      (@partition_due_proposals
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now st (mls_pending_proposals st))
      as [remaining sent_proposals] eqn:Hpartition.
    intros Hstep Hnodup.
    inversion Hstep; subst; clear Hstep.
    eapply partition_due_proposals_preserves_remaining_keys_nodup.
    {
      exact Hpartition.
    }
    {
      exact Hnodup.
    }
  Qed.

  Lemma slot_phase_timer_step_preserves_pending_keys_nodup
      (phase_gap : nat)
      (fallback_reencoded_chunk :
         SlotT -> Validator -> Root -> Validator -> Chunk)
      (fallback_reencoded_merkle_proof :
         SlotT -> Validator -> Root -> Validator -> MerkleProof)
      (decrypt_share : Validator -> SlotT -> Share)
      (fallback_decoded_root :
         Validator -> SlotT -> Validator ->
         list (@VoteMessage Validator Root Chunk MerkleProof Share Sig) ->
         list (@ChunkMessage Validator Root Chunk MerkleProof Sig) ->
         option (Root * Sig))
      (sign_entry : Validator -> @Entry Validator Root -> Sig)
      (sign_fallback_entry : Validator -> @Entry Validator Root -> Sig)
      (sign_fallback_slot : Validator -> SlotT -> Sig)
      (valid_fast_metablock : @MetaBlock Validator Root Sig -> bool)
      (valid_mvba_input : @MetaBlock Validator Root Sig -> bool)
      (try_fallback_metablock :
         SlotT -> list (@FallbackVoteMessage Validator Root Sig) ->
         option (@MetaBlock Validator Root Sig))
      (me : Validator) (now : nat) (tm : @McpTimer Validator)
      (st st' : McpLocalStateT)
      (outs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    @slot_phase_timer_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root sign_proposal_root sign_entry
      sign_fallback_entry sign_fallback_slot valid_fast_metablock
      valid_mvba_input try_fallback_metablock
      me now tm st = (outs, st', sent, timer_commands) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    {
      eapply slot_start_timer_step_preserves_pending_keys_nodup.
    }
    all:
      intros Hstep Hnodup;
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
      inversion Hstep; subst; clear Hstep;
      eapply slot_phase_step_preserves_pending_keys_nodup;
      [ exact Hphase | exact Hnodup ].
  Qed.

  Lemma honest_timer_handler_preserves_pending_keys_nodup
      (phase_gap : nat)
      (fallback_reencoded_chunk :
         SlotT -> Validator -> Root -> Validator -> Chunk)
      (fallback_reencoded_merkle_proof :
         SlotT -> Validator -> Root -> Validator -> MerkleProof)
      (decrypt_share : Validator -> SlotT -> Share)
      (fallback_decoded_root :
         Validator -> SlotT -> Validator ->
         list (@VoteMessage Validator Root Chunk MerkleProof Share Sig) ->
         list (@ChunkMessage Validator Root Chunk MerkleProof Sig) ->
         option (Root * Sig))
      (sign_entry : Validator -> @Entry Validator Root -> Sig)
      (sign_fallback_entry : Validator -> @Entry Validator Root -> Sig)
      (sign_fallback_slot : Validator -> SlotT -> Sig)
      (valid_fast_metablock : @MetaBlock Validator Root Sig -> bool)
      (valid_mvba_input : @MetaBlock Validator Root Sig -> bool)
      (try_fallback_metablock :
         SlotT -> list (@FallbackVoteMessage Validator Root Sig) ->
         option (@MetaBlock Validator Root Sig))
      (me : Validator) (now : nat) (tm : @McpTimer Validator)
      (st st' : McpLocalStateT)
      (outs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    @honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root sign_proposal_root sign_entry
      sign_fallback_entry sign_fallback_slot valid_fast_metablock
      valid_mvba_input try_fallback_metablock
      now me tm st = (outs, st', sent, timer_commands) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_preserves_pending_keys_nodup.
  Qed.

  Lemma honest_startup_handler_preserves_pending_keys_nodup
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    @honest_startup_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert me st =
      (outs, st', sent, timer_commands) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    simpl.
    intros Hhandler Hnodup.
    inversion Hhandler; subst; clear Hhandler.
    exact Hnodup.
  Qed.
End McpPendingProofs.
