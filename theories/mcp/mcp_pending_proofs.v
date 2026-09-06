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
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let CommitVoteRecordT : Type :=
    @CommitVoteRecord Validator Root Share Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpSlotStateT : Type :=
    @McpSlotState Validator Root Chunk MerkleProof Share Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpInputT : Type :=
    @McpInput Validator Payload Root Sig MvbaCert.
  Let McpTimerT : Type := @McpTimer Validator.

  Variable validators : list Validator.
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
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

  Lemma partition_slot_start_proposals_remaining_key_in
      (me : Validator) (now : nat) (timer_slot : SlotT)
      (st : McpLocalStateT)
      (pending remaining : list ProposalT)
      (sent : list (Validator * McpMessageT))
      (key : SlotT * Validator) :
    partition_slot_start_proposals
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root
      me now timer_slot st pending = (remaining, sent) ->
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
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now timer_slot st rest)
      as [remaining_rest sent_rest] eqn:Hrest.
    destruct
      (decidable.bool_decide (proposal_slot head = timer_slot)).
    {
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

  Lemma partition_slot_start_proposals_preserves_remaining_keys_nodup
      (me : Validator) (now : nat) (timer_slot : SlotT)
      (st : McpLocalStateT)
      (pending remaining : list ProposalT)
      (sent : list (Validator * McpMessageT)) :
    partition_slot_start_proposals
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root
      me now timer_slot st pending = (remaining, sent) ->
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
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now timer_slot st rest)
      as [remaining_rest sent_rest] eqn:Hrest.
    destruct
      (decidable.bool_decide (proposal_slot head = timer_slot)).
    {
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
          eapply partition_slot_start_proposals_remaining_key_in.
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
    }
    {
      inversion Hpartition; subst.
      unfold pending_proposals_keys_nodup.
      simpl.
      constructor.
      {
        intros Hin_remaining.
        apply Hnotin.
        eapply partition_slot_start_proposals_remaining_key_in.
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

  Lemma pending_due_slot_source
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (pending : list ProposalT) (s : SlotT) :
    In s
      (List.map proposal_slot
         (List.filter
            (mcp_pending_proposal_due_for_dissemination me now st)
            pending)) ->
    exists proposal,
      In proposal pending /\
      mcp_pending_proposal_due_for_dissemination
        me now st proposal = true /\
      proposal_slot proposal = s.
  Proof.
    intros Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [proposal [Hslot Hin_filter]].
    apply List.filter_In in Hin_filter.
    destruct Hin_filter as [Hpending Hdue].
    exists proposal.
    repeat split.
    {
      exact Hpending.
    }
    {
      exact Hdue.
    }
    {
      exact Hslot.
    }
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

  Lemma pending_due_proposals_length_le_due_slot_bound
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (pending : list ProposalT) (bound : nat) :
    pending_proposals_keys_nodup pending ->
    (forall due_slots : list SlotT,
      List.NoDup due_slots ->
      (forall s,
        In s due_slots ->
        exists proposal,
          In proposal pending /\
          mcp_pending_proposal_due_for_dissemination
            me now st proposal = true /\
          proposal_slot proposal = s) ->
      length due_slots <= bound) ->
    length
      (List.filter
         (mcp_pending_proposal_due_for_dissemination me now st)
         pending) <= bound.
  Proof.
    intros Hnodup Hdue_bound.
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
      apply Hdue_bound.
      {
        apply pending_due_slots_nodup.
        exact Hnodup.
      }
      {
        intros s Hin.
        eapply pending_due_slot_source.
        exact Hin.
      }
    }
    {
      rewrite List.map_length.
      reflexivity.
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

  Lemma pending_due_proposals_length_le_external_active_bound
      (TraceActive : SlotT -> Prop)
      (me : Validator) (now : nat) (st : McpLocalStateT)
      (pending : list ProposalT) (bound : nat) :
    pending_proposals_keys_nodup pending ->
    (forall s,
      active_participating s st = true ->
      TraceActive s) ->
    (forall active_slots : list SlotT,
      List.NoDup active_slots ->
      (forall s,
        In s active_slots ->
        TraceActive s) ->
      length active_slots <= bound) ->
    length
      (List.filter
         (mcp_pending_proposal_due_for_dissemination me now st)
         pending) <= bound.
  Proof.
    intros Hnodup Hlocal_to_external Hactive_bound.
    eapply pending_due_proposals_length_le_active_slot_bound.
    {
      exact Hnodup.
    }
    {
      intros active_slots Hnodup_active Hactive_slots.
      apply Hactive_bound.
      {
        exact Hnodup_active.
      }
      {
        intros s Hin.
        apply Hlocal_to_external.
        apply Hactive_slots.
        exact Hin.
      }
    }
  Qed.

  Lemma initial_mcp_local_state_pending_keys_nodup :
    pending_proposals_keys_nodup
      (mls_pending_proposals
         (@initial_mcp_local_state
            Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)).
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
         SlotT -> list (@Entry Validator Root) -> ProposalVector Validator Payload)
      (s : SlotT) (mb : @MetaBlock Validator Root Sig)
      (st st' : McpLocalStateT) (outs : list (@McpOutput Validator Payload Root Sig)) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert recover_proposals
      s mb st = (outs, st') ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold emit_commit_outputs.
    intros Hemit Hnodup.
    inversion Hemit; subst; clear Hemit.
    exact Hnodup.
  Qed.

  Lemma finalize_retained_certificate_preserves_pending_keys_nodup
      (recover_proposals :
         SlotT -> list EntryT -> list ChunkMessageT -> list (Validator * Share) ->
         option (ProposalVector Validator Payload))
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outs, st', sent) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold finalize_retained_certificate, emit_finalization_outputs.
    destruct (recover_proposals (retained_finalization_slot cert)
      (retained_finalization_entries cert)
      (mss_chunks (get_slot_state (retained_finalization_slot cert) st))
      (retained_finalization_shares fast_certificate_shares cert));
      intros Hhandler Hnodup;
      inversion Hhandler; subst; exact Hnodup.
  Qed.

  Lemma process_retained_finalization_certificate_preserves_pending_keys_nodup
      (recover_proposals :
         SlotT -> list EntryT -> list ChunkMessageT -> list (Validator * Share) ->
         option (ProposalVector Validator Payload))
      (sign_fallback_entry : Validator -> EntryT -> Sig)
      (sign_commit_entries : Validator -> SlotT -> list EntryT -> Sig)
      (valid_commit_vote : Validator -> CommitVoteRecordT -> bool)
      (valid_fast_commit_certificate :
         SlotT -> list EntryT -> FastCommitCert -> bool)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outs, st', sent) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_preserves_pending_keys_nodup. }
    intros Hhandler Hnodup. inversion Hhandler; subst. exact Hnodup.
  Qed.

  Lemma retry_retained_finalization_preserves_pending_keys_nodup
      (recover_proposals :
         SlotT -> list EntryT -> list ChunkMessageT -> list (Validator * Share) ->
         option (ProposalVector Validator Payload))
      (sign_fallback_entry : Validator -> EntryT -> Sig)
      (sign_commit_entries : Validator -> SlotT -> list EntryT -> Sig)
      (valid_commit_vote : Validator -> CommitVoteRecordT -> bool)
      (valid_fast_commit_certificate :
         SlotT -> list EntryT -> FastCommitCert -> bool)
      (s : SlotT) (st st' : McpLocalStateT) (outs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outs, st', sent) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler Hnodup. inversion Hhandler; subst. exact Hnodup. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler Hnodup. inversion Hhandler; subst. exact Hnodup. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_preserves_pending_keys_nodup. }
      intros Hhandler Hnodup. inversion Hhandler; subst. exact Hnodup. }
    intros Hhandler Hnodup. inversion Hhandler; subst. exact Hnodup.
  Qed.

  Lemma continue_after_chunk_progress_preserves_pending_keys_nodup
      (decrypt_share : Validator -> SlotT -> Share)
      (recover_proposals :
         SlotT -> list EntryT -> list ChunkMessageT -> list (Validator * Share) ->
         option (ProposalVector Validator Payload))
      (sign_fallback_entry : Validator -> EntryT -> Sig)
      (sign_commit_entries : Validator -> SlotT -> list EntryT -> Sig)
      (valid_commit_vote : Validator -> CommitVoteRecordT -> bool)
      (valid_fast_commit_certificate :
         SlotT -> list EntryT -> FastCommitCert -> bool)
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT)
      (outputs outputs' : list McpOutputT)
      (sent sent' : list (Validator * McpMessageT)) :
    @continue_after_chunk_progress
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me s (outputs, st, sent) = (outputs', st', sent') ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state st))
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    intros Hhandler Hnodup.
    inversion Hhandler; subst; clear Hhandler.
    eapply retry_retained_finalization_preserves_pending_keys_nodup.
    { exact Hretry. }
    simpl. exact Hnodup.
  Qed.

  Lemma honest_input_handler_preserves_pending_keys_nodup
      (decrypt_share : Validator -> SlotT -> Share)
      (recover_proposals :
         SlotT -> list (@Entry Validator Root) -> list ChunkMessageT -> list (Validator * Share) ->
         option (ProposalVector Validator Payload))
      (sign_fallback_entry : Validator -> EntryT -> Sig)
      (sign_commit_entries : Validator -> SlotT -> list EntryT -> Sig)
      (valid_commit_vote : Validator -> CommitVoteRecordT -> bool)
      (valid_fast_commit_certificate :
         SlotT -> list EntryT -> FastCommitCert -> bool)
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
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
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
      unfold honest_open_slot_handler.
      destruct (slot_opened s st || slot_resolved s st).
      {
        intros Hhandler Hnodup.
        inversion Hhandler; subst; clear Hhandler.
        exact Hnodup.
      }
      {
        set (opened := open_slot_and_skip_lower s st).
        destruct
          (ready_finalization_certificate_for
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate
             s opened (mls_finalization_certificates opened))
          as [retained |] eqn:Hretained.
        {
          destruct
            (retained_finalization_certificate_valid
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote
               valid_fast_commit_certificate retained)
            eqn:Hvalid.
          {
            intros Hhandler Hnodup.
            subst opened.
            destruct
              (retained_finalization_recovery_ready
                 validators sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate retained
                 (open_slot_and_skip_lower s st)).
            {
              destruct (finalize_retained_certificate validators recover_proposals fast_certificate_shares retained (open_slot_and_skip_lower s st))
                as [[recovery_outputs recovery_st] recovery_sent] eqn:Hrecovery.
              inversion Hhandler; subst; clear Hhandler.
              eapply finalize_retained_certificate_preserves_pending_keys_nodup.
              { exact Hrecovery. }
              apply open_slot_and_skip_lower_preserves_pending_keys_nodup.
              exact Hnodup.
            }
            {
              inversion Hhandler; subst; clear Hhandler.
              apply open_slot_and_skip_lower_preserves_pending_keys_nodup.
              exact Hnodup.
            }
          }
          {
            intros Hhandler Hnodup.
            subst opened.
            inversion Hhandler; subst; clear Hhandler.
            apply open_slot_and_skip_lower_preserves_pending_keys_nodup.
            exact Hnodup.
          }
        }
        {
          intros Hhandler Hnodup.
          subst opened.
          inversion Hhandler; subst; clear Hhandler.
          apply open_slot_and_skip_lower_preserves_pending_keys_nodup.
          exact Hnodup.
        }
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
        intros Hhandler Hnodup.
        inversion Hhandler; subst; clear Hhandler.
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
         SlotT -> Validator -> Root -> Validator -> list ChunkMessageT -> Chunk)
      (fallback_reencoded_merkle_proof :
         SlotT -> Validator -> Root -> Validator -> list ChunkMessageT -> MerkleProof)
      (decrypt_share : Validator -> SlotT -> Share)
      (fallback_decoded_root :
         Validator -> SlotT -> Validator ->
         list (@VoteMessage Validator Root Chunk MerkleProof Sig) ->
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
      (@partition_slot_start_proposals
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now s st (mls_pending_proposals st))
      as [remaining sent_proposals] eqn:Hpartition.
    intros Hstep Hnodup.
    inversion Hstep; subst; clear Hstep.
    eapply partition_slot_start_proposals_preserves_remaining_keys_nodup.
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
         SlotT -> Validator -> Root -> Validator -> list ChunkMessageT -> Chunk)
      (fallback_reencoded_merkle_proof :
         SlotT -> Validator -> Root -> Validator -> list ChunkMessageT -> MerkleProof)
      (decrypt_share : Validator -> SlotT -> Share)
      (fallback_decoded_root :
         Validator -> SlotT -> Validator ->
         list (@VoteMessage Validator Root Chunk MerkleProof Sig) ->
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
      sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input
      try_fallback_metablock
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
         SlotT -> Validator -> Root -> Validator -> list ChunkMessageT -> Chunk)
      (fallback_reencoded_merkle_proof :
         SlotT -> Validator -> Root -> Validator -> list ChunkMessageT -> MerkleProof)
      (decrypt_share : Validator -> SlotT -> Share)
      (fallback_decoded_root :
         Validator -> SlotT -> Validator ->
         list (@VoteMessage Validator Root Chunk MerkleProof Sig) ->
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
      sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input
      try_fallback_metablock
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

  Lemma honest_net_handler_preserves_pending_keys_nodup
      (phase_gap : nat)
      (fallback_reencoded_chunk :
         SlotT -> Validator -> Root -> Validator -> list ChunkMessageT -> Chunk)
      (fallback_reencoded_merkle_proof :
         SlotT -> Validator -> Root -> Validator -> list ChunkMessageT -> MerkleProof)
      (decrypt_share : Validator -> SlotT -> Share)
      (recover_proposals : SlotT -> list EntryT -> list ChunkMessageT -> list (Validator * Share) ->
         option (ProposalVector Validator Payload))
      (fallback_decoded_root :
         Validator -> SlotT -> Validator ->
         list VoteMessageT -> list ChunkMessageT -> option (Root * Sig))
      (sign_entry : Validator -> EntryT -> Sig)
      (sign_fallback_entry : Validator -> EntryT -> Sig)
      (sign_fallback_slot : Validator -> SlotT -> Sig)
      (sign_commit_entries : Validator -> SlotT -> list EntryT -> Sig)
      (valid_chunk_message : ChunkMessageT -> bool)
      (valid_vote_message : Validator -> VoteMessageT -> bool)
      (valid_fast_metablock : MetaBlockT -> bool)
      (valid_commit_vote : Validator -> CommitVoteRecordT -> bool)
      (valid_fast_commit_certificate :
         SlotT -> list EntryT -> FastCommitCert -> bool)
      (valid_fallback_vote : Validator -> FallbackVoteMessageT -> bool)
      (valid_mvba_input : MetaBlockT -> bool)
      (try_fast_metablock : SlotT -> list VoteMessageT -> option MetaBlockT)
      (try_fast_commit_certificate :
         SlotT -> list EntryT -> list CommitVoteRecordT ->
         option FastCommitCert)
      (try_fallback_metablock :
         SlotT -> list FallbackVoteMessageT -> option MetaBlockT)
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    {
      destruct (valid_chunk_message chunk); simpl.
      {
        destruct
          (decidable.bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false));
          simpl.
        {
          set (st0 :=
            put_slot_state
              (chunk_header_slot (chunk_message_header chunk))
              (record_chunk
                 (decidable.bool_decide
                    (now <=
                     slot_deadline
                       (chunk_header_slot (chunk_message_header chunk))))
                 chunk
                 (get_slot_state
                    (chunk_header_slot (chunk_message_header chunk)) st))
              st).
          intros Hhandler Hnodup.
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st)
            eqn:Hactive;
            simpl in Hhandler.
          { eapply
              (@continue_after_chunk_progress_preserves_pending_keys_nodup
                 decrypt_share recover_proposals sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate me
                 (chunk_header_slot (chunk_message_header chunk))
                 st0 st' [] outs [] sent).
            { unfold continue_after_chunk_progress. exact Hhandler. }
            apply put_slot_state_preserves_pending_keys_nodup.
            exact Hnodup. }
          inversion Hhandler; subst; clear Hhandler.
          apply put_slot_state_preserves_pending_keys_nodup.
          exact Hnodup.
        }
        {
          intros Hhandler Hnodup.
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st)
            eqn:Hactive;
            simpl in Hhandler.
          {
            eapply
              (@continue_after_chunk_progress_preserves_pending_keys_nodup
                 decrypt_share recover_proposals sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate me
                 (chunk_header_slot (chunk_message_header chunk))
                 st st' [] outs [] sent).
            { unfold continue_after_chunk_progress; exact Hhandler. }
            exact Hnodup.
          }
          inversion Hhandler; subst; clear Hhandler.
          exact Hnodup.
        }
      }
      intros Hhandler Hnodup.
      inversion Hhandler; subst; clear Hhandler.
      exact Hnodup.
    }
    {
      destruct
        (decidable.bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true));
        simpl.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks
               valid_chunk_message
               (decidable.bool_decide
                  (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks
                 valid_chunk_message
                 (decidable.bool_decide
                    (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        destruct
          (try_fast_metablock
             (vote_message_slot vote) (mss_votes slot_state)) as [mb|];
          simpl.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true));
            simpl.
          {
            destruct
              (@process_fast_metablock_and_due_mvba
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _ _ _
        validators phase_gap decrypt_share recover_proposals sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_mvba_input try_fallback_metablock
                 me now (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs_fast] sent_fast].
            intros Hhandler Hnodup.
            eapply
              (@continue_after_chunk_progress_preserves_pending_keys_nodup
                 decrypt_share recover_proposals sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate me (vote_message_slot vote)
                 (put_slot_state
                    (vote_message_slot vote) slot_state' st)
                 st' outs_fast outs sent_fast sent).
            { exact Hhandler. }
            apply put_slot_state_preserves_pending_keys_nodup.
            exact Hnodup.
          }
          destruct
            (@slot_phase_step
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          intros Hhandler Hnodup.
          eapply
            (@continue_after_chunk_progress_preserves_pending_keys_nodup
               decrypt_share recover_proposals sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate me (vote_message_slot vote)
               st_phase st' outs_phase outs sent_phase sent).
          { exact Hhandler. }
          eapply slot_phase_step_preserves_pending_keys_nodup.
          { exact Hphase. }
          apply put_slot_state_preserves_pending_keys_nodup.
          exact Hnodup.
        }
        destruct
          (@slot_phase_step
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        intros Hhandler Hnodup.
        eapply
          (@continue_after_chunk_progress_preserves_pending_keys_nodup
             decrypt_share recover_proposals sign_fallback_entry
             sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate me (vote_message_slot vote)
             st_phase st' outs_phase outs sent_phase sent).
        { exact Hhandler. }
        eapply slot_phase_step_preserves_pending_keys_nodup.
        { exact Hphase. }
        apply put_slot_state_preserves_pending_keys_nodup.
        exact Hnodup.
      }
      destruct
        (decidable.bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            slot_finalized (vote_message_slot vote) st = true));
        intros Hhandler Hnodup;
        inversion Hhandler; subst; clear Hhandler;
        exact Hnodup.
    }
    {
      destruct
        (decidable.bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true));
        simpl.
      {
        destruct
          (@process_fast_metablock_and_due_mvba
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _
        validators phase_gap decrypt_share recover_proposals sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_mvba_input try_fallback_metablock
             me now s mb (get_slot_state s st))
          as [[slot_state' outs_fast] sent_fast].
        intros Hhandler Hnodup.
        inversion Hhandler; subst; clear Hhandler.
        apply put_slot_state_preserves_pending_keys_nodup.
        exact Hnodup.
      }
      intros Hhandler Hnodup.
      inversion Hhandler; subst; clear Hhandler.
      exact Hnodup.
    }
    {
      destruct
        (decidable.bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false));
        simpl.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|];
          simpl.
        {
          destruct
            (decidable.bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true));
            simpl.
          {
            set (retained :=
              RetainedFastCommitCertificate
                (commit_vote_slot vote) (commit_vote_entries vote)
                commit_cert).
            set (st0 :=
              remember_finalization_certificate retained
                (put_slot_state (commit_vote_slot vote) slot_state st)).
            destruct
              (@process_retained_finalization_certificate
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _ _ _ validators
                 recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate retained st0)
              as [[outputs state'] sent'] eqn:Hprocess.
            intros Hhandler Hnodup.
            inversion Hhandler; subst; clear Hhandler.
            eapply
              process_retained_finalization_certificate_preserves_pending_keys_nodup.
            { exact Hprocess. }
            unfold st0, remember_finalization_certificate.
            simpl.
            exact Hnodup.
          }
          all:
            intros Hhandler Hnodup;
            inversion Hhandler; subst; clear Hhandler;
            apply put_slot_state_preserves_pending_keys_nodup;
            exact Hnodup.
        }
        intros Hhandler Hnodup.
        inversion Hhandler; subst; clear Hhandler.
        apply put_slot_state_preserves_pending_keys_nodup.
        exact Hnodup.
      }
      intros Hhandler Hnodup.
      inversion Hhandler; subst; clear Hhandler.
      exact Hnodup.
    }
    {
      destruct
        (decidable.bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
        simpl.
      {
        destruct (active_participating s st); simpl.
        {
          intros Hhandler Hnodup.
          eapply
            process_retained_finalization_certificate_preserves_pending_keys_nodup.
          { exact Hhandler. }
          simpl.
          exact Hnodup.
        }
        {
          intros Hhandler Hnodup.
          inversion Hhandler; subst; clear Hhandler.
          exact Hnodup.
        }
      }
      intros Hhandler Hnodup.
      inversion Hhandler; subst; clear Hhandler.
      exact Hnodup.
    }
    {
      destruct
        (decidable.bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true));
        simpl.
      {
        remember
          (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
          as slot_state.
        destruct
          (@slot_phase_step
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                slot_state
                st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        intros Hhandler Hnodup.
        inversion Hhandler; subst; clear Hhandler.
        eapply slot_phase_step_preserves_pending_keys_nodup.
        {
          exact Hphase.
        }
        {
          apply put_slot_state_preserves_pending_keys_nodup.
          exact Hnodup.
        }
      }
      intros Hhandler Hnodup.
      inversion Hhandler; subst; clear Hhandler.
      exact Hnodup.
    }
    {
      destruct
        (decidable.bool_decide
           (validator_member validators
              (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries
              valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl.
      {
        set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [commit_cert|];
          simpl.
        {
          destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) commit_cert);
            simpl.
          {
            set (retained :=
              RetainedFallbackCommitCertificate
                (fallback_commit_vote_slot vote)
                (fallback_commit_vote_entries vote) commit_cert).
            set (st0 :=
              remember_finalization_certificate retained
                (put_slot_state
                   (fallback_commit_vote_slot vote) slot_state st)).
            destruct
              (@process_retained_finalization_certificate
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _ _ _ validators
                 recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate retained st0)
              as [[outputs state'] sent'] eqn:Hprocess.
            intros Hhandler Hnodup.
            inversion Hhandler; subst; clear Hhandler.
            eapply
              process_retained_finalization_certificate_preserves_pending_keys_nodup.
            { exact Hprocess. }
            unfold st0, remember_finalization_certificate.
            simpl.
            exact Hnodup.
          }
          all:
            intros Hhandler Hnodup;
            inversion Hhandler; subst; clear Hhandler;
            apply put_slot_state_preserves_pending_keys_nodup;
            exact Hnodup.
        }
        intros Hhandler Hnodup.
        inversion Hhandler; subst; clear Hhandler.
        apply put_slot_state_preserves_pending_keys_nodup.
        exact Hnodup.
      }
      intros Hhandler Hnodup.
      inversion Hhandler; subst; clear Hhandler.
      exact Hnodup.
    }
    {
      destruct
        (decidable.bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries
              valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
        simpl.
      {
        destruct (active_participating s st); simpl.
        {
          intros Hhandler Hnodup.
          eapply
            process_retained_finalization_certificate_preserves_pending_keys_nodup.
          { exact Hhandler. }
          simpl.
          exact Hnodup.
        }
        {
          intros Hhandler Hnodup.
          inversion Hhandler; subst; clear Hhandler.
          exact Hnodup.
        }
      }
      intros Hhandler Hnodup.
      inversion Hhandler; subst; clear Hhandler.
      exact Hnodup.
    }
    {
      destruct
        (decidable.bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      {
        destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        {
          intros Hhandler Hnodup.
          eapply
            process_retained_finalization_certificate_preserves_pending_keys_nodup.
          { exact Hhandler. }
          simpl.
          exact Hnodup.
        }
        {
          intros Hhandler Hnodup.
          inversion Hhandler; subst; clear Hhandler.
          simpl.
          exact Hnodup.
        }
      }
      intros Hhandler Hnodup.
      inversion Hhandler; subst; clear Hhandler.
      exact Hnodup.
    }
    {
      intros Hhandler Hnodup.
      inversion Hhandler; subst; clear Hhandler.
      exact Hnodup.
    }
  Qed.

  Lemma mcp_input_handler_honest_preserves_pending_keys_nodup
      {ByzantineData : Type}
      (decrypt_share : Validator -> SlotT -> Share)
      (recover_proposals :
         SlotT -> list (@Entry Validator Root) -> list ChunkMessageT -> list (Validator * Share) ->
         option (ProposalVector Validator Payload))
      (sign_fallback_entry : Validator -> EntryT -> Sig)
      (sign_commit_entries : Validator -> SlotT -> list EntryT -> Sig)
      (valid_commit_vote : Validator -> CommitVoteRecordT -> bool)
      (valid_fast_commit_certificate :
         SlotT -> list EntryT -> FastCommitCert -> bool)
      (valid_mvba_input : MetaBlockT -> bool)
      (valid_mvba_certificate : MetaBlockT -> MvbaCert -> bool)
      (byzantine_input_handler :
         Validator -> McpInputT -> ByzantineData ->
         list McpOutputT * ByzantineData *
           list (Validator * McpMessageT))
      (me : Validator) (inp : McpInputT)
      (st : McpLocalStateT)
      (outs : list McpOutputT)
      (d : @McpNodeState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             ByzantineData)
      (sent : list (Validator * McpMessageT)) :
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler
      me inp (McpHonestState st) = (outs, d, sent) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    exists st',
      d = McpHonestState st' /\
      pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold mcp_input_handler.
    destruct
      (@honest_input_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators decrypt_share recover_proposals fast_certificate_shares
         sign_fallback_entry sign_commit_entries
         valid_commit_vote
         valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler Hnodup.
    inversion Hhandler; subst; clear Hhandler.
    exists st_h.
    split.
    {
      reflexivity.
    }
    {
      eapply honest_input_handler_preserves_pending_keys_nodup.
      {
        exact Hhonest.
      }
      {
        exact Hnodup.
      }
    }
  Qed.

  Lemma mcp_startup_handler_honest_preserves_pending_keys_nodup
      {ByzantineData : Type}
      (byzantine_startup_handler :
         Validator -> ByzantineData ->
         list McpOutputT * ByzantineData *
           list (Validator * McpMessageT) *
           list (timer_command McpTimerT))
      (me : Validator) (st : McpLocalStateT)
      (outs : list McpOutputT)
      (d : @McpNodeState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             ByzantineData)
      (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, d, sent, timer_commands) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    exists st',
      d = McpHonestState st' /\
      pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold mcp_startup_handler.
    destruct
      (@honest_startup_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler Hnodup.
    inversion Hhandler; subst; clear Hhandler.
    exists st_h.
    split.
    {
      reflexivity.
    }
    {
      eapply honest_startup_handler_preserves_pending_keys_nodup.
      {
        exact Hhonest.
      }
      {
        exact Hnodup.
      }
    }
  Qed.

  Lemma mcp_net_handler_honest_preserves_pending_keys_nodup
      {ByzantineData : Type}
      (phase_gap : nat)
      (fallback_reencoded_chunk :
         SlotT -> Validator -> Root -> Validator -> list ChunkMessageT -> Chunk)
      (fallback_reencoded_merkle_proof :
         SlotT -> Validator -> Root -> Validator -> list ChunkMessageT -> MerkleProof)
      (decrypt_share : Validator -> SlotT -> Share)
      (recover_proposals : SlotT -> list EntryT -> list ChunkMessageT -> list (Validator * Share) ->
         option (ProposalVector Validator Payload))
      (fallback_decoded_root :
         Validator -> SlotT -> Validator ->
         list VoteMessageT -> list ChunkMessageT -> option (Root * Sig))
      (sign_entry : Validator -> EntryT -> Sig)
      (sign_fallback_entry : Validator -> EntryT -> Sig)
      (sign_fallback_slot : Validator -> SlotT -> Sig)
      (sign_commit_entries : Validator -> SlotT -> list EntryT -> Sig)
      (valid_chunk_message : ChunkMessageT -> bool)
      (valid_vote_message : Validator -> VoteMessageT -> bool)
      (valid_fast_metablock : MetaBlockT -> bool)
      (valid_commit_vote : Validator -> CommitVoteRecordT -> bool)
      (valid_fast_commit_certificate :
         SlotT -> list EntryT -> FastCommitCert -> bool)
      (valid_fallback_vote : Validator -> FallbackVoteMessageT -> bool)
      (valid_mvba_input : MetaBlockT -> bool)
      (try_fast_metablock : SlotT -> list VoteMessageT -> option MetaBlockT)
      (try_fast_commit_certificate :
         SlotT -> list EntryT -> list CommitVoteRecordT ->
         option FastCommitCert)
      (try_fallback_metablock :
         SlotT -> list FallbackVoteMessageT -> option MetaBlockT)
      (byzantine_net_handler :
         Validator -> Validator -> McpMessageT -> ByzantineData ->
         list McpOutputT * ByzantineData *
           list (Validator * McpMessageT))
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st : McpLocalStateT)
      (outs : list McpOutputT)
      (d : @McpNodeState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             ByzantineData)
      (sent : list (Validator * McpMessageT)) :
    mcp_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, d, sent) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    exists st',
      d = McpHonestState st' /\
      pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold mcp_net_handler.
    destruct
      (@honest_net_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _ _
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_entry sign_fallback_entry sign_fallback_slot
         sign_commit_entries valid_chunk_message valid_vote_message
         valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote
         valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler Hnodup.
    inversion Hhandler; subst; clear Hhandler.
    exists st_h.
    split.
    {
      reflexivity.
    }
    {
      eapply honest_net_handler_preserves_pending_keys_nodup.
      {
        exact Hhonest.
      }
      {
        exact Hnodup.
      }
    }
  Qed.

  Lemma mcp_timer_handler_honest_preserves_pending_keys_nodup
      {ByzantineData : Type}
      (phase_gap : nat)
      (fallback_reencoded_chunk :
         SlotT -> Validator -> Root -> Validator -> list ChunkMessageT -> Chunk)
      (fallback_reencoded_merkle_proof :
         SlotT -> Validator -> Root -> Validator -> list ChunkMessageT -> MerkleProof)
      (decrypt_share : Validator -> SlotT -> Share)
      (fallback_decoded_root :
         Validator -> SlotT -> Validator ->
         list VoteMessageT -> list ChunkMessageT -> option (Root * Sig))
      (sign_entry : Validator -> EntryT -> Sig)
      (sign_fallback_entry : Validator -> EntryT -> Sig)
      (sign_fallback_slot : Validator -> SlotT -> Sig)
      (valid_fast_metablock : MetaBlockT -> bool)
      (valid_mvba_input : MetaBlockT -> bool)
      (try_fallback_metablock :
         SlotT -> list FallbackVoteMessageT -> option MetaBlockT)
      (byzantine_timer_handler :
         Validator -> McpTimerT -> ByzantineData ->
         list McpOutputT * ByzantineData *
           list (Validator * McpMessageT) *
           list (timer_command McpTimerT))
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st : McpLocalStateT)
      (outs : list McpOutputT)
      (d : @McpNodeState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             ByzantineData)
      (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root sign_proposal_root sign_entry
      sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input
      try_fallback_metablock byzantine_timer_handler
      now me tm (McpHonestState st) =
      (outs, d, sent, timer_commands) ->
    pending_proposals_keys_nodup (mls_pending_proposals st) ->
    exists st',
      d = McpHonestState st' /\
      pending_proposals_keys_nodup (mls_pending_proposals st').
  Proof.
    unfold mcp_timer_handler.
    destruct
      (@honest_timer_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root sign_proposal_root sign_entry
         sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input
         try_fallback_metablock
         now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler Hnodup.
    inversion Hhandler; subst; clear Hhandler.
    exists st_h.
    split.
    {
      reflexivity.
    }
    {
      eapply honest_timer_handler_preserves_pending_keys_nodup.
      {
        exact Hhonest.
      }
      {
        exact Hnodup.
      }
    }
  Qed.

  Section McpTimedPendingProofs.
    Context {ByzantineData : Type}.
    Context `{!EqDecision FastCommitCert}.
    Context `{!EqDecision MvbaCert}.

    Variable validators_all : forall v : Validator, In v validators.
    Variable validators_nodup : List.NoDup validators.
    Variable node_is_honest : Validator -> bool.
    Variable phase_gap clock_epsilon : nat.
    Variable fallback_reencoded_chunk :
      SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> Chunk.
    Variable fallback_reencoded_merkle_proof :
      SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> MerkleProof.
    Variable decrypt_share : Validator -> SlotT -> Share.
    Variable recover_proposals :
      SlotT -> list EntryT -> list ChunkMessageT -> list (Validator * Share) ->
         option (ProposalVector Validator Payload).
    Variable fallback_decoded_root :
      Validator -> SlotT -> Validator ->
      list VoteMessageT -> list ChunkMessageT -> option (Root * Sig).
    Variable sign_entry : Validator -> EntryT -> Sig.
    Variable sign_fallback_entry : Validator -> EntryT -> Sig.
    Variable sign_fallback_slot : Validator -> SlotT -> Sig.
    Variable sign_commit_entries : Validator -> SlotT -> list EntryT -> Sig.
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
    Variable byzantine_init : Validator -> ByzantineData.
    Variable byzantine_net_handler :
      Validator -> Validator -> McpMessageT -> ByzantineData ->
      list McpOutputT * ByzantineData * list (Validator * McpMessageT).
    Variable byzantine_input_handler :
      Validator -> McpInputT -> ByzantineData ->
      list McpOutputT * ByzantineData * list (Validator * McpMessageT).
    Variable byzantine_startup_handler :
      Validator -> ByzantineData ->
      list McpOutputT * ByzantineData * list (Validator * McpMessageT) *
      list (timer_command McpTimerT).
    Variable byzantine_timer_handler :
      Validator -> McpTimerT -> ByzantineData ->
      list McpOutputT * ByzantineData * list (Validator * McpMessageT) *
      list (timer_command McpTimerT).
    Variable local_clock : Validator -> GlobalTime -> LocalTime.

    Let McpTimedParamsT : TimedParams :=
      McpTimedParams
        (validators:=validators)
        validators_all validators_nodup node_is_honest network_delta
        phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries
        valid_chunk_message valid_vote_message valid_fast_metablock
        valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input valid_mvba_certificate
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        byzantine_init byzantine_net_handler byzantine_input_handler
        byzantine_startup_handler byzantine_timer_handler local_clock.

    Let McpNetworkT : Type := @timed_network McpTimedParamsT.
    Let McpEventT : Type := @timed_event McpTimedParamsT.

    Ltac reduce_mcp_timed_handlers :=
      cbn
        [net_handlers input_handlers input_timer_commands startup_handler
       handle_timer local_time environment_local_time
       timed_protocol_params timed_environment_params
       McpTimedParamsT McpTimedParams
       McpTimedProtocolParams McpTimedEnvironmentParams]
      in *.

    Lemma mcp_timed_step_preserves_pending_keys_nodup_for_node
        (net net' : McpNetworkT) (ev : McpEventT)
        (v : Validator) (st : McpLocalStateT) :
      @timed_step McpTimedParamsT net net' ev ->
      tn_state net v = McpHonestState st ->
      pending_proposals_keys_nodup (mls_pending_proposals st) ->
      exists st',
        tn_state net' v = McpHonestState st' /\
        pending_proposals_keys_nodup (mls_pending_proposals st').
    Proof.
      intros Hstep Hstate Hpending.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hstarted Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hstarted Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hstarted Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_mcp_timed_handlers;
        autorewrite with timed_network_state in *.
      {
        destruct (decide (v = tp_dst p)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          eapply mcp_net_handler_honest_preserves_pending_keys_nodup
            in Hhandler.
          2: exact Hpending.
          destruct Hhandler as [st' [Hd Hpending']].
          exists st'.
          split; assumption.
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
          eapply mcp_input_handler_honest_preserves_pending_keys_nodup
            in Hhandler.
          2: exact Hpending.
          destruct Hhandler as [st' [Hd Hpending']].
          exists st'.
          split; assumption.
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
          eapply mcp_input_handler_honest_preserves_pending_keys_nodup
            in Hhandler.
          2: exact Hpending.
          destruct Hhandler as [st' [Hd Hpending']].
          exists st'.
          split; assumption.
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
          eapply mcp_startup_handler_honest_preserves_pending_keys_nodup
            in Hhandler.
          2: exact Hpending.
          destruct Hhandler as [st' [Hd Hpending']].
          exists st'.
          split; assumption.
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
          eapply mcp_timer_handler_honest_preserves_pending_keys_nodup
            in Hhandler.
          2: exact Hpending.
          destruct Hhandler as [st' [Hd Hpending']].
          exists st'.
          split; assumption.
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          exists st.
          split; assumption.
        }
      }
      {
        exists st.
        split; assumption.
      }
      {
        exists st.
        split; assumption.
      }
    Qed.

    Lemma mcp_timed_step_star_pending_keys_nodup_for_node
        (net net' : McpNetworkT) (tr : list McpEventT)
        (v : Validator) (st st' : McpLocalStateT) :
      @timed_step_star McpTimedParamsT net net' tr ->
      tn_state net v = McpHonestState st ->
      tn_state net' v = McpHonestState st' ->
      pending_proposals_keys_nodup (mls_pending_proposals st) ->
      pending_proposals_keys_nodup (mls_pending_proposals st').
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstate0 Hstate3 Hpending0.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst st3.
        exact Hpending0.
      }
      {
        destruct
          (mcp_timed_step_preserves_pending_keys_nodup_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) v Hstep Hstate0 Hpending0)
          as [st2 [Hstate2 Hpending2]].
        apply (IH st2 st3 Hstate2 Hstate3 Hpending2).
      }
    Qed.

    Lemma mcp_initialized_honest_pending_keys_nodup
        (tr : list McpEventT) (net : McpNetworkT)
        (v : Validator) (st : McpLocalStateT) :
      @initialized_timed_execution McpTimedParamsT tr net ->
      node_is_honest v = true ->
      tn_state net v = McpHonestState st ->
      pending_proposals_keys_nodup (mls_pending_proposals st).
    Proof.
      intros Hexec Hhonest Hstate.
      assert
        (Hinit_state :
          tn_state (@timed_init_network McpTimedParamsT) v =
          McpHonestState initial_mcp_local_state).
      {
        replace (tn_state (@timed_init_network McpTimedParamsT) v)
          with
          (@initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert ByzantineData
             node_is_honest byzantine_init v)
          by reflexivity.
        unfold initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      eapply mcp_timed_step_star_pending_keys_nodup_for_node.
      {
        exact Hexec.
      }
      {
        exact Hinit_state.
      }
      {
        exact Hstate.
      }
      {
        apply initial_mcp_local_state_pending_keys_nodup.
      }
    Qed.
  End McpTimedPendingProofs.
End McpPendingProofs.
