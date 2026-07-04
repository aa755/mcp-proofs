(**
  First MCP liveness bridge lemmas.

  The liveness statement in [mcp_theorem_statements.v] intentionally does not
  assume that opening a slot schedules the Chorus phase timers.  This file
  starts deriving that fact from the executable timed-network semantics and the
  honest input handler.
*)

From Stdlib Require Import Lia List.
From stdpp Require Import base.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_pending_proofs.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpLivenessProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.
  Context `{!EqDecision FastCommitCert}.
  Context `{!EqDecision MvbaCert}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Share Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let CommitVoteRecordT : Type :=
    @CommitVoteRecord Validator Root Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let EvidenceT : Type := @Evidence Validator Root Sig.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpInputT : Type :=
    @McpInput Validator Payload Root Sig MvbaCert.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpSlotStateT : Type :=
    @McpSlotState Validator Root Chunk MerkleProof Share Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.

  Variable validators : list Validator.
  Hypothesis validators_all : forall v : Validator, In v validators.
  Hypothesis validators_nodup : List.NoDup validators.
  Variable node_is_honest : Validator -> bool.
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
    SlotT -> list EntryT -> ProposalVectorT.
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
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock.

  Let McpEventT : Type := @timed_event McpTimedParamsT.
  Let McpNetworkT : Type := @timed_network McpTimedParamsT.

  Lemma mcp_vector_in_log_by_time_monotone
      (tr : list McpEventT) (t t' : nat)
      (v : Validator) (pv : ProposalVectorT) :
    t <= t' ->
    mcp_vector_in_log_by_time tr t v pv ->
    mcp_vector_in_log_by_time tr t' v pv.
  Proof using Type.
    intros Hle Hlog.
    destruct Hlog as [log [Hlog_by_time [Hwf Hcontains]]].
    exists log.
    split.
    {
      destruct Hlog_by_time as [ev [Hin [Hev_time Hout]]].
      exists ev.
      repeat split.
      {
        exact Hin.
      }
      {
        lia.
      }
      {
        exact Hout.
      }
    }
    split.
    {
      exact Hwf.
    }
    {
      exact Hcontains.
    }
  Qed.

  Lemma mcp_slot_opened_by_time_monotone
      (tr : list McpEventT) (t t' : nat)
      (v : Validator) (s : SlotT) :
    t <= t' ->
    mcp_slot_opened_by_time tr t v s ->
    mcp_slot_opened_by_time tr t' v s.
  Proof using Type.
    intros Hle Hopened.
    destruct Hopened as [ev [Hin [Htime Hout]]].
    exists ev.
    repeat split.
    {
      exact Hin.
    }
    {
      lia.
    }
    {
      exact Hout.
    }
  Qed.

  Lemma mcp_slot_completed_by_time_monotone
      (tr : list McpEventT) (t t' : nat)
      (v : Validator) (slot_no : nat) :
    t <= t' ->
    mcp_slot_completed_by_time tr t v slot_no ->
    mcp_slot_completed_by_time tr t' v slot_no.
  Proof using Type.
    intros Hle Hcompleted.
    destruct Hcompleted as [ev [Hin [Htime Hout]]].
    exists ev.
    repeat split.
    {
      exact Hin.
    }
    {
      lia.
    }
    {
      exact Hout.
    }
  Qed.

  Lemma mcp_slot_skipped_by_time_monotone
      (tr : list McpEventT) (t t' : nat)
      (v : Validator) (slot_no : nat) :
    t <= t' ->
    mcp_slot_skipped_by_time tr t v slot_no ->
    mcp_slot_skipped_by_time tr t' v slot_no.
  Proof using Type.
    intros Hle Hskipped.
    destruct Hskipped as [higher [ev [Hlt [Hin [Htime
      [Hout [Hnot_opened Hnot_completed]]]]]]].
    exists higher, ev.
    repeat split.
    {
      exact Hlt.
    }
    {
      exact Hin.
    }
    {
      lia.
    }
    {
      exact Hout.
    }
    {
      exact Hnot_opened.
    }
    {
      exact Hnot_completed.
    }
  Qed.

  Lemma mcp_slot_resolved_by_time_monotone
      (tr : list McpEventT) (t t' : nat)
      (v : Validator) (slot_no : nat) :
    t <= t' ->
    mcp_slot_resolved_by_time tr t v slot_no ->
    mcp_slot_resolved_by_time tr t' v slot_no.
  Proof using Type.
    intros Hle Hresolved.
    destruct Hresolved as [Hcompleted | Hskipped].
    {
      left.
      eapply mcp_slot_completed_by_time_monotone.
      {
        exact Hle.
      }
      {
        exact Hcompleted.
      }
    }
    {
      right.
      eapply mcp_slot_skipped_by_time_monotone.
      {
        exact Hle.
      }
      {
        exact Hskipped.
      }
    }
  Qed.

  Lemma mcp_slot_not_completed_by_later_time
      (tr : list McpEventT) (t t' : nat)
      (v : Validator) (slot_no : nat) :
    t <= t' ->
    ~ mcp_slot_completed_by_time tr t' v slot_no ->
    ~ mcp_slot_completed_by_time tr t v slot_no.
  Proof using Type.
    intros Hle Hnot_later Hcompleted.
    apply Hnot_later.
    eapply mcp_slot_completed_by_time_monotone.
    {
      exact Hle.
    }
    {
      exact Hcompleted.
    }
  Qed.

  Lemma mcp_slot_not_skipped_by_later_time
      (tr : list McpEventT) (t t' : nat)
      (v : Validator) (slot_no : nat) :
    t <= t' ->
    ~ mcp_slot_skipped_by_time tr t' v slot_no ->
    ~ mcp_slot_skipped_by_time tr t v slot_no.
  Proof using Type.
    intros Hle Hnot_later Hskipped.
    apply Hnot_later.
    eapply mcp_slot_skipped_by_time_monotone.
    {
      exact Hle.
    }
    {
      exact Hskipped.
    }
  Qed.

  Lemma mcp_liveness_active_participating_slot_number_opened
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

  Lemma mcp_liveness_active_participating_slot_number_opened_by_network_time
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    tn_state net v = McpHonestState st ->
    active_participating s st = true ->
    mcp_slot_number_opened_by_time tr (tn_time net) v (slot_number s).
  Proof.
    intros Hexec Hhonest Hstate Hactive.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    pose proof
      (mcp_liveness_active_participating_slot_number_opened
         s st Hactive) as Hopened.
    destruct
      (@mcp_timed_step_star_opened_slots_source_for_node
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _ _ _
         validators validators_all validators_nodup node_is_honest
         network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote
         valid_mvba_input valid_mvba_certificate try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         byzantine_init byzantine_net_handler byzantine_input_handler
         byzantine_startup_handler byzantine_timer_handler local_clock
         (@timed_init_network McpTimedParamsT) net tr v
         initial_mcp_local_state st Hexec Hinit_state Hstate
         (slot_number s) Hopened)
      as [Hinitial_opened | [ev [opened
        [Hin [Hopened_number Hout]]]]].
    {
      simpl in Hinitial_opened.
      discriminate.
    }
    exists opened.
    split.
    {
      exact Hopened_number.
    }
    exists ev.
    split.
    {
      exact Hin.
    }
    split.
    {
      pose proof
        (@event_time_in_timed_step_star_bounds
           McpTimedParamsT
           (@timed_init_network McpTimedParamsT) net tr ev
           Hexec Hin) as [_ Hupper].
      exact Hupper.
    }
    {
      exact Hout.
    }
  Qed.

  Lemma mcp_liveness_completed_by_network_time_reflected_in_state
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (slot_no : nat) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    tn_state net v = McpHonestState st ->
    mcp_slot_completed_by_time tr (tn_time net) v slot_no ->
    slot_number_completed slot_no (mls_completed_slots st) = true.
  Proof.
    intros Hexec Hhonest Hstate Hcompleted_by_time.
    destruct Hcompleted_by_time as [ev [Hin [_ Hout]]].
    destruct
      (@timed_step_star_event_step McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev Hexec Hin)
      as [pre [post [net_before [net_after
           [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (@mcp_timed_step_star_preserves_honest_state_shape_for_node
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _ _ _
         validators validators_all validators_nodup node_is_honest
         network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote
         valid_mvba_input valid_mvba_certificate try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         byzantine_init byzantine_net_handler byzantine_input_handler
         byzantine_startup_handler byzantine_timer_handler local_clock
         (@timed_init_network McpTimedParamsT) net_before pre
         v initial_mcp_local_state Hprefix Hinit_state)
      as [st_before Hstate_before].
    destruct
      (@mcp_timed_step_completed_output_matches_post_state
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _ _ _
         validators validators_all validators_nodup node_is_honest
         network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote
         valid_mvba_input valid_mvba_certificate try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         byzantine_init byzantine_net_handler byzantine_input_handler
         byzantine_startup_handler byzantine_timer_handler local_clock
         net_before net_after ev v st_before slot_no
         Hstep Hstate_before Hout)
      as [st_after [Hstate_after Hcompleted_after]].
    pose proof
      (@mcp_timed_step_star_completed_slots_preserved_for_node
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _ _ _
         validators validators_all validators_nodup node_is_honest
         network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote
         valid_mvba_input valid_mvba_certificate try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         byzantine_init byzantine_net_handler byzantine_input_handler
         byzantine_startup_handler byzantine_timer_handler local_clock
         net_after net post v st_after st
         Hsuffix Hstate_after Hstate)
      as Hpreserved.
    exact (Hpreserved slot_no Hcompleted_after).
  Qed.

  Lemma mcp_liveness_skipped_by_network_time_reflected_in_state
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (slot_no : nat) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    tn_state net v = McpHonestState st ->
    1 <= slot_no ->
    mcp_slot_skipped_by_time tr (tn_time net) v slot_no ->
    slot_number_skipped slot_no (mls_skipped_slots st) = true.
  Proof.
    intros Hexec Hhonest Hstate Hslot_positive Hskipped_by_time.
    destruct Hskipped_by_time as [higher [ev [Hlt [Hin
      [_Htime [Hout [Hnot_opened Hnot_completed]]]]]]].
    destruct
      (@timed_step_star_event_step McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev Hexec Hin)
      as [pre [post [net_before [net_after
           [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (@mcp_timed_step_star_preserves_honest_state_shape_for_node
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _ _ _
         validators validators_all validators_nodup node_is_honest
         network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote
         valid_mvba_input valid_mvba_certificate try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         byzantine_init byzantine_net_handler byzantine_input_handler
         byzantine_startup_handler byzantine_timer_handler local_clock
         (@timed_init_network McpTimedParamsT) net_before pre
         v initial_mcp_local_state Hprefix Hinit_state)
      as [st_before Hstate_before].
    assert
      (Hnot_opened_state :
        slot_number_opened slot_no (mls_open_slots st_before) = false).
    {
      destruct (slot_number_opened slot_no (mls_open_slots st_before))
        eqn:Hopened_state;
        [| reflexivity ].
      destruct
        (@mcp_timed_step_star_opened_slots_source_for_node
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _ _ _
           validators validators_all validators_nodup node_is_honest
           network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_chunk_message
           valid_vote_message valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           byzantine_init byzantine_net_handler byzantine_input_handler
           byzantine_startup_handler byzantine_timer_handler local_clock
           (@timed_init_network McpTimedParamsT) net_before pre v
           initial_mcp_local_state st_before Hprefix Hinit_state
           Hstate_before slot_no Hopened_state)
        as [Hinitial_opened | [ev_lower [opened_lower
          [Hin_lower [Hopened_number Hout_lower]]]]].
      {
        simpl in Hinitial_opened.
        discriminate.
      }
      exfalso.
      apply Hnot_opened.
      exists opened_lower, ev_lower.
      split.
      {
        exact Hopened_number.
      }
      split.
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_lower.
      }
      split.
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             McpTimedParamsT
             (@timed_init_network McpTimedParamsT) net_before
             pre ev_lower Hprefix Hin_lower) as [_ Hlower_upper].
        destruct (timed_step_time Hstep) as [Hstep_time _].
        eapply PeanoNat.Nat.le_lt_trans.
        {
          exact Hlower_upper.
        }
        {
          exact Hstep_time.
        }
      }
      {
        exact Hout_lower.
      }
    }
    assert
      (Hnot_completed_state :
        slot_number_completed slot_no
          (mls_completed_slots st_before) = false).
    {
      destruct
        (slot_number_completed slot_no (mls_completed_slots st_before))
        eqn:Hcompleted_state;
        [| reflexivity ].
      destruct
        (@mcp_timed_step_star_completed_slots_source_for_node
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _ _ _
           validators validators_all validators_nodup node_is_honest
           network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_chunk_message
           valid_vote_message valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           byzantine_init byzantine_net_handler byzantine_input_handler
           byzantine_startup_handler byzantine_timer_handler local_clock
           (@timed_init_network McpTimedParamsT) net_before pre v
           initial_mcp_local_state st_before Hprefix Hinit_state
           Hstate_before slot_no Hcompleted_state)
        as [Hinitial_completed | [ev_completed
          [Hin_completed Hout_completed]]].
      {
        simpl in Hinitial_completed.
        discriminate.
      }
      exfalso.
      apply Hnot_completed.
      exists ev_completed.
      split.
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_completed.
      }
      split.
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             McpTimedParamsT
             (@timed_init_network McpTimedParamsT) net_before
             pre ev_completed Hprefix Hin_completed) as [_ Hcompleted_upper].
        destruct (timed_step_time Hstep) as [Hstep_time _].
        eapply PeanoNat.Nat.le_lt_trans.
        {
          exact Hcompleted_upper.
        }
        {
          exact Hstep_time.
        }
      }
      {
        exact Hout_completed.
      }
    }
    change (@event_outputs McpTimedParamsT v (MOutputOpened higher) ev)
      in Hout.
    destruct
      (@mcp_timed_step_opened_output_skips_lower_unresolved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _ _ _
         validators validators_all validators_nodup node_is_honest
         network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote
         valid_mvba_input valid_mvba_certificate try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         byzantine_init byzantine_net_handler byzantine_input_handler
         byzantine_startup_handler byzantine_timer_handler local_clock
         net_before net_after ev v st_before higher slot_no
         Hstep Hstate_before Hout Hslot_positive Hlt
         Hnot_opened_state Hnot_completed_state)
      as [st_after [Hstate_after Hskipped_after]].
    pose proof
      (@mcp_timed_step_star_skipped_slots_preserved_for_node
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _ _ _
         validators validators_all validators_nodup node_is_honest
         network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote
         valid_mvba_input valid_mvba_certificate try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         byzantine_init byzantine_net_handler byzantine_input_handler
         byzantine_startup_handler byzantine_timer_handler local_clock
         net_after net post v st_after st
         Hsuffix Hstate_after Hstate) as Hpreserved.
    exact (Hpreserved slot_no Hskipped_after).
  Qed.

  Lemma mcp_liveness_resolved_by_network_time_reflected_in_state
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (slot_no : nat) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    tn_state net v = McpHonestState st ->
    1 <= slot_no ->
    mcp_slot_resolved_by_time tr (tn_time net) v slot_no ->
    slot_number_resolved
      slot_no (mls_completed_slots st) (mls_skipped_slots st) = true.
  Proof.
    intros Hexec Hhonest Hstate Hslot_positive Hresolved.
    unfold slot_number_resolved.
    destruct Hresolved as [Hcompleted | Hskipped].
    {
      pose proof
        (mcp_liveness_completed_by_network_time_reflected_in_state
           Hexec Hhonest Hstate Hcompleted) as Hcompleted_state.
      rewrite Hcompleted_state.
      reflexivity.
    }
    {
      pose proof
        (mcp_liveness_skipped_by_network_time_reflected_in_state
           Hexec Hhonest Hstate Hslot_positive Hskipped)
        as Hskipped_state.
      rewrite Hskipped_state.
      destruct (slot_number_completed slot_no (mls_completed_slots st));
        reflexivity.
    }
  Qed.

  Lemma mcp_liveness_active_participating_opened_by_network_time_exact
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    tn_state net v = McpHonestState st ->
    active_participating s st = true ->
    mcp_slot_opened_by_time tr (tn_time net) v s.
  Proof.
    intros Hexec Hhonest Hstate Hactive.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    assert (Hopened : slot_opened s st = true).
    {
      unfold active_participating in Hactive.
      repeat rewrite Bool.andb_true_iff in Hactive.
      destruct Hactive as [[Hopened _] _].
      exact Hopened.
    }
    unfold slot_opened in Hopened.
    apply List.existsb_exists in Hopened.
    destruct Hopened as [opened [Hin_opened Hopened_eq]].
    apply decidable.bool_decide_eq_true_1 in Hopened_eq.
    subst opened.
    destruct
      (mcp_timed_step_star_exact_opened_slots_source_for_node
         (net:=@timed_init_network McpTimedParamsT) (net':=net)
         (tr:=tr) (st:=initial_mcp_local_state) (st':=st)
         v Hexec Hinit_state Hstate s Hin_opened)
      as [Hin_initial | [ev [Hin Hout]]].
    {
      simpl in Hin_initial.
      contradiction.
    }
    {
      exists ev.
      split.
      {
        exact Hin.
      }
      split.
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             McpTimedParamsT
             (@timed_init_network McpTimedParamsT) net tr ev
             Hexec Hin) as [_ Hupper].
        exact Hupper.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Theorem mcp_honest_input_handler_mvba_decision_outputs_commit
      (v : Validator) (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input
      valid_mvba_certificate
      v (MInputMvbaDecision s mb cert) st =
      (outs, st', sent) ->
    valid_mvba_input mb = true ->
    valid_mvba_certificate mb cert = true ->
    metablock_slot mb = s ->
    active_participating s st = true ->
    mss_mvba_invoked (get_slot_state s st) = true ->
    slot_finalized s st = false ->
    exists pv log,
      pv = recover_proposals s (metablock_entries mb) /\
      In (MOutputFinalized pv) outs /\
      In (MOutputLog log) outs /\
      In (MOutputCompleted (slot_number s)) outs.
  Proof.
    intros Hhandler Hvalid Hcert Hslot Hactive Hmvba_invoked Hnot_finalized.
    simpl in Hhandler.
    rewrite decidable.bool_decide_eq_true_2 in Hhandler.
    {
      destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals s mb st) as [commit_outs commit_st] eqn:Hemit.
      inversion Hhandler; subst; clear Hhandler.
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst; clear Hemit.
      exists (recover_proposals (metablock_slot mb) (metablock_entries mb)).
      exists
        (flush_completed_log
           (slot_number (metablock_slot mb) :: mls_completed_slots st)
           (mls_skipped_slots st)
           (recover_proposals (metablock_slot mb) (metablock_entries mb) ::
            mls_finalized_vectors st)
           (mls_log st)).
      repeat split; simpl; auto.
    }
    {
      repeat split; assumption.
    }
  Qed.

  Lemma mcp_emit_commit_outputs_has_finalized_and_log_outputs
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      recover_proposals s mb st = (outs, st') ->
    exists pv log,
      In (MOutputFinalized pv) outs /\
      In (MOutputLog log) outs.
  Proof.
    intros Hemit.
    unfold emit_commit_outputs in Hemit.
    inversion Hemit; subst; clear Hemit.
    eexists.
    eexists.
    simpl.
    split.
    {
      left.
      reflexivity.
    }
    {
      right.
      left.
      reflexivity.
    }
  Qed.

  Lemma mcp_emit_commit_outputs_completed_slot_outputs
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (slot_no : nat) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      recover_proposals s mb st = (outs, st') ->
    In (MOutputCompleted slot_no) outs ->
    exists pv log,
      slot_no = slot_number s /\
      pv = recover_proposals s (metablock_entries mb) /\
      In (MOutputFinalized pv) outs /\
      In (MOutputLog log) outs.
  Proof.
    intros Hemit Hcompleted.
    unfold emit_commit_outputs in Hemit.
    inversion Hemit; subst; clear Hemit.
    simpl in Hcompleted.
    destruct Hcompleted as [Hcompleted | [Hcompleted | [Hcompleted | []]]].
    {
      discriminate.
    }
    {
      discriminate.
    }
    inversion Hcompleted; subst slot_no; clear Hcompleted.
    exists (recover_proposals s (metablock_entries mb)).
    exists
      (flush_completed_log
         (slot_number s :: mls_completed_slots st)
         (mls_skipped_slots st)
         (recover_proposals s (metablock_entries mb) ::
          mls_finalized_vectors st)
         (mls_log st)).
    repeat split; simpl; auto.
  Qed.

  Lemma mcp_honest_input_handler_completed_output_has_log_output
      (v : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input
      valid_mvba_certificate v inp st = (outs, st', sent) ->
    In (MOutputCompleted slot_no) outs ->
    exists log,
      In (MOutputLog log) outs.
  Proof.
    destruct inp as [proposal | opened | decision_slot mb cert];
      simpl; intros Hhandler Hcompleted.
    {
      destruct
        (own_slot_proposal v proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
    }
    {
      destruct (slot_opened opened st || slot_resolved opened st);
        inversion Hhandler; subst; simpl in Hcompleted.
      {
        contradiction.
      }
      destruct Hcompleted as [Hcompleted | [Hcompleted | []]];
        discriminate.
    }
    destruct
      (decidable.bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = decision_slot /\
          active_participating decision_slot st = true /\
          mss_mvba_invoked (get_slot_state decision_slot st) = true /\
          slot_finalized decision_slot st = false)) eqn:Hguard;
      simpl in Hhandler.
    {
      destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals decision_slot mb st) as [commit_outs commit_st]
        eqn:Hemit.
      inversion Hhandler; subst; clear Hhandler.
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst; clear Hemit.
      exists
        (flush_completed_log
           (slot_number decision_slot :: mls_completed_slots st)
           (mls_skipped_slots st)
           (recover_proposals decision_slot (metablock_entries mb) ::
            mls_finalized_vectors st)
           (mls_log st)).
      simpl.
      right.
      left.
      reflexivity.
    }
    {
      inversion Hhandler; subst; simpl in Hcompleted; contradiction.
    }
  Qed.

  Lemma mcp_honest_input_handler_completed_output_has_finalized_log_output
      (v : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input
      valid_mvba_certificate v inp st = (outs, st', sent) ->
    In (MOutputCompleted slot_no) outs ->
    exists pv log,
      In (MOutputFinalized pv) outs /\
      In (MOutputLog log) outs.
  Proof.
    destruct inp as [proposal | opened | decision_slot mb cert];
      simpl; intros Hhandler Hcompleted.
    {
      destruct
        (own_slot_proposal v proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
    }
    {
      destruct (slot_opened opened st || slot_resolved opened st);
        inversion Hhandler; subst; simpl in Hcompleted.
      {
        contradiction.
      }
      destruct Hcompleted as [Hcompleted | [Hcompleted | []]];
        discriminate.
    }
    destruct
      (decidable.bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = decision_slot /\
          active_participating decision_slot st = true /\
          mss_mvba_invoked (get_slot_state decision_slot st) = true /\
          slot_finalized decision_slot st = false)) eqn:Hguard;
      simpl in Hhandler.
    {
      destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals decision_slot mb st) as [commit_outs commit_st]
        eqn:Hemit.
      inversion Hhandler; subst; clear Hhandler.
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst; clear Hemit.
      eexists.
      eexists.
      simpl.
      split.
      {
        left.
        reflexivity.
      }
      {
        right.
        left.
        reflexivity.
      }
    }
    {
      inversion Hhandler; subst; simpl in Hcompleted; contradiction.
    }
  Qed.

  Lemma
    mcp_honest_input_handler_completed_output_has_matching_finalized_log_output
      (v : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input
      valid_mvba_certificate v inp st = (outs, st', sent) ->
    In (MOutputCompleted slot_no) outs ->
    exists pv log,
      slot_number (pv_slot pv) = slot_no /\
      In (MOutputFinalized pv) outs /\
      In (MOutputLog log) outs.
  Proof.
    destruct inp as [proposal | opened | decision_slot mb cert];
      simpl; intros Hrecover_slot Hhandler Hcompleted.
    {
      destruct
        (own_slot_proposal v proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
    }
    {
      destruct (slot_opened opened st || slot_resolved opened st);
        inversion Hhandler; subst; simpl in Hcompleted.
      {
        contradiction.
      }
      destruct Hcompleted as [Hcompleted | [Hcompleted | []]];
        discriminate.
    }
    destruct
      (decidable.bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = decision_slot /\
          active_participating decision_slot st = true /\
          mss_mvba_invoked (get_slot_state decision_slot st) = true /\
          slot_finalized decision_slot st = false)) eqn:Hguard;
      simpl in Hhandler.
    {
      destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals decision_slot mb st) as [commit_outs commit_st]
        eqn:Hemit.
      inversion Hhandler; subst; clear Hhandler.
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst; clear Hemit.
      simpl in Hcompleted.
      destruct Hcompleted as [Hcompleted | [Hcompleted | [Hcompleted | []]]].
      {
        discriminate.
      }
      {
        discriminate.
      }
      inversion Hcompleted; subst slot_no; clear Hcompleted.
      exists (recover_proposals decision_slot (metablock_entries mb)).
      exists
        (flush_completed_log
           (slot_number decision_slot :: mls_completed_slots st)
           (mls_skipped_slots st)
           (recover_proposals decision_slot (metablock_entries mb) ::
            mls_finalized_vectors st)
           (mls_log st)).
      split.
      {
        rewrite Hrecover_slot.
        reflexivity.
      }
      split.
      {
        simpl.
        left.
        reflexivity.
      }
      {
        simpl.
        right.
        left.
        reflexivity.
      }
    }
    {
      inversion Hhandler; subst; simpl in Hcompleted; contradiction.
    }
  Qed.
  Lemma mcp_honest_net_handler_completed_output_has_finalized_log_output
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators phase_gap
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
    exists pv log,
      In (MOutputFinalized pv) outs /\
      In (MOutputLog log) outs.
  Proof.
    destruct msg as
      [chunk | vote | fast_slot fast_mb | commit_vote
      | qc_slot entries cert | fallback_vote | commit_slot mb mvba_cert];
      simpl; intros Hhandler Hcompleted.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl in Hhandler.
      {
        destruct
          (decidable.bool_decide
             (active_participating
                (chunk_header_slot (chunk_message_header chunk)) st = true /\
              chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl in Hhandler.
        {
          destruct (decidable.bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst; simpl in Hcompleted; contradiction.
        }
        {
          inversion Hhandler; subst; simpl in Hcompleted; contradiction.
        }
      }
      {
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
      }
    }
    {
      destruct
        (decidable.bool_decide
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
          as [mb |] eqn:Hfast;
          simpl in Hhandler.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl in Hhandler.
          {
            pose proof
              (@process_fast_metablock_and_due_mvba_no_completed_output
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _
                 validators phase_gap recover_proposals sign_commit_entries
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now (vote_message_slot vote) mb slot_state slot_no)
              as Hno_completed.
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap recover_proposals sign_commit_entries
                 valid_fast_metablock valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
            simpl in Hno_completed.
            simpl in Hhandler.
            inversion Hhandler; subst; clear Hhandler.
            exfalso.
            exact (Hno_completed Hcompleted).
          }
          {
            pose proof
              (@slot_phase_step_no_completed_output
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root sign_entry
                 sign_fallback_entry sign_fallback_slot valid_fast_metablock
                 valid_mvba_input try_fallback_metablock
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st)
                 slot_no) as Hno_completed.
            destruct
              (slot_phase_step
                 validators phase_gap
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
            exfalso.
            exact (Hno_completed Hcompleted).
          }
        }
        {
          pose proof
            (@slot_phase_step_no_completed_output
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               slot_no) as Hno_completed.
          destruct
            (slot_phase_step
               validators phase_gap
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
          exfalso.
          exact (Hno_completed Hcompleted).
        }
      }
      {
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_fast_metablock fast_mb = true /\
            metablock_slot fast_mb = fast_slot /\
            active_participating fast_slot st = true)) eqn:Hguard;
        simpl in Hhandler.
      {
        pose proof
          (@process_fast_metablock_and_due_mvba_no_completed_output
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap recover_proposals sign_commit_entries
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now fast_slot fast_mb (get_slot_state fast_slot st) slot_no)
          as Hno_completed.
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals sign_commit_entries
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now fast_slot fast_mb (get_slot_state fast_slot st))
          as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
        simpl in Hno_completed.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        exact (Hno_completed Hcompleted).
      }
      {
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (validator_member validators
              (commit_vote_voter commit_vote) = true /\
            valid_commit_vote
              (commit_vote_voter commit_vote) commit_vote = true /\
            active_participating (commit_vote_slot commit_vote) st = true /\
            commit_vote_seen commit_vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot commit_vote) st)) =
            false)) eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_commit_vote commit_vote
            (get_slot_state (commit_vote_slot commit_vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot commit_vote)
             (commit_vote_entries commit_vote)
             (mss_commit_votes slot_state)) as [commit_cert |] eqn:Hcert;
          simpl in Hhandler.
        {
          set (st_before_commit :=
            put_slot_state (commit_vote_slot commit_vote) slot_state st).
          fold st_before_commit in Hhandler.
          destruct
            (decidable.bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot commit_vote)
                  (commit_vote_entries commit_vote) commit_cert = true))
            eqn:Hcert_valid;
            simpl in Hhandler.
          {
            destruct
              (@emit_commit_outputs
                 Validator Payload Root Chunk MerkleProof Share Sig
                 recover_proposals
                 (commit_vote_slot commit_vote)
                 (mkMetaBlock
                    (commit_vote_slot commit_vote)
                    (List.map
                       (fun entry =>
                         (entry_proposer entry, EvidenceFastQC entry []))
                       (commit_vote_entries commit_vote))
                    None)
                 st_before_commit) as [outs_commit st_commit] eqn:Hemit.
            inversion Hhandler; subst; clear Hhandler.
            unfold emit_commit_outputs in Hemit.
            inversion Hemit; subst; clear Hemit.
            eexists.
            eexists.
            simpl.
            split.
            {
              left.
              reflexivity.
            }
            {
              right.
              left.
              reflexivity.
            }
          }
          {
            inversion Hhandler; subst; simpl in Hcompleted; contradiction.
          }
        }
        {
          inversion Hhandler; subst; simpl in Hcompleted; contradiction.
        }
      }
      {
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_fast_commit_certificate qc_slot entries cert = true /\
            slot_finalized qc_slot st = false /\
            slot_skipped qc_slot st = false)) eqn:Hguard;
        simpl in Hhandler.
      {
        destruct
          (@emit_commit_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             recover_proposals qc_slot
             (mkMetaBlock
                qc_slot
                (List.map
                   (fun entry =>
                     (entry_proposer entry, EvidenceFastQC entry []))
                   entries)
                None)
             st) as [outs_commit st_commit] eqn:Hemit.
        inversion Hhandler; subst; clear Hhandler.
        unfold emit_commit_outputs in Hemit.
        inversion Hemit; subst; clear Hemit.
        eexists.
        eexists.
        simpl.
        split.
        {
          left.
          reflexivity.
        }
        {
          right.
          left.
          reflexivity.
        }
      }
      {
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (validator_member validators
              (fallback_vote_voter fallback_vote) = true /\
            valid_fallback_vote
              (fallback_vote_voter fallback_vote) fallback_vote = true /\
            active_participating (fallback_vote_slot fallback_vote) st =
            true /\
            fallback_vote_seen fallback_vote
              (mss_fallback_votes
                 (get_slot_state (fallback_vote_slot fallback_vote) st)) =
            false)) eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_fallback_vote fallback_vote
            (get_slot_state (fallback_vote_slot fallback_vote) st)).
        fold slot_state in Hhandler.
        pose proof
          (@slot_phase_step_no_completed_output
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot fallback_vote)
             (put_slot_state (fallback_vote_slot fallback_vote) slot_state st)
             slot_no) as Hno_completed.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot fallback_vote)
             (put_slot_state (fallback_vote_slot fallback_vote)
                slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hno_completed.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        exact (Hno_completed Hcompleted).
      }
      {
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
      }
    }
    destruct
      (decidable.bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb mvba_cert = true /\
          metablock_slot mb = commit_slot /\
          slot_finalized commit_slot st = false /\
          slot_skipped commit_slot st = false)) eqn:Hguard;
      simpl in Hhandler.
    {
      destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals commit_slot mb st) as [outs_commit st_commit]
        eqn:Hemit.
      inversion Hhandler; subst; clear Hhandler.
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst; clear Hemit.
      eexists.
      eexists.
      simpl.
      split.
      {
        left.
        reflexivity.
      }
      {
        right.
        left.
        reflexivity.
      }
    }
    {
      inversion Hhandler; subst; simpl in Hcompleted; contradiction.
    }
  Qed.

  Lemma
    mcp_honest_net_handler_completed_output_has_matching_finalized_log_output
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators phase_gap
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
    exists pv log,
      slot_number (pv_slot pv) = slot_no /\
      In (MOutputFinalized pv) outs /\
      In (MOutputLog log) outs.
  Proof.
    destruct msg as
      [chunk | vote | fast_slot fast_mb | commit_vote
      | qc_slot entries cert | fallback_vote | commit_slot mb mvba_cert];
      simpl; intros Hrecover_slot Hhandler Hcompleted.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl in Hhandler.
      {
        destruct
          (decidable.bool_decide
             (active_participating
                (chunk_header_slot (chunk_message_header chunk)) st = true /\
              chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl in Hhandler.
        {
          destruct (decidable.bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst; simpl in Hcompleted; contradiction.
        }
        {
          inversion Hhandler; subst; simpl in Hcompleted; contradiction.
        }
      }
      {
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
      }
    }
    {
      destruct
        (decidable.bool_decide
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
          as [mb |] eqn:Hfast;
          simpl in Hhandler.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl in Hhandler.
          {
            pose proof
              (@process_fast_metablock_and_due_mvba_no_completed_output
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _
                 validators phase_gap recover_proposals sign_commit_entries
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now (vote_message_slot vote) mb slot_state slot_no)
              as Hno_completed.
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap recover_proposals sign_commit_entries
                 valid_fast_metablock valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
            simpl in Hno_completed.
            simpl in Hhandler.
            inversion Hhandler; subst; clear Hhandler.
            exfalso.
            exact (Hno_completed Hcompleted).
          }
          {
            pose proof
              (@slot_phase_step_no_completed_output
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root sign_entry
                 sign_fallback_entry sign_fallback_slot valid_fast_metablock
                 valid_mvba_input try_fallback_metablock
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st)
                 slot_no) as Hno_completed.
            destruct
              (slot_phase_step
                 validators phase_gap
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
            exfalso.
            exact (Hno_completed Hcompleted).
          }
        }
        {
          pose proof
            (@slot_phase_step_no_completed_output
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               slot_no) as Hno_completed.
          destruct
            (slot_phase_step
               validators phase_gap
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
          exfalso.
          exact (Hno_completed Hcompleted).
        }
      }
      {
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_fast_metablock fast_mb = true /\
            metablock_slot fast_mb = fast_slot /\
            active_participating fast_slot st = true)) eqn:Hguard;
        simpl in Hhandler.
      {
        pose proof
          (@process_fast_metablock_and_due_mvba_no_completed_output
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap recover_proposals sign_commit_entries
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now fast_slot fast_mb (get_slot_state fast_slot st) slot_no)
          as Hno_completed.
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals sign_commit_entries
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now fast_slot fast_mb (get_slot_state fast_slot st))
          as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
        simpl in Hno_completed.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        exact (Hno_completed Hcompleted).
      }
      {
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (validator_member validators
              (commit_vote_voter commit_vote) = true /\
            valid_commit_vote
              (commit_vote_voter commit_vote) commit_vote = true /\
            active_participating (commit_vote_slot commit_vote) st = true /\
            commit_vote_seen commit_vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot commit_vote) st)) =
            false)) eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_commit_vote commit_vote
            (get_slot_state (commit_vote_slot commit_vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot commit_vote)
             (commit_vote_entries commit_vote)
             (mss_commit_votes slot_state)) as [commit_cert |] eqn:Hcert;
          simpl in Hhandler.
        {
          set (st_before_commit :=
            put_slot_state (commit_vote_slot commit_vote) slot_state st).
          fold st_before_commit in Hhandler.
          destruct
            (decidable.bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot commit_vote)
                  (commit_vote_entries commit_vote) commit_cert = true))
            eqn:Hcert_valid;
            simpl in Hhandler.
          {
            destruct
              (@emit_commit_outputs
                 Validator Payload Root Chunk MerkleProof Share Sig
                 recover_proposals
                 (commit_vote_slot commit_vote)
                 (mkMetaBlock
                    (commit_vote_slot commit_vote)
                    (List.map
                       (fun entry =>
                         (entry_proposer entry, EvidenceFastQC entry []))
                       (commit_vote_entries commit_vote))
                    None)
                 st_before_commit) as [outs_commit st_commit] eqn:Hemit.
            inversion Hhandler; subst; clear Hhandler.
            unfold emit_commit_outputs in Hemit.
            inversion Hemit; subst; clear Hemit.
            simpl in Hcompleted.
            destruct Hcompleted as
              [Hcompleted | [Hcompleted | [Hcompleted | []]]].
            {
              discriminate.
            }
            {
              discriminate.
            }
            inversion Hcompleted; subst slot_no; clear Hcompleted.
            exists (recover_proposals
                      (commit_vote_slot commit_vote)
                      (@metablock_entries Validator Root Sig
                         (mkMetaBlock
                            (commit_vote_slot commit_vote)
                            (List.map
                               (fun entry =>
                                 (entry_proposer entry,
                                  EvidenceFastQC entry []))
                               (commit_vote_entries commit_vote))
                            None))).
            exists
              (flush_completed_log
                 (slot_number (commit_vote_slot commit_vote) ::
                  mls_completed_slots st)
                 (mls_skipped_slots st)
                 (recover_proposals
                    (commit_vote_slot commit_vote)
                    (@metablock_entries Validator Root Sig
                       (mkMetaBlock
                          (commit_vote_slot commit_vote)
                          (List.map
                             (fun entry =>
                               (entry_proposer entry,
                                EvidenceFastQC entry []))
                             (commit_vote_entries commit_vote))
                          None)) ::
                  mls_finalized_vectors st)
                 (mls_log st)).
            split.
            {
              rewrite Hrecover_slot.
              reflexivity.
            }
            split.
            {
              simpl.
              left.
              reflexivity.
            }
            {
              simpl.
              right.
              left.
              reflexivity.
            }
          }
          {
            inversion Hhandler; subst; simpl in Hcompleted; contradiction.
          }
        }
        {
          inversion Hhandler; subst; simpl in Hcompleted; contradiction.
        }
      }
      {
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_fast_commit_certificate qc_slot entries cert = true /\
            slot_finalized qc_slot st = false /\
            slot_skipped qc_slot st = false)) eqn:Hguard;
        simpl in Hhandler.
      {
        destruct
          (@emit_commit_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             recover_proposals qc_slot
             (mkMetaBlock
                qc_slot
                (List.map
                   (fun entry =>
                     (entry_proposer entry, EvidenceFastQC entry []))
                   entries)
                None)
             st) as [outs_commit st_commit] eqn:Hemit.
        inversion Hhandler; subst; clear Hhandler.
        unfold emit_commit_outputs in Hemit.
        inversion Hemit; subst; clear Hemit.
        simpl in Hcompleted.
        destruct Hcompleted as
          [Hcompleted | [Hcompleted | [Hcompleted | []]]].
        {
          discriminate.
        }
        {
          discriminate.
        }
        inversion Hcompleted; subst slot_no; clear Hcompleted.
        exists (recover_proposals
                  qc_slot
                  (@metablock_entries Validator Root Sig
                     (mkMetaBlock
                        qc_slot
                        (List.map
                           (fun entry =>
                             (entry_proposer entry, EvidenceFastQC entry []))
                           entries)
                        None))).
        exists
          (flush_completed_log
             (slot_number qc_slot :: mls_completed_slots st)
             (mls_skipped_slots st)
             (recover_proposals
                qc_slot
                (@metablock_entries Validator Root Sig
                   (mkMetaBlock
                      qc_slot
                      (List.map
                         (fun entry =>
                           (entry_proposer entry, EvidenceFastQC entry []))
                         entries)
                      None)) ::
              mls_finalized_vectors st)
             (mls_log st)).
        split.
        {
          rewrite Hrecover_slot.
          reflexivity.
        }
        split.
        {
          simpl.
          left.
          reflexivity.
        }
        {
          simpl.
          right.
          left.
          reflexivity.
        }
      }
      {
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (validator_member validators
              (fallback_vote_voter fallback_vote) = true /\
            valid_fallback_vote
              (fallback_vote_voter fallback_vote) fallback_vote = true /\
            active_participating (fallback_vote_slot fallback_vote) st =
            true /\
            fallback_vote_seen fallback_vote
              (mss_fallback_votes
                 (get_slot_state (fallback_vote_slot fallback_vote) st)) =
            false)) eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_fallback_vote fallback_vote
            (get_slot_state (fallback_vote_slot fallback_vote) st)).
        fold slot_state in Hhandler.
        pose proof
          (@slot_phase_step_no_completed_output
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot fallback_vote)
             (put_slot_state (fallback_vote_slot fallback_vote) slot_state st)
             slot_no) as Hno_completed.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot fallback_vote)
             (put_slot_state (fallback_vote_slot fallback_vote)
                slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hno_completed.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        exact (Hno_completed Hcompleted).
      }
      {
        inversion Hhandler; subst; simpl in Hcompleted; contradiction.
      }
    }
    destruct
      (decidable.bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb mvba_cert = true /\
          metablock_slot mb = commit_slot /\
          slot_finalized commit_slot st = false /\
          slot_skipped commit_slot st = false)) eqn:Hguard;
      simpl in Hhandler.
    {
      destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals commit_slot mb st) as [outs_commit st_commit]
        eqn:Hemit.
      inversion Hhandler; subst; clear Hhandler.
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst; clear Hemit.
      simpl in Hcompleted.
      destruct Hcompleted as
        [Hcompleted | [Hcompleted | [Hcompleted | []]]].
      {
        discriminate.
      }
      {
        discriminate.
      }
      inversion Hcompleted; subst slot_no; clear Hcompleted.
      exists (recover_proposals commit_slot (metablock_entries mb)).
      exists
        (flush_completed_log
           (slot_number commit_slot :: mls_completed_slots st)
           (mls_skipped_slots st)
           (recover_proposals commit_slot (metablock_entries mb) ::
            mls_finalized_vectors st)
           (mls_log st)).
      split.
      {
        rewrite Hrecover_slot.
        reflexivity.
      }
      split.
      {
        simpl.
        left.
        reflexivity.
      }
      {
        simpl.
        right.
        left.
        reflexivity.
      }
    }
    {
      inversion Hhandler; subst; simpl in Hcompleted; contradiction.
    }
  Qed.

  Lemma mcp_honest_net_handler_completed_output_has_log_output
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators phase_gap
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
    exists log,
      In (MOutputLog log) outs.
  Proof.
    intros Hhandler Hcompleted.
    destruct
      (@mcp_honest_net_handler_completed_output_has_finalized_log_output
         now me src msg st st' outs sent slot_no Hhandler Hcompleted)
      as [pv [log [_Hfinalized Hlog]]].
    exists log.
    exact Hlog.
  Qed.

  Lemma mcp_liveness_log_contains_vector_app_left
      (pv : ProposalVectorT) (log suffix : McpLog Validator Payload) :
    log_contains_vector pv log ->
    log_contains_vector pv (log ++ suffix).
  Proof.
    induction log as [|pv_head log IH]; simpl.
    {
      intros Hcontains.
      destruct Hcontains.
    }
    {
      intros Hcontains.
      destruct Hcontains as [Hhead | Htail].
      {
        left.
        exact Hhead.
      }
      {
        right.
        apply IH.
        exact Htail.
      }
    }
  Qed.

  Lemma mcp_liveness_log_contains_vector_app_singleton
      (pv : ProposalVectorT) (log : McpLog Validator Payload) :
    log_contains_vector pv (log ++ [pv]).
  Proof.
    induction log as [|pv_head log IH]; simpl.
    {
      left.
      split; [reflexivity|].
      intros p _.
      reflexivity.
    }
    {
      right.
      exact IH.
    }
  Qed.

  Lemma mcp_liveness_flush_completed_log_from_preserves_contains
      (fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLog Validator Payload)
      (pv : ProposalVectorT) :
    log_contains_vector pv log ->
    log_contains_vector pv
      (flush_completed_log_from
         fuel next_slot completed skipped finalized log).
  Proof.
    intros Hcontains.
    destruct
      (@flush_completed_log_from_appends
         Validator Payload fuel next_slot completed skipped finalized log)
      as [suffix Hflush].
    rewrite Hflush.
    apply mcp_liveness_log_contains_vector_app_left.
    exact Hcontains.
  Qed.

  Lemma mcp_liveness_flush_completed_log_from_contains_next_vector
      (fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLog Validator Payload)
      (pv : ProposalVectorT) :
    slot_number (pv_slot pv) = next_slot ->
    slot_number_skipped next_slot skipped = false ->
    log_contains_vector pv
      (flush_completed_log_from
         (S fuel) next_slot
         (next_slot :: completed) skipped (pv :: finalized) log).
  Proof.
    intros Hpv_slot Hnot_skipped.
    simpl.
    unfold slot_number_resolved.
    rewrite slot_number_completed_cons_true.
    simpl.
    rewrite Hnot_skipped.
    simpl.
    rewrite decidable.bool_decide_eq_true_2.
    {
      apply mcp_liveness_flush_completed_log_from_preserves_contains.
      apply mcp_liveness_log_contains_vector_app_singleton.
    }
    {
      exact Hpv_slot.
    }
  Qed.

  Theorem mcp_honest_input_handler_mvba_decision_adjacent_log_contains
      (v : Validator) (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input
      valid_mvba_certificate
      v (MInputMvbaDecision s mb cert) st =
      (outs, st', sent) ->
    valid_mvba_input mb = true ->
    valid_mvba_certificate mb cert = true ->
    metablock_slot mb = s ->
    active_participating s st = true ->
    mss_mvba_invoked (get_slot_state s st) = true ->
    slot_finalized s st = false ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    slot_number s = S (last_log_slot_number (mls_log st)) ->
    exists pv log,
      pv = recover_proposals s (metablock_entries mb) /\
      In (MOutputLog log) outs /\
      log_contains_vector pv log.
  Proof.
    intros Hhandler Hvalid Hcert Hslot Hactive Hmvba_invoked Hnot_finalized
      Hpv_slot Hadjacent.
    simpl in Hhandler.
    rewrite decidable.bool_decide_eq_true_2 in Hhandler.
    {
      destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals s mb st) as [commit_outs commit_st] eqn:Hemit.
      inversion Hhandler; subst; clear Hhandler.
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst; clear Hemit.
      set (pv :=
        recover_proposals (metablock_slot mb) (metablock_entries mb)).
      exists pv.
      exists
        (flush_completed_log
           (slot_number (metablock_slot mb) :: mls_completed_slots st)
           (mls_skipped_slots st)
           (pv :: mls_finalized_vectors st)
           (mls_log st)).
      split.
      {
        reflexivity.
      }
      split.
      {
        simpl.
        right.
        left.
        reflexivity.
      }
      {
        subst pv.
        unfold flush_completed_log.
        rewrite Hadjacent.
        assert
          (Hnot_skipped :
            slot_number_skipped
              (slot_number (metablock_slot mb))
              (mls_skipped_slots st) = false).
        {
          unfold active_participating in Hactive.
          destruct (slot_opened (metablock_slot mb) st);
            simpl in Hactive;
            try discriminate.
          destruct (slot_finalized (metablock_slot mb) st);
            simpl in Hactive;
            try discriminate.
          destruct (slot_skipped (metablock_slot mb) st) eqn:Hskipped;
            simpl in Hactive;
            try discriminate.
          unfold slot_skipped in Hskipped.
          exact Hskipped.
        }
        eapply mcp_liveness_flush_completed_log_from_contains_next_vector.
        {
          rewrite Hpv_slot.
          exact Hadjacent.
        }
        {
          rewrite <- Hadjacent.
          exact Hnot_skipped.
        }
      }
    }
    {
      repeat split; assumption.
    }
  Qed.

  Theorem mcp_open_slot_input_event_schedules_phase_timers
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @mcp_open_slot_input_event
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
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
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock
      v s ev ->
    @mcp_event_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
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
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock
      v (MOutputOpened s) ev ->
    @mcp_slot_phase_timers_scheduled
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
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
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock
      v s ev.
  Proof.
    intros Hexec Hhonest Hin Hinput Hopened.
    unfold initialized_timed_execution in Hexec.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         v (st:=initial_mcp_local_state)
         Hprefix Hinit_state)
      as [st_before Hstate_before].
    unfold mcp_open_slot_input_event in Hinput.
    unfold mcp_event_outputs in Hopened.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hinput; try contradiction.
    {
      destruct Hinput as [Heq_h Heq_inp].
      subst h inp.
      simpl in Hopened.
      destruct Hopened as [_ Hopened].
      change
        (mcp_input_handler
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate byzantine_input_handler
          v (MInputOpenSlot s) (tn_state net0 v) =
        (outputs, d, sent)) in Hhandler.
      change
        (mcp_input_timer_commands
          (MvbaCert:=MvbaCert) (ByzantineData:=ByzantineData)
          network_delta phase_gap clock_epsilon
          v (MInputOpenSlot s) (tn_state net0 v) = []) in Htimer_empty.
      replace (tn_state net0 v) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      replace (tn_state net0 v) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Htimer_empty by (symmetry; exact Hstate_before).
      cbn in Hhandler, Htimer_empty.
      destruct (slot_opened s st_before || slot_resolved s st_before)
        eqn:Hguard.
      {
        inversion Hhandler; subst; clear Hhandler.
        simpl in Hopened.
        contradiction.
      }
      inversion Hhandler; subst; clear Hhandler.
      simpl in Htimer_empty.
      discriminate.
    }
    {
      destruct Hinput as [Heq_h Heq_inp].
      subst h inp.
      simpl in Hopened.
      destruct Hopened as [_ Hopened].
      change
        (mcp_input_handler
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate byzantine_input_handler
          v (MInputOpenSlot s) (tn_state net0 v) =
        (outputs, d, sent)) in Hhandler.
      change
        (mcp_input_timer_commands
          (MvbaCert:=MvbaCert) (ByzantineData:=ByzantineData)
          network_delta phase_gap clock_epsilon
          v (MInputOpenSlot s) (tn_state net0 v) =
        timer_commands) in Htimer_commands.
      replace (tn_state net0 v) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      replace (tn_state net0 v) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Htimer_commands by (symmetry; exact Hstate_before).
      cbn in Hhandler, Htimer_commands.
      destruct (slot_opened s st_before || slot_resolved s st_before)
        eqn:Hguard.
      {
        inversion Hhandler; subst; clear Hhandler.
        simpl in Hopened.
        contradiction.
      }
      inversion Hhandler; subst; clear Hhandler.
      unfold mcp_slot_phase_timers_scheduled.
      unfold mcp_timer_deadline.
      repeat split.
      {
        exists (slot_phase_timer_commands
                  network_delta phase_gap clock_epsilon s).
        split; [ simpl; split; reflexivity | simpl; auto ].
      }
      {
        exists (slot_phase_timer_commands
                  network_delta phase_gap clock_epsilon s).
        split; [ simpl; split; reflexivity | simpl; auto ].
      }
      {
        exists (slot_phase_timer_commands
                  network_delta phase_gap clock_epsilon s).
        split; [ simpl; split; reflexivity | simpl; auto ].
      }
      {
        exists (slot_phase_timer_commands
                  network_delta phase_gap clock_epsilon s).
        split; [ simpl; split; reflexivity | simpl; auto ].
      }
    }
  Qed.

  Theorem mcp_honest_input_event_runs_honest_handler
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (inp : McpInputT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_input McpTimedParamsT v inp ev ->
    exists st_before outputs st_after sent new_packets timer_commands,
      te_kind ev =
        @TimedEventInput McpTimedParamsT
          v inp outputs new_packets timer_commands /\
      @honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators recover_proposals valid_mvba_input
        valid_mvba_certificate
        v inp st_before =
        (outputs, st_after, sent).
  Proof.
    intros Hexec Hhonest Hin Hinput.
    unfold initialized_timed_execution in Hexec.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         v (st:=initial_mcp_local_state)
         Hprefix Hinit_state)
      as [st_before Hstate_before].
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp_step outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp_step outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hinput; try contradiction.
    {
      destruct Hinput as [Heq_h Heq_inp].
      subst h inp_step.
      change
        (mcp_input_handler
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate byzantine_input_handler
          v inp (tn_state net0 v) =
        (outputs, d, sent)) in Hhandler.
      replace (tn_state net0 v) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate
           v inp st_before)
        as [[outputs' st_after] sent'] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      exists st_before, outputs, st_after, sent, new_packets, [].
      split.
      {
        reflexivity.
      }
      {
        exact Hhonest_handler.
      }
    }
    {
      destruct Hinput as [Heq_h Heq_inp].
      subst h inp_step.
      change
        (mcp_input_handler
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate byzantine_input_handler
          v inp (tn_state net0 v) =
        (outputs, d, sent)) in Hhandler.
      replace (tn_state net0 v) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate
           v inp st_before)
        as [[outputs' st_after] sent'] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      exists st_before, outputs, st_after, sent, new_packets,
        (@input_timer_commands McpTimedParamsT v inp (tn_state net0 v)).
      split.
      {
        reflexivity.
      }
      {
        exact Hhonest_handler.
      }
    }
  Qed.

  Theorem mcp_open_slot_input_event_pre_state_unresolved
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_input McpTimedParamsT v (MInputOpenSlot s) ev ->
    mcp_event_outputs v (MOutputOpened s) ev ->
    exists st_before outputs st_after sent new_packets timer_commands,
      te_kind ev =
        @TimedEventInput McpTimedParamsT
          v (MInputOpenSlot s) outputs new_packets timer_commands /\
      @honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators recover_proposals valid_mvba_input
        valid_mvba_certificate
        v (MInputOpenSlot s) st_before =
        (outputs, st_after, sent) /\
      slot_opened s st_before = false /\
      slot_resolved s st_before = false.
  Proof.
    intros Hexec Hhonest Hin Hinput Hopened_output.
    destruct
      (mcp_honest_input_event_runs_honest_handler
         (tr:=tr) (net:=net) (v:=v)
         (MInputOpenSlot s) ev Hexec Hhonest Hin Hinput)
      as [st_before [outputs [st_after [sent
        [new_packets [timer_commands [Hkind Hhandler]]]]]]].
    unfold mcp_event_outputs in Hopened_output.
    destruct ev as [event_time event_kind].
    simpl in Hkind, Hopened_output |- *.
    subst event_kind.
    simpl in Hopened_output.
    destruct Hopened_output as [_ Hopened_output].
    cbn in Hhandler.
    destruct (slot_opened s st_before) eqn:Hopened_state.
    {
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hopened_output.
      contradiction.
    }
    destruct (slot_resolved s st_before) eqn:Hresolved_state.
    {
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hopened_output.
      contradiction.
    }
    exists st_before, outputs, st_after, sent, new_packets, timer_commands.
    split.
    {
      reflexivity.
    }
    split.
    {
      rewrite Hopened_state, Hresolved_state.
      exact Hhandler.
    }
    split.
    {
      exact Hopened_state.
    }
    {
      exact Hresolved_state.
    }
  Qed.

  Theorem mcp_open_slot_input_event_split_pre_state_unresolved
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_input McpTimedParamsT v (MInputOpenSlot s) ev ->
    mcp_event_outputs v (MOutputOpened s) ev ->
    exists pre post net_before net_after st_before,
      tr = pre ++ ev :: post /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before pre /\
      @timed_step McpTimedParamsT net_before net_after ev /\
      @timed_step_star McpTimedParamsT net_after net post /\
      tn_state net_before v = McpHonestState st_before /\
      slot_opened s st_before = false /\
      slot_resolved s st_before = false.
  Proof.
    intros Hexec Hhonest Hin Hinput Hopened_output.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         v (st:=initial_mcp_local_state)
         Hprefix Hinit_state)
      as [st_before Hstate_before].
    subst tr.
    unfold mcp_event_outputs in Hopened_output.
    pose proof Hstep as Hstep_ev.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp_step outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp_step outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hinput, Hopened_output; try contradiction.
    {
      destruct Hinput as [Heq_h Heq_inp].
      subst h inp_step.
      destruct Hopened_output as [_ Hopened_output].
      change
        (mcp_input_handler
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate byzantine_input_handler
          v (MInputOpenSlot s) (tn_state net0 v) =
        (outputs, d, sent)) in Hhandler.
      replace (tn_state net0 v) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      destruct (slot_opened s st_before) eqn:Hopened_state.
      {
        inversion Hhandler; subst; clear Hhandler.
        simpl in Hopened_output.
        contradiction.
      }
      destruct (slot_resolved s st_before) eqn:Hresolved_state.
      {
        inversion Hhandler; subst; clear Hhandler.
        simpl in Hopened_output.
        contradiction.
      }
      exists pre, post, net0.
      eexists.
      exists st_before.
      split.
      {
        reflexivity.
      }
      split.
      {
        exact Hprefix.
      }
      split.
      {
        exact Hstep_ev.
      }
      split.
      {
        exact Hsuffix.
      }
      split.
      {
        exact Hstate_before.
      }
      split.
      {
        exact Hopened_state.
      }
      {
        exact Hresolved_state.
      }
    }
    {
      destruct Hinput as [Heq_h Heq_inp].
      subst h inp_step.
      destruct Hopened_output as [_ Hopened_output].
      change
        (mcp_input_handler
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate byzantine_input_handler
          v (MInputOpenSlot s) (tn_state net0 v) =
        (outputs, d, sent)) in Hhandler.
      replace (tn_state net0 v) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      destruct (slot_opened s st_before) eqn:Hopened_state.
      {
        inversion Hhandler; subst; clear Hhandler.
        simpl in Hopened_output.
        contradiction.
      }
      destruct (slot_resolved s st_before) eqn:Hresolved_state.
      {
        inversion Hhandler; subst; clear Hhandler.
        simpl in Hopened_output.
        contradiction.
      }
      exists pre, post, net0.
      eexists.
      exists st_before.
      split.
      {
        reflexivity.
      }
      split.
      {
        exact Hprefix.
      }
      split.
      {
        exact Hstep_ev.
      }
      split.
      {
        exact Hsuffix.
      }
      split.
      {
        exact Hstate_before.
      }
      split.
      {
        exact Hopened_state.
      }
      {
        exact Hresolved_state.
      }
    }
  Qed.

  Theorem mcp_open_slot_input_event_split_prefix_not_completed
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_input McpTimedParamsT v (MInputOpenSlot s) ev ->
    mcp_event_outputs v (MOutputOpened s) ev ->
    exists pre post net_before net_after st_before,
      tr = pre ++ ev :: post /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before pre /\
      @timed_step McpTimedParamsT net_before net_after ev /\
      @timed_step_star McpTimedParamsT net_after net post /\
      tn_state net_before v = McpHonestState st_before /\
      slot_opened s st_before = false /\
      slot_resolved s st_before = false /\
      ~ mcp_slot_completed_by_time
          pre (tn_time net_before) v (slot_number s).
  Proof.
    intros Hexec Hhonest Hin Hinput Hopened_output.
    destruct
      (mcp_open_slot_input_event_split_pre_state_unresolved
         (tr:=tr) (net:=net) (v:=v)
         s ev Hexec Hhonest Hin Hinput Hopened_output)
      as [pre Hsplit].
    destruct Hsplit as [post Hsplit].
    destruct Hsplit as [net_before Hsplit].
    destruct Hsplit as [net_after Hsplit].
    destruct Hsplit as [st_before Hsplit].
    destruct Hsplit as [Htr [Hprefix [Hstep [Hsuffix
      [Hstate [Hopened_state Hresolved_state]]]]]].
    assert
      (Hcompleted_false :
        slot_number_completed
          (slot_number s) (mls_completed_slots st_before) = false).
    {
      unfold slot_resolved, slot_number_resolved in Hresolved_state.
      destruct
        (slot_number_completed
           (slot_number s) (mls_completed_slots st_before))
        eqn:Hcompleted.
      {
        discriminate.
      }
      {
        reflexivity.
      }
    }
    exists pre, post, net_before, net_after, st_before.
    repeat split; try assumption.
    {
      intros Hcompleted_by_time.
      pose proof
        (mcp_liveness_completed_by_network_time_reflected_in_state
           Hprefix Hhonest Hstate Hcompleted_by_time)
        as Hcompleted_state.
      rewrite Hcompleted_false in Hcompleted_state.
      discriminate.
    }
  Qed.

  Theorem mcp_mvba_decision_input_event_outputs_commit
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert)
      (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_input
      McpTimedParamsT v (MInputMvbaDecision s mb cert) ev ->
    valid_mvba_input mb = true ->
    valid_mvba_certificate mb cert = true ->
    metablock_slot mb = s ->
    exists st_before : McpLocalStateT,
      active_participating s st_before = true ->
      mss_mvba_invoked (get_slot_state s st_before) = true ->
      slot_finalized s st_before = false ->
      exists pv log,
        pv = recover_proposals s (metablock_entries mb) /\
        @mcp_event_outputs
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert ByzantineData
          _ _ _ _ _ _ _ _
          validators validators_all validators_nodup node_is_honest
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
          byzantine_init byzantine_net_handler byzantine_input_handler
          byzantine_startup_handler byzantine_timer_handler local_clock
          v (MOutputFinalized pv) ev /\
        @mcp_event_outputs
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert ByzantineData
          _ _ _ _ _ _ _ _
          validators validators_all validators_nodup node_is_honest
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
          byzantine_init byzantine_net_handler byzantine_input_handler
          byzantine_startup_handler byzantine_timer_handler local_clock
          v (MOutputLog log) ev /\
        @mcp_event_outputs
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert ByzantineData
          _ _ _ _ _ _ _ _
          validators validators_all validators_nodup node_is_honest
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
          byzantine_init byzantine_net_handler byzantine_input_handler
          byzantine_startup_handler byzantine_timer_handler local_clock
          v (MOutputCompleted (slot_number s)) ev.
  Proof.
    intros Hexec Hhonest Hin Hinput Hvalid Hcert Hslot.
    destruct
      (@mcp_honest_input_event_runs_honest_handler
         tr net v (MInputMvbaDecision s mb cert) ev
         Hexec Hhonest Hin Hinput)
      as [st_before [outputs [st_after [sent [new_packets
        [timer_commands [Hkind Hhandler]]]]]]].
    exists st_before.
    intros Hactive Hmvba_invoked Hnot_finalized.
    destruct
      (@mcp_honest_input_handler_mvba_decision_outputs_commit
         v s mb cert st_before st_after outputs sent
         Hhandler Hvalid Hcert Hslot Hactive Hmvba_invoked
         Hnot_finalized)
      as [pv [log [Hpv [Hfinalized [Hlog Hcompleted]]]]].
    destruct ev as [ev_time ev_kind].
    simpl in Hkind.
    exists pv, log.
    repeat split.
    {
      exact Hpv.
    }
    {
      unfold mcp_event_outputs.
      rewrite Hkind.
      simpl.
      split; [ reflexivity | exact Hfinalized ].
    }
    {
      unfold mcp_event_outputs.
      rewrite Hkind.
      simpl.
      split; [ reflexivity | exact Hlog ].
    }
    {
      unfold mcp_event_outputs.
      rewrite Hkind.
      simpl.
      split; [ reflexivity | exact Hcompleted ].
    }
  Qed.

  Theorem mcp_mvba_decision_input_by_time_outputs_commit_by_time
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert)
      (t : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    mcp_mvba_decision_input_by_time tr t v s mb cert ->
    valid_mvba_input mb = true ->
    valid_mvba_certificate mb cert = true ->
    metablock_slot mb = s ->
    exists st_before : McpLocalStateT,
      active_participating s st_before = true ->
      mss_mvba_invoked (get_slot_state s st_before) = true ->
      slot_finalized s st_before = false ->
      exists pv log,
        pv = recover_proposals s (metablock_entries mb) /\
        mcp_finalized_by_time tr t v pv /\
        mcp_log_output_by_time tr t v log /\
        mcp_slot_completed_by_time tr t v (slot_number s).
  Proof.
    intros Hexec Hhonest Hdecision Hvalid Hcert Hslot.
    destruct Hdecision as [ev [Hin [Htime Hdecision]]].
    assert
      (Hinput :
        @event_input
          McpTimedParamsT v (MInputMvbaDecision s mb cert) ev).
    {
      unfold event_input.
      destruct ev as [ev_time ev_kind].
      simpl in Hdecision |- *.
      destruct ev_kind
        as [p outputs new_packets
           | h inp outputs new_packets timer_commands
           | h outputs new_packets timer_commands
           | h timer outputs new_packets timer_commands
           | p_drop
           |];
        simpl in Hdecision; try contradiction.
      destruct inp as [proposal | opened_slot | s' mb' cert'];
        try contradiction.
      destruct Hdecision as [Hh [Hs [Hmb Hcert_eq]]].
      subst h s' mb' cert'.
      split; reflexivity.
    }
    destruct
      (@mcp_mvba_decision_input_event_outputs_commit
         tr net v s mb cert ev
         Hexec Hhonest Hin Hinput Hvalid Hcert Hslot)
      as [st_before Hcommit].
    exists st_before.
    intros Hactive Hmvba_invoked Hnot_finalized.
    destruct
      (Hcommit Hactive Hmvba_invoked Hnot_finalized)
      as [pv [log [Hpv [Hfinalized [Hlog Hcompleted]]]]].
    exists pv, log.
    repeat split.
    {
      exact Hpv.
    }
    {
      unfold mcp_finalized_by_time.
      exists ev.
      split.
      {
        exact Hin.
      }
      split.
      {
        exact Htime.
      }
      {
        exact Hfinalized.
      }
    }
    {
      unfold mcp_log_output_by_time.
      exists ev.
      split.
      {
        exact Hin.
      }
      split.
      {
        exact Htime.
      }
      {
        exact Hlog.
      }
    }
    {
      unfold mcp_slot_completed_by_time.
      exists ev.
      split.
      {
        exact Hin.
      }
      split.
      {
        exact Htime.
      }
      {
        exact Hcompleted.
      }
    }
  Qed.

  Theorem mcp_mvba_decision_input_by_time_vector_in_log_by_time_adjacent
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert)
      (t : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    mcp_mvba_decision_input_by_time tr t v s mb cert ->
    valid_mvba_input mb = true ->
    valid_mvba_certificate mb cert = true ->
    metablock_slot mb = s ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    exists st_before : McpLocalStateT,
      active_participating s st_before = true ->
      mss_mvba_invoked (get_slot_state s st_before) = true ->
      slot_finalized s st_before = false ->
      slot_number s = S (last_log_slot_number (mls_log st_before)) ->
      exists pv,
        pv = recover_proposals s (metablock_entries mb) /\
        mcp_vector_in_log_by_time tr t v pv.
  Proof.
    intros Hexec Hhonest Hlog_wf_property Hdecision Hvalid Hcert Hslot
      Hpv_slot.
    destruct Hdecision as [ev [Hin [Htime Hdecision]]].
    assert
      (Hinput :
        @event_input
          McpTimedParamsT v (MInputMvbaDecision s mb cert) ev).
    {
      unfold event_input.
      destruct ev as [ev_time ev_kind].
      simpl in Hdecision |- *.
      destruct ev_kind
        as [p outputs new_packets
           | h inp outputs new_packets timer_commands
           | h outputs new_packets timer_commands
           | h timer outputs new_packets timer_commands
           | p_drop
           |];
        simpl in Hdecision; try contradiction.
      destruct inp as [proposal | opened_slot | s' mb' cert'];
        try contradiction.
      destruct Hdecision as [Hh [Hs [Hmb Hcert_eq]]].
      subst h s' mb' cert'.
      split; reflexivity.
    }
    destruct
      (@mcp_honest_input_event_runs_honest_handler
         tr net v (MInputMvbaDecision s mb cert) ev
         Hexec Hhonest Hin Hinput)
      as [st_before [outputs [st_after [sent [new_packets
        [timer_commands [Hkind Hhandler]]]]]]].
    exists st_before.
    intros Hactive Hmvba_invoked Hnot_finalized Hadjacent.
    destruct
      (@mcp_honest_input_handler_mvba_decision_adjacent_log_contains
         v s mb cert st_before st_after outputs sent
         Hhandler Hvalid Hcert Hslot Hactive Hmvba_invoked
         Hnot_finalized Hpv_slot Hadjacent)
      as [pv [log [Hpv [Hlog_output Hcontains]]]].
    destruct ev as [ev_time ev_kind].
    simpl in Hkind.
    assert
      (Hlog_by_time :
        mcp_log_output_by_time tr t v log).
    {
      unfold mcp_log_output_by_time.
      exists {| te_time := ev_time; te_kind := ev_kind |}.
      split.
      {
        exact Hin.
      }
      split.
      {
        exact Htime.
      }
      {
        unfold mcp_event_outputs.
        rewrite Hkind.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          exact Hlog_output.
        }
      }
    }
    pose proof
      (Hlog_wf_property v t log Hhonest Hlog_by_time)
      as Hlog_wf.
    exists pv.
    split.
    {
      exact Hpv.
    }
    {
      unfold mcp_vector_in_log_by_time.
      exists log.
      split; [ exact Hlog_by_time | ].
      split; [ exact Hlog_wf | exact Hcontains ].
    }
  Qed.

  Theorem mcp_honest_timer_event_runs_honest_handler
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (tm : McpTimerT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer McpTimedParamsT v tm ev ->
    exists st_before outputs st_after sent timer_commands new_packets,
      te_kind ev =
        @TimedEventTimer McpTimedParamsT
          v tm outputs new_packets timer_commands /\
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        _ validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input try_fallback_metablock
        (local_clock v (te_time ev)) v tm st_before =
        (outputs, st_after, sent, timer_commands).
  Proof.
    intros Hexec Hhonest Hin Htimer.
    unfold initialized_timed_execution in Hexec.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         v (st:=initial_mcp_local_state)
         Hprefix Hinit_state)
      as [st_before Hstate_before].
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Htimer; try contradiction.
    {
      destruct Htimer as [Howner Htm].
      subst v tm.
      change
        (@mcp_timer_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert ByzantineData
          _ validators network_delta phase_gap
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
          valid_fast_metablock valid_mvba_input try_fallback_metablock
          byzantine_timer_handler
          (local_clock (st_owner scheduled) event_time)
          (st_owner scheduled) (st_timer scheduled)
          (tn_state net0 (st_owner scheduled)) =
        (outputs, d, sent, timer_commands)) in Hhandler.
      replace (tn_state net0 (st_owner scheduled)) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      destruct
        (@honest_timer_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert
           _ validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st_before)
        as [[[outputs' st_after] sent'] timer_commands']
        eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      exists st_before, outputs, st_after, sent, timer_commands,
        new_packets.
      split.
      {
        reflexivity.
      }
      {
        exact Hhonest_handler.
      }
    }
  Qed.

  Theorem mcp_honest_timer_event_runs_honest_handler_with_packet_tags
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (tm : McpTimerT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer McpTimedParamsT v tm ev ->
    exists st_before outputs st_after sent timer_commands new_packets
           next_id next_id',
      te_kind ev =
        @TimedEventTimer McpTimedParamsT
          v tm outputs new_packets timer_commands /\
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        _ validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input try_fallback_metablock
        (local_clock v (te_time ev)) v tm st_before =
        (outputs, st_after, sent, timer_commands) /\
      @tag_packets_from McpTimedParamsT
        (te_time ev) next_id v sent =
        (new_packets, next_id').
  Proof.
    intros Hexec Hhonest Hin Htimer.
    unfold initialized_timed_execution in Hexec.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         v (st:=initial_mcp_local_state)
         Hprefix Hinit_state)
      as [st_before Hstate_before].
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Htimer; try contradiction.
    {
      destruct Htimer as [Howner Htm].
      subst v tm.
      change
        (@mcp_timer_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert ByzantineData
          _ validators network_delta phase_gap
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
          valid_fast_metablock valid_mvba_input try_fallback_metablock
          byzantine_timer_handler
          (local_clock (st_owner scheduled) event_time)
          (st_owner scheduled) (st_timer scheduled)
          (tn_state net0 (st_owner scheduled)) =
        (outputs, d, sent, timer_commands)) in Hhandler.
      replace (tn_state net0 (st_owner scheduled)) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      destruct
        (@honest_timer_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert
           _ validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st_before)
        as [[[outputs' st_after] sent'] timer_commands']
        eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      exists st_before, outputs, st_after, sent, timer_commands,
        new_packets, (tn_next_id net0), next_id'.
      split.
      {
        reflexivity.
      }
      split.
      {
        cbn.
        exact Hhonest_handler.
      }
      {
        cbn.
        exact Htag.
      }
    }
  Qed.

  Theorem mcp_honest_timer_step_runs_honest_handler
      (net_before net_after : McpNetworkT)
      (v : Validator) (tm : McpTimerT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (timer_commands : list (@timer_command McpTimerT))
      (ev : McpEventT) (st_before : McpLocalStateT) :
    @honest_node Validator node_is_honest v ->
    @timed_step McpTimedParamsT net_before net_after ev ->
    tn_state net_before v = McpHonestState st_before ->
    te_kind ev =
      @TimedEventTimer McpTimedParamsT
        v tm outputs new_packets timer_commands ->
    exists st_after sent,
      tn_state net_after v = McpHonestState st_after /\
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        _ validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input try_fallback_metablock
        (local_clock v (te_time ev)) v tm st_before =
      (outputs, st_after, sent, timer_commands).
  Proof.
    intros _Hhonest Hstep Hstate_before Htimer.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs' d sent
        new_packets' next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs' d sent new_packets' next_id'
        Htime Hhandler Htimer_empty Htag
      | net0 event_time h inp outputs' d sent timer_commands'
        new_packets' next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs' d sent timer_commands'
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands' new_packets' next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Htimer; inversion Htimer; subst; clear Htimer;
      try discriminate.
    change
      (@mcp_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert ByzantineData
        _ validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input try_fallback_metablock
        byzantine_timer_handler
        (local_clock (st_owner scheduled) event_time)
        (st_owner scheduled) (st_timer scheduled)
        (tn_state net0 (st_owner scheduled)) =
      (outputs, d, sent, timer_commands)) in Hhandler.
    replace (tn_state net0 (st_owner scheduled)) with
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig
         ByzantineData st_before)
      in Hhandler by (symmetry; exact Hstate_before).
    cbn in Hhandler.
    destruct
      (@honest_timer_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         _ validators network_delta phase_gap
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input try_fallback_metablock
         (local_clock (st_owner scheduled) event_time)
         (st_owner scheduled) (st_timer scheduled) st_before)
      as [[[outputs0 st_after] sent0] timer_commands0]
      eqn:Hhonest_handler.
    inversion Hhandler; subst; clear Hhandler.
    exists st_after, sent.
    split.
    {
      autorewrite with timed_network_state.
      reflexivity.
    }
    {
      exact Hhonest_handler.
    }
  Qed.

  Theorem mcp_honest_timer_step_event_runs_honest_handler
      (net_before net_after : McpNetworkT)
      (v : Validator) (tm : McpTimerT)
      (ev : McpEventT) (st_before : McpLocalStateT) :
    @honest_node Validator node_is_honest v ->
    @timed_step McpTimedParamsT net_before net_after ev ->
    tn_state net_before v = McpHonestState st_before ->
    @event_timer McpTimedParamsT v tm ev ->
    exists outputs st_after sent timer_commands new_packets,
      te_kind ev =
        @TimedEventTimer McpTimedParamsT
          v tm outputs new_packets timer_commands /\
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        _ validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input try_fallback_metablock
        (local_clock v (te_time ev)) v tm st_before =
      (outputs, st_after, sent, timer_commands).
  Proof.
    intros Hhonest Hstep Hstate_before Htimer.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Htimer; try contradiction.
    {
      destruct Htimer as [Howner Htm].
      subst v tm.
      change
        (@mcp_timer_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert ByzantineData
          _ validators network_delta phase_gap
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
          valid_fast_metablock valid_mvba_input try_fallback_metablock
          byzantine_timer_handler
          (local_clock (st_owner scheduled) event_time)
          (st_owner scheduled) (st_timer scheduled)
          (tn_state net0 (st_owner scheduled)) =
        (outputs, d, sent, timer_commands)) in Hhandler.
      replace (tn_state net0 (st_owner scheduled)) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      destruct
        (@honest_timer_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert
           _ validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st_before)
        as [[[outputs' st_after] sent'] timer_commands']
        eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      exists outputs, st_after, sent, timer_commands, new_packets.
      split.
      {
        reflexivity.
      }
      {
        exact Hhonest_handler.
      }
    }
  Qed.

  Theorem mcp_honest_timer_step_event_runs_honest_handler_with_packet_tags
      (net_before net_after : McpNetworkT)
      (v : Validator) (tm : McpTimerT)
      (ev : McpEventT) (st_before : McpLocalStateT) :
    @honest_node Validator node_is_honest v ->
    @timed_step McpTimedParamsT net_before net_after ev ->
    tn_state net_before v = McpHonestState st_before ->
    @event_timer McpTimedParamsT v tm ev ->
    exists outputs st_after sent timer_commands new_packets next_id',
      te_kind ev =
        @TimedEventTimer McpTimedParamsT
          v tm outputs new_packets timer_commands /\
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        _ validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input try_fallback_metablock
        (local_clock v (te_time ev)) v tm st_before =
      (outputs, st_after, sent, timer_commands) /\
      @tag_packets_from McpTimedParamsT
        (te_time ev) (tn_next_id net_before) v sent =
      (new_packets, next_id') /\
      tn_state net_after v = McpHonestState st_after.
  Proof using All.
    intros _Hhonest Hstep Hstate_before Htimer.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Htimer; try contradiction.
    {
      destruct Htimer as [Howner Htm].
      subst v tm.
      change
        (@mcp_timer_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert ByzantineData
          _ validators network_delta phase_gap
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
          valid_fast_metablock valid_mvba_input try_fallback_metablock
          byzantine_timer_handler
          (local_clock (st_owner scheduled) event_time)
          (st_owner scheduled) (st_timer scheduled)
          (tn_state net0 (st_owner scheduled)) =
        (outputs, d, sent, timer_commands)) in Hhandler.
      replace (tn_state net0 (st_owner scheduled)) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      destruct
        (@honest_timer_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert
           _ validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st_before)
        as [[[outputs' st_after] sent'] timer_commands']
        eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      exists outputs, st_after, sent, timer_commands, new_packets, next_id'.
      split.
      {
        reflexivity.
      }
      split.
      {
        exact Hhonest_handler.
      }
      split.
      {
        exact Htag.
      }
      {
        autorewrite with timed_network_state.
        reflexivity.
      }
    }
  Qed.

  Theorem mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    exists pre post net_before net_after
      st_before st_after sent next_id next_id',
      tr = pre ++ ev :: post /\
      @timed_step_star McpTimedParamsT
        (@timed_init_network McpTimedParamsT) net_before pre /\
      @timed_step McpTimedParamsT net_before net_after ev /\
      @timed_step_star McpTimedParamsT net_after net post /\
      tn_state net_before (tp_dst p) = McpHonestState st_before /\
      tn_state net_after (tp_dst p) = McpHonestState st_after /\
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_fallback_vote valid_mvba_input valid_mvba_certificate
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        (local_clock (tp_dst p) (te_time ev))
        (tp_dst p) (tp_src p) (tp_body p) st_before =
      (outputs, st_after, sent) /\
      @tag_packets_from McpTimedParamsT
        (te_time ev) next_id (tp_dst p) sent =
      (new_packets, next_id').
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver.
    unfold initialized_timed_execution in Hexec.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) (tp_dst p) =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) (tp_dst p))
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init (tp_dst p))
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest_dst.
      rewrite Hhonest_dst.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         (tp_dst p) (st:=initial_mcp_local_state)
         Hprefix Hinit_state)
      as [st_before Hstate_before].
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p' outputs' d sent
        new_packets' next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs' d sent new_packets' next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs' d sent timer_commands
        new_packets' next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs' d sent timer_commands
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands new_packets' next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p' Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hdeliver; inversion Hdeliver; subst; clear Hdeliver;
      try discriminate.
    change
      (@mcp_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert ByzantineData
        _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_fallback_vote valid_mvba_input valid_mvba_certificate
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        byzantine_net_handler
        (local_clock (tp_dst p) event_time)
        (tp_dst p) (tp_src p) (tp_body p)
        (tn_state net0 (tp_dst p)) =
      (outputs, d, sent)) in Hhandler.
    replace (tn_state net0 (tp_dst p)) with
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig
         ByzantineData st_before)
      in Hhandler by (symmetry; exact Hstate_before).
    cbn in Hhandler.
    destruct
      (@honest_net_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         sign_entry sign_fallback_entry sign_fallback_slot
         sign_commit_entries valid_chunk_message valid_vote_message
         valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
         valid_fallback_vote valid_mvba_input valid_mvba_certificate
         try_fast_metablock try_fast_commit_certificate try_fallback_metablock
         (local_clock (tp_dst p) event_time)
         (tp_dst p) (tp_src p) (tp_body p) st_before)
      as [[outputs0 st_after] sent0] eqn:Hhonest_handler.
    inversion Hhandler; subst; clear Hhandler.
    set
      (net_after :=
         Lens.set _tn_next_id next_id'
           (Lens.set _tn_packets
              (new_packets ++ pre_packets ++ post_packets)
              (Lens.set _tn_state
                 (update_node_state
                    (tn_state net0) (tp_dst p)
                    (McpHonestState st_after))
                 (Lens.set _tn_time event_time net0)))).
    exists pre, post, net0, net_after,
      st_before, st_after, sent, (tn_next_id net0), next_id'.
    split.
    {
      reflexivity.
    }
    split.
    {
      exact Hprefix.
    }
    split.
    {
      subst net_after.
      eapply
        (@TimedStepDeliver McpTimedParamsT net0 event_time
           pre_packets post_packets p outputs (McpHonestState st_after)
           sent new_packets next_id').
      {
        exact Htime.
      }
      {
        exact Hpackets.
      }
      {
        change
          (@mcp_net_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             _ _ _ _ _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries valid_chunk_message valid_vote_message
             valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate
             valid_fallback_vote valid_mvba_input valid_mvba_certificate
             try_fast_metablock try_fast_commit_certificate
             try_fallback_metablock byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p)
             (tn_state net0 (tp_dst p)) =
           (outputs, McpHonestState st_after, sent)).
        replace (tn_state net0 (tp_dst p)) with
          (@McpHonestState
             Validator Payload Root Chunk MerkleProof Share Sig
             ByzantineData st_before)
          by (symmetry; exact Hstate_before).
        cbn.
        rewrite Hhonest_handler.
        reflexivity.
      }
      {
        exact Htag.
      }
    }
    split.
    {
      exact Hsuffix.
    }
    split.
    {
      exact Hstate_before.
    }
    split.
    {
      subst net_after.
      autorewrite with timed_network_state.
      reflexivity.
    }
    split.
    {
      exact Hhonest_handler.
    }
    {
      exact Htag.
    }
  Qed.

  Theorem mcp_honest_deliver_step_runs_honest_handler_with_packet_tags
      (net_before net_after : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (st_before : McpLocalStateT) :
    @honest_node Validator node_is_honest (tp_dst p) ->
    @timed_step McpTimedParamsT net_before net_after ev ->
    tn_state net_before (tp_dst p) = McpHonestState st_before ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    exists st_after sent next_id',
      tn_state net_after (tp_dst p) = McpHonestState st_after /\
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_fallback_vote valid_mvba_input valid_mvba_certificate
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        (local_clock (tp_dst p) (te_time ev))
        (tp_dst p) (tp_src p) (tp_body p) st_before =
      (outputs, st_after, sent) /\
      @tag_packets_from McpTimedParamsT
        (te_time ev) (tn_next_id net_before) (tp_dst p) sent =
      (new_packets, next_id').
  Proof.
    intros _Hhonest_dst Hstep Hstate_before Hdeliver.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p' outputs' d sent
        new_packets' next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs' d sent new_packets' next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs' d sent timer_commands
        new_packets' next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs' d sent timer_commands
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands new_packets' next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p' Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hdeliver; inversion Hdeliver; subst; clear Hdeliver;
      try discriminate.
    change
      (@mcp_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert ByzantineData
        _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_fallback_vote valid_mvba_input valid_mvba_certificate
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        byzantine_net_handler
        (local_clock (tp_dst p) event_time)
        (tp_dst p) (tp_src p) (tp_body p)
        (tn_state net0 (tp_dst p)) =
      (outputs, d, sent)) in Hhandler.
    replace (tn_state net0 (tp_dst p)) with
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig
         ByzantineData st_before)
      in Hhandler by (symmetry; exact Hstate_before).
    cbn in Hhandler.
    destruct
      (@honest_net_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         sign_entry sign_fallback_entry sign_fallback_slot
         sign_commit_entries valid_chunk_message valid_vote_message
         valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
         valid_fallback_vote valid_mvba_input valid_mvba_certificate
         try_fast_metablock try_fast_commit_certificate try_fallback_metablock
         (local_clock (tp_dst p) event_time)
         (tp_dst p) (tp_src p) (tp_body p) st_before)
      as [[outputs0 st_after] sent0] eqn:Hhonest_handler.
    inversion Hhandler; subst; clear Hhandler.
    exists st_after, sent, next_id'.
    split.
    {
      autorewrite with timed_network_state.
      reflexivity.
    }
    split.
    {
      exact Hhonest_handler.
    }
    {
      exact Htag.
    }
  Qed.

  Lemma mcp_event_completed_output_has_finalized_log_output
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (ev : McpEventT) (slot_no : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    mcp_event_outputs v (MOutputCompleted slot_no) ev ->
    exists pv log,
      mcp_event_outputs v (MOutputFinalized pv) ev /\
      mcp_event_outputs v (MOutputLog log) ev.
  Proof.
    intros Hexec Hhonest Hin Hcompleted.
    destruct ev as [event_time ev_kind].
    destruct ev_kind as
      [p outputs new_packets
      | h inp outputs new_packets timer_commands
      | h outputs new_packets timer_commands
      | h tm outputs new_packets timer_commands
      | p
      | ];
      simpl in Hcompleted; try contradiction.
    {
      destruct Hcompleted as [Hdst Hcompleted].
      subst v.
      destruct
        (@mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
           tr net p outputs new_packets
           {| te_time := event_time;
              te_kind :=
                @TimedEventDeliver McpTimedParamsT
                  p outputs new_packets |}
           Hexec Hhonest Hin eq_refl)
        as [pre Hbridge].
      destruct Hbridge as [post Hbridge].
      destruct Hbridge as [net_before Hbridge].
      destruct Hbridge as [net_after Hbridge].
      destruct Hbridge as [st_before Hbridge].
      destruct Hbridge as [st_after Hbridge].
      destruct Hbridge as [sent Hbridge].
      destruct Hbridge as [next_id Hbridge].
      destruct Hbridge as [next_id' Hbridge].
      destruct Hbridge as
        [_Htr [_Hprefix [_Hstep [_Hsuffix
          [_Hstate_before [_Hstate_after [Hhandler _Htag]]]]]]].
      destruct
        (@mcp_honest_net_handler_completed_output_has_finalized_log_output
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p)
           st_before st_after outputs sent slot_no
           Hhandler Hcompleted)
        as [pv [log [Hfinalized Hlog]]].
      exists pv, log.
      simpl.
      split.
      {
        split; [ reflexivity | exact Hfinalized ].
      }
      {
        split; [ reflexivity | exact Hlog ].
      }
    }
    {
      destruct Hcompleted as [Heq Hcompleted].
      subst h.
      destruct
        (@mcp_honest_input_event_runs_honest_handler
           tr net v inp
           {| te_time := event_time;
              te_kind :=
                @TimedEventInput McpTimedParamsT
                  v inp outputs new_packets timer_commands |}
           Hexec Hhonest Hin)
        as [st_before [outputs' [st_after [sent
          [new_packets' [timer_commands'
            [Hev Hhandler]]]]]]].
      {
        simpl.
        split; reflexivity.
      }
      simpl in Hev.
      inversion Hev; subst; clear Hev.
      destruct
        (@mcp_honest_input_handler_completed_output_has_finalized_log_output
           v inp st_before st_after outputs' sent slot_no
           Hhandler Hcompleted)
        as [pv [log [Hfinalized Hlog]]].
      exists pv, log.
      simpl.
      split.
      {
        split; [ reflexivity | exact Hfinalized ].
      }
      {
        split; [ reflexivity | exact Hlog ].
      }
    }
    {
      destruct Hcompleted as [Heq Hcompleted].
      subst h.
      unfold initialized_timed_execution in Hexec.
      remember
        {| te_time := event_time;
           te_kind :=
             @TimedEventStartup McpTimedParamsT
               v outputs new_packets timer_commands |}
        as ev_start eqn:Hev_start.
      pose proof
        (@timed_step_star_event_step
           McpTimedParamsT
           (@timed_init_network McpTimedParamsT) net tr ev_start
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      subst tr.
      assert
        (Hinit_state :
          tn_state (@timed_init_network McpTimedParamsT) v =
          McpHonestState initial_mcp_local_state).
      {
        replace (tn_state (@timed_init_network McpTimedParamsT) v)
          with (@initial_node_state
            Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
            node_is_honest byzantine_init v)
          by reflexivity.
        unfold initial_node_state.
        unfold honest_node in Hhonest.
        rewrite Hhonest.
        reflexivity.
      }
      destruct
        (mcp_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network McpTimedParamsT)
           (net':=net_before) (tr:=pre)
           v (st:=initial_mcp_local_state)
           Hprefix Hinit_state)
        as [st_before Hstate_before].
      destruct Hstep as
        [ net0 event_time' pre_packets post_packets p outputs' d sent
          new_packets' next_id' Htime Hpackets Hhandler Htag
        | net0 event_time' h inp outputs' d sent new_packets' next_id'
          Htime Hhandler Htimer_empty Htag
        | net0 event_time' h inp outputs' d sent timer_commands'
          new_packets' next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time' h outputs' d sent timer_commands'
          new_packets' next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time' pre_timers post_timers scheduled outputs' d sent
          timer_commands' new_packets' next_id'
          Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time' pre_packets post_packets p Htime Hpackets
        | net0 event_time' Htime ];
        simpl in Hev_start; inversion Hev_start;
        subst; clear Hev_start; try discriminate.
      change
        (mcp_startup_handler
           byzantine_startup_handler v (tn_state net0 v) =
         (outputs, d, sent, timer_commands)) in Hhandler.
      assert
        (Hhandler_honest :
          mcp_startup_handler
            byzantine_startup_handler v
            (@McpHonestState
               Validator Payload Root Chunk MerkleProof Share Sig
               ByzantineData st_before) =
          (outputs, d, sent, timer_commands)).
      {
        rewrite <- Hstate_before.
        exact Hhandler.
      }
      cbn in Hhandler_honest.
      inversion Hhandler_honest; subst; clear Hhandler_honest Hhandler.
      simpl in Hcompleted.
      contradiction.
    }
    {
      destruct Hcompleted as [Heq Hcompleted].
      subst h.
      destruct
        (@mcp_honest_timer_event_runs_honest_handler
           tr net v tm
           {| te_time := event_time;
              te_kind :=
                @TimedEventTimer McpTimedParamsT
                  v tm outputs new_packets timer_commands |}
           Hexec Hhonest Hin)
        as [st_before [outputs' [st_after [sent
          [timer_commands' [new_packets'
            [Hev Hhandler]]]]]]].
      {
        simpl.
        split; reflexivity.
      }
      simpl in Hev.
      inversion Hev; subst; clear Hev.
      cbn in Hhandler.
      pose proof
        (@mcp_timer_handler_honest_no_completed_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           byzantine_timer_handler
           (local_clock v event_time) v tm st_before st_after
           outputs' sent timer_commands' slot_no) as Hno_completed.
      exfalso.
      apply Hno_completed.
      {
        unfold mcp_timer_handler.
        cbn.
        rewrite Hhandler.
        reflexivity.
      }
      {
        exact Hcompleted.
      }
    }
  Qed.

  Lemma mcp_event_completed_output_has_matching_finalized_log_output
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (ev : McpEventT) (slot_no : nat) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    mcp_event_outputs v (MOutputCompleted slot_no) ev ->
    exists pv log,
      slot_number (pv_slot pv) = slot_no /\
      mcp_event_outputs v (MOutputFinalized pv) ev /\
      mcp_event_outputs v (MOutputLog log) ev.
  Proof.
    intros Hrecover_slot Hexec Hhonest Hin Hcompleted.
    destruct ev as [event_time ev_kind].
    destruct ev_kind as
      [p outputs new_packets
      | h inp outputs new_packets timer_commands
      | h outputs new_packets timer_commands
      | h tm outputs new_packets timer_commands
      | p
      | ];
      simpl in Hcompleted; try contradiction.
    {
      destruct Hcompleted as [Hdst Hcompleted].
      subst v.
      destruct
        (@mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
           tr net p outputs new_packets
           {| te_time := event_time;
              te_kind :=
                @TimedEventDeliver McpTimedParamsT
                  p outputs new_packets |}
           Hexec Hhonest Hin eq_refl)
        as [pre Hbridge].
      destruct Hbridge as [post Hbridge].
      destruct Hbridge as [net_before Hbridge].
      destruct Hbridge as [net_after Hbridge].
      destruct Hbridge as [st_before Hbridge].
      destruct Hbridge as [st_after Hbridge].
      destruct Hbridge as [sent Hbridge].
      destruct Hbridge as [next_id Hbridge].
      destruct Hbridge as [next_id' Hbridge].
      destruct Hbridge as
        [_Htr [_Hprefix [_Hstep [_Hsuffix
          [_Hstate_before [_Hstate_after [Hhandler _Htag]]]]]]].
      destruct
        (@mcp_honest_net_handler_completed_output_has_matching_finalized_log_output
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p)
           st_before st_after outputs sent slot_no
           Hrecover_slot Hhandler Hcompleted)
        as [pv [log [Hslot [Hfinalized Hlog]]]].
      exists pv, log.
      simpl.
      split.
      {
        exact Hslot.
      }
      split.
      {
        split; [ reflexivity | exact Hfinalized ].
      }
      {
        split; [ reflexivity | exact Hlog ].
      }
    }
    {
      destruct Hcompleted as [Heq Hcompleted].
      subst h.
      destruct
        (@mcp_honest_input_event_runs_honest_handler
           tr net v inp
           {| te_time := event_time;
              te_kind :=
                @TimedEventInput McpTimedParamsT
                  v inp outputs new_packets timer_commands |}
           Hexec Hhonest Hin)
        as [st_before [outputs' [st_after [sent
          [new_packets' [timer_commands'
            [Hev Hhandler]]]]]]].
      {
        simpl.
        split; reflexivity.
      }
      simpl in Hev.
      inversion Hev; subst; clear Hev.
      destruct
        (@mcp_honest_input_handler_completed_output_has_matching_finalized_log_output
           v inp st_before st_after outputs' sent slot_no
           Hrecover_slot Hhandler Hcompleted)
        as [pv [log [Hslot [Hfinalized Hlog]]]].
      exists pv, log.
      simpl.
      split.
      {
        exact Hslot.
      }
      split.
      {
        split; [ reflexivity | exact Hfinalized ].
      }
      {
        split; [ reflexivity | exact Hlog ].
      }
    }
    {
      destruct Hcompleted as [Heq Hcompleted].
      subst h.
      unfold initialized_timed_execution in Hexec.
      remember
        {| te_time := event_time;
           te_kind :=
             @TimedEventStartup McpTimedParamsT
               v outputs new_packets timer_commands |}
        as ev_start eqn:Hev_start.
      pose proof
        (@timed_step_star_event_step
           McpTimedParamsT
           (@timed_init_network McpTimedParamsT) net tr ev_start
           Hexec Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep Hsuffix]]]]]]].
      subst tr.
      assert
        (Hinit_state :
          tn_state (@timed_init_network McpTimedParamsT) v =
          McpHonestState initial_mcp_local_state).
      {
        replace (tn_state (@timed_init_network McpTimedParamsT) v)
          with (@initial_node_state
            Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
            node_is_honest byzantine_init v)
          by reflexivity.
        unfold initial_node_state.
        unfold honest_node in Hhonest.
        rewrite Hhonest.
        reflexivity.
      }
      destruct
        (mcp_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network McpTimedParamsT)
           (net':=net_before) (tr:=pre)
           v (st:=initial_mcp_local_state)
           Hprefix Hinit_state)
        as [st_before Hstate_before].
      destruct Hstep as
        [ net0 event_time' pre_packets post_packets p outputs' d sent
          new_packets' next_id' Htime Hpackets Hhandler Htag
        | net0 event_time' h inp outputs' d sent new_packets' next_id'
          Htime Hhandler Htimer_empty Htag
        | net0 event_time' h inp outputs' d sent timer_commands'
          new_packets' next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time' h outputs' d sent timer_commands'
          new_packets' next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time' pre_timers post_timers scheduled outputs' d sent
          timer_commands' new_packets' next_id'
          Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time' pre_packets post_packets p Htime Hpackets
        | net0 event_time' Htime ];
        simpl in Hev_start; inversion Hev_start;
        subst; clear Hev_start; try discriminate.
      change
        (mcp_startup_handler
           byzantine_startup_handler v (tn_state net0 v) =
         (outputs, d, sent, timer_commands)) in Hhandler.
      assert
        (Hhandler_honest :
          mcp_startup_handler
            byzantine_startup_handler v
            (@McpHonestState
               Validator Payload Root Chunk MerkleProof Share Sig
               ByzantineData st_before) =
          (outputs, d, sent, timer_commands)).
      {
        rewrite <- Hstate_before.
        exact Hhandler.
      }
      cbn in Hhandler_honest.
      inversion Hhandler_honest; subst; clear Hhandler_honest Hhandler.
      simpl in Hcompleted.
      contradiction.
    }
    {
      destruct Hcompleted as [Heq Hcompleted].
      subst h.
      destruct
        (@mcp_honest_timer_event_runs_honest_handler
           tr net v tm
           {| te_time := event_time;
              te_kind :=
                @TimedEventTimer McpTimedParamsT
                  v tm outputs new_packets timer_commands |}
           Hexec Hhonest Hin)
        as [st_before [outputs' [st_after [sent
          [timer_commands' [new_packets'
            [Hev Hhandler]]]]]]].
      {
        simpl.
        split; reflexivity.
      }
      simpl in Hev.
      inversion Hev; subst; clear Hev.
      cbn in Hhandler.
      pose proof
        (@mcp_timer_handler_honest_no_completed_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           byzantine_timer_handler
           (local_clock v event_time) v tm st_before st_after
           outputs' sent timer_commands' slot_no) as Hno_completed.
      exfalso.
      apply Hno_completed.
      {
        unfold mcp_timer_handler.
        cbn.
        rewrite Hhandler.
        reflexivity.
      }
      {
        exact Hcompleted.
      }
    }
  Qed.

  Lemma mcp_event_completed_output_has_log_output
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (ev : McpEventT) (slot_no : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    mcp_event_outputs v (MOutputCompleted slot_no) ev ->
    exists log,
      mcp_event_outputs v (MOutputLog log) ev.
  Proof.
    intros Hexec Hhonest Hin Hcompleted.
    destruct
      (@mcp_event_completed_output_has_finalized_log_output
         tr net v ev slot_no Hexec Hhonest Hin Hcompleted)
      as [pv [log [_Hfinalized Hlog]]].
    exists log.
    exact Hlog.
  Qed.

  Lemma mcp_slot_completed_by_time_has_finalized_log_outputs_by_time
      (tr : list McpEventT) (net : McpNetworkT)
      (t : nat) (v : Validator) (slot_no : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    mcp_slot_completed_by_time tr t v slot_no ->
    exists pv log,
      mcp_finalized_by_time tr t v pv /\
      mcp_log_output_by_time tr t v log.
  Proof.
    intros Hexec Hhonest Hcompleted_by_time.
    destruct Hcompleted_by_time
      as [ev [Hin [Htime Hcompleted]]].
    destruct
      (@mcp_event_completed_output_has_finalized_log_output
         tr net v ev slot_no Hexec Hhonest Hin Hcompleted)
      as [pv [log [Hfinalized Hlog]]].
    exists pv, log.
    split.
    {
      unfold mcp_finalized_by_time.
      exists ev.
      repeat split; assumption.
    }
    {
      unfold mcp_log_output_by_time.
      exists ev.
      repeat split; assumption.
    }
  Qed.

  Lemma mcp_slot_completed_by_time_has_matching_finalized_log_outputs_by_time
      (tr : list McpEventT) (net : McpNetworkT)
      (t : nat) (v : Validator) (slot_no : nat) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    mcp_slot_completed_by_time tr t v slot_no ->
    exists pv log,
      slot_number (pv_slot pv) = slot_no /\
      mcp_finalized_by_time tr t v pv /\
      mcp_log_output_by_time tr t v log.
  Proof.
    intros Hrecover_slot Hexec Hhonest Hcompleted_by_time.
    destruct Hcompleted_by_time
      as [ev [Hin [Htime Hcompleted]]].
    destruct
      (@mcp_event_completed_output_has_matching_finalized_log_output
         tr net v ev slot_no Hrecover_slot Hexec Hhonest Hin Hcompleted)
      as [pv [log [Hslot [Hfinalized Hlog]]]].
    exists pv, log.
    split.
    {
      exact Hslot.
    }
    split.
    {
      unfold mcp_finalized_by_time.
      exists ev.
      repeat split; assumption.
    }
    {
      unfold mcp_log_output_by_time.
      exists ev.
      repeat split; assumption.
    }
  Qed.

  Lemma mcp_slot_completed_by_time_has_log_output_by_time
      (tr : list McpEventT) (net : McpNetworkT)
      (t : nat) (v : Validator) (slot_no : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    mcp_slot_completed_by_time tr t v slot_no ->
    exists log,
      mcp_log_output_by_time tr t v log.
  Proof.
    intros Hexec Hhonest Hcompleted_by_time.
    destruct Hcompleted_by_time
      as [ev [Hin [Htime Hcompleted]]].
    destruct
      (mcp_event_completed_output_has_log_output
         (tr:=tr) (net:=net) (v:=v) ev slot_no
         Hexec Hhonest Hin Hcompleted)
      as [log Hlog].
    exists log.
    unfold mcp_log_output_by_time.
    exists ev.
    repeat split; assumption.
  Qed.

  Lemma mcp_liveness_lookup_slot_state_upsert_eq
      (s : SlotT) (slot_state : McpSlotStateT) slots :
    lookup_slot_state s (upsert_slot_state s slot_state slots) =
    Some slot_state.
  Proof.
    induction slots as [|[s' st'] rest IH].
    {
      simpl.
      rewrite decidable.bool_decide_eq_true_2 by reflexivity.
      reflexivity.
    }
    simpl.
    destruct (decidable.bool_decide (s' = s)) eqn:Heq.
    {
      simpl.
      rewrite decidable.bool_decide_eq_true_2 by reflexivity.
      reflexivity.
    }
    {
      simpl.
      rewrite Heq.
      exact IH.
    }
  Qed.

  Lemma mcp_liveness_get_put_slot_state_eq
      (s : SlotT) (slot_state : McpSlotStateT) (st : McpLocalStateT) :
    get_slot_state s (put_slot_state s slot_state st) = slot_state.
  Proof.
    unfold get_slot_state, put_slot_state.
    change
      (match
         lookup_slot_state s
           (upsert_slot_state s slot_state (mls_slots st))
       with
       | Some slot_state' => slot_state'
       | None => initial_slot_state s
       end = slot_state).
    rewrite
      (mcp_liveness_lookup_slot_state_upsert_eq
         s slot_state (mls_slots st)).
    reflexivity.
  Qed.

  Lemma mcp_liveness_vote_seen_cons_same
      (vote : VoteMessageT) (votes : list VoteMessageT) :
    vote_seen vote (vote :: votes) = true.
  Proof.
    unfold vote_seen.
    simpl.
    rewrite decidable.bool_decide_eq_true_2 by (split; reflexivity).
    reflexivity.
  Qed.

  Lemma mcp_liveness_vote_seen_cons_preserved
      (vote old : VoteMessageT) (votes : list VoteMessageT) :
    vote_seen vote votes = true ->
    vote_seen vote (old :: votes) = true.
  Proof.
    unfold vote_seen.
    simpl.
    destruct
      (decidable.bool_decide
         (vote_message_slot old = vote_message_slot vote /\
          vote_message_voter old = vote_message_voter vote)).
    {
      reflexivity.
    }
    {
      intro Hseen.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_record_vote_seen
      (vote : VoteMessageT) (slot_state : McpSlotStateT) :
    vote_seen vote (mss_votes (record_vote vote slot_state)) = true.
  Proof.
    unfold record_vote.
    destruct (vote_seen vote (mss_votes slot_state)) eqn:Hseen.
    {
      exact Hseen.
    }
    {
      simpl.
      apply mcp_liveness_vote_seen_cons_same.
    }
  Qed.

  Lemma mcp_liveness_fallback_vote_seen_cons_same
      (vote : FallbackVoteMessageT) votes :
    fallback_vote_seen vote (vote :: votes) = true.
  Proof.
    unfold fallback_vote_seen.
    simpl.
    rewrite decidable.bool_decide_eq_true_2.
    {
      reflexivity.
    }
    {
      split; reflexivity.
    }
  Qed.

  Lemma mcp_liveness_fallback_vote_seen_cons_preserved
      (vote old : FallbackVoteMessageT) votes :
    fallback_vote_seen vote votes = true ->
    fallback_vote_seen vote (old :: votes) = true.
  Proof.
    unfold fallback_vote_seen.
    simpl.
    destruct
      (decidable.bool_decide
         (fallback_vote_slot old = fallback_vote_slot vote /\
          fallback_vote_voter old = fallback_vote_voter vote)).
    {
      reflexivity.
    }
    {
      intro Hseen.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_record_fallback_vote_seen
      (vote : FallbackVoteMessageT) (slot_state : McpSlotStateT) :
    fallback_vote_seen vote
      (mss_fallback_votes (record_fallback_vote vote slot_state)) = true.
  Proof.
    unfold record_fallback_vote.
    destruct (fallback_vote_seen vote (mss_fallback_votes slot_state))
      eqn:Hseen.
    {
      exact Hseen.
    }
    {
      apply mcp_liveness_fallback_vote_seen_cons_same.
    }
  Qed.

  Definition fallback_votes_valid
      (votes : list FallbackVoteMessageT) : Prop :=
    forall vote,
      In vote votes ->
      valid_fallback_vote (fallback_vote_voter vote) vote = true.

  Definition no_usable_fast_metablock
      (s : SlotT) (evidence : list (Validator * EvidenceT)) : Prop :=
    forall mb,
      fast_metablock_from_evidence s evidence = Some mb ->
      valid_fast_metablock mb <> true \/ valid_mvba_input mb <> true.

  Lemma mcp_liveness_record_fallback_vote_preserves_valid
      (vote : FallbackVoteMessageT) (slot_state : McpSlotStateT) :
    fallback_votes_valid (mss_fallback_votes slot_state) ->
    valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    fallback_votes_valid
      (mss_fallback_votes (record_fallback_vote vote slot_state)).
  Proof.
    intros Hvalid Hvote_valid vote' Hin.
    unfold record_fallback_vote in Hin.
    destruct (fallback_vote_seen vote (mss_fallback_votes slot_state)).
    {
      exact (Hvalid vote' Hin).
    }
    {
      simpl in Hin.
      destruct Hin as [Heq|Hin].
      {
        subst vote'.
        exact Hvote_valid.
      }
      {
        exact (Hvalid vote' Hin).
      }
    }
  Qed.

  Lemma mcp_liveness_slot_vote_phase_step_preserves_fallback_votes_valid
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (sent : list (Validator * McpMessageT)) :
    slot_vote_phase_step validators decrypt_share sign_entry me now s slot_state =
    (slot_state', sent) ->
    fallback_votes_valid (mss_fallback_votes slot_state) ->
    fallback_votes_valid (mss_fallback_votes slot_state').
  Proof.
    intros Hstep Hvalid.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    {
      inversion Hstep; subst; clear Hstep.
      simpl.
      exact Hvalid.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hvalid.
    }
  Qed.

  Lemma mcp_liveness_slot_fallback_phase_step_preserves_fallback_votes_valid
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (sent : list (Validator * McpMessageT)) :
    slot_fallback_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      sign_fallback_entry sign_fallback_slot
      me now s slot_state = (slot_state', sent) ->
    valid_fallback_vote me
      (@fallback_vote_for
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry sign_fallback_slot
         me s slot_state) = true ->
    fallback_votes_valid (mss_fallback_votes slot_state) ->
    fallback_votes_valid (mss_fallback_votes slot_state').
  Proof.
    intros Hstep Hown_valid Hvalid vote Hin.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true)).
    {
      destruct
        (fallback_vote_and_messages_for
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me s slot_state)
        as [fallback_vote sent_chunks] eqn:Hfallback.
      inversion Hstep; subst; clear Hstep.
      simpl in Hin.
      destruct Hin as [Heq|Hin].
      {
        subst vote.
        assert
          (Hvoter : fallback_vote_voter fallback_vote = me).
        {
          unfold fallback_vote_and_messages_for in Hfallback.
          destruct
            (fallback_evidence_and_messages_for_proposers
               validators fallback_reencoded_chunk
               fallback_reencoded_merkle_proof fallback_decoded_root
               sign_fallback_entry me s slot_state (slot_proposers s)).
          inversion Hfallback; subst; clear Hfallback.
          reflexivity.
        }
        rewrite Hvoter.
        unfold fallback_vote_for in Hown_valid.
        rewrite Hfallback in Hown_valid.
        simpl in Hown_valid.
        exact Hown_valid.
      }
      {
        exact (Hvalid vote Hin).
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact (Hvalid vote Hin).
    }
  Qed.

  Lemma mcp_liveness_slot_mvba_phase_step_preserves_fallback_votes_valid
      (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state =
    (slot_state', outs) ->
    fallback_votes_valid (mss_fallback_votes slot_state) ->
    fallback_votes_valid (mss_fallback_votes slot_state').
  Proof.
    intros Hstep Hvalid.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)).
    {
      destruct
        (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [mb|].
      {
        destruct
          (decidable.bool_decide
             (valid_fast_metablock mb = true /\
              valid_mvba_input mb = true)).
        {
          inversion Hstep; subst; clear Hstep.
          simpl.
          exact Hvalid.
        }
        {
          destruct
            (try_fallback_metablock s (mss_fallback_votes slot_state))
            as [fallback_mb|].
          {
            destruct
              (decidable.bool_decide
                 (metablock_for_slot s fallback_mb = true /\
                  valid_mvba_input fallback_mb = true));
              inversion Hstep; subst; clear Hstep; simpl; exact Hvalid.
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hvalid.
          }
        }
      }
      {
        destruct
          (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [mb|].
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s mb = true /\
                valid_mvba_input mb = true)).
          {
            inversion Hstep; subst; clear Hstep.
            simpl.
            exact Hvalid.
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hvalid.
          }
        }
        {
          inversion Hstep; subst; clear Hstep.
          exact Hvalid.
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hvalid.
    }
  Qed.

  Lemma mcp_liveness_vote_seen_implies_vote_from_voter_seen
      (vote : VoteMessageT) (votes : list VoteMessageT) :
    vote_seen vote votes = true ->
    vote_from_voter_seen (vote_message_voter vote) votes = true.
  Proof.
    unfold vote_seen, vote_from_voter_seen.
    intro Hseen.
    apply List.existsb_exists in Hseen.
    destruct Hseen as [old [Hin Hsame]].
    apply List.existsb_exists.
    exists old.
    split.
    {
      exact Hin.
    }
    {
      apply decidable.bool_decide_eq_true_1 in Hsame.
      destruct Hsame as [_ Hvoter].
      apply decidable.bool_decide_eq_true_2.
      exact Hvoter.
    }
  Qed.

  Lemma mcp_liveness_vote_quorum_reached_from_honest_voter_seen
      (votes : list VoteMessageT) :
    mcp_honest_quorum validators node_is_honest ->
    (forall v,
      In v validators ->
      node_is_honest v = true ->
      vote_from_voter_seen v votes = true) ->
    vote_quorum_reached validators votes = true.
  Proof.
    intros Hquorum Hseen.
    unfold vote_quorum_reached.
    apply decidable.bool_decide_eq_true_2.
    transitivity (length (List.filter node_is_honest validators)).
    {
      exact Hquorum.
    }
    {
      eapply filter_length_le_by_in_imp.
      intros v Hin Hhonest.
      exact (Hseen v Hin Hhonest).
    }
  Qed.

  Lemma mcp_liveness_vote_quorum_reached_from_honest_votes
      (s : SlotT) (votes : list VoteMessageT) :
    mcp_honest_quorum validators node_is_honest ->
    (forall v,
      In v validators ->
      node_is_honest v = true ->
      exists slot_state,
        vote_seen (vote_message_for decrypt_share sign_entry v s slot_state)
          votes = true) ->
    vote_quorum_reached validators votes = true.
  Proof.
    intros Hquorum Hvotes.
    apply mcp_liveness_vote_quorum_reached_from_honest_voter_seen.
    {
      exact Hquorum.
    }
    {
      intros v Hin Hhonest.
      destruct (Hvotes v Hin Hhonest) as [slot_state Hvote].
      change v with
        (vote_message_voter
           (vote_message_for decrypt_share sign_entry v s slot_state)).
      apply mcp_liveness_vote_seen_implies_vote_from_voter_seen.
      exact Hvote.
    }
  Qed.

  Definition fallback_vote_matches_slot_voter
      (s : SlotT) (v : Validator) (vote : FallbackVoteMessageT) : bool :=
    decidable.bool_decide
      (fallback_vote_slot vote = s /\ fallback_vote_voter vote = v).

  Fixpoint mcp_liveness_fallback_quorum_witnesses
      (s : SlotT) (voters : list Validator)
      (votes : list FallbackVoteMessageT) : list FallbackVoteMessageT :=
    match voters with
    | [] => []
    | v :: rest =>
        let rest_witnesses :=
          mcp_liveness_fallback_quorum_witnesses s rest votes in
        if node_is_honest v
        then
          match List.find (fallback_vote_matches_slot_voter s v) votes with
          | Some vote => vote :: rest_witnesses
          | None => rest_witnesses
          end
        else rest_witnesses
    end.

  Lemma mcp_liveness_fallback_quorum_witnesses_voters
      (s : SlotT) (voters : list Validator)
      (votes : list FallbackVoteMessageT) :
    (forall v,
      In v voters ->
      node_is_honest v = true ->
      exists vote,
        List.find (fallback_vote_matches_slot_voter s v) votes =
        Some vote) ->
    List.map fallback_vote_voter
      (mcp_liveness_fallback_quorum_witnesses s voters votes) =
    List.filter node_is_honest voters.
  Proof.
    induction voters as [|v voters IH]; intros Hfind; simpl.
    {
      reflexivity.
    }
    {
      destruct (node_is_honest v) eqn:Hhonest.
      {
        destruct (Hfind v (or_introl eq_refl) Hhonest)
          as [vote Hvote].
        rewrite Hvote.
        simpl.
        f_equal.
        {
          pose proof
            (List.find_some
               (fallback_vote_matches_slot_voter s v) votes Hvote)
            as [_ Hmatch].
          unfold fallback_vote_matches_slot_voter in Hmatch.
          apply decidable.bool_decide_eq_true_1 in Hmatch.
          exact (proj2 Hmatch).
        }
        {
          apply IH.
          intros v' Hin Hhonest'.
          apply Hfind.
          {
            right.
            exact Hin.
          }
          {
            exact Hhonest'.
          }
        }
      }
      {
        apply IH.
        intros v' Hin Hhonest'.
        apply Hfind.
        {
          right.
          exact Hin.
        }
        {
          exact Hhonest'.
        }
      }
    }
  Qed.

  Lemma mcp_liveness_fallback_quorum_witnesses_valid
      (s : SlotT) (voters : list Validator)
      (votes : list FallbackVoteMessageT) :
    (forall v vote,
      In v voters ->
      node_is_honest v = true ->
      List.find (fallback_vote_matches_slot_voter s v) votes =
        Some vote ->
      valid_fallback_vote v vote = true) ->
    forall vote,
      In vote
        (mcp_liveness_fallback_quorum_witnesses s voters votes) ->
      In vote votes /\
      fallback_vote_slot vote = s /\
      In (fallback_vote_voter vote) voters /\
      valid_fallback_vote (fallback_vote_voter vote) vote = true.
  Proof.
    induction voters as [|v voters IH]; intros Hvalid vote Hin; simpl in Hin.
    {
      contradiction.
    }
    {
      destruct (node_is_honest v) eqn:Hhonest.
      {
        destruct
          (List.find (fallback_vote_matches_slot_voter s v) votes)
          as [found|] eqn:Hfound.
        {
          simpl in Hin.
          destruct Hin as [Heq|Hin].
          {
            subst found.
            pose proof
              (List.find_some
                 (fallback_vote_matches_slot_voter s v) votes Hfound)
              as [Hin_votes Hmatch].
            unfold fallback_vote_matches_slot_voter in Hmatch.
            apply decidable.bool_decide_eq_true_1 in Hmatch.
            destruct Hmatch as [Hslot Hvoter].
            repeat split.
            {
              exact Hin_votes.
            }
            {
              exact Hslot.
            }
            {
              rewrite Hvoter.
              left.
              reflexivity.
            }
            {
              rewrite Hvoter.
              eapply Hvalid.
              {
                left.
                reflexivity.
              }
              {
                exact Hhonest.
              }
              {
                exact Hfound.
              }
            }
          }
          {
            destruct
              (IH
                 (fun v' vote' Hin' Hhonest' Hfind' =>
                    Hvalid v' vote'
                      (or_intror Hin') Hhonest' Hfind')
                 vote Hin)
              as [Hin_votes [Hslot [Hvoter_in Hvalid_vote]]].
            repeat split.
            {
              exact Hin_votes.
            }
            {
              exact Hslot.
            }
            {
              right.
              exact Hvoter_in.
            }
            {
              exact Hvalid_vote.
            }
          }
        }
        {
          destruct
            (IH
               (fun v' vote' Hin' Hhonest' Hfind' =>
                  Hvalid v' vote'
                    (or_intror Hin') Hhonest' Hfind')
               vote Hin)
            as [Hin_votes [Hslot [Hvoter_in Hvalid_vote]]].
          repeat split.
          {
            exact Hin_votes.
          }
          {
            exact Hslot.
          }
          {
            right.
            exact Hvoter_in.
          }
          {
            exact Hvalid_vote.
          }
        }
      }
      {
        destruct
          (IH
             (fun v' vote' Hin' Hhonest' Hfind' =>
                Hvalid v' vote'
                  (or_intror Hin') Hhonest' Hfind')
             vote Hin)
          as [Hin_votes [Hslot [Hvoter_in Hvalid_vote]]].
        repeat split.
        {
          exact Hin_votes.
        }
        {
          exact Hslot.
        }
        {
          right.
          exact Hvoter_in.
        }
        {
          exact Hvalid_vote.
        }
      }
    }
  Qed.

  Lemma mcp_liveness_contains_fallback_quorum_from_honest_found
      (s : SlotT) (votes : list FallbackVoteMessageT) :
    mcp_honest_quorum validators node_is_honest ->
    (forall v,
      In v validators ->
      node_is_honest v = true ->
      exists vote,
        List.find (fallback_vote_matches_slot_voter s v) votes =
          Some vote /\
        valid_fallback_vote v vote = true) ->
    @mcp_contains_fallback_quorum_for_slot
      Validator Root Sig validators valid_fallback_vote s votes.
  Proof.
    intros Hquorum Hfound.
    set
      (quorum_votes :=
         mcp_liveness_fallback_quorum_witnesses s validators votes).
    exists quorum_votes.
    assert
      (Hfind_only :
        forall v,
          In v validators ->
          node_is_honest v = true ->
          exists vote,
            List.find (fallback_vote_matches_slot_voter s v) votes =
            Some vote).
    {
      intros v Hin Hhonest.
      destruct (Hfound v Hin Hhonest) as [vote [Hfind _]].
      exists vote.
      exact Hfind.
    }
    assert
      (Hvoters :
        List.map fallback_vote_voter quorum_votes =
        List.filter node_is_honest validators).
    {
      subst quorum_votes.
      apply mcp_liveness_fallback_quorum_witnesses_voters.
      exact Hfind_only.
    }
    split.
    {
      unfold mcp_honest_quorum in Hquorum.
      rewrite <- Hvoters in Hquorum.
      rewrite List.length_map in Hquorum.
      exact Hquorum.
    }
    split.
    {
      rewrite Hvoters.
      apply NoDup_filter.
      exact validators_nodup.
    }
    {
      intros vote Hin.
      assert
        (Hvalid_find :
          forall v vote,
            In v validators ->
            node_is_honest v = true ->
            List.find (fallback_vote_matches_slot_voter s v) votes =
              Some vote ->
            valid_fallback_vote v vote = true).
      {
        intros v vote' Hin_v Hhonest Hfind.
        destruct (Hfound v Hin_v Hhonest) as [expected [Hexpected Hvalid]].
        rewrite Hfind in Hexpected.
        inversion Hexpected; subst; clear Hexpected.
        exact Hvalid.
      }
      destruct
        (mcp_liveness_fallback_quorum_witnesses_valid
           s validators votes Hvalid_find vote)
        as [Hin_votes [Hslot [Hvoter_in Hvalid_vote]]].
      {
        subst quorum_votes.
        exact Hin.
      }
      split.
      {
        exact Hin_votes.
      }
      {
        unfold mcp_valid_fallback_vote_for_slot.
        repeat split.
        {
          exact Hslot.
        }
        {
          exact Hvoter_in.
        }
        {
          exact Hvalid_vote.
        }
      }
    }
  Qed.

  Lemma mcp_liveness_fallback_vote_seen_find_valid
      (s : SlotT) (v : Validator)
      (expected : FallbackVoteMessageT)
      (votes : list FallbackVoteMessageT) :
    fallback_vote_slot expected = s ->
    fallback_vote_voter expected = v ->
    fallback_vote_seen expected votes = true ->
    (forall vote,
      In vote votes ->
      fallback_vote_slot vote = s ->
      fallback_vote_voter vote = v ->
      valid_fallback_vote v vote = true) ->
    exists vote,
      List.find (fallback_vote_matches_slot_voter s v) votes =
        Some vote /\
      valid_fallback_vote v vote = true.
  Proof.
    intros Hslot_expected Hvoter_expected Hseen Hvalid.
    destruct
      (List.find (fallback_vote_matches_slot_voter s v) votes)
      as [found|] eqn:Hfind.
    {
      pose proof
        (List.find_some
           (fallback_vote_matches_slot_voter s v) votes Hfind)
        as [Hfound_in Hmatch].
      unfold fallback_vote_matches_slot_voter in Hmatch.
      apply decidable.bool_decide_eq_true_1 in Hmatch.
      destruct Hmatch as [Hslot_found Hvoter_found].
      exists found.
      split.
      {
        reflexivity.
      }
      {
        exact
          (Hvalid found Hfound_in Hslot_found Hvoter_found).
      }
    }
    {
      unfold fallback_vote_seen in Hseen.
      apply List.existsb_exists in Hseen.
      destruct Hseen as [old [Hold_in Hold_match]].
      apply decidable.bool_decide_eq_true_1 in Hold_match.
      destruct Hold_match as [Hold_slot Hold_voter].
      assert
        (Hold_pred :
          fallback_vote_matches_slot_voter s v old = true).
      {
        unfold fallback_vote_matches_slot_voter.
        apply decidable.bool_decide_eq_true_2.
        split.
        {
          rewrite <- Hslot_expected.
          exact Hold_slot.
        }
        {
          rewrite <- Hvoter_expected.
          exact Hold_voter.
        }
      }
      pose proof
        (List.find_none
           (fallback_vote_matches_slot_voter s v) votes Hfind
           old Hold_in)
        as Hold_pred_false.
      rewrite Hold_pred in Hold_pred_false.
      discriminate.
    }
  Qed.

  Lemma mcp_liveness_contains_fallback_quorum_from_honest_seen_valid
      (s : SlotT) (votes : list FallbackVoteMessageT) :
    mcp_honest_quorum validators node_is_honest ->
    (forall v,
      In v validators ->
      node_is_honest v = true ->
      exists expected,
        fallback_vote_slot expected = s /\
        fallback_vote_voter expected = v /\
        fallback_vote_seen expected votes = true) ->
    (forall v vote,
      In v validators ->
      node_is_honest v = true ->
      In vote votes ->
      fallback_vote_slot vote = s ->
      fallback_vote_voter vote = v ->
      valid_fallback_vote v vote = true) ->
    @mcp_contains_fallback_quorum_for_slot
      Validator Root Sig validators valid_fallback_vote s votes.
  Proof.
    intros Hquorum Hseen Hvalid.
    apply mcp_liveness_contains_fallback_quorum_from_honest_found.
    {
      exact Hquorum.
    }
    {
      intros v Hin Hhonest.
      destruct (Hseen v Hin Hhonest)
        as [expected [Hslot_expected [Hvoter_expected Hseen_expected]]].
      eapply mcp_liveness_fallback_vote_seen_find_valid.
      {
        exact Hslot_expected.
      }
      {
        exact Hvoter_expected.
      }
      {
        exact Hseen_expected.
      }
      {
        intros vote Hin_vote Hslot_vote Hvoter_vote.
        exact
          (Hvalid v vote Hin Hhonest Hin_vote Hslot_vote Hvoter_vote).
      }
    }
  Qed.

  Definition commit_vote_matches_slot_voter
      (s : SlotT) (v : Validator) (vote : CommitVoteRecordT) : bool :=
    decidable.bool_decide
      (commit_vote_slot vote = s /\ commit_vote_voter vote = v).

  Fixpoint mcp_liveness_commit_quorum_witnesses
      (s : SlotT) (voters : list Validator)
      (votes : list CommitVoteRecordT) : list CommitVoteRecordT :=
    match voters with
    | [] => []
    | v :: rest =>
        let rest_witnesses :=
          mcp_liveness_commit_quorum_witnesses s rest votes in
        if node_is_honest v
        then
          match List.find (commit_vote_matches_slot_voter s v) votes with
          | Some vote => vote :: rest_witnesses
          | None => rest_witnesses
          end
        else rest_witnesses
    end.

  Lemma mcp_liveness_commit_quorum_witnesses_voters
      (s : SlotT) (voters : list Validator)
      (votes : list CommitVoteRecordT) :
    (forall v,
      In v voters ->
      node_is_honest v = true ->
      exists vote,
        List.find (commit_vote_matches_slot_voter s v) votes =
        Some vote) ->
    List.map commit_vote_voter
      (mcp_liveness_commit_quorum_witnesses s voters votes) =
    List.filter node_is_honest voters.
  Proof.
    induction voters as [|v voters IH]; intros Hfind; simpl.
    {
      reflexivity.
    }
    {
      destruct (node_is_honest v) eqn:Hhonest.
      {
        destruct (Hfind v (or_introl eq_refl) Hhonest)
          as [vote Hvote].
        rewrite Hvote.
        simpl.
        f_equal.
        {
          pose proof
            (List.find_some
               (commit_vote_matches_slot_voter s v) votes Hvote)
            as [_ Hmatch].
          unfold commit_vote_matches_slot_voter in Hmatch.
          apply decidable.bool_decide_eq_true_1 in Hmatch.
          exact (proj2 Hmatch).
        }
        {
          apply IH.
          intros u Hin Hhonest_u.
          apply Hfind.
          {
            right.
            exact Hin.
          }
          {
            exact Hhonest_u.
          }
        }
      }
      {
        apply IH.
        intros u Hin Hhonest_u.
        apply Hfind.
        {
          right.
          exact Hin.
        }
        {
          exact Hhonest_u.
        }
      }
    }
  Qed.

  Lemma mcp_liveness_commit_quorum_witnesses_valid
      (s : SlotT) (entries : list EntryT)
      (voters : list Validator) (votes : list CommitVoteRecordT) :
    (forall v vote,
      In v voters ->
      node_is_honest v = true ->
      List.find (commit_vote_matches_slot_voter s v) votes = Some vote ->
      commit_vote_entries vote = entries /\
      valid_commit_vote v vote = true) ->
    forall vote,
      In vote
        (mcp_liveness_commit_quorum_witnesses s voters votes) ->
      In vote votes /\
      commit_vote_slot vote = s /\
      In (commit_vote_voter vote) voters /\
      commit_vote_entries vote = entries /\
      valid_commit_vote (commit_vote_voter vote) vote = true.
  Proof.
    intros Hvalid.
    induction voters as [|v voters IH]; intros vote Hin; simpl in Hin.
    {
      contradiction.
    }
    {
      destruct (node_is_honest v) eqn:Hhonest.
      {
        destruct
          (List.find (commit_vote_matches_slot_voter s v) votes)
          as [found|] eqn:Hfind.
        {
          simpl in Hin.
          destruct Hin as [Heq|Hin].
          {
            subst vote.
            pose proof
              (List.find_some
                 (commit_vote_matches_slot_voter s v) votes Hfind)
              as [Hin_votes Hmatch].
            unfold commit_vote_matches_slot_voter in Hmatch.
            apply decidable.bool_decide_eq_true_1 in Hmatch.
            destruct Hmatch as [Hslot Hvoter].
            destruct
              (Hvalid v found (or_introl eq_refl) Hhonest Hfind)
              as [Hentries Hvalid_vote].
            repeat split.
            {
              exact Hin_votes.
            }
            {
              exact Hslot.
            }
            {
              rewrite Hvoter.
              left.
              reflexivity.
            }
            {
              exact Hentries.
            }
            {
              rewrite Hvoter.
              exact Hvalid_vote.
            }
          }
          {
            destruct
              (IH
                 (fun v' vote' Hin' Hhonest' Hfind' =>
                    Hvalid v' vote'
                      (or_intror Hin') Hhonest' Hfind')
                 vote Hin)
              as [Hin_votes [Hslot [Hvoter_in [Hentries Hvalid_vote]]]].
            repeat split.
            {
              exact Hin_votes.
            }
            {
              exact Hslot.
            }
            {
              right.
              exact Hvoter_in.
            }
            {
              exact Hentries.
            }
            {
              exact Hvalid_vote.
            }
          }
        }
        {
          destruct
            (IH
               (fun v' vote' Hin' Hhonest' Hfind' =>
                  Hvalid v' vote'
                    (or_intror Hin') Hhonest' Hfind')
               vote Hin)
            as [Hin_votes [Hslot [Hvoter_in [Hentries Hvalid_vote]]]].
          repeat split.
          {
            exact Hin_votes.
          }
          {
            exact Hslot.
          }
          {
            right.
            exact Hvoter_in.
          }
          {
            exact Hentries.
          }
          {
            exact Hvalid_vote.
          }
        }
      }
      {
        destruct
          (IH
             (fun v' vote' Hin' Hhonest' Hfind' =>
                Hvalid v' vote'
                  (or_intror Hin') Hhonest' Hfind')
             vote Hin)
          as [Hin_votes [Hslot [Hvoter_in [Hentries Hvalid_vote]]]].
        repeat split.
        {
          exact Hin_votes.
        }
        {
          exact Hslot.
        }
        {
          right.
          exact Hvoter_in.
        }
        {
          exact Hentries.
        }
        {
          exact Hvalid_vote.
        }
      }
    }
  Qed.

  Lemma mcp_liveness_contains_commit_quorum_from_honest_found
      (s : SlotT) (entries : list EntryT)
      (votes : list CommitVoteRecordT) :
    mcp_honest_quorum validators node_is_honest ->
    (forall v,
      In v validators ->
      node_is_honest v = true ->
      exists vote,
        List.find (commit_vote_matches_slot_voter s v) votes =
          Some vote /\
        commit_vote_entries vote = entries /\
        valid_commit_vote v vote = true) ->
    @mcp_contains_commit_quorum_for_entries
      Validator Root Sig validators valid_commit_vote s entries votes.
  Proof.
    intros Hquorum Hfound.
    set
      (quorum_votes :=
         mcp_liveness_commit_quorum_witnesses s validators votes).
    exists quorum_votes.
    assert
      (Hfind_only :
        forall v,
          In v validators ->
          node_is_honest v = true ->
          exists vote,
            List.find (commit_vote_matches_slot_voter s v) votes =
            Some vote).
    {
      intros v Hin Hhonest.
      destruct (Hfound v Hin Hhonest) as [vote [Hfind _]].
      exists vote.
      exact Hfind.
    }
    assert
      (Hvoters :
        List.map commit_vote_voter quorum_votes =
        List.filter node_is_honest validators).
    {
      subst quorum_votes.
      apply mcp_liveness_commit_quorum_witnesses_voters.
      exact Hfind_only.
    }
    split.
    {
      unfold mcp_honest_quorum in Hquorum.
      rewrite <- Hvoters in Hquorum.
      rewrite List.length_map in Hquorum.
      exact Hquorum.
    }
    split.
    {
      rewrite Hvoters.
      apply NoDup_filter.
      exact validators_nodup.
    }
    {
      intros vote Hin.
      assert
        (Hvalid_find :
          forall v vote,
            In v validators ->
            node_is_honest v = true ->
            List.find (commit_vote_matches_slot_voter s v) votes =
              Some vote ->
            commit_vote_entries vote = entries /\
            valid_commit_vote v vote = true).
      {
        intros v vote' Hin_v Hhonest Hfind.
        destruct (Hfound v Hin_v Hhonest)
          as [expected [Hexpected [Hentries Hvalid]]].
        rewrite Hfind in Hexpected.
        injection Hexpected as Hvote_eq.
        subst vote'.
        split.
        {
          exact Hentries.
        }
        {
          exact Hvalid.
        }
      }
      destruct
        (@mcp_liveness_commit_quorum_witnesses_valid
           s entries validators votes Hvalid_find vote)
        as [Hin_votes [Hslot [Hvoter_in [Hentries Hvalid_vote]]]].
      {
        subst quorum_votes.
        exact Hin.
      }
      split.
      {
        exact Hin_votes.
      }
      {
        unfold mcp_valid_commit_vote_for_entries.
        repeat split.
        {
          exact Hslot.
        }
        {
          exact Hentries.
        }
        {
          exact Hvoter_in.
        }
        {
          exact Hvalid_vote.
        }
      }
    }
  Qed.

  Lemma mcp_liveness_commit_vote_seen_find_valid
      (s : SlotT) (entries : list EntryT) (v : Validator)
      (expected : CommitVoteRecordT)
      (votes : list CommitVoteRecordT) :
    commit_vote_slot expected = s ->
    commit_vote_entries expected = entries ->
    commit_vote_voter expected = v ->
    commit_vote_seen expected votes = true ->
    (forall vote,
      In vote votes ->
      commit_vote_slot vote = s ->
      commit_vote_voter vote = v ->
      commit_vote_entries vote = entries /\
      valid_commit_vote v vote = true) ->
    exists vote,
      List.find (commit_vote_matches_slot_voter s v) votes =
        Some vote /\
      commit_vote_entries vote = entries /\
      valid_commit_vote v vote = true.
  Proof.
    intros Hslot_expected Hentries_expected Hvoter_expected Hseen Hvalid.
    destruct
      (List.find (commit_vote_matches_slot_voter s v) votes)
      as [found|] eqn:Hfind.
    {
      pose proof
        (List.find_some
           (commit_vote_matches_slot_voter s v) votes Hfind)
        as [Hfound_in Hmatch].
      unfold commit_vote_matches_slot_voter in Hmatch.
      apply decidable.bool_decide_eq_true_1 in Hmatch.
      destruct Hmatch as [Hslot_found Hvoter_found].
      exists found.
      split.
      {
        reflexivity.
      }
      {
        exact
          (Hvalid found Hfound_in Hslot_found Hvoter_found).
      }
    }
    {
      unfold commit_vote_seen in Hseen.
      apply List.existsb_exists in Hseen.
      destruct Hseen as [old [Hold_in Hold_match]].
      apply decidable.bool_decide_eq_true_1 in Hold_match.
      destruct Hold_match as [Hold_slot Hold_voter].
      assert
        (Hold_pred :
          commit_vote_matches_slot_voter s v old = true).
      {
        unfold commit_vote_matches_slot_voter.
        apply decidable.bool_decide_eq_true_2.
        split.
        {
          rewrite <- Hslot_expected.
          exact Hold_slot.
        }
        {
          rewrite <- Hvoter_expected.
          exact Hold_voter.
        }
      }
      pose proof
        (List.find_none
           (commit_vote_matches_slot_voter s v) votes Hfind
           old Hold_in)
        as Hold_pred_false.
      rewrite Hold_pred in Hold_pred_false.
      discriminate.
    }
  Qed.

  Lemma mcp_liveness_contains_commit_quorum_from_honest_seen_valid
      (s : SlotT) (entries : list EntryT)
      (votes : list CommitVoteRecordT) :
    mcp_honest_quorum validators node_is_honest ->
    (forall v,
      In v validators ->
      node_is_honest v = true ->
      exists expected,
        commit_vote_slot expected = s /\
        commit_vote_entries expected = entries /\
        commit_vote_voter expected = v /\
        commit_vote_seen expected votes = true) ->
    (forall v vote,
      In v validators ->
      node_is_honest v = true ->
      In vote votes ->
      commit_vote_slot vote = s ->
      commit_vote_voter vote = v ->
      commit_vote_entries vote = entries /\
      valid_commit_vote v vote = true) ->
    @mcp_contains_commit_quorum_for_entries
      Validator Root Sig validators valid_commit_vote s entries votes.
  Proof.
    intros Hquorum Hseen Hvalid.
    apply mcp_liveness_contains_commit_quorum_from_honest_found.
    {
      exact Hquorum.
    }
    {
      intros v Hin Hhonest.
      destruct (Hseen v Hin Hhonest)
        as [expected [Hslot_expected [Hentries_expected
          [Hvoter_expected Hseen_expected]]]].
      eapply mcp_liveness_commit_vote_seen_find_valid.
      {
        exact Hslot_expected.
      }
      {
        exact Hentries_expected.
      }
      {
        exact Hvoter_expected.
      }
      {
        exact Hseen_expected.
      }
      {
        intros vote Hin_vote Hslot_vote Hvoter_vote.
        exact
          (Hvalid v vote Hin Hhonest Hin_vote Hslot_vote Hvoter_vote).
      }
    }
  Qed.

  Lemma mcp_liveness_commit_vote_seen_cons_same
      (vote : CommitVoteRecordT) votes :
    commit_vote_seen vote (vote :: votes) = true.
  Proof.
    unfold commit_vote_seen.
    simpl.
    rewrite decidable.bool_decide_eq_true_2.
    {
      reflexivity.
    }
    {
      split; reflexivity.
    }
  Qed.

  Lemma mcp_liveness_record_commit_vote_seen
      (vote : CommitVoteRecordT) (slot_state : McpSlotStateT) :
    commit_vote_seen vote
      (mss_commit_votes (record_commit_vote vote slot_state)) = true.
  Proof.
    unfold record_commit_vote.
    destruct (commit_vote_seen vote (mss_commit_votes slot_state))
      eqn:Hseen.
    {
      exact Hseen.
    }
    {
      apply mcp_liveness_commit_vote_seen_cons_same.
    }
  Qed.

  Lemma mcp_liveness_broadcast_in
      (msg : McpMessageT) (dst : Validator) :
    In dst validators ->
    In (dst, msg) (broadcast validators msg).
  Proof.
    intro Hdst.
    unfold broadcast.
    apply in_map_iff.
    exists dst.
    split.
    {
      reflexivity.
    }
    {
      exact Hdst.
    }
  Qed.

  Lemma mcp_liveness_update_slot_state_mark_finalized_preserves_commit_vote_seen
      (s : SlotT) (vote : CommitVoteRecordT) (st : McpLocalStateT) :
    commit_vote_seen vote
      (mss_commit_votes (get_slot_state s st)) = true ->
    commit_vote_seen vote
      (mss_commit_votes
         (get_slot_state s (update_slot_state s mark_slot_finalized st))) =
    true.
  Proof.
    intro Hseen.
    unfold update_slot_state.
    rewrite mcp_liveness_get_put_slot_state_eq.
    simpl.
    exact Hseen.
  Qed.

  Lemma mcp_liveness_slot_vote_phase_step_preserves_commit_vote_seen
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : CommitVoteRecordT) :
    slot_vote_phase_step validators decrypt_share sign_entry me now s slot_state =
    (slot_state', sent) ->
    commit_vote_seen vote (mss_commit_votes slot_state) = true ->
    commit_vote_seen vote (mss_commit_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    {
      inversion Hstep; subst; clear Hstep.
      simpl.
      exact Hseen.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_slot_fallback_phase_step_preserves_commit_vote_seen
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : CommitVoteRecordT) :
    slot_fallback_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      sign_fallback_entry sign_fallback_slot
      me now s slot_state = (slot_state', sent) ->
    commit_vote_seen vote (mss_commit_votes slot_state) = true ->
    commit_vote_seen vote (mss_commit_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true)).
    {
      destruct
        (fallback_vote_and_messages_for
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me s slot_state)
        as [fallback_vote sent_chunks].
      inversion Hstep; subst; clear Hstep.
      simpl.
      exact Hseen.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_slot_vote_phase_step_preserves_vote_seen
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    slot_vote_phase_step validators decrypt_share sign_entry me now s slot_state =
    (slot_state', sent) ->
    vote_seen vote (mss_votes slot_state) = true ->
    vote_seen vote (mss_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    {
      inversion Hstep; subst; clear Hstep.
      simpl.
      rewrite Hseen.
      remember
        (decidable.bool_decide
           (s = vote_message_slot vote /\
            me = vote_message_voter vote)) as head_seen.
      replace
        (decidable.bool_decide
           (s = vote_message_slot vote /\
            me = vote_message_voter vote))
        with head_seen by exact Heqhead_seen.
      destruct head_seen; simpl; reflexivity.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_slot_fallback_phase_step_preserves_vote_seen
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    slot_fallback_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      sign_fallback_entry sign_fallback_slot
      me now s slot_state = (slot_state', sent) ->
    vote_seen vote (mss_votes slot_state) = true ->
    vote_seen vote (mss_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true)).
    {
      destruct
        (fallback_vote_and_messages_for
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me s slot_state)
        as [fallback_vote sent_chunks].
      inversion Hstep; subst; clear Hstep.
      simpl.
      exact Hseen.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_slot_mvba_phase_step_preserves_vote_seen
      (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT)
      (vote : VoteMessageT) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state =
    (slot_state', outs) ->
    vote_seen vote (mss_votes slot_state) = true ->
    vote_seen vote (mss_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)).
    {
      destruct
        (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [mb|].
      {
        destruct
          (decidable.bool_decide
             (valid_fast_metablock mb = true /\
              valid_mvba_input mb = true)).
        {
          inversion Hstep; subst; clear Hstep.
          simpl.
          exact Hseen.
        }
        {
          destruct
            (try_fallback_metablock s (mss_fallback_votes slot_state))
            as [fallback_mb|].
          {
            destruct
              (decidable.bool_decide
                 (metablock_for_slot s fallback_mb = true /\
                  valid_mvba_input fallback_mb = true));
            inversion Hstep; subst; clear Hstep; simpl; exact Hseen.
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hseen.
          }
        }
      }
      {
        destruct
          (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [mb|].
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s mb = true /\
                valid_mvba_input mb = true)).
          {
            inversion Hstep; subst; clear Hstep.
            simpl.
            exact Hseen.
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hseen.
          }
        }
        {
          inversion Hstep; subst; clear Hstep.
          exact Hseen.
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_slot_mvba_phase_step_preserves_commit_vote_seen
      (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT)
      (vote : CommitVoteRecordT) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state =
    (slot_state', outs) ->
    commit_vote_seen vote (mss_commit_votes slot_state) = true ->
    commit_vote_seen vote (mss_commit_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)).
    {
      destruct
        (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [mb|].
      {
        destruct
          (decidable.bool_decide
             (valid_fast_metablock mb = true /\
              valid_mvba_input mb = true)).
        {
          inversion Hstep; subst; clear Hstep.
          simpl.
          exact Hseen.
        }
        {
          destruct
            (try_fallback_metablock s (mss_fallback_votes slot_state))
            as [fallback_mb|].
          {
            destruct
              (decidable.bool_decide
                 (metablock_for_slot s fallback_mb = true /\
                  valid_mvba_input fallback_mb = true));
              inversion Hstep; subst; clear Hstep; simpl; exact Hseen.
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hseen.
          }
        }
      }
      {
        destruct
          (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [mb|].
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s mb = true /\
                valid_mvba_input mb = true)).
          {
            inversion Hstep; subst; clear Hstep.
            simpl.
            exact Hseen.
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hseen.
          }
        }
        {
          inversion Hstep; subst; clear Hstep.
          exact Hseen.
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_slot_vote_phase_step_preserves_fallback_vote_seen
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    slot_vote_phase_step validators decrypt_share sign_entry me now s slot_state =
    (slot_state', sent) ->
    fallback_vote_seen vote (mss_fallback_votes slot_state) = true ->
    fallback_vote_seen vote (mss_fallback_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    {
      inversion Hstep; subst; clear Hstep.
      simpl.
      exact Hseen.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_slot_fallback_phase_step_preserves_fallback_vote_seen
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    slot_fallback_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      sign_fallback_entry sign_fallback_slot
      me now s slot_state = (slot_state', sent) ->
    fallback_vote_seen vote (mss_fallback_votes slot_state) = true ->
    fallback_vote_seen vote (mss_fallback_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true)).
    {
      destruct
        (fallback_vote_and_messages_for
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me s slot_state)
        as [fallback_vote sent_chunks].
      inversion Hstep; subst; clear Hstep.
      simpl.
      apply mcp_liveness_fallback_vote_seen_cons_preserved.
      exact Hseen.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_slot_mvba_phase_step_preserves_fallback_vote_seen
      (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT)
      (vote : FallbackVoteMessageT) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state =
    (slot_state', outs) ->
    fallback_vote_seen vote (mss_fallback_votes slot_state) = true ->
    fallback_vote_seen vote (mss_fallback_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)).
    {
      destruct
        (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [mb|].
      {
        destruct
          (decidable.bool_decide
             (valid_fast_metablock mb = true /\
              valid_mvba_input mb = true)).
        {
          inversion Hstep; subst; clear Hstep.
          simpl.
          exact Hseen.
        }
        {
          destruct
            (try_fallback_metablock s (mss_fallback_votes slot_state))
            as [fallback_mb|].
          {
            destruct
              (decidable.bool_decide
                 (metablock_for_slot s fallback_mb = true /\
                  valid_mvba_input fallback_mb = true));
              inversion Hstep; subst; clear Hstep; simpl; exact Hseen.
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hseen.
          }
        }
      }
      {
        destruct
          (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [mb|].
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s mb = true /\
                valid_mvba_input mb = true)).
          {
            inversion Hstep; subst; clear Hstep.
            simpl.
            exact Hseen.
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hseen.
          }
        }
        {
          inversion Hstep; subst; clear Hstep.
          exact Hseen.
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_slot_mvba_phase_step_outputs_fallback_mvba
      (fallback_aggregation_complete :
        forall s votes,
          @mcp_contains_fallback_quorum_for_slot
            Validator Root Sig validators valid_fallback_vote s votes ->
          exists mb,
            try_fallback_metablock s votes = Some mb /\
            metablock_for_slot s mb = true /\
            valid_mvba_input mb = true)
      (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state =
    (slot_state', outs) ->
    slot_deadline s + 2 * phase_gap <= now ->
    mss_mvba_invoked slot_state = false ->
    no_usable_fast_metablock s (mss_evidence slot_state) ->
    @mcp_contains_fallback_quorum_for_slot
      Validator Root Sig validators valid_fallback_vote
      s (mss_fallback_votes slot_state) ->
    exists mb,
      try_fallback_metablock s (mss_fallback_votes slot_state) =
        Some mb /\
      metablock_for_slot s mb = true /\
      valid_mvba_input mb = true /\
      In (MOutputMvbaPropose s mb) outs /\
      mss_mvba_invoked slot_state' = true.
  Proof.
    intros Hstep Htime Hnot_invoked Hno_usable_fast Hquorum.
    destruct
      (fallback_aggregation_complete
         s (mss_fallback_votes slot_state) Hquorum)
      as [mb [Htry [Hslot Hvalid]]].
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false))
      as [|] eqn:Hguard.
    {
      destruct
        (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [fast_mb|] eqn:Hfast.
      {
        destruct
          (decidable.bool_decide
             (valid_fast_metablock fast_mb = true /\
              valid_mvba_input fast_mb = true))
          eqn:Hfast_guard.
        {
          apply decidable.bool_decide_eq_true_1 in Hfast_guard.
          exfalso.
          destruct (Hno_usable_fast fast_mb Hfast)
            as [Hnot_valid_fast | Hnot_valid_mvba];
            apply Hnot_valid_fast || apply Hnot_valid_mvba;
            exact (proj1 Hfast_guard) || exact (proj2 Hfast_guard).
        }
        {
          rewrite Htry in Hstep.
          destruct
            (decidable.bool_decide
               (metablock_for_slot s mb = true /\
                valid_mvba_input mb = true))
            as [|] eqn:Hfallback_guard.
          {
            inversion Hstep; subst; clear Hstep.
            exists mb.
            split.
            {
              rewrite Htry.
              reflexivity.
            }
            split.
            {
              exact Hslot.
            }
            split.
            {
              exact Hvalid.
            }
            split.
            {
              simpl.
              auto.
            }
            {
              simpl.
              reflexivity.
            }
          }
          {
            apply decidable.bool_decide_eq_false_1 in Hfallback_guard.
            exfalso.
            apply Hfallback_guard.
            split; assumption.
          }
        }
      }
      {
        rewrite Htry in Hstep.
        destruct
          (decidable.bool_decide
             (metablock_for_slot s mb = true /\
              valid_mvba_input mb = true))
          as [|] eqn:Hfallback_guard.
        {
          inversion Hstep; subst; clear Hstep.
          exists mb.
          split.
          {
            rewrite Htry.
            reflexivity.
          }
          split.
          {
            exact Hslot.
          }
          split.
          {
            exact Hvalid.
          }
          split.
          {
            simpl.
            auto.
          }
          {
            simpl.
            reflexivity.
          }
        }
        {
          apply decidable.bool_decide_eq_false_1 in Hfallback_guard.
          exfalso.
          apply Hfallback_guard.
          split; assumption.
        }
      }
    }
    {
      apply decidable.bool_decide_eq_false_1 in Hguard.
      exfalso.
      apply Hguard.
      split; assumption.
    }
  Qed.

  Lemma mcp_liveness_slot_mvba_phase_step_outputs_fast_mvba
      (fast_metablock_mvba_valid :
        forall mb,
          valid_fast_metablock mb = true ->
          valid_mvba_input mb = true)
      (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) (mb : MetaBlockT) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state =
    (slot_state', outs) ->
    slot_deadline s + 2 * phase_gap <= now ->
    mss_mvba_invoked slot_state = false ->
    fast_metablock_from_evidence s (mss_evidence slot_state) = Some mb ->
    valid_fast_metablock mb = true ->
    valid_mvba_input mb = true /\
    In (MOutputMvbaPropose s mb) outs /\
    mss_mvba_invoked slot_state' = true.
  Proof.
    intros Hstep Htime Hnot_invoked Hfast Hvalid_fast.
    pose proof
      (fast_metablock_mvba_valid mb Hvalid_fast)
      as Hvalid_mvba.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false))
      as [|] eqn:Hguard.
    {
      rewrite Hfast in Hstep.
      rewrite decidable.bool_decide_eq_true_2 in Hstep
        by (split; assumption).
      inversion Hstep; subst; clear Hstep.
      split.
      {
        exact Hvalid_mvba.
      }
      split.
      {
        simpl.
        auto.
      }
      {
        simpl.
        reflexivity.
      }
    }
    {
      apply decidable.bool_decide_eq_false_1 in Hguard.
      exfalso.
      apply Hguard.
      split; assumption.
    }
  Qed.

  Lemma mcp_liveness_process_fast_metablock_preserves_vote_seen
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    process_fast_metablock
      validators recover_proposals sign_commit_entries
      me s mb slot_state = (slot_state', outs, sent) ->
    vote_seen vote (mss_votes slot_state) = true ->
    vote_seen vote (mss_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold process_fast_metablock in Hstep.
    simpl in Hstep.
    destruct
      (decidable.bool_decide
         (mss_fast_block_sent slot_state = false)).
    {
      destruct
        (decidable.bool_decide
           (mss_path_vote slot_state = PathVoteNone)).
      {
        inversion Hstep; subst; clear Hstep.
        simpl.
        unfold record_commit_vote.
        destruct
          (commit_vote_seen
             {|
               commit_vote_slot := s;
               commit_vote_voter := me;
               commit_vote_entries := metablock_entries mb;
               commit_vote_signature :=
                 sign_commit_entries me s (metablock_entries mb);
             |}
             (mss_commit_votes
                {|
                  mss_slot := mss_slot slot_state;
                  mss_chunks := mss_chunks slot_state;
                  mss_vote_chunks := mss_vote_chunks slot_state;
                  mss_votes := mss_votes slot_state;
                  mss_own_vote_sent := mss_own_vote_sent slot_state;
                  mss_fast_block_sent := true;
                  mss_evidence :=
                    merge_evidence s (metablock_evidence mb)
                      (mss_evidence slot_state);
                  mss_fallback_votes := mss_fallback_votes slot_state;
                  mss_commit_votes := mss_commit_votes slot_state;
                  mss_path_vote := mss_path_vote slot_state;
                  mss_mvba_invoked := mss_mvba_invoked slot_state;
                  mss_finalized := mss_finalized slot_state;
                |}));
          simpl;
          exact Hseen.
      }
      {
        inversion Hstep; subst; clear Hstep.
        simpl.
        exact Hseen.
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      simpl.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_process_fast_metablock_preserves_commit_vote_seen
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (vote : CommitVoteRecordT) :
    process_fast_metablock
      validators recover_proposals sign_commit_entries
      me s mb slot_state = (slot_state', outs, sent) ->
    commit_vote_seen vote (mss_commit_votes slot_state) = true ->
    commit_vote_seen vote (mss_commit_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold process_fast_metablock in Hstep.
    simpl in Hstep.
    destruct
      (decidable.bool_decide
         (mss_fast_block_sent slot_state = false)).
    {
      destruct
        (decidable.bool_decide
           (mss_path_vote slot_state = PathVoteNone)).
      {
        inversion Hstep; subst; clear Hstep.
        unfold set_path_vote_fast, record_commit_vote.
        destruct
          (commit_vote_seen
             {|
               commit_vote_slot := s;
               commit_vote_voter := me;
               commit_vote_entries := metablock_entries mb;
               commit_vote_signature :=
                 sign_commit_entries me s (metablock_entries mb);
             |}
             (mss_commit_votes
                {|
                  mss_slot := mss_slot slot_state;
                  mss_chunks := mss_chunks slot_state;
                  mss_vote_chunks := mss_vote_chunks slot_state;
                  mss_votes := mss_votes slot_state;
                  mss_own_vote_sent := mss_own_vote_sent slot_state;
                  mss_fast_block_sent := true;
                  mss_evidence :=
                    merge_evidence s (metablock_evidence mb)
                      (mss_evidence slot_state);
                  mss_fallback_votes := mss_fallback_votes slot_state;
                  mss_commit_votes := mss_commit_votes slot_state;
                  mss_path_vote := mss_path_vote slot_state;
                  mss_mvba_invoked := mss_mvba_invoked slot_state;
                  mss_finalized := mss_finalized slot_state;
                |})).
        {
          simpl.
          exact Hseen.
        }
        {
          simpl.
          rewrite Hseen.
          apply Bool.orb_true_r.
        }
      }
      {
        inversion Hstep; subst; clear Hstep.
        simpl.
        exact Hseen.
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      simpl.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_process_fast_metablock_preserves_fallback_votes_valid
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    process_fast_metablock
      validators recover_proposals sign_commit_entries
      me s mb slot_state = (slot_state', outs, sent) ->
    fallback_votes_valid (mss_fallback_votes slot_state) ->
    fallback_votes_valid (mss_fallback_votes slot_state').
  Proof.
    intros Hstep Hvalid.
    unfold process_fast_metablock in Hstep.
    simpl in Hstep.
    destruct
      (decidable.bool_decide
         (mss_fast_block_sent slot_state = false)).
    {
      destruct
        (decidable.bool_decide
           (mss_path_vote slot_state = PathVoteNone)).
      {
        inversion Hstep; subst; clear Hstep.
        unfold set_path_vote_fast, record_commit_vote.
        destruct
          (commit_vote_seen
             {|
               commit_vote_slot := s;
               commit_vote_voter := me;
               commit_vote_entries := metablock_entries mb;
               commit_vote_signature :=
                 sign_commit_entries me s (metablock_entries mb);
             |}
             (mss_commit_votes
                {|
                  mss_slot := mss_slot slot_state;
                  mss_chunks := mss_chunks slot_state;
                  mss_vote_chunks := mss_vote_chunks slot_state;
                  mss_votes := mss_votes slot_state;
                  mss_own_vote_sent := mss_own_vote_sent slot_state;
                  mss_fast_block_sent := true;
                  mss_evidence :=
                    merge_evidence s (metablock_evidence mb)
                      (mss_evidence slot_state);
                  mss_fallback_votes := mss_fallback_votes slot_state;
                  mss_commit_votes := mss_commit_votes slot_state;
                  mss_path_vote := mss_path_vote slot_state;
                  mss_mvba_invoked := mss_mvba_invoked slot_state;
                  mss_finalized := mss_finalized slot_state;
                |})).
        {
          simpl.
          exact Hvalid.
        }
        {
          simpl.
          exact Hvalid.
        }
      }
      {
        inversion Hstep; subst; clear Hstep.
        simpl.
        exact Hvalid.
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      simpl.
      exact Hvalid.
    }
  Qed.

  Lemma mcp_liveness_process_fast_metablock_records_own_commit_vote
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    process_fast_metablock
      validators recover_proposals sign_commit_entries
      me s mb slot_state = (slot_state', outs, sent) ->
    mss_fast_block_sent slot_state = false ->
    mss_path_vote slot_state = PathVoteNone ->
    let vote :=
      mkCommitVoteRecord
        s me (metablock_entries mb)
        (sign_commit_entries me s (metablock_entries mb)) in
    commit_vote_seen vote (mss_commit_votes slot_state') = true /\
    forall dst,
      In dst validators ->
      In (dst, MMsgCommitVote vote) sent.
  Proof.
    intros Hstep Hnot_sent Hpath.
    unfold process_fast_metablock in Hstep.
    simpl in Hstep.
    rewrite decidable.bool_decide_eq_true_2 in Hstep by exact Hnot_sent.
    rewrite decidable.bool_decide_eq_true_2 in Hstep by exact Hpath.
    inversion Hstep; subst; clear Hstep.
    split.
    {
      simpl.
      apply mcp_liveness_record_commit_vote_seen.
    }
    {
      intros dst Hdst.
      apply in_or_app.
      right.
      apply mcp_liveness_broadcast_in.
      exact Hdst.
    }
  Qed.

  Lemma mcp_liveness_process_fast_metablock_and_due_mvba_preserves_vote_seen
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals sign_commit_entries
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outs, sent) ->
    vote_seen vote (mss_votes slot_state) = true ->
    vote_seen vote (mss_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold process_fast_metablock_and_due_mvba in Hstep.
    destruct
      (process_fast_metablock
         validators recover_proposals sign_commit_entries
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    inversion Hstep; subst; clear Hstep.
    eapply mcp_liveness_slot_mvba_phase_step_preserves_vote_seen.
    {
      exact Hmvba.
    }
    {
      eapply mcp_liveness_process_fast_metablock_preserves_vote_seen.
      {
        exact Hfast.
      }
      {
        exact Hseen.
      }
    }
  Qed.

  Lemma mcp_liveness_process_fast_metablock_and_due_mvba_preserves_commit_vote_seen
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (vote : CommitVoteRecordT) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals sign_commit_entries
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outs, sent) ->
    commit_vote_seen vote (mss_commit_votes slot_state) = true ->
    commit_vote_seen vote (mss_commit_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold process_fast_metablock_and_due_mvba in Hstep.
    destruct
      (process_fast_metablock
         validators recover_proposals sign_commit_entries
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    inversion Hstep; subst; clear Hstep.
    eapply mcp_liveness_slot_mvba_phase_step_preserves_commit_vote_seen.
    {
      exact Hmvba.
    }
    {
      eapply mcp_liveness_process_fast_metablock_preserves_commit_vote_seen.
      {
        exact Hfast.
      }
      {
        exact Hseen.
      }
    }
  Qed.

  Lemma mcp_liveness_process_fast_metablock_and_due_mvba_preserves_fallback_votes_valid
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals sign_commit_entries
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outs, sent) ->
    fallback_votes_valid (mss_fallback_votes slot_state) ->
    fallback_votes_valid (mss_fallback_votes slot_state').
  Proof.
    intros Hstep Hvalid.
    unfold process_fast_metablock_and_due_mvba in Hstep.
    destruct
      (process_fast_metablock
         validators recover_proposals sign_commit_entries
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    inversion Hstep; subst; clear Hstep.
    eapply mcp_liveness_slot_mvba_phase_step_preserves_fallback_votes_valid.
    {
      exact Hmvba.
    }
    {
      eapply mcp_liveness_process_fast_metablock_preserves_fallback_votes_valid.
      {
        exact Hfast.
      }
      {
        exact Hvalid.
      }
    }
  Qed.

  Lemma mcp_liveness_process_fast_metablock_and_due_mvba_records_own_commit_vote
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals sign_commit_entries
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outs, sent) ->
    mss_fast_block_sent slot_state = false ->
    mss_path_vote slot_state = PathVoteNone ->
    let vote :=
      mkCommitVoteRecord
        s me (metablock_entries mb)
        (sign_commit_entries me s (metablock_entries mb)) in
    commit_vote_seen vote (mss_commit_votes slot_state') = true /\
    forall dst,
      In dst validators ->
      In (dst, MMsgCommitVote vote) sent.
  Proof.
    intros Hstep Hnot_sent Hpath.
    unfold process_fast_metablock_and_due_mvba in Hstep.
    destruct
      (process_fast_metablock
         validators recover_proposals sign_commit_entries
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    inversion Hstep; subst; clear Hstep.
    assert
      (Hfast_commit :
        let vote :=
          mkCommitVoteRecord
            s me (metablock_entries mb)
            (sign_commit_entries me s (metablock_entries mb)) in
        commit_vote_seen vote (mss_commit_votes slot_state1) = true /\
        forall dst,
          In dst validators ->
          In (dst, MMsgCommitVote vote) sent).
    {
      eapply mcp_liveness_process_fast_metablock_records_own_commit_vote.
      {
        exact Hfast.
      }
      {
        exact Hnot_sent.
      }
      {
        exact Hpath.
      }
    }
    destruct Hfast_commit as [Hseen Hsent].
    split.
    {
      eapply mcp_liveness_slot_mvba_phase_step_preserves_commit_vote_seen.
      {
        exact Hmvba.
      }
      {
        exact Hseen.
      }
    }
    {
      exact Hsent.
    }
  Qed.

  Lemma mcp_liveness_slot_phase_step_preserves_vote_seen
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    slot_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    vote_seen vote (mss_votes (get_slot_state s st)) = true ->
    vote_seen vote (mss_votes (get_slot_state s st')) = true.
  Proof.
    intros Hstep Hseen.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step validators decrypt_share sign_entry
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba.
      inversion Hstep; subst; clear Hstep.
      rewrite mcp_liveness_get_put_slot_state_eq.
      eapply mcp_liveness_slot_mvba_phase_step_preserves_vote_seen.
      {
        exact Hmvba.
      }
      {
        eapply mcp_liveness_slot_fallback_phase_step_preserves_vote_seen.
        {
          exact Hfallback.
        }
        {
          eapply mcp_liveness_slot_vote_phase_step_preserves_vote_seen.
          {
            exact Hvote.
          }
          {
            exact Hseen.
          }
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_slot_phase_step_preserves_commit_vote_seen
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (vote : CommitVoteRecordT) :
    slot_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    commit_vote_seen vote
      (mss_commit_votes (get_slot_state s st)) = true ->
    commit_vote_seen vote
      (mss_commit_votes (get_slot_state s st')) = true.
  Proof.
    intros Hstep Hseen.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step validators decrypt_share sign_entry
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba.
      inversion Hstep; subst; clear Hstep.
      rewrite mcp_liveness_get_put_slot_state_eq.
      eapply mcp_liveness_slot_mvba_phase_step_preserves_commit_vote_seen.
      {
        exact Hmvba.
      }
      {
        eapply
          mcp_liveness_slot_fallback_phase_step_preserves_commit_vote_seen.
        {
          exact Hfallback.
        }
        {
          eapply mcp_liveness_slot_vote_phase_step_preserves_commit_vote_seen.
          {
            exact Hvote.
          }
          {
            exact Hseen.
          }
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_slot_phase_step_preserves_fallback_vote_seen
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    slot_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    fallback_vote_seen vote
      (mss_fallback_votes (get_slot_state s st)) = true ->
    fallback_vote_seen vote
      (mss_fallback_votes (get_slot_state s st')) = true.
  Proof.
    intros Hstep Hseen.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step validators decrypt_share sign_entry
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba.
      inversion Hstep; subst; clear Hstep.
      rewrite mcp_liveness_get_put_slot_state_eq.
      eapply mcp_liveness_slot_mvba_phase_step_preserves_fallback_vote_seen.
      {
        exact Hmvba.
      }
      {
        eapply mcp_liveness_slot_fallback_phase_step_preserves_fallback_vote_seen.
        {
          exact Hfallback.
        }
        {
          eapply mcp_liveness_slot_vote_phase_step_preserves_fallback_vote_seen.
          {
            exact Hvote.
          }
          {
            exact Hseen.
          }
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_slot_phase_step_preserves_fallback_votes_valid
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    slot_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    (forall slot_state,
      valid_fallback_vote me
        (@fallback_vote_for
           Validator Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           me s slot_state) = true) ->
    fallback_votes_valid (mss_fallback_votes (get_slot_state s st)) ->
    fallback_votes_valid (mss_fallback_votes (get_slot_state s st')).
  Proof.
    intros Hstep Hown_valid Hvalid.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step validators decrypt_share sign_entry
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba.
      inversion Hstep; subst; clear Hstep.
      rewrite mcp_liveness_get_put_slot_state_eq.
      eapply mcp_liveness_slot_mvba_phase_step_preserves_fallback_votes_valid.
      {
        exact Hmvba.
      }
      {
        eapply
          mcp_liveness_slot_fallback_phase_step_preserves_fallback_votes_valid.
        {
          exact Hfallback.
        }
        {
          exact (Hown_valid slot_state1).
        }
        {
          eapply
            mcp_liveness_slot_vote_phase_step_preserves_fallback_votes_valid.
          {
            exact Hvote.
          }
          {
            exact Hvalid.
          }
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hvalid.
    }
  Qed.

  Lemma mcp_liveness_honest_net_handler_vote_seen
      (now : LocalTime) (me src : Validator)
      (vote : VoteMessageT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src (MMsgVote vote) st = (outputs, st', sent) ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    active_participating (vote_message_slot vote) st = true ->
    vote_seen vote
      (mss_votes (get_slot_state (vote_message_slot vote) st')) = true.
  Proof.
    intros Hhandler Hmember Hvalid Hactive.
    unfold honest_net_handler in Hhandler.
    simpl in Hhandler.
    rewrite decidable.bool_decide_eq_true_2 in Hhandler
      by (repeat split; assumption).
    set (s := vote_message_slot vote) in *.
    set (slot_state0 := get_slot_state s st) in *.
    set
      (slot_state :=
         if vote_seen vote (mss_votes slot_state0)
         then slot_state0
         else record_vote vote slot_state0) in *.
    assert
      (Hseen_slot_state :
        vote_seen vote (mss_votes slot_state) = true).
    {
      unfold slot_state.
      destruct (vote_seen vote (mss_votes slot_state0)) eqn:Hseen.
      {
        exact Hseen.
      }
      {
        apply mcp_liveness_record_vote_seen.
      }
    }
    destruct (try_fast_metablock s (mss_votes slot_state))
      as [mb|] eqn:Hfast.
    {
      destruct
        (decidable.bool_decide
           (metablock_for_slot s mb = true /\
            valid_fast_metablock mb = true)) eqn:Hfast_valid.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals sign_commit_entries
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s mb slot_state)
          as [[slot_state_after outs] sent_fast] eqn:Hprocess.
        inversion Hhandler; subst; clear Hhandler.
        rewrite mcp_liveness_get_put_slot_state_eq.
        eapply
          mcp_liveness_process_fast_metablock_and_due_mvba_preserves_vote_seen.
        {
          exact Hprocess.
        }
        {
          exact Hseen_slot_state.
        }
      }
      {
        set (st0 := put_slot_state s slot_state st) in Hhandler.
        destruct
          (slot_phase_step
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock me now s st0)
          as [[outs st_after] sent_phase] eqn:Hphase.
        inversion Hhandler; subst; clear Hhandler.
        eapply mcp_liveness_slot_phase_step_preserves_vote_seen.
        {
          exact Hphase.
        }
        {
          subst st0.
          rewrite mcp_liveness_get_put_slot_state_eq.
          exact Hseen_slot_state.
        }
      }
    }
    {
      set (st0 := put_slot_state s slot_state st) in Hhandler.
      destruct
        (slot_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s st0)
        as [[outs st_after] sent_phase] eqn:Hphase.
      inversion Hhandler; subst; clear Hhandler.
      eapply mcp_liveness_slot_phase_step_preserves_vote_seen.
      {
        exact Hphase.
      }
      {
        subst st0.
        rewrite mcp_liveness_get_put_slot_state_eq.
        exact Hseen_slot_state.
      }
    }
  Qed.

  Lemma mcp_liveness_honest_net_handler_fallback_vote_seen
      (now : LocalTime) (me src : Validator)
      (vote : FallbackVoteMessageT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src (MMsgFallbackVote vote) st = (outputs, st', sent) ->
    validator_member validators (fallback_vote_voter vote) = true ->
    valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    active_participating (fallback_vote_slot vote) st = true ->
    fallback_vote_seen vote
      (mss_fallback_votes
         (get_slot_state (fallback_vote_slot vote) st')) = true.
  Proof.
    intros Hhandler Hmember Hvalid Hactive.
    unfold honest_net_handler in Hhandler.
    simpl in Hhandler.
    set (s := fallback_vote_slot vote) in *.
    set (slot_state0 := get_slot_state s st) in *.
    destruct
      (fallback_vote_seen vote (mss_fallback_votes slot_state0))
      eqn:Halready_seen.
    {
      rewrite decidable.bool_decide_eq_false_2 in Hhandler.
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Halready_seen.
      }
      {
        intros [_ [_ [_ Hnot_seen]]].
        discriminate.
      }
    }
    {
      rewrite decidable.bool_decide_eq_true_2 in Hhandler
        by (repeat split; assumption).
      set (slot_state := record_fallback_vote vote slot_state0) in *.
      assert
        (Hseen_slot_state :
          fallback_vote_seen vote
            (mss_fallback_votes slot_state) = true).
      {
        subst slot_state.
        apply mcp_liveness_record_fallback_vote_seen.
      }
      set (st0 := put_slot_state s slot_state st) in Hhandler.
      destruct
        (slot_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock me now s st0)
        as [[outs st_after] sent_phase] eqn:Hphase.
      inversion Hhandler; subst; clear Hhandler.
      eapply mcp_liveness_slot_phase_step_preserves_fallback_vote_seen.
      {
        exact Hphase.
      }
      {
        subst st0.
        rewrite mcp_liveness_get_put_slot_state_eq.
        exact Hseen_slot_state.
      }
    }
  Qed.

  Lemma mcp_liveness_honest_deliver_vote_packet_seen_if_active
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (vote : VoteMessageT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgVote vote ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    exists st_before st_after sent next_id next_id',
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_fallback_vote valid_mvba_input valid_mvba_certificate
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        (local_clock (tp_dst p) (te_time ev))
        (tp_dst p) (tp_src p) (tp_body p) st_before =
      (outputs, st_after, sent) /\
      @tag_packets_from McpTimedParamsT
        (te_time ev) next_id (tp_dst p) sent =
      (new_packets, next_id') /\
      (active_participating (vote_message_slot vote) st_before = true ->
       vote_seen vote
         (mss_votes (get_slot_state (vote_message_slot vote) st_after)) =
       true).
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver Hbody Hmember Hvalid.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev
         Hexec Hhonest_dst Hin Hdeliver)
      as [pre [post [net_before [net_after
        [st_before [st_after [sent [next_id [next_id'
          [_ [_ [_ [_ [_ [_ [Hhandler Htag]]]]]]]]]]]]]]]].
    exists st_before, st_after, sent, next_id, next_id'.
    repeat split.
    {
      exact Hhandler.
    }
    {
      exact Htag.
    }
    {
      intro Hactive.
      rewrite Hbody in Hhandler.
      eapply mcp_liveness_honest_net_handler_vote_seen.
      {
        exact Hhandler.
      }
      {
        exact Hmember.
      }
      {
        exact Hvalid.
      }
      {
        exact Hactive.
      }
    }
  Qed.

  Lemma mcp_liveness_honest_deliver_fallback_vote_packet_seen_if_active
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (vote : FallbackVoteMessageT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgFallbackVote vote ->
    validator_member validators (fallback_vote_voter vote) = true ->
    valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    exists st_before st_after sent next_id next_id',
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_fallback_vote valid_mvba_input valid_mvba_certificate
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        (local_clock (tp_dst p) (te_time ev))
        (tp_dst p) (tp_src p) (tp_body p) st_before =
      (outputs, st_after, sent) /\
      @tag_packets_from McpTimedParamsT
        (te_time ev) next_id (tp_dst p) sent =
      (new_packets, next_id') /\
      (active_participating (fallback_vote_slot vote) st_before = true ->
       fallback_vote_seen vote
         (mss_fallback_votes
            (get_slot_state (fallback_vote_slot vote) st_after)) =
       true).
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver Hbody Hmember Hvalid.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev
         Hexec Hhonest_dst Hin Hdeliver)
      as [pre [post [net_before [net_after
        [st_before [st_after [sent [next_id [next_id'
          [_ [_ [_ [_ [_ [_ [Hhandler Htag]]]]]]]]]]]]]]]].
    exists st_before, st_after, sent, next_id, next_id'.
    repeat split.
    {
      exact Hhandler.
    }
    {
      exact Htag.
    }
    {
      intro Hactive.
      rewrite Hbody in Hhandler.
      eapply mcp_liveness_honest_net_handler_fallback_vote_seen.
      {
        exact Hhandler.
      }
      {
        exact Hmember.
      }
      {
        exact Hvalid.
      }
      {
        exact Hactive.
      }
    }
  Qed.

  Lemma mcp_liveness_honest_net_handler_fast_block_commit_vote
      (now : LocalTime) (me src : Validator) (s : SlotT)
      (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src (MMsgFastBlock s mb) st = (outputs, st', sent) ->
    valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    active_participating s st = true ->
    mss_fast_block_sent (get_slot_state s st) = false ->
    mss_path_vote (get_slot_state s st) = PathVoteNone ->
    let vote :=
      mkCommitVoteRecord
        s me (metablock_entries mb)
        (sign_commit_entries me s (metablock_entries mb)) in
    commit_vote_seen vote
      (mss_commit_votes (get_slot_state s st')) = true /\
    forall dst,
      In dst validators ->
      In (dst, MMsgCommitVote vote) sent.
  Proof.
    intros Hhandler Hvalid Hslot Hactive Hnot_sent Hpath.
    unfold honest_net_handler in Hhandler.
    simpl in Hhandler.
    rewrite decidable.bool_decide_eq_true_2 in Hhandler
      by (repeat split; assumption).
    destruct
      (process_fast_metablock_and_due_mvba
         validators phase_gap recover_proposals sign_commit_entries
         valid_fast_metablock valid_mvba_input try_fallback_metablock
         me now s mb (get_slot_state s st))
      as [[slot_state_after outs] sent_fast] eqn:Hprocess.
    assert
      (Hprocess_commit :
        let vote :=
          mkCommitVoteRecord
            s me (metablock_entries mb)
            (sign_commit_entries me s (metablock_entries mb)) in
        commit_vote_seen vote
          (mss_commit_votes slot_state_after) = true /\
        forall dst,
          In dst validators ->
          In (dst, MMsgCommitVote vote) sent_fast).
    {
      eapply
        mcp_liveness_process_fast_metablock_and_due_mvba_records_own_commit_vote.
      {
        exact Hprocess.
      }
      {
        exact Hnot_sent.
      }
      {
        exact Hpath.
      }
    }
    inversion Hhandler; subst; clear Hhandler.
    destruct Hprocess_commit as [Hseen Hsent].
    split.
    {
      rewrite mcp_liveness_get_put_slot_state_eq.
      exact Hseen.
    }
    {
      exact Hsent.
    }
  Qed.

  Lemma mcp_liveness_honest_deliver_fast_block_commit_vote_if_active
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (s : SlotT) (mb : MetaBlockT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgFastBlock s mb ->
    valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    exists st_before st_after sent next_id next_id',
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_fallback_vote valid_mvba_input valid_mvba_certificate
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        (local_clock (tp_dst p) (te_time ev))
        (tp_dst p) (tp_src p) (tp_body p) st_before =
      (outputs, st_after, sent) /\
      @tag_packets_from McpTimedParamsT
        (te_time ev) next_id (tp_dst p) sent =
      (new_packets, next_id') /\
      (active_participating s st_before = true ->
       mss_fast_block_sent (get_slot_state s st_before) = false ->
       mss_path_vote (get_slot_state s st_before) = PathVoteNone ->
       let vote :=
         mkCommitVoteRecord
           s (tp_dst p) (metablock_entries mb)
           (sign_commit_entries
              (tp_dst p) s (metablock_entries mb)) in
       commit_vote_seen vote
         (mss_commit_votes (get_slot_state s st_after)) = true /\
       forall dst,
         In dst validators ->
         In (dst, MMsgCommitVote vote) sent).
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver Hbody Hvalid Hslot.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev
         Hexec Hhonest_dst Hin Hdeliver)
      as [_pre [_post [_net_before [_net_after
        [st_before [st_after [sent [next_id [next_id'
          [_ [_ [_ [_ [_ [_ [Hhandler Htag]]]]]]]]]]]]]]]].
    exists st_before, st_after, sent, next_id, next_id'.
    split.
    {
      exact Hhandler.
    }
    split.
    {
      exact Htag.
    }
    {
      intros Hactive Hnot_sent Hpath.
      rewrite Hbody in Hhandler.
      eapply mcp_liveness_honest_net_handler_fast_block_commit_vote;
        eauto.
    }
  Qed.

  Lemma mcp_liveness_honest_deliver_fast_block_commit_vote_packet_if_active
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (s : SlotT) (mb : MetaBlockT)
      (dst : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgFastBlock s mb ->
    valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    In dst validators ->
    exists receiver_st_before : McpLocalStateT,
      active_participating s receiver_st_before = true ->
      mss_fast_block_sent (get_slot_state s receiver_st_before) = false ->
      mss_path_vote (get_slot_state s receiver_st_before) = PathVoteNone ->
      exists p_commit,
        @sent_in_trace McpTimedParamsT p_commit tr /\
        In p_commit (@event_sent_packets McpTimedParamsT ev) /\
        tp_sender p_commit = tp_dst p /\
        tp_src p_commit = tp_dst p /\
        tp_dst p_commit = dst /\
        tp_body p_commit =
          MMsgCommitVote
            (mkCommitVoteRecord
               s (tp_dst p) (metablock_entries mb)
               (sign_commit_entries
                  (tp_dst p) s (metablock_entries mb))) /\
        tp_sent_at p_commit = te_time ev.
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver Hbody Hvalid Hslot Hdst.
    assert
      (Hcommit_delivery :
        exists st_before st_after sent next_id next_id',
          @honest_net_handler
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _ _ _ _ _
            validators phase_gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share recover_proposals fallback_decoded_root
            sign_entry sign_fallback_entry sign_fallback_slot
            sign_commit_entries valid_chunk_message valid_vote_message
            valid_fast_metablock valid_commit_vote
            valid_fast_commit_certificate
            valid_fallback_vote valid_mvba_input valid_mvba_certificate
            try_fast_metablock try_fast_commit_certificate
            try_fallback_metablock
            (local_clock (tp_dst p) (te_time ev))
            (tp_dst p) (tp_src p) (tp_body p) st_before =
          (outputs, st_after, sent) /\
          @tag_packets_from McpTimedParamsT
            (te_time ev) next_id (tp_dst p) sent =
          (new_packets, next_id') /\
          (active_participating s st_before = true ->
           mss_fast_block_sent (get_slot_state s st_before) = false ->
           mss_path_vote (get_slot_state s st_before) = PathVoteNone ->
           let vote :=
             mkCommitVoteRecord
               s (tp_dst p) (metablock_entries mb)
               (sign_commit_entries
                  (tp_dst p) s (metablock_entries mb)) in
           commit_vote_seen vote
             (mss_commit_votes (get_slot_state s st_after)) = true /\
           forall dst0,
             In dst0 validators ->
             In (dst0, MMsgCommitVote vote) sent)).
    {
      eapply mcp_liveness_honest_deliver_fast_block_commit_vote_if_active.
      {
        exact Hexec.
      }
      {
        exact Hhonest_dst.
      }
      {
        exact Hin.
      }
      {
        exact Hdeliver.
      }
      {
        exact Hbody.
      }
      {
        exact Hvalid.
      }
      {
        exact Hslot.
      }
    }
    destruct Hcommit_delivery
      as [receiver_st_before [receiver_st_after [sent
        [next_id [next_id' [Hhandler [Htag Hcommit_if_active]]]]]]].
    exists receiver_st_before.
    intros Hactive Hnot_sent Hpath.
    destruct (Hcommit_if_active Hactive Hnot_sent Hpath)
      as [_ Hsent_commit].
    set
      (commit_msg :=
        MMsgCommitVote
          (mkCommitVoteRecord
             s (tp_dst p) (metablock_entries mb)
             (sign_commit_entries
                (tp_dst p) s (metablock_entries mb)))).
    assert (Hsent : In (dst, commit_msg) sent).
    {
      subst commit_msg.
      apply Hsent_commit.
      exact Hdst.
    }
    destruct
      (@tag_packets_from_out McpTimedParamsT
         (te_time ev) next_id (tp_dst p) sent new_packets next_id'
         dst commit_msg Htag Hsent)
      as [p_commit [Hp_in [Hsrc [Hdst_packet [Hbody_commit Hsent_at]]]]].
    pose proof
      (@tag_packets_from_sender McpTimedParamsT
         (te_time ev) next_id (tp_dst p) sent new_packets next_id'
         p_commit Htag Hp_in)
      as Hsender.
    assert (Hp_event : In p_commit (@event_sent_packets McpTimedParamsT ev)).
    {
      unfold event_sent_packets.
      rewrite Hdeliver.
      simpl.
      exact Hp_in.
    }
    exists p_commit.
    repeat split.
    {
      unfold sent_in_trace.
      exists ev.
      split.
      {
        exact Hin.
      }
      {
        exact Hp_event.
      }
    }
    {
      exact Hp_event.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      subst commit_msg.
      exact Hbody_commit.
    }
    {
      exact Hsent_at.
    }
  Qed.

  Lemma mcp_liveness_honest_net_handler_commit_vote_seen
      (now : LocalTime) (me src : Validator)
      (vote : CommitVoteRecordT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src (MMsgCommitVote vote) st = (outputs, st', sent) ->
    validator_member validators (commit_vote_voter vote) = true ->
    valid_commit_vote (commit_vote_voter vote) vote = true ->
    active_participating (commit_vote_slot vote) st = true ->
    commit_vote_seen vote
      (mss_commit_votes (get_slot_state (commit_vote_slot vote) st)) =
    false ->
    commit_vote_seen vote
      (mss_commit_votes (get_slot_state (commit_vote_slot vote) st')) =
    true.
  Proof.
    intros Hhandler Hmember Hvalid Hactive Hnot_seen.
    unfold honest_net_handler in Hhandler.
    simpl in Hhandler.
    rewrite decidable.bool_decide_eq_true_2 in Hhandler
      by (repeat split; assumption).
    set (s := commit_vote_slot vote) in *.
    set (slot_state0 := get_slot_state s st) in *.
    set (slot_state := record_commit_vote vote slot_state0) in *.
    assert
      (Hseen_slot_state :
        commit_vote_seen vote (mss_commit_votes slot_state) = true).
    {
      subst slot_state.
      apply mcp_liveness_record_commit_vote_seen.
    }
    destruct
      (try_fast_commit_certificate
         s (commit_vote_entries vote) (mss_commit_votes slot_state))
      as [cert|] eqn:Hcert.
    {
      destruct
        (decidable.bool_decide
           (valid_fast_commit_certificate
              s (commit_vote_entries vote) cert = true))
        eqn:Hcert_valid.
      {
        set
          (entries := commit_vote_entries vote) in *.
        set
          (mb :=
             mkMetaBlock
               s
               (List.map
                  (fun entry =>
                     (entry_proposer entry, EvidenceFastQC entry []))
                  entries)
               None) in *.
        set (st_with_vote := put_slot_state s slot_state st) in Hhandler.
        destruct
          (emit_commit_outputs recover_proposals s mb st_with_vote)
          as [commit_outputs st_after_outputs] eqn:Hemit.
        inversion Hhandler; subst; clear Hhandler.
        eapply
          mcp_liveness_update_slot_state_mark_finalized_preserves_commit_vote_seen.
        unfold get_slot_state.
        simpl.
        rewrite mcp_liveness_lookup_slot_state_upsert_eq.
        exact Hseen_slot_state.
      }
      {
        set (st_with_vote := put_slot_state s slot_state st) in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        subst st_with_vote.
        rewrite mcp_liveness_get_put_slot_state_eq.
        exact Hseen_slot_state.
      }
    }
    {
      inversion Hhandler; subst; clear Hhandler.
      rewrite mcp_liveness_get_put_slot_state_eq.
      exact Hseen_slot_state.
    }
  Qed.

  Lemma mcp_liveness_honest_deliver_commit_vote_packet_seen_if_active
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (vote : CommitVoteRecordT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgCommitVote vote ->
    validator_member validators (commit_vote_voter vote) = true ->
    valid_commit_vote (commit_vote_voter vote) vote = true ->
    exists st_before st_after sent next_id next_id',
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_fallback_vote valid_mvba_input valid_mvba_certificate
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        (local_clock (tp_dst p) (te_time ev))
        (tp_dst p) (tp_src p) (tp_body p) st_before =
      (outputs, st_after, sent) /\
      @tag_packets_from McpTimedParamsT
        (te_time ev) next_id (tp_dst p) sent =
      (new_packets, next_id') /\
      (active_participating (commit_vote_slot vote) st_before = true ->
       commit_vote_seen vote
         (mss_commit_votes
            (get_slot_state (commit_vote_slot vote) st_before)) = false ->
       commit_vote_seen vote
         (mss_commit_votes
            (get_slot_state (commit_vote_slot vote) st_after)) = true).
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver Hbody Hmember Hvalid.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev
         Hexec Hhonest_dst Hin Hdeliver)
      as [_pre [_post [_net_before [_net_after
        [st_before [st_after [sent [next_id [next_id'
          [_ [_ [_ [_ [_ [_ [Hhandler Htag]]]]]]]]]]]]]]]].
    exists st_before, st_after, sent, next_id, next_id'.
    repeat split.
    {
      exact Hhandler.
    }
    {
      exact Htag.
    }
    {
      intros Hactive Hnot_seen.
      rewrite Hbody in Hhandler.
      eapply mcp_liveness_honest_net_handler_commit_vote_seen.
      {
        exact Hhandler.
      }
      {
        exact Hmember.
      }
      {
        exact Hvalid.
      }
      {
        exact Hactive.
      }
      {
        exact Hnot_seen.
      }
    }
  Qed.

  Lemma mcp_liveness_partition_due_proposals_sends_due_proposal
      (me : Validator) (now : LocalTime) (st : McpLocalStateT)
      (pending : list ProposalT)
      (remaining : list ProposalT) (sent : list (Validator * McpMessageT))
      (proposal : ProposalT) (msg : Validator * McpMessageT) :
    partition_due_proposals
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root
      me now st pending = (remaining, sent) ->
    In proposal pending ->
    slot_resolved (proposal_slot proposal) st = false ->
    own_slot_proposal me proposal = true ->
    active_participating (proposal_slot proposal) st = true ->
    slot_start network_delta (proposal_slot proposal) <= now ->
    In msg
      (dissemination_messages
         validators proposal_root proposal_chunk proposal_merkle_proof
         sign_proposal_root proposal) ->
    In msg sent.
  Proof.
    revert remaining sent proposal msg.
    induction pending as [|head rest IH];
      intros remaining sent proposal msg Hpartition Hin Hresolved
        Hown Hactive Hstart Hmsg; simpl in Hin.
    {
      contradiction.
    }
    simpl in Hpartition.
    destruct
      (partition_due_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now st rest) as [remaining_rest sent_rest] eqn:Hrest.
    destruct Hin as [Heq | Hin].
    {
      subst head.
      rewrite decidable.bool_decide_eq_false_2 in Hpartition by congruence.
      rewrite decidable.bool_decide_eq_true_2 in Hpartition
        by (repeat split; assumption).
      inversion Hpartition; subst; clear Hpartition.
      apply in_or_app.
      left.
      exact Hmsg.
    }
    destruct
      (decidable.bool_decide
         (slot_resolved (proposal_slot head) st = true)).
    {
      inversion Hpartition; subst; clear Hpartition.
      eapply IH; eauto.
    }
    destruct
      (decidable.bool_decide
         (own_slot_proposal me head = true /\
          active_participating (proposal_slot head) st = true /\
          slot_start network_delta (proposal_slot head) <= now)).
    {
      inversion Hpartition; subst; clear Hpartition.
      apply in_or_app.
      right.
      eapply IH; eauto.
    }
    {
      inversion Hpartition; subst; clear Hpartition.
      eapply IH; eauto.
    }
  Qed.

  Theorem mcp_slot_start_timer_event_sends_due_pending_proposal
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerSlotStart s) ev ->
    exists st_before outputs st_after sent timer_commands new_packets,
      te_kind ev =
        @TimedEventTimer McpTimedParamsT
          v (MTimerSlotStart s) outputs new_packets timer_commands /\
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        _ validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input try_fallback_metablock
        (local_clock v (te_time ev)) v (MTimerSlotStart s) st_before =
        (outputs, st_after, sent, timer_commands) /\
      forall proposal msg,
        In proposal (mls_pending_proposals st_before) ->
        slot_resolved (proposal_slot proposal) st_before = false ->
        own_slot_proposal v proposal = true ->
        active_participating (proposal_slot proposal) st_before = true ->
        slot_start network_delta (proposal_slot proposal) <=
          local_clock v (te_time ev) ->
        In msg
          (dissemination_messages
             validators proposal_root proposal_chunk proposal_merkle_proof
             sign_proposal_root proposal) ->
        In msg sent.
  Proof.
    intros Hexec Hhonest Hin Htimer.
    destruct
      (@mcp_honest_timer_event_runs_honest_handler
         tr net v (MTimerSlotStart s) ev
         Hexec Hhonest Hin Htimer)
      as [st_before [outputs [st_after [sent [timer_commands
        [new_packets [Hkind Hhandler]]]]]]].
    exists st_before, outputs, st_after, sent, timer_commands, new_packets.
    split.
    {
      exact Hkind.
    }
    split.
    {
      exact Hhandler.
    }
    intros proposal msg Hpending Hresolved Hown Hactive Hstart Hmsg.
    unfold honest_timer_handler in Hhandler.
    unfold slot_phase_timer_step in Hhandler.
    unfold slot_start_timer_step in Hhandler.
    destruct
      (partition_due_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         v (local_clock v (te_time ev)) st_before
         (mls_pending_proposals st_before))
      as [remaining sent_proposals] eqn:Hpartition.
    inversion Hhandler; subst; clear Hhandler.
    eapply mcp_liveness_partition_due_proposals_sends_due_proposal; eauto.
  Qed.

  Theorem mcp_vote_timer_event_sends_vote
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerVote s) ev ->
    exists st_before outputs st_after sent timer_commands new_packets,
      te_kind ev =
        @TimedEventTimer McpTimedParamsT
          v (MTimerVote s) outputs new_packets timer_commands /\
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        _ validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input try_fallback_metablock
        (local_clock v (te_time ev)) v (MTimerVote s) st_before =
        (outputs, st_after, sent, timer_commands) /\
      forall msg,
        active_participating s st_before = true ->
        slot_deadline s <= local_clock v (te_time ev) ->
        mss_own_vote_sent (get_slot_state s st_before) = false ->
        In msg
          (broadcast validators
             (MMsgVote
                (vote_message_for decrypt_share sign_entry
                   v s (get_slot_state s st_before)))) ->
        In msg sent.
  Proof.
    intros Hexec Hhonest Hin Htimer.
    destruct
      (@mcp_honest_timer_event_runs_honest_handler
         tr net v (MTimerVote s) ev
         Hexec Hhonest Hin Htimer)
      as [st_before [outputs [st_after [sent [timer_commands
        [new_packets [Hkind Hhandler]]]]]]].
    exists st_before, outputs, st_after, sent, timer_commands, new_packets.
    split.
    {
      exact Hkind.
    }
    split.
    {
      exact Hhandler.
    }
    intros msg Hactive Hdeadline Hnot_voted Hmsg.
    unfold honest_timer_handler in Hhandler.
    unfold slot_phase_timer_step in Hhandler.
    unfold slot_phase_step in Hhandler.
    rewrite Hactive in Hhandler.
    destruct
      (slot_vote_phase_step
         validators decrypt_share sign_entry
         v (local_clock v (te_time ev)) s
         (get_slot_state s st_before))
      as [slot_state1 sent_vote] eqn:Hvote_step.
    destruct
      (slot_fallback_phase_step
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry sign_fallback_slot
         v (local_clock v (te_time ev)) s slot_state1)
      as [slot_state2 sent_fallback] eqn:Hfallback_step.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock
         (local_clock v (te_time ev)) s slot_state2)
      as [slot_state3 outs_mvba] eqn:Hmvba_step.
    unfold slot_vote_phase_step in Hvote_step.
    rewrite decidable.bool_decide_eq_true_2 in Hvote_step
      by (split; assumption).
    inversion Hvote_step; subst; clear Hvote_step.
    inversion Hhandler; subst; clear Hhandler.
    apply in_or_app.
    left.
    exact Hmsg.
  Qed.

  Theorem mcp_vote_timer_event_sends_vote_packet
      (tr : list McpEventT) (net : McpNetworkT)
      (v dst : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerVote s) ev ->
    In dst validators ->
    exists st_before : McpLocalStateT,
      active_participating s st_before = true ->
      slot_deadline s <= local_clock v (te_time ev) ->
      mss_own_vote_sent (get_slot_state s st_before) = false ->
      exists p,
        @sent_in_trace McpTimedParamsT p tr /\
        In p (@event_sent_packets McpTimedParamsT ev) /\
        tp_sender p = v /\
        tp_src p = v /\
        tp_dst p = dst /\
        tp_body p =
          MMsgVote
            (vote_message_for decrypt_share sign_entry
               v s (get_slot_state s st_before)) /\
        tp_sent_at p = te_time ev.
  Proof.
    intros Hexec Hhonest Hin Htimer Hdst.
    destruct
      (@mcp_honest_timer_event_runs_honest_handler_with_packet_tags
         tr net v (MTimerVote s) ev
         Hexec Hhonest Hin Htimer)
      as [st_before Hpacket_tags].
    destruct Hpacket_tags as [outputs Hpacket_tags].
    destruct Hpacket_tags as [st_after Hpacket_tags].
    destruct Hpacket_tags as [sent Hpacket_tags].
    destruct Hpacket_tags as [timer_commands Hpacket_tags].
    destruct Hpacket_tags as [new_packets Hpacket_tags].
    destruct Hpacket_tags as [next_id Hpacket_tags].
    destruct Hpacket_tags as [next_id_after [Hkind [Hhandler Htag]]].
    exists st_before.
    intros Hactive Hdeadline Hnot_voted.
    set
      (vote_msg :=
        MMsgVote
          (vote_message_for decrypt_share sign_entry
             v s (get_slot_state s st_before))).
    assert (Hbroadcast : In (dst, vote_msg) (broadcast validators vote_msg)).
    {
      unfold broadcast.
      apply in_map_iff.
      exists dst.
      split.
      {
        reflexivity.
      }
      {
        exact Hdst.
      }
    }
    assert (Hsent : In (dst, vote_msg) sent).
    {
      unfold honest_timer_handler in Hhandler.
      unfold slot_phase_timer_step in Hhandler.
      unfold slot_phase_step in Hhandler.
      rewrite Hactive in Hhandler.
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry
           v (local_clock v (te_time ev)) s
           (get_slot_state s st_before))
        as [slot_state1 sent_vote] eqn:Hvote_step.
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           v (local_clock v (te_time ev)) s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback_step.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           (local_clock v (te_time ev)) s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba_step.
      unfold slot_vote_phase_step in Hvote_step.
      rewrite decidable.bool_decide_eq_true_2 in Hvote_step
        by (split; assumption).
      inversion Hvote_step; subst; clear Hvote_step.
      inversion Hhandler; subst; clear Hhandler.
      apply in_or_app.
      left.
      exact Hbroadcast.
    }
    destruct
      (@tag_packets_from_out McpTimedParamsT
         (te_time ev) next_id v sent new_packets next_id_after
         dst vote_msg Htag Hsent)
      as [p [Hp_in [Hsrc [Hdst_packet [Hbody Hsent_at]]]]].
    pose proof
      (@tag_packets_from_sender McpTimedParamsT
         (te_time ev) next_id v sent new_packets next_id_after p
         Htag Hp_in)
      as Hsender.
    assert (Hp_event : In p (@event_sent_packets McpTimedParamsT ev)).
    {
      unfold event_sent_packets.
      rewrite Hkind.
      simpl.
      exact Hp_in.
    }
    exists p.
    repeat split.
    {
      unfold sent_in_trace.
      exists ev.
      split.
      {
        exact Hin.
      }
      {
        exact Hp_event.
      }
    }
    {
      exact Hp_event.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      unfold vote_msg in Hbody.
      exact Hbody.
    }
    {
      exact Hsent_at.
    }
  Qed.

  Theorem mcp_vote_timer_step_sends_vote_packet
      (net_before net_after : McpNetworkT)
      (v dst : Validator) (s : SlotT) (ev : McpEventT)
      (st_before : McpLocalStateT) :
    @honest_node Validator node_is_honest v ->
    @timed_step McpTimedParamsT net_before net_after ev ->
    tn_state net_before v = McpHonestState st_before ->
    @event_timer McpTimedParamsT v (MTimerVote s) ev ->
    In dst validators ->
    active_participating s st_before = true ->
    slot_deadline s <= local_clock v (te_time ev) ->
    mss_own_vote_sent (get_slot_state s st_before) = false ->
    exists p,
      In p (@event_sent_packets McpTimedParamsT ev) /\
      tp_sender p = v /\
      tp_src p = v /\
      tp_dst p = dst /\
      tp_body p =
        MMsgVote
          (vote_message_for decrypt_share sign_entry
             v s (get_slot_state s st_before)) /\
      tp_sent_at p = te_time ev.
  Proof using All.
    intros Hhonest Hstep Hstate Htimer Hdst Hactive Hdeadline Hnot_voted.
    destruct
      (mcp_honest_timer_step_event_runs_honest_handler_with_packet_tags
         (net_before:=net_before) (net_after:=net_after)
         (v:=v) (ev:=ev) (st_before:=st_before)
         (MTimerVote s) Hhonest Hstep Hstate Htimer)
      as [outputs [st_after [sent [timer_commands [new_packets
        [next_id' [Hkind [Hhandler [Htag _Hstate_after]]]]]]]]].
    set
      (vote_msg :=
        MMsgVote
          (vote_message_for decrypt_share sign_entry
             v s (get_slot_state s st_before))).
    assert (Hbroadcast : In (dst, vote_msg) (broadcast validators vote_msg)).
    {
      unfold broadcast.
      apply in_map_iff.
      exists dst.
      split.
      {
        reflexivity.
      }
      {
        exact Hdst.
      }
    }
    assert (Hsent : In (dst, vote_msg) sent).
    {
      unfold honest_timer_handler in Hhandler.
      unfold slot_phase_timer_step in Hhandler.
      unfold slot_phase_step in Hhandler.
      rewrite Hactive in Hhandler.
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry
           v (local_clock v (te_time ev)) s
           (get_slot_state s st_before))
        as [slot_state1 sent_vote] eqn:Hvote_step.
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           v (local_clock v (te_time ev)) s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback_step.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           (local_clock v (te_time ev)) s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba_step.
      unfold slot_vote_phase_step in Hvote_step.
      rewrite decidable.bool_decide_eq_true_2 in Hvote_step
        by (split; assumption).
      inversion Hvote_step; subst; clear Hvote_step.
      inversion Hhandler; subst; clear Hhandler.
      apply in_or_app.
      left.
      exact Hbroadcast.
    }
    destruct
      (@tag_packets_from_out McpTimedParamsT
         (te_time ev) (tn_next_id net_before) v sent new_packets next_id'
         dst vote_msg Htag Hsent)
      as [p [Hp_in [Hsrc [Hdst_packet [Hbody Hsent_at]]]]].
    pose proof
      (@tag_packets_from_sender McpTimedParamsT
         (te_time ev) (tn_next_id net_before) v sent new_packets next_id'
         p Htag Hp_in)
      as Hsender.
    exists p.
    repeat split.
    {
      unfold event_sent_packets.
      rewrite Hkind.
      simpl.
      exact Hp_in.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      unfold vote_msg in Hbody.
      exact Hbody.
    }
    {
      exact Hsent_at.
    }
  Qed.

  Theorem mcp_fallback_timer_event_sends_fallback_vote
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerFallback s) ev ->
    exists st_before outputs st_after sent timer_commands new_packets
           slot_state_after_vote sent_vote,
      te_kind ev =
        @TimedEventTimer McpTimedParamsT
          v (MTimerFallback s) outputs new_packets timer_commands /\
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        _ validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input try_fallback_metablock
        (local_clock v (te_time ev)) v (MTimerFallback s) st_before =
        (outputs, st_after, sent, timer_commands) /\
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      forall fallback_vote sent_chunks msg,
        @fallback_vote_and_messages_for
          Validator Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          sign_fallback_entry sign_fallback_slot
          v s slot_state_after_vote =
          (fallback_vote, sent_chunks) ->
        active_participating s st_before = true ->
        slot_deadline s + phase_gap <= local_clock v (te_time ev) ->
        mss_path_vote slot_state_after_vote = PathVoteNone ->
        vote_quorum_reached validators (mss_votes slot_state_after_vote) =
          true ->
        In msg
          (broadcast validators
             (MMsgFallbackVote fallback_vote)) ->
        In msg sent.
  Proof.
    intros Hexec Hhonest Hin Htimer.
    destruct
      (@mcp_honest_timer_event_runs_honest_handler
         tr net v (MTimerFallback s) ev
         Hexec Hhonest Hin Htimer)
      as [st_before [outputs [st_after [sent [timer_commands
        [new_packets [Hkind Hhandler]]]]]]].
    remember
      (@slot_vote_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators decrypt_share sign_entry
         v (local_clock v (te_time ev)) s
         (get_slot_state s st_before))
      as vote_step eqn:Hvote_step.
    destruct vote_step as [slot_state_after_vote sent_vote].
    symmetry in Hvote_step.
    exists st_before, outputs, st_after, sent, timer_commands, new_packets.
    exists slot_state_after_vote, sent_vote.
    repeat split.
    {
      exact Hkind.
    }
    {
      exact Hhandler.
    }
    {
      exact Hvote_step.
    }
    {
      intros fallback_vote sent_chunks msg Hfallback_vote
        Hactive Hdeadline Hpath Hquorum Hmsg.
      unfold honest_timer_handler in Hhandler.
      unfold slot_phase_timer_step in Hhandler.
      unfold slot_phase_step in Hhandler.
      rewrite Hactive in Hhandler.
      rewrite Hvote_step in Hhandler.
      destruct
        (@slot_fallback_phase_step
           Validator Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           v (local_clock v (te_time ev)) s slot_state_after_vote)
        as [slot_state_after_fallback sent_fallback] eqn:Hfallback_step.
      destruct
        (@slot_mvba_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig _
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           (local_clock v (te_time ev)) s slot_state_after_fallback)
        as [slot_state_after_mvba outs_mvba] eqn:Hmvba_step.
      unfold slot_fallback_phase_step in Hfallback_step.
      rewrite decidable.bool_decide_eq_true_2 in Hfallback_step.
      {
        destruct
          (@fallback_vote_and_messages_for
             Validator Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators fallback_reencoded_chunk
             fallback_reencoded_merkle_proof fallback_decoded_root
             sign_fallback_entry sign_fallback_slot
             v s slot_state_after_vote)
          as [fallback_vote' sent_chunks'] eqn:Hfallback_vote'.
        inversion Hfallback_vote; subst; clear Hfallback_vote.
        inversion Hfallback_step; subst; clear Hfallback_step.
        inversion Hhandler; subst; clear Hhandler.
        apply in_or_app.
        right.
        apply in_or_app.
        right.
        exact Hmsg.
      }
      {
        repeat split; assumption.
      }
    }
  Qed.

  Theorem mcp_fallback_timer_event_sends_fallback_vote_packet
      (tr : list McpEventT) (net : McpNetworkT)
      (v dst : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerFallback s) ev ->
    In dst validators ->
    exists st_before slot_state_after_vote sent_vote,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      forall fallback_vote sent_chunks,
        @fallback_vote_and_messages_for
          Validator Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          sign_fallback_entry sign_fallback_slot
          v s slot_state_after_vote =
          (fallback_vote, sent_chunks) ->
        @active_participating
          Validator Payload Root Chunk MerkleProof Share Sig _
          s st_before = true ->
        slot_deadline s + phase_gap <= local_clock v (te_time ev) ->
        mss_path_vote slot_state_after_vote = PathVoteNone ->
        vote_quorum_reached validators (mss_votes slot_state_after_vote) =
          true ->
        exists p,
          @sent_in_trace McpTimedParamsT p tr /\
          In p (@event_sent_packets McpTimedParamsT ev) /\
          tp_sender p = v /\
          tp_src p = v /\
          tp_dst p = dst /\
          tp_body p = MMsgFallbackVote fallback_vote /\
          tp_sent_at p = te_time ev.
  Proof.
    intros Hexec Hhonest Hin Htimer Hdst.
    destruct
      (@mcp_honest_timer_event_runs_honest_handler_with_packet_tags
         tr net v (MTimerFallback s) ev
         Hexec Hhonest Hin Htimer)
      as [st_before Hpacket_tags].
    destruct Hpacket_tags as [outputs Hpacket_tags].
    destruct Hpacket_tags as [st_after Hpacket_tags].
    destruct Hpacket_tags as [sent Hpacket_tags].
    destruct Hpacket_tags as [timer_commands Hpacket_tags].
    destruct Hpacket_tags as [new_packets Hpacket_tags].
    destruct Hpacket_tags as [next_id Hpacket_tags].
    destruct Hpacket_tags as [next_id_after [Hkind [Hhandler Htag]]].
    remember
      (@slot_vote_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators decrypt_share sign_entry
         v (local_clock v (te_time ev)) s
         (get_slot_state s st_before))
      as vote_step eqn:Hvote_step.
    destruct vote_step as [slot_state_after_vote sent_vote].
    symmetry in Hvote_step.
    exists st_before, slot_state_after_vote, sent_vote.
    split.
    {
      exact Hvote_step.
    }
    intros fallback_vote sent_chunks Hfallback_vote
      Hactive Hdeadline Hpath Hquorum.
    set (fallback_msg := MMsgFallbackVote fallback_vote).
    assert
      (Hbroadcast :
        In (dst, fallback_msg) (broadcast validators fallback_msg)).
    {
      apply mcp_liveness_broadcast_in.
      exact Hdst.
    }
    assert (Hsent : In (dst, fallback_msg) sent).
    {
      unfold honest_timer_handler in Hhandler.
      unfold slot_phase_timer_step in Hhandler.
      unfold slot_phase_step in Hhandler.
      rewrite Hactive in Hhandler.
      rewrite Hvote_step in Hhandler.
      destruct
        (@slot_fallback_phase_step
           Validator Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           v (local_clock v (te_time ev)) s slot_state_after_vote)
        as [slot_state_after_fallback sent_fallback] eqn:Hfallback_step.
      destruct
        (@slot_mvba_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig _
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           (local_clock v (te_time ev)) s slot_state_after_fallback)
        as [slot_state_after_mvba outs_mvba] eqn:Hmvba_step.
      unfold slot_fallback_phase_step in Hfallback_step.
      rewrite decidable.bool_decide_eq_true_2 in Hfallback_step.
      {
        destruct
          (@fallback_vote_and_messages_for
             Validator Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators fallback_reencoded_chunk
             fallback_reencoded_merkle_proof fallback_decoded_root
             sign_fallback_entry sign_fallback_slot
             v s slot_state_after_vote)
          as [fallback_vote' sent_chunks'] eqn:Hfallback_vote'.
        inversion Hfallback_vote; subst; clear Hfallback_vote.
        inversion Hfallback_step; subst; clear Hfallback_step.
        inversion Hhandler; subst; clear Hhandler.
        apply in_or_app.
        right.
        apply in_or_app.
        right.
        exact Hbroadcast.
      }
      {
        repeat split; assumption.
      }
    }
    destruct
      (@tag_packets_from_out McpTimedParamsT
         (te_time ev) next_id v sent new_packets next_id_after
         dst fallback_msg Htag Hsent)
      as [p [Hp_in [Hsrc [Hdst_packet [Hbody Hsent_at]]]]].
    pose proof
      (@tag_packets_from_sender McpTimedParamsT
         (te_time ev) next_id v sent new_packets next_id_after p
         Htag Hp_in)
      as Hsender.
    assert (Hp_event : In p (@event_sent_packets McpTimedParamsT ev)).
    {
      unfold event_sent_packets.
      rewrite Hkind.
      simpl.
      exact Hp_in.
    }
    exists p.
    repeat split.
    {
      unfold sent_in_trace.
      exists ev.
      split.
      {
        exact Hin.
      }
      {
        exact Hp_event.
      }
    }
    {
      exact Hp_event.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      unfold fallback_msg in Hbody.
      exact Hbody.
    }
    {
      exact Hsent_at.
    }
  Qed.

  Variable slot_at : nat -> SlotT.

  Lemma mcp_liveness_public_prefix_resolved_in_final_state
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    tn_state net v = McpHonestState st ->
    forall slot_no,
      1 <= slot_no ->
      slot_no < slot_number s ->
      slot_number_resolved
        slot_no (mls_completed_slots st) (mls_skipped_slots st) = true.
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hstate slot_no
      Hslot_positive Hslot_lt.
    eapply mcp_liveness_resolved_by_network_time_reflected_in_state.
    {
      exact Hexec.
    }
    {
      exact Hhonest.
    }
    {
      exact Hstate.
    }
    {
      exact Hslot_positive.
    }
    {
      eapply mcp_slot_resolved_by_time_monotone.
      {
        exact (mcp_liveness_trace_reaches_deadline Henv Hin Helig).
      }
      {
        eapply mcp_liveness_conductor_resolves_prefix.
        {
          exact Henv.
        }
        {
          exact Hin.
        }
        {
          exact Helig.
        }
        {
          exact Hhonest.
        }
        {
          lia.
        }
        {
          exact Hslot_lt.
        }
      }
    }
  Qed.

  Lemma mcp_liveness_public_prefix_resolved_cons_in_final_state
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    tn_state net v = McpHonestState st ->
    forall slot_no,
      1 <= slot_no ->
      slot_no < slot_number s ->
      slot_number_resolved
        slot_no
        (slot_number s :: mls_completed_slots st)
        (mls_skipped_slots st) = true.
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hstate slot_no
      Hslot_positive Hslot_lt.
    pose proof
      (mcp_liveness_public_prefix_resolved_in_final_state
         Hexec Henv Hin Helig Hhonest Hstate
         Hslot_positive Hslot_lt) as Hresolved.
    unfold slot_number_resolved in Hresolved |- *.
    apply Bool.orb_true_iff in Hresolved.
    apply Bool.orb_true_iff.
    destruct Hresolved as [Hcompleted | Hskipped].
    {
      left.
      unfold slot_number_completed in Hcompleted |- *.
      simpl.
      apply Bool.orb_true_iff.
      right.
      exact Hcompleted.
    }
    {
      right.
      exact Hskipped.
    }
  Qed.

  Lemma mcp_liveness_scheduled_same_number_eq
      (s opened : SlotT) :
    mcp_slot_in_schedule slot_at s ->
    mcp_slot_in_schedule slot_at opened ->
    slot_number opened = slot_number s ->
    opened = s.
  Proof.
    unfold mcp_slot_in_schedule, slot_in_schedule.
    intros [_ Hs] [_ Hopened] Hnum.
    rewrite <- Hopened.
    rewrite Hnum.
    exact Hs.
  Qed.

  Lemma mcp_liveness_opened_by_network_time_reflected_in_state_exact
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    tn_state net v = McpHonestState st ->
    mcp_slot_opened_by_time tr (tn_time net) v s ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    slot_opened s st = true.
  Proof using Type.
    intros Hexec Hhonest Hstate Hopened_by_time Hopened_schedule.
    pose proof (Hopened_schedule s Hopened_by_time) as Hs_scheduled.
    destruct Hopened_by_time as [ev [Hin [_Htime Hout]]].
    destruct
      (@timed_step_star_event_step McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev Hexec Hin)
      as [pre [post [net_before [net_after
           [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=initial_mcp_local_state) v Hprefix Hinit_state)
      as [st_before Hstate_before].
    change (@event_outputs McpTimedParamsT v (MOutputOpened s) ev) in Hout.
    destruct
      (mcp_timed_step_opened_output_matches_post_state
         (net:=net_before) (net':=net_after) (ev:=ev)
         v (st:=st_before) s Hstep Hstate_before Hout)
      as [st_after [Hstate_after Hopened_after_number]].
    pose proof
      (mcp_timed_step_star_opened_slots_preserved_for_node
         (net:=net_after) (net':=net) (tr:=post)
         v (st:=st_after) (st':=st)
         Hsuffix Hstate_after Hstate)
      as Hpreserved.
    pose proof
      (Hpreserved (slot_number s) Hopened_after_number)
      as Hopened_final_number.
    unfold slot_number_opened in Hopened_final_number.
    apply List.existsb_exists in Hopened_final_number.
    destruct Hopened_final_number as [opened [Hin_opened Hopened_number]].
    apply decidable.bool_decide_eq_true_1 in Hopened_number.
    destruct
      (mcp_timed_step_star_exact_opened_slots_source_for_node
         (net:=@timed_init_network McpTimedParamsT) (net':=net)
         (tr:=tr) (st:=initial_mcp_local_state) (st':=st)
         v Hexec Hinit_state Hstate opened Hin_opened)
      as [Hin_initial | [ev_opened [Hin_opened_event Hout_opened_event]]].
    {
      simpl in Hin_initial.
      contradiction.
    }
    assert
      (Hopened_by_time_opened :
        mcp_slot_opened_by_time tr (tn_time net) v opened).
    {
      exists ev_opened.
      split.
      {
        exact Hin_opened_event.
      }
      split.
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             McpTimedParamsT
             (@timed_init_network McpTimedParamsT) net tr ev_opened
             Hexec Hin_opened_event) as [_ Hupper].
        exact Hupper.
      }
      {
        change (mcp_event_outputs v (MOutputOpened opened) ev_opened).
        exact Hout_opened_event.
      }
    }
    pose proof
      (Hopened_schedule opened Hopened_by_time_opened)
      as Hopened_scheduled.
    assert (Heq_opened : opened = s).
    {
      eapply mcp_liveness_scheduled_same_number_eq.
      {
        exact Hs_scheduled.
      }
      {
        exact Hopened_scheduled.
      }
      {
        exact Hopened_number.
      }
    }
    subst opened.
    unfold slot_opened.
    apply List.existsb_exists.
    exists s.
    split.
    {
      exact Hin_opened.
    }
    {
      apply decidable.bool_decide_eq_true_2.
      reflexivity.
    }
  Qed.

  Lemma mcp_liveness_active_participating_opened_by_network_time_from_scheduled_openings
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    tn_state net v = McpHonestState st ->
    active_participating s st = true ->
    mcp_slot_in_schedule slot_at s ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    mcp_slot_opened_by_time tr (tn_time net) v s.
  Proof.
    intros Hexec Hhonest Hstate Hactive Hscheduled Hopened_schedule.
    destruct
      (@mcp_liveness_active_participating_slot_number_opened_by_network_time
         tr net v s st Hexec Hhonest Hstate Hactive)
      as [opened [Hopened_number Hopened_by_time]].
    assert (Hopened_scheduled : mcp_slot_in_schedule slot_at opened).
    {
      apply Hopened_schedule.
      exact Hopened_by_time.
    }
    assert (Heq : opened = s).
    {
      eapply mcp_liveness_scheduled_same_number_eq.
      {
        exact Hscheduled.
      }
      {
        exact Hopened_scheduled.
      }
      {
        exact Hopened_number.
      }
    }
    subst opened.
    exact Hopened_by_time.
  Qed.

  Lemma mcp_liveness_active_watched_slot_opened_by_network_time
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest v ->
    tn_state net v = McpHonestState st ->
    In s watched_slots ->
    active_participating s st = true ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    mcp_slot_opened_by_time tr (tn_time net) v s.
  Proof.
    intros Hexec Henv Hhonest Hstate Hin Hactive Hopened_schedule.
    eapply
      mcp_liveness_active_participating_opened_by_network_time_from_scheduled_openings.
    {
      exact Hexec.
    }
    {
      exact Hhonest.
    }
    {
      exact Hstate.
    }
    {
      exact Hactive.
    }
    {
      exact (mcp_liveness_watched_slots_scheduled Henv s Hin).
    }
    {
      exact Hopened_schedule.
    }
  Qed.

  Lemma mcp_liveness_due_proposal_not_completed_by_network_time
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (st : McpLocalStateT) (now : LocalTime)
      (proposal : ProposalT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    tn_state net v = McpHonestState st ->
    mcp_pending_proposal_due_for_dissemination
      network_delta v now st proposal = true ->
    ~ mcp_slot_completed_by_time
        tr (tn_time net) v (slot_number (proposal_slot proposal)).
  Proof.
    intros Hexec Hhonest Hstate Hdue Hcompleted.
    pose proof
      (mcp_liveness_completed_by_network_time_reflected_in_state
         Hexec Hhonest Hstate Hcompleted)
      as Hcompleted_state.
    pose proof
      (pending_proposal_due_not_resolved
         network_delta v now st proposal Hdue)
      as Hnot_resolved.
    unfold slot_resolved, slot_number_resolved in Hnot_resolved.
    rewrite Hcompleted_state in Hnot_resolved.
    simpl in Hnot_resolved.
    discriminate.
  Qed.

  Lemma mcp_liveness_due_scheduled_proposal_active_by_network_time
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (st : McpLocalStateT) (now : LocalTime)
      (proposal : ProposalT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    tn_state net v = McpHonestState st ->
    mcp_pending_proposal_due_for_dissemination
      network_delta v now st proposal = true ->
    mcp_slot_in_schedule slot_at (proposal_slot proposal) ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    mcp_slot_active_by_time
      tr (tn_time net) v (proposal_slot proposal).
  Proof.
    intros Hexec Hhonest Hstate Hdue Hscheduled Hopened_schedule.
    split.
    {
      eapply
        mcp_liveness_active_participating_opened_by_network_time_from_scheduled_openings.
      {
        exact Hexec.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate.
      }
      {
        eapply pending_proposal_due_active_participating.
        exact Hdue.
      }
      {
        exact Hscheduled.
      }
      {
        exact Hopened_schedule.
      }
    }
    {
      eapply mcp_liveness_due_proposal_not_completed_by_network_time.
      {
        exact Hexec.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate.
      }
      {
        exact Hdue.
      }
    }
  Qed.

  Lemma mcp_tag_packets_from_filter_sender_length_le
      (sender actor : @name McpTimedParamsT) (now : GlobalTime)
      (next : nat) (sent : list (@name McpTimedParamsT * @msg McpTimedParamsT))
      (tagged : list (@timed_packet McpTimedParamsT)) (next' C : nat) :
    @tag_packets_from McpTimedParamsT now next actor sent =
      (tagged, next') ->
    (sender = actor -> length sent <= C) ->
    length
      (List.filter
         (fun p =>
            @decidable.bool_decide
              (tp_sender p = sender)
              (@name_eq_dec McpTimedParamsT (tp_sender p) sender))
         tagged) <= C.
  Proof.
    revert next tagged next' C.
    induction sent as [| [dst msg] rest IH];
      intros next tagged next' C Htag Hsame_bound; simpl in Htag.
    {
      inversion Htag; subst.
      simpl.
      lia.
    }
    destruct
      (@tag_packets_from McpTimedParamsT now (S next) actor rest)
      as [tagged_rest next_rest] eqn:Hrest.
    inversion Htag; subst; clear Htag.
    simpl.
    destruct (@name_eq_dec McpTimedParamsT actor sender)
      as [Hactor_sender | Hactor_sender].
    {
      assert (Hsender_actor : sender = actor).
      {
        symmetry.
        exact Hactor_sender.
      }
      pose proof (Hsame_bound Hsender_actor) as Hsent_bound.
      simpl in Hsent_bound.
      simpl.
      rewrite decidable.bool_decide_eq_true_2 by exact Hactor_sender.
      simpl.
      assert
        (Htail_filter :
          length
            (List.filter
               (fun p =>
                  decidable.bool_decide (tp_sender p = sender))
               tagged_rest) <= length rest).
      {
        eapply (IH (S next) tagged_rest next' (length rest)).
        {
          exact Hrest.
        }
        {
          intros _.
          reflexivity.
        }
      }
      eapply PeanoNat.Nat.le_trans with (m := S (length rest)).
      {
        apply (proj1 (PeanoNat.Nat.succ_le_mono _ _)).
        exact Htail_filter.
      }
      {
        exact Hsent_bound.
      }
    }
    {
      rewrite decidable.bool_decide_eq_false_2 by exact Hactor_sender.
      eapply IH.
      {
        exact Hrest.
      }
      {
        intros Hsender_actor.
        exfalso.
        apply Hactor_sender.
        symmetry.
        exact Hsender_actor.
      }
    }
  Qed.

  Lemma mcp_tag_packets_from_filter_sender_neq_length_zero
      (sender actor : @name McpTimedParamsT) (now : GlobalTime)
      (next : nat) (sent : list (@name McpTimedParamsT * @msg McpTimedParamsT))
      (tagged : list (@timed_packet McpTimedParamsT)) (next' : nat) :
    @tag_packets_from McpTimedParamsT now next actor sent =
      (tagged, next') ->
    sender <> actor ->
    length
      (List.filter
         (fun p =>
            @decidable.bool_decide
              (@tp_sender McpTimedParamsT p = sender)
              (@name_eq_dec
                 McpTimedParamsT (@tp_sender McpTimedParamsT p) sender))
         tagged) = 0.
  Proof.
    revert next tagged next'.
    induction sent as [| [dst body] rest IH];
      intros next tagged next' Htag Hneq; simpl in Htag.
    {
      inversion Htag; subst.
      reflexivity.
    }
    destruct
      (@tag_packets_from McpTimedParamsT now (S next) actor rest)
      as [tagged_rest next_rest] eqn:Hrest.
    inversion Htag; subst; clear Htag.
    simpl.
    rewrite decidable.bool_decide_eq_false_2.
    {
      eapply IH.
      {
        exact Hrest.
      }
      {
        exact Hneq.
      }
    }
    {
      intros Hactor_sender.
      apply Hneq.
      symmetry.
      exact Hactor_sender.
    }
  Qed.

  Lemma mcp_liveness_honest_timer_event_sender_packets_length_le
      (tr : list McpEventT) (net : McpNetworkT)
      (v sender : Validator) (tm : McpTimerT) (ev : McpEventT)
      (active_slot_bound : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer McpTimedParamsT v tm ev ->
    exists st_before : McpLocalStateT,
      (forall s,
        active_participating s st_before = true ->
        length (slot_proposers s) <= length validators) ->
      length
        (List.filter
           (mcp_pending_proposal_due_for_dissemination
              network_delta v (local_clock v (te_time ev)) st_before)
           (mls_pending_proposals st_before)) <= active_slot_bound ->
      length
        (List.filter
           (fun p =>
              @decidable.bool_decide
                (@tp_sender McpTimedParamsT p = sender)
                (@name_eq_dec
                   McpTimedParamsT (@tp_sender McpTimedParamsT p) sender))
           (@event_sent_packets McpTimedParamsT ev)) <=
      @mcp_liveness_sender_packet_budget
        Validator validators active_slot_bound.
  Proof.
    intros Hexec Hhonest Hin Htimer.
    destruct
      (@mcp_honest_timer_event_runs_honest_handler_with_packet_tags
         tr net v tm ev Hexec Hhonest Hin Htimer)
      as [st_before Hbridge].
    destruct Hbridge as [outputs Hbridge].
    destruct Hbridge as [st_after Hbridge].
    destruct Hbridge as [sent Hbridge].
    destruct Hbridge as [timer_commands Hbridge].
    destruct Hbridge as [new_packets Hbridge].
    destruct Hbridge as [next_id Hbridge].
    destruct Hbridge as [next_id' Hbridge].
    destruct Hbridge as [Hkind [Hhandler Htag]].
    exists st_before.
    intros Hproposers Hdue.
    unfold event_sent_packets.
    rewrite Hkind.
    simpl.
    eapply mcp_tag_packets_from_filter_sender_length_le.
    {
      exact Htag.
    }
    {
      intros Hsender.
      subst sender.
      pose proof
        (@honest_timer_handler_sent_length_le_with_active_due_bound
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           v (local_clock v (te_time ev)) tm st_before
           active_slot_bound Hproposers Hdue)
      as Hsent_length.
      rewrite Hhandler in Hsent_length.
      simpl in Hsent_length.
      exact Hsent_length.
    }
  Qed.

  Lemma mcp_liveness_honest_input_event_sender_packets_length_le
      (tr : list McpEventT) (net : McpNetworkT)
      (v sender : Validator) (inp : McpInputT) (ev : McpEventT)
      (active_slot_bound : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_input McpTimedParamsT v inp ev ->
    length
      (List.filter
         (fun p =>
            @decidable.bool_decide
              (@tp_sender McpTimedParamsT p = sender)
              (@name_eq_dec
                 McpTimedParamsT (@tp_sender McpTimedParamsT p) sender))
         (@event_sent_packets McpTimedParamsT ev)) <=
    @mcp_liveness_sender_packet_budget
      Validator validators active_slot_bound.
  Proof.
    intros Hexec Hhonest Hin Hinput.
    unfold initialized_timed_execution in Hexec.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep _Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         v (st:=initial_mcp_local_state)
         Hprefix Hinit_state)
      as [st_before Hstate_before].
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp_step outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp_step outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hinput; try contradiction.
    {
      destruct Hinput as [Heq_h Heq_inp].
      subst h inp_step.
      change
        (mcp_input_handler
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate byzantine_input_handler
          v inp (tn_state net0 v) =
        (outputs, d, sent)) in Hhandler.
      replace (tn_state net0 v) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate
           v inp st_before)
        as [[outputs' st_after] sent'] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      unfold event_sent_packets.
      simpl.
      eapply mcp_tag_packets_from_filter_sender_length_le.
      {
        exact Htag.
      }
      {
        intros Hsender.
        subst sender.
        pose proof
          (@honest_input_handler_sent_length_le
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate v inp st_before)
        as Hsent_length.
        rewrite Hhonest_handler in Hsent_length.
        simpl in Hsent_length.
        eapply PeanoNat.Nat.le_trans.
        {
          exact Hsent_length.
        }
        {
          unfold mcp_liveness_sender_packet_budget.
          destruct (length validators); nia.
        }
      }
    }
    {
      destruct Hinput as [Heq_h Heq_inp].
      subst h inp_step.
      change
        (mcp_input_handler
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate byzantine_input_handler
          v inp (tn_state net0 v) =
        (outputs, d, sent)) in Hhandler.
      replace (tn_state net0 v) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate
           v inp st_before)
        as [[outputs' st_after] sent'] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      unfold event_sent_packets.
      simpl.
      eapply mcp_tag_packets_from_filter_sender_length_le.
      {
        exact Htag.
      }
      {
        intros Hsender.
        subst sender.
        pose proof
          (@honest_input_handler_sent_length_le
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate v inp st_before)
        as Hsent_length.
        rewrite Hhonest_handler in Hsent_length.
        simpl in Hsent_length.
        eapply PeanoNat.Nat.le_trans.
        {
          exact Hsent_length.
        }
        {
          unfold mcp_liveness_sender_packet_budget.
          destruct (length validators); nia.
        }
      }
    }
  Qed.

  Lemma mcp_liveness_honest_deliver_event_sender_packets_length_le
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (sender : Validator) (active_slot_bound : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (@tp_dst McpTimedParamsT p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    exists st_before : McpLocalStateT,
      (forall s,
        active_participating s st_before = true ->
        length (slot_proposers s) <= length validators) ->
      length
        (List.filter
           (fun packet =>
              @decidable.bool_decide
                (@tp_sender McpTimedParamsT packet = sender)
                (@name_eq_dec
                   McpTimedParamsT
                   (@tp_sender McpTimedParamsT packet) sender))
           (@event_sent_packets McpTimedParamsT ev)) <=
      @mcp_liveness_sender_packet_budget
        Validator validators active_slot_bound.
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev
         Hexec Hhonest_dst Hin Hdeliver)
      as [_pre [_post [_net_before [_net_after
        [st_before [st_after [sent [next_id [next_id'
          [_ [_ [_ [_ [_ [_ [Hhandler Htag]]]]]]]]]]]]]]]].
    exists st_before.
    intros Hproposers.
    unfold event_sent_packets.
    rewrite Hdeliver.
    simpl.
    eapply mcp_tag_packets_from_filter_sender_length_le.
    {
      exact Htag.
    }
    {
      intros Hsender.
      subst sender.
      pose proof
        (@honest_net_handler_sent_length_le
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           (local_clock (tp_dst p) (te_time ev))
           (tp_dst p) (tp_src p) (tp_body p) st_before
           Hproposers)
      as Hsent_length.
      rewrite Hhandler in Hsent_length.
      simpl in Hsent_length.
      eapply PeanoNat.Nat.le_trans.
      {
        exact Hsent_length.
      }
      {
        unfold mcp_liveness_sender_packet_budget.
        destruct (length validators); nia.
      }
    }
  Qed.

  Lemma mcp_liveness_honest_startup_event_sender_packets_length_le
      (tr : list McpEventT) (net : McpNetworkT)
      (v sender : Validator) (ev : McpEventT)
      (active_slot_bound : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_startup McpTimedParamsT v ev ->
    length
      (List.filter
         (fun packet =>
            @decidable.bool_decide
              (@tp_sender McpTimedParamsT packet = sender)
              (@name_eq_dec
                 McpTimedParamsT
                 (@tp_sender McpTimedParamsT packet) sender))
         (@event_sent_packets McpTimedParamsT ev)) <=
    @mcp_liveness_sender_packet_budget
      Validator validators active_slot_bound.
  Proof.
    intros Hexec Hhonest Hin Hstartup.
    unfold initialized_timed_execution in Hexec.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep _Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         v (st:=initial_mcp_local_state)
         Hprefix Hinit_state)
      as [st_before Hstate_before].
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp_step outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp_step outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hstartup; try contradiction.
    {
      unfold event_startup in Hstartup.
      simpl in Hstartup.
      subst h.
      change
        (mcp_startup_handler
          byzantine_startup_handler v (tn_state net0 v) =
        (outputs, d, sent, timer_commands)) in Hhandler.
      replace (tn_state net0 v) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      unfold honest_startup_handler in Hhandler.
      inversion Hhandler; subst; clear Hhandler.
      simpl in Htag.
      inversion Htag; subst; clear Htag.
      unfold event_sent_packets.
      simpl.
      lia.
    }
  Qed.

  Lemma mcp_liveness_scheduled_slot_proposers_length_le
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) :
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    mcp_slot_in_schedule slot_at s ->
    length (slot_proposers s) <= length validators.
  Proof.
    intros Henv Hscheduled.
    pose proof (mcp_liveness_slot_schedule Henv) as Hschedule.
    destruct Hschedule as [Hwf Hsubset _Hfirst].
    unfold mcp_slot_in_schedule, slot_in_schedule in Hscheduled.
    destruct Hscheduled as [Hpositive Hslot_at].
    destruct Hwf as [_Hnumbers [Hnodup_proposers _Hdeadlines]].
    rewrite <- Hslot_at.
    eapply NoDup_incl_length.
    {
      apply Hnodup_proposers.
      exact Hpositive.
    }
    {
      unfold incl.
      intros proposer Hin.
      eapply Hsubset.
      {
        exact Hpositive.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma mcp_liveness_active_participating_slot_proposers_length_le
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest v ->
    tn_state net v = McpHonestState st ->
    active_participating s st = true ->
    length (slot_proposers s) <= length validators.
  Proof.
    intros Hexec Henv Hhonest Hstate Hactive.
    pose proof
      (mcp_liveness_active_participating_opened_by_network_time_exact
         (tr:=tr) (net:=net) (v:=v) (st:=st)
         s Hexec Hhonest Hstate Hactive)
      as Hopened.
    eapply mcp_liveness_scheduled_slot_proposers_length_le.
    {
      exact Henv.
    }
    {
      eapply mcp_liveness_conductor_honest_openings_scheduled.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        exact Hopened.
      }
    }
  Qed.

  Lemma mcp_liveness_prefix_active_participating_slot_proposers_length_le
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr pre suffix : list McpEventT) (net_prefix net : McpNetworkT)
      (v : Validator) (s : SlotT) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT pre net_prefix ->
    tr = pre ++ suffix ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest v ->
    tn_state net_prefix v = McpHonestState st ->
    active_participating s st = true ->
    length (slot_proposers s) <= length validators.
  Proof.
    intros Hprefix Htr Henv Hhonest Hstate Hactive.
    pose proof
      (mcp_liveness_active_participating_opened_by_network_time_exact
         (tr:=pre) (net:=net_prefix) (v:=v) (st:=st)
         s Hprefix Hhonest Hstate Hactive)
      as Hopened_prefix.
    eapply mcp_liveness_scheduled_slot_proposers_length_le.
    {
      exact Henv.
    }
    {
      assert
        (Hopened_full :
          mcp_slot_opened_by_time tr (tn_time net_prefix) v s).
      {
        destruct Hopened_prefix as
          [ev_open [Hin_open [Htime_open Houtput_open]]].
        exists ev_open.
        split.
        {
          rewrite Htr.
          apply in_or_app.
          left.
          exact Hin_open.
        }
        split; assumption.
      }
      eapply mcp_liveness_conductor_honest_openings_scheduled.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        exact Hopened_full.
      }
    }
  Qed.

  Lemma mcp_liveness_due_pending_proposals_length_le_active_slot_bound
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (st : McpLocalStateT) (now : LocalTime) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest v ->
    tn_state net v = McpHonestState st ->
    length
      (List.filter
         (mcp_pending_proposal_due_for_dissemination
            network_delta v now st)
         (mls_pending_proposals st)) <= active_slot_bound.
  Proof.
    intros Hexec Henv Hhonest Hstate.
    eapply pending_due_proposals_length_le_due_slot_bound.
    {
      eapply mcp_initialized_honest_pending_keys_nodup.
      {
        exact Hexec.
      }
      {
        unfold honest_node in Hhonest.
        exact Hhonest.
      }
      {
        exact Hstate.
      }
    }
    {
      intros due_slots Hnodup_due Hsource.
      eapply mcp_liveness_conductor_bounded_active_slots.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        exact Hnodup_due.
      }
      {
        intros s Hin.
        destruct (Hsource s Hin) as
          [proposal [Hin_pending [Hdue Hslot]]].
        subst s.
        eapply mcp_liveness_due_scheduled_proposal_active_by_network_time.
        {
          exact Hexec.
        }
        {
          exact Hhonest.
        }
        {
          exact Hstate.
        }
        {
          exact Hdue.
        }
        {
          eapply mcp_liveness_conductor_honest_openings_scheduled.
          {
            exact Henv.
          }
          {
            exact Hhonest.
          }
          {
            eapply mcp_liveness_active_participating_opened_by_network_time_exact.
            {
              exact Hexec.
            }
            {
              exact Hhonest.
            }
            {
              exact Hstate.
            }
            {
              eapply pending_proposal_due_active_participating.
              exact Hdue.
            }
          }
        }
        {
          intros opened Hopened.
          eapply mcp_liveness_conductor_honest_openings_scheduled.
          {
            exact Henv.
          }
          {
            exact Hhonest.
          }
          {
            exact Hopened.
          }
        }
      }
    }
  Qed.

  Lemma mcp_liveness_due_pending_proposals_length_le_active_slot_bound_for_prefix
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr pre suffix : list McpEventT) (net_prefix net : McpNetworkT)
      (v : Validator) (st : McpLocalStateT) (now : LocalTime) :
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_prefix pre ->
    @timed_step_star McpTimedParamsT net_prefix net suffix ->
    tr = pre ++ suffix ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest v ->
    tn_state net_prefix v = McpHonestState st ->
    length
      (List.filter
         (mcp_pending_proposal_due_for_dissemination
            network_delta v now st)
         (mls_pending_proposals st)) <= active_slot_bound.
  Proof.
    intros Hprefix Hsuffix Htr Henv Hhonest Hstate.
    eapply pending_due_proposals_length_le_due_slot_bound.
    {
      eapply mcp_initialized_honest_pending_keys_nodup.
      {
        exact Hprefix.
      }
      {
        unfold honest_node in Hhonest.
        exact Hhonest.
      }
      {
        exact Hstate.
      }
    }
    {
      intros due_slots Hnodup_due Hsource.
      pose proof
        (mcp_liveness_conductor_bounded_active_slots Henv)
        as Hactive_bound.
      unfold mcp_honest_active_slot_bound in Hactive_bound.
      eapply (Hactive_bound v (tn_time net_prefix) due_slots).
      {
        exact Hhonest.
      }
      {
        exact Hnodup_due.
      }
      {
        intros s Hin.
        destruct (Hsource s Hin) as
          [proposal [_Hin_pending [Hdue Hslot]]].
        subst s.
        assert
          (Hopened_prefix :
            mcp_slot_opened_by_time
              pre (tn_time net_prefix) v (proposal_slot proposal)).
        {
          eapply mcp_liveness_active_participating_opened_by_network_time_exact.
          {
            exact Hprefix.
          }
          {
            exact Hhonest.
          }
          {
            exact Hstate.
          }
          {
            eapply pending_proposal_due_active_participating.
            exact Hdue.
          }
        }
        assert
          (Hnot_completed_prefix :
            ~ mcp_slot_completed_by_time
                pre (tn_time net_prefix) v
                (slot_number (proposal_slot proposal))).
        {
          eapply mcp_liveness_due_proposal_not_completed_by_network_time.
          {
            exact Hprefix.
          }
          {
            exact Hhonest.
          }
          {
            exact Hstate.
          }
          {
            exact Hdue.
          }
        }
        split.
        {
          destruct Hopened_prefix as
            [ev_open [Hin_open [Htime_open Houtput_open]]].
          exists ev_open.
          split.
          {
            rewrite Htr.
            apply in_or_app.
            left.
            exact Hin_open.
          }
          split; assumption.
        }
        {
          intros Hcompleted.
          apply Hnot_completed_prefix.
          destruct Hcompleted as
            [ev_completed [Hin_completed
              [Htime_completed Houtput_completed]]].
          rewrite Htr in Hin_completed.
          apply in_app_or in Hin_completed.
          destruct Hin_completed as [Hin_prefix | Hin_suffix].
          {
            exists ev_completed.
            repeat split; assumption.
          }
          {
            pose proof
              (@event_time_in_timed_step_star_bounds
                 McpTimedParamsT net_prefix net suffix
                 ev_completed Hsuffix Hin_suffix)
              as [Hsuffix_time _].
            exfalso.
            apply (PeanoNat.Nat.lt_irrefl (tn_time net_prefix)).
            eapply PeanoNat.Nat.lt_le_trans.
            {
              exact Hsuffix_time.
            }
            {
              exact Htime_completed.
            }
          }
        }
      }
    }
  Qed.
  Lemma mcp_liveness_honest_sender_event_packets_length_le
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (sender : Validator) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest sender ->
    In ev tr ->
    length
      (List.filter
         (fun packet =>
            @decidable.bool_decide
              (@tp_sender McpTimedParamsT packet = sender)
              (@name_eq_dec
                 McpTimedParamsT
                 (@tp_sender McpTimedParamsT packet) sender))
         (@event_sent_packets McpTimedParamsT ev)) <=
    @mcp_liveness_sender_packet_budget
      Validator validators active_slot_bound.
  Proof.
    intros Hexec Henv Hhonest_sender Hin.
    pose proof Hexec as Hexec_raw.
    unfold initialized_timed_execution in Hexec_raw.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec_raw Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    assert
      (Hsuffix_full :
        @timed_step_star McpTimedParamsT net_before net (ev :: post)).
    {
      eapply TimedStepStarStep.
      {
        exact Hstep.
      }
      {
        exact Hsuffix.
      }
    }
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      unfold event_sent_packets; simpl.
    {
      destruct (@name_eq_dec McpTimedParamsT sender (tp_dst p))
        as [Hsame_sender | Hdifferent_sender].
      {
        subst sender.
        assert
          (Hinit_state :
            tn_state (@timed_init_network McpTimedParamsT) (tp_dst p) =
            McpHonestState initial_mcp_local_state).
        {
          replace
            (tn_state (@timed_init_network McpTimedParamsT) (tp_dst p))
            with (@initial_node_state
              Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
              node_is_honest byzantine_init (tp_dst p))
            by reflexivity.
          unfold initial_node_state.
          unfold honest_node in Hhonest_sender.
          rewrite Hhonest_sender.
          reflexivity.
        }
        destruct
          (mcp_timed_step_star_preserves_honest_state_shape_for_node
             (net:=@timed_init_network McpTimedParamsT)
             (net':=net0) (tr:=pre)
             (tp_dst p) (st:=initial_mcp_local_state)
             Hprefix Hinit_state)
          as [st_before Hstate_before].
        change
          (@mcp_net_handler
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert ByzantineData
            _ _ _ _ _
            validators phase_gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share recover_proposals fallback_decoded_root
            sign_entry sign_fallback_entry sign_fallback_slot
            sign_commit_entries valid_chunk_message valid_vote_message
            valid_fast_metablock valid_commit_vote
            valid_fast_commit_certificate valid_fallback_vote
            valid_mvba_input valid_mvba_certificate try_fast_metablock
            try_fast_commit_certificate try_fallback_metablock
            byzantine_net_handler
            (local_clock (tp_dst p) event_time)
            (tp_dst p) (tp_src p) (tp_body p)
            (tn_state net0 (tp_dst p)) =
          (outputs, d, sent)) in Hhandler.
        replace (tn_state net0 (tp_dst p)) with
          (@McpHonestState
             Validator Payload Root Chunk MerkleProof Share Sig
             ByzantineData st_before)
          in Hhandler by (symmetry; exact Hstate_before).
        cbn in Hhandler.
        destruct
          (@honest_net_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _ _ _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries valid_chunk_message valid_vote_message
             valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote
             valid_mvba_input valid_mvba_certificate try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st_before)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        eapply mcp_tag_packets_from_filter_sender_length_le.
        {
          exact Htag.
        }
        {
          intros _.
          pose proof
            (@honest_net_handler_sent_length_le
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _ _ _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries valid_chunk_message valid_vote_message
               valid_fast_metablock valid_commit_vote
               valid_fast_commit_certificate valid_fallback_vote
               valid_mvba_input valid_mvba_certificate try_fast_metablock
               try_fast_commit_certificate try_fallback_metablock
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st_before)
            as Hsent_length.
          assert
            (Hproposers :
              forall s,
                active_participating s st_before = true ->
                length (slot_proposers s) <= length validators).
          {
            intros s Hactive.
            eapply mcp_liveness_prefix_active_participating_slot_proposers_length_le.
            {
              exact Hprefix.
            }
            {
              reflexivity.
            }
            {
              exact Henv.
            }
            {
              exact Hhonest_sender.
            }
            {
              exact Hstate_before.
            }
            {
              exact Hactive.
            }
          }
          specialize (Hsent_length Hproposers).
          rewrite Hhonest_handler in Hsent_length.
          simpl in Hsent_length.
          eapply PeanoNat.Nat.le_trans.
          {
            exact Hsent_length.
          }
          {
            unfold mcp_liveness_sender_packet_budget.
            destruct (length validators); nia.
          }
        }
      }
      {
        pose proof
          (@mcp_tag_packets_from_filter_sender_neq_length_zero
             sender (tp_dst p) event_time (tn_next_id net0) sent
             new_packets next_id'
             Htag Hdifferent_sender)
          as Hzero.
        change
          (length
             (List.filter
                (fun packet =>
                   @decidable.bool_decide
                     (@tp_sender McpTimedParamsT packet = sender)
                     (@name_eq_dec
                        McpTimedParamsT
                        (@tp_sender McpTimedParamsT packet) sender))
                new_packets) <=
           mcp_liveness_sender_packet_budget validators active_slot_bound).
        rewrite Hzero.
        unfold mcp_liveness_sender_packet_budget.
        lia.
      }
    }
    {
      destruct (@name_eq_dec McpTimedParamsT sender h)
        as [Hsame_sender | Hdifferent_sender].
      {
        subst sender.
        change
          (length
             (List.filter
                (fun packet =>
                   @decidable.bool_decide
                     (@tp_sender McpTimedParamsT packet = h)
                     (@name_eq_dec
                        McpTimedParamsT
                        (@tp_sender McpTimedParamsT packet) h))
                (@event_sent_packets McpTimedParamsT
                   {|
                     te_time := event_time;
                     te_kind :=
                       @TimedEventInput McpTimedParamsT
                         h inp outputs new_packets [];
                   |})) <=
           mcp_liveness_sender_packet_budget validators active_slot_bound).
        eapply mcp_liveness_honest_input_event_sender_packets_length_le.
        {
          exact Hexec.
        }
        {
          exact Hhonest_sender.
        }
        {
          exact Hin.
        }
        {
          unfold event_input.
          simpl.
          split; reflexivity.
        }
      }
      {
        pose proof
          (@mcp_tag_packets_from_filter_sender_neq_length_zero
             sender h event_time (tn_next_id net0) sent
             new_packets next_id'
             Htag Hdifferent_sender)
          as Hzero.
        change
          (length
             (List.filter
                (fun packet =>
                   @decidable.bool_decide
                     (@tp_sender McpTimedParamsT packet = sender)
                     (@name_eq_dec
                        McpTimedParamsT
                        (@tp_sender McpTimedParamsT packet) sender))
                new_packets) <=
           mcp_liveness_sender_packet_budget validators active_slot_bound).
        rewrite Hzero.
        unfold mcp_liveness_sender_packet_budget.
        lia.
      }
    }
    {
      destruct (@name_eq_dec McpTimedParamsT sender h)
        as [Hsame_sender | Hdifferent_sender].
      {
        subst sender.
        change
          (length
             (List.filter
                (fun packet =>
                   @decidable.bool_decide
                     (@tp_sender McpTimedParamsT packet = h)
                     (@name_eq_dec
                        McpTimedParamsT
                        (@tp_sender McpTimedParamsT packet) h))
                (@event_sent_packets McpTimedParamsT
                   {|
                     te_time := event_time;
                     te_kind :=
                       @TimedEventInput McpTimedParamsT
                         h inp outputs new_packets timer_commands;
                   |})) <=
           mcp_liveness_sender_packet_budget validators active_slot_bound).
        eapply mcp_liveness_honest_input_event_sender_packets_length_le.
        {
          exact Hexec.
        }
        {
          exact Hhonest_sender.
        }
        {
          exact Hin.
        }
        {
          unfold event_input.
          simpl.
          split; reflexivity.
        }
      }
      {
        pose proof
          (@mcp_tag_packets_from_filter_sender_neq_length_zero
             sender h event_time (tn_next_id net0) sent
             new_packets next_id'
             Htag Hdifferent_sender)
          as Hzero.
        change
          (length
             (List.filter
                (fun packet =>
                   @decidable.bool_decide
                     (@tp_sender McpTimedParamsT packet = sender)
                     (@name_eq_dec
                        McpTimedParamsT
                        (@tp_sender McpTimedParamsT packet) sender))
                new_packets) <=
           mcp_liveness_sender_packet_budget validators active_slot_bound).
        rewrite Hzero.
        unfold mcp_liveness_sender_packet_budget.
        lia.
      }
    }
    {
      destruct (@name_eq_dec McpTimedParamsT sender h)
        as [Hsame_sender | Hdifferent_sender].
      {
        subst sender.
        change
          (length
             (List.filter
                (fun packet =>
                   @decidable.bool_decide
                     (@tp_sender McpTimedParamsT packet = h)
                     (@name_eq_dec
                        McpTimedParamsT
                        (@tp_sender McpTimedParamsT packet) h))
                (@event_sent_packets McpTimedParamsT
                   {|
                     te_time := event_time;
                     te_kind :=
                       @TimedEventStartup McpTimedParamsT
                         h outputs new_packets timer_commands;
                   |})) <=
           mcp_liveness_sender_packet_budget validators active_slot_bound).
        eapply mcp_liveness_honest_startup_event_sender_packets_length_le.
        {
          exact Hexec.
        }
        {
          exact Hhonest_sender.
        }
        {
          exact Hin.
        }
        {
          unfold event_startup.
          simpl.
          reflexivity.
        }
      }
      {
        pose proof
          (@mcp_tag_packets_from_filter_sender_neq_length_zero
             sender h event_time (tn_next_id net0) sent
             new_packets next_id'
             Htag Hdifferent_sender)
          as Hzero.
        change
          (length
             (List.filter
                (fun packet =>
                   @decidable.bool_decide
                     (@tp_sender McpTimedParamsT packet = sender)
                     (@name_eq_dec
                        McpTimedParamsT
                        (@tp_sender McpTimedParamsT packet) sender))
                new_packets) <=
           mcp_liveness_sender_packet_budget validators active_slot_bound).
        rewrite Hzero.
        unfold mcp_liveness_sender_packet_budget.
        lia.
      }
    }
    {
      destruct (@name_eq_dec McpTimedParamsT sender (st_owner scheduled))
        as [Hsame_sender | Hdifferent_sender].
      {
        subst sender.
        assert
          (Hinit_state :
            tn_state (@timed_init_network McpTimedParamsT)
              (st_owner scheduled) =
            McpHonestState initial_mcp_local_state).
        {
          replace
            (tn_state (@timed_init_network McpTimedParamsT)
               (st_owner scheduled))
            with (@initial_node_state
              Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
              node_is_honest byzantine_init (st_owner scheduled))
            by reflexivity.
          unfold initial_node_state.
          unfold honest_node in Hhonest_sender.
          rewrite Hhonest_sender.
          reflexivity.
        }
        destruct
          (mcp_timed_step_star_preserves_honest_state_shape_for_node
             (net:=@timed_init_network McpTimedParamsT)
             (net':=net0) (tr:=pre)
             (st_owner scheduled) (st:=initial_mcp_local_state)
             Hprefix Hinit_state)
          as [st_before Hstate_before].
        change
          (@mcp_timer_handler
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert ByzantineData
            _ validators network_delta phase_gap
            proposal_root proposal_chunk proposal_merkle_proof
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share fallback_decoded_root
            sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
            valid_fast_metablock valid_mvba_input try_fallback_metablock
            byzantine_timer_handler
            (local_clock (st_owner scheduled) event_time)
            (st_owner scheduled) (st_timer scheduled)
            (tn_state net0 (st_owner scheduled)) =
          (outputs, d, sent, timer_commands)) in Hhandler.
        replace (tn_state net0 (st_owner scheduled)) with
          (@McpHonestState
             Validator Payload Root Chunk MerkleProof Share Sig
             ByzantineData st_before)
          in Hhandler by (symmetry; exact Hstate_before).
        cbn in Hhandler.
        destruct
          (@honest_timer_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert
             _ validators network_delta phase_gap
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st_before)
          as [[[outputs' st_after] sent'] timer_commands']
          eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        eapply mcp_tag_packets_from_filter_sender_length_le.
        {
          exact Htag.
        }
        {
          intros _.
          assert
            (Hproposers :
              forall s,
                active_participating s st_before = true ->
                length (slot_proposers s) <= length validators).
          {
            intros s Hactive.
            eapply mcp_liveness_prefix_active_participating_slot_proposers_length_le.
            {
              exact Hprefix.
            }
            {
              reflexivity.
            }
            {
              exact Henv.
            }
            {
              exact Hhonest_sender.
            }
            {
              exact Hstate_before.
            }
            {
              exact Hactive.
            }
          }
          assert
            (Hdue :
              length
                (List.filter
                   (mcp_pending_proposal_due_for_dissemination
                      network_delta (st_owner scheduled)
                      (local_clock (st_owner scheduled) event_time)
                      st_before)
                   (mls_pending_proposals st_before)) <=
              active_slot_bound).
          {
            eapply mcp_liveness_due_pending_proposals_length_le_active_slot_bound_for_prefix.
            {
              exact Hprefix.
            }
            {
              exact Hsuffix_full.
            }
            {
              reflexivity.
            }
            {
              exact Henv.
            }
            {
              exact Hhonest_sender.
            }
            {
              exact Hstate_before.
            }
          }
          pose proof
            (@honest_timer_handler_sent_length_le_with_active_due_bound
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators network_delta phase_gap proposal_root proposal_chunk
               proposal_merkle_proof fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share
               fallback_decoded_root sign_proposal_root sign_entry
               sign_fallback_entry sign_fallback_slot
               valid_fast_metablock valid_mvba_input try_fallback_metablock
               (st_owner scheduled)
               (local_clock (st_owner scheduled) event_time)
               (st_timer scheduled) st_before
               active_slot_bound Hproposers Hdue)
          as Hsent_length.
          rewrite Hhonest_handler in Hsent_length.
          simpl in Hsent_length.
          exact Hsent_length.
        }
      }
      {
        pose proof
          (@mcp_tag_packets_from_filter_sender_neq_length_zero
             sender (st_owner scheduled) event_time (tn_next_id net0) sent
             new_packets next_id'
             Htag Hdifferent_sender)
          as Hzero.
        change
          (length
             (List.filter
                (fun packet =>
                   @decidable.bool_decide
                     (@tp_sender McpTimedParamsT packet = sender)
                     (@name_eq_dec
                        McpTimedParamsT
                        (@tp_sender McpTimedParamsT packet) sender))
                new_packets) <=
           mcp_liveness_sender_packet_budget validators active_slot_bound).
        rewrite Hzero.
        unfold mcp_liveness_sender_packet_budget.
        lia.
      }
    }
    {
      lia.
    }
    {
      lia.
    }
  Qed.

  Lemma mcp_liveness_honest_sender_packet_bound_for
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (sender : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest sender ->
    @event_sender_packet_bound_for McpTimedParamsT
      sender
      (@mcp_liveness_sender_packet_budget
         Validator validators active_slot_bound)
      tr.
  Proof.
    intros Hexec Henv Hhonest ev Hin.
    eapply mcp_liveness_honest_sender_event_packets_length_le.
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
      exact Hin.
    }
  Qed.

  Theorem mcp_mvba_timer_event_outputs_fallback_mvba
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    exists st_before slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       no_usable_fast_metablock
         s (mss_evidence slot_state_after_fallback) ->
       @mcp_contains_fallback_quorum_for_slot
         Validator Root Sig validators valid_fallback_vote
         s (mss_fallback_votes slot_state_after_fallback) ->
       exists mb,
         try_fallback_metablock
           s (mss_fallback_votes slot_state_after_fallback) =
           Some mb /\
         metablock_for_slot s mb = true /\
         valid_mvba_input mb = true /\
         mcp_event_outputs v (MOutputMvbaPropose s mb) ev).
  Proof.
    intros Hexec Henv Hhonest Hin Htimer.
    destruct
      (@mcp_honest_timer_event_runs_honest_handler
         tr net v (MTimerMvba s) ev
         Hexec Hhonest Hin Htimer)
      as [st_before [outputs [st_after [sent [timer_commands
        [new_packets [Hkind Hhandler]]]]]]].
    remember
      (@slot_vote_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators decrypt_share sign_entry
         v (local_clock v (te_time ev)) s
         (get_slot_state s st_before))
      as vote_step eqn:Hvote_step.
    destruct vote_step as [slot_state_after_vote sent_vote].
    symmetry in Hvote_step.
    remember
      (@slot_fallback_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry sign_fallback_slot
         v (local_clock v (te_time ev)) s slot_state_after_vote)
      as fallback_step eqn:Hfallback_step.
    destruct fallback_step as [slot_state_after_fallback sent_fallback].
    symmetry in Hfallback_step.
    exists st_before, slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      exact Hvote_step.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hno_fast Hquorum.
    unfold honest_timer_handler in Hhandler.
    unfold slot_phase_timer_step in Hhandler.
    unfold slot_phase_step in Hhandler.
    rewrite Hactive in Hhandler.
    rewrite Hvote_step in Hhandler.
    rewrite Hfallback_step in Hhandler.
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig _
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock
         (local_clock v (te_time ev)) s slot_state_after_fallback)
      as [slot_state_after_mvba outs_mvba] eqn:Hmvba_step.
    inversion Hhandler; subst; clear Hhandler.
    destruct
      (@mcp_liveness_slot_mvba_phase_step_outputs_fallback_mvba
         (mcp_liveness_fallback_aggregation_complete Henv)
         (local_clock v (te_time ev)) s
         slot_state_after_fallback slot_state_after_mvba outputs
         Hmvba_step Hdeadline Hnot_invoked Hno_fast Hquorum)
      as [mb [Htry [Hslot [Hvalid [Hin_output _]]]]].
    exists mb.
    split.
    {
      exact Htry.
    }
    split.
    {
      exact Hslot.
    }
    split.
    {
      exact Hvalid.
    }
    {
      unfold mcp_event_outputs.
      destruct ev as [ev_time ev_kind].
      simpl in Hkind |- *.
      rewrite Hkind.
      simpl.
      split.
      {
        reflexivity.
      }
      {
        exact Hin_output.
      }
    }
  Qed.

  Theorem mcp_mvba_timer_event_outputs_fast_mvba
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT)
      (mb : MetaBlockT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    exists st_before slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       fast_metablock_from_evidence
         s (mss_evidence slot_state_after_fallback) = Some mb ->
       valid_fast_metablock mb = true ->
       valid_mvba_input mb = true /\
       mcp_event_outputs v (MOutputMvbaPropose s mb) ev).
  Proof.
    intros Hexec Henv Hhonest Hin Htimer.
    destruct
      (@mcp_honest_timer_event_runs_honest_handler
         tr net v (MTimerMvba s) ev
         Hexec Hhonest Hin Htimer)
      as [st_before [outputs [st_after [sent [timer_commands
        [new_packets [Hkind Hhandler]]]]]]].
    remember
      (@slot_vote_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators decrypt_share sign_entry
         v (local_clock v (te_time ev)) s
         (get_slot_state s st_before))
      as vote_step eqn:Hvote_step.
    destruct vote_step as [slot_state_after_vote sent_vote].
    symmetry in Hvote_step.
    remember
      (@slot_fallback_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry sign_fallback_slot
         v (local_clock v (te_time ev)) s slot_state_after_vote)
      as fallback_step eqn:Hfallback_step.
    destruct fallback_step as [slot_state_after_fallback sent_fallback].
    symmetry in Hfallback_step.
    exists st_before, slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      exact Hvote_step.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hfast Hvalid_fast.
    unfold honest_timer_handler in Hhandler.
    unfold slot_phase_timer_step in Hhandler.
    unfold slot_phase_step in Hhandler.
    rewrite Hactive in Hhandler.
    rewrite Hvote_step in Hhandler.
    rewrite Hfallback_step in Hhandler.
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig _
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock
         (local_clock v (te_time ev)) s slot_state_after_fallback)
      as [slot_state_after_mvba outs_mvba] eqn:Hmvba_step.
    inversion Hhandler; subst; clear Hhandler.
    destruct
      (@mcp_liveness_slot_mvba_phase_step_outputs_fast_mvba
         (mcp_liveness_fast_metablock_mvba_valid Henv)
         (local_clock v (te_time ev)) s
         slot_state_after_fallback slot_state_after_mvba outputs mb
         Hmvba_step Hdeadline Hnot_invoked Hfast Hvalid_fast)
      as [Hvalid_mvba [Hin_output _]].
    split.
    {
      exact Hvalid_mvba.
    }
    {
      unfold mcp_event_outputs.
      destruct ev as [ev_time ev_kind].
      simpl in Hkind |- *.
      rewrite Hkind.
      simpl.
      split.
      {
        reflexivity.
      }
      {
        exact Hin_output.
      }
    }
  Qed.

  Theorem mcp_mvba_timer_event_fast_decision_input_by_time
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT)
      (mb : MetaBlockT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    exists st_before slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       fast_metablock_from_evidence
         s (mss_evidence slot_state_after_fallback) = Some mb ->
       valid_fast_metablock mb = true ->
       exists cert,
         metablock_slot mb = s /\
         valid_mvba_input mb = true /\
         valid_mvba_certificate mb cert = true /\
         mcp_event_outputs v (MOutputMvbaPropose s mb) ev /\
         mcp_mvba_decision_input_by_time
           tr (te_time ev + mvba_latency) v s mb cert).
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hev_in Htimer.
    destruct
      (mcp_mvba_timer_event_outputs_fast_mvba
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) s ev mb
         Hexec Henv Hhonest Hev_in Htimer)
      as [st_before [slot_state_after_vote [sent_vote
        [slot_state_after_fallback [sent_fallback
          [Hvote_step [Hfallback_step Hfast_output]]]]]]].
    exists st_before, slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      exact Hvote_step.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hfast Hvalid_fast.
    destruct
      (Hfast_output Hactive Hdeadline Hnot_invoked Hfast Hvalid_fast)
      as [Hvalid_mvba Houtput].
    assert (Hslot : metablock_slot mb = s).
    {
      unfold fast_metablock_from_evidence in Hfast.
      destruct
        (fast_evidence_for_proposers s (slot_proposers s)
           (mss_evidence slot_state_after_fallback))
        as [fast_evidence |] eqn:Hfast_evidence;
        inversion Hfast; subst; clear Hfast.
      reflexivity.
    }
    assert
      (Hproposed :
        mcp_mvba_proposed_by_time tr (te_time ev) v s mb).
    {
      exists ev.
      split.
      {
        exact Hev_in.
      }
      split.
      {
        constructor.
      }
      {
        exact Houtput.
      }
    }
    destruct
      (mcp_liveness_mvba_decisions
         Henv Hin Helig Hhonest Hproposed Hvalid_mvba)
      as [cert [Hcert Hdecision]].
    exists cert.
    split.
    {
      exact Hslot.
    }
    split.
    {
      exact Hvalid_mvba.
    }
    split.
    {
      exact Hcert.
    }
    split.
    {
      exact Houtput.
    }
    {
      exact Hdecision.
    }
  Qed.

  Theorem mcp_mvba_timer_event_fallback_decision_input_by_time
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    exists st_before slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       no_usable_fast_metablock
         s (mss_evidence slot_state_after_fallback) ->
       @mcp_contains_fallback_quorum_for_slot
         Validator Root Sig validators valid_fallback_vote
         s (mss_fallback_votes slot_state_after_fallback) ->
       exists mb cert,
         try_fallback_metablock
           s (mss_fallback_votes slot_state_after_fallback) =
           Some mb /\
         metablock_for_slot s mb = true /\
         valid_mvba_input mb = true /\
         valid_mvba_certificate mb cert = true /\
         mcp_event_outputs v (MOutputMvbaPropose s mb) ev /\
         mcp_mvba_decision_input_by_time
           tr (te_time ev + mvba_latency) v s mb cert).
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hev_in Htimer.
    destruct
      (mcp_mvba_timer_event_outputs_fallback_mvba
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v)
         s ev Hexec Henv Hhonest Hev_in Htimer)
      as [st_before [slot_state_after_vote [sent_vote
        [slot_state_after_fallback [sent_fallback
          [Hvote_step [Hfallback_step Hfallback_output]]]]]]].
    exists st_before, slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      exact Hvote_step.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hno_fast Hquorum.
    destruct
      (Hfallback_output
         Hactive Hdeadline Hnot_invoked Hno_fast Hquorum)
      as [mb [Htry [Hslot [Hvalid Houtput]]]].
    assert
      (Hproposed :
        mcp_mvba_proposed_by_time tr (te_time ev) v s mb).
    {
      exists ev.
      split.
      {
        exact Hev_in.
      }
      split.
      {
        constructor.
      }
      {
        exact Houtput.
      }
    }
    destruct
      (mcp_liveness_mvba_decisions
         Henv Hin Helig Hhonest Hproposed Hvalid)
      as [cert [Hcert Hdecision]].
    exists mb, cert.
    split.
    {
      exact Htry.
    }
    split.
    {
      exact Hslot.
    }
    split.
    {
      exact Hvalid.
    }
    split.
    {
      exact Hcert.
    }
    split.
    {
      exact Houtput.
    }
    {
      exact Hdecision.
    }
  Qed.

  Theorem mcp_mvba_proposed_by_time_vector_in_log_by_time_adjacent
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (mb : MetaBlockT) (t : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    mcp_mvba_proposed_by_time tr t v s mb ->
    valid_mvba_input mb = true ->
    metablock_slot mb = s ->
    exists st_before : McpLocalStateT,
      active_participating s st_before = true ->
      mss_mvba_invoked (get_slot_state s st_before) = true ->
      slot_finalized s st_before = false ->
      slot_number s = S (last_log_slot_number (mls_log st_before)) ->
      exists pv,
        pv_slot pv = s /\
        proposal_vector_wf pv /\
        mcp_vector_in_log_by_time tr (t + mvba_latency) v pv.
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hlog_wf_property Hproposed
      Hvalid Hslot.
    destruct
      (mcp_liveness_mvba_decisions
         Henv Hin Helig Hhonest Hproposed Hvalid)
      as [cert [Hcert Hdecision]].
    destruct
      (@mcp_mvba_decision_input_by_time_vector_in_log_by_time_adjacent
         tr net v s mb cert (t + mvba_latency)
         Hexec Hhonest Hlog_wf_property Hdecision Hvalid Hcert Hslot
         (mcp_liveness_da_recovery_available
            Henv s (metablock_entries mb)))
      as [st_before Hlog_bridge].
    exists st_before.
    intros Hactive Hmvba_invoked Hnot_finalized Hadjacent.
    destruct
      (Hlog_bridge Hactive Hmvba_invoked Hnot_finalized Hadjacent)
      as [pv [Hpv Hlog]].
    exists pv.
    split.
    {
      rewrite Hpv.
      exact
        (mcp_liveness_da_recovery_available
           Henv s (metablock_entries mb)).
    }
    split.
    {
      rewrite Hpv.
      exact
        (mcp_liveness_da_recovery_wf Henv s (metablock_entries mb)).
    }
    {
      exact Hlog.
    }
  Qed.

  Theorem mcp_mvba_timer_event_fast_vector_in_log_by_time_adjacent
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT)
      (mb : MetaBlockT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    exists st_before slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       fast_metablock_from_evidence
         s (mss_evidence slot_state_after_fallback) = Some mb ->
       valid_fast_metablock mb = true ->
       exists decision_st_before : McpLocalStateT,
         metablock_slot mb = s /\
         valid_mvba_input mb = true /\
         mcp_event_outputs v (MOutputMvbaPropose s mb) ev /\
         (active_participating s decision_st_before = true ->
          mss_mvba_invoked (get_slot_state s decision_st_before) = true ->
          slot_finalized s decision_st_before = false ->
          slot_number s =
            S (last_log_slot_number (mls_log decision_st_before)) ->
          exists pv,
            pv_slot pv = s /\
            proposal_vector_wf pv /\
            mcp_vector_in_log_by_time
              tr (te_time ev + mvba_latency) v pv)).
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hlog_wf_property Hev_in Htimer.
    destruct
      (mcp_mvba_timer_event_fast_decision_input_by_time
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) ev mb
         Hexec Henv Hin Helig Hhonest Hev_in Htimer)
      as [st_before [slot_state_after_vote [sent_vote
        [slot_state_after_fallback [sent_fallback
          [Hvote_step [Hfallback_step Hfast_decision]]]]]]].
    exists st_before, slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      exact Hvote_step.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hfast Hvalid_fast.
    destruct
      (Hfast_decision Hactive Hdeadline Hnot_invoked Hfast Hvalid_fast)
      as [cert [Hslot [Hvalid [Hcert [Houtput Hdecision]]]]].
    destruct
      (@mcp_mvba_decision_input_by_time_vector_in_log_by_time_adjacent
         tr net v s mb cert (te_time ev + mvba_latency)
         Hexec Hhonest Hlog_wf_property Hdecision Hvalid Hcert Hslot
         (mcp_liveness_da_recovery_available
            Henv s (metablock_entries mb)))
      as [decision_st_before Hlog_bridge].
    exists decision_st_before.
    split.
    {
      exact Hslot.
    }
    split.
    {
      exact Hvalid.
    }
    split.
    {
      exact Houtput.
    }
    intros Hdecision_active Hmvba_invoked Hnot_finalized Hadjacent.
    destruct
      (Hlog_bridge Hdecision_active Hmvba_invoked Hnot_finalized Hadjacent)
      as [pv [Hpv Hlog]].
    exists pv.
    split.
    {
      rewrite Hpv.
      exact
        (mcp_liveness_da_recovery_available
           Henv s (metablock_entries mb)).
    }
    split.
    {
      rewrite Hpv.
      exact
        (mcp_liveness_da_recovery_wf Henv s (metablock_entries mb)).
    }
    {
      exact Hlog.
    }
  Qed.

  Theorem mcp_mvba_timer_event_fallback_vector_in_log_by_time_adjacent
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    exists st_before slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       no_usable_fast_metablock
         s (mss_evidence slot_state_after_fallback) ->
       @mcp_contains_fallback_quorum_for_slot
         Validator Root Sig validators valid_fallback_vote
         s (mss_fallback_votes slot_state_after_fallback) ->
       exists mb (decision_st_before : McpLocalStateT),
         try_fallback_metablock
           s (mss_fallback_votes slot_state_after_fallback) =
           Some mb /\
         metablock_for_slot s mb = true /\
         valid_mvba_input mb = true /\
         mcp_event_outputs v (MOutputMvbaPropose s mb) ev /\
         (active_participating s decision_st_before = true ->
          mss_mvba_invoked (get_slot_state s decision_st_before) = true ->
          slot_finalized s decision_st_before = false ->
          slot_number s =
            S (last_log_slot_number (mls_log decision_st_before)) ->
          exists pv,
            pv_slot pv = s /\
            proposal_vector_wf pv /\
            mcp_vector_in_log_by_time
              tr (te_time ev + mvba_latency) v pv)).
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hlog_wf_property Hev_in Htimer.
    destruct
      (mcp_mvba_timer_event_outputs_fallback_mvba
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v)
         s ev Hexec Henv Hhonest Hev_in Htimer)
      as [st_before [slot_state_after_vote [sent_vote
        [slot_state_after_fallback [sent_fallback
          [Hvote_step [Hfallback_step Hfallback_output]]]]]]].
    exists st_before, slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      exact Hvote_step.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hno_fast Hquorum.
    destruct
      (Hfallback_output
         Hactive Hdeadline Hnot_invoked Hno_fast Hquorum)
      as [mb [Htry [Hslot_bool [Hvalid Houtput]]]].
    assert
      (Hslot_eq : metablock_slot mb = s).
    {
      unfold metablock_for_slot in Hslot_bool.
      apply decidable.bool_decide_eq_true_1 in Hslot_bool.
      exact Hslot_bool.
    }
    assert
      (Hproposed :
        mcp_mvba_proposed_by_time tr (te_time ev) v s mb).
    {
      exists ev.
      split.
      {
        exact Hev_in.
      }
      split.
      {
        constructor.
      }
      {
        exact Houtput.
      }
    }
    destruct
      (mcp_mvba_proposed_by_time_vector_in_log_by_time_adjacent
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) (s:=s)
         (mb:=mb) (t:=te_time ev)
         Hexec Henv Hin Helig Hhonest Hlog_wf_property
         Hproposed Hvalid Hslot_eq)
      as [decision_st_before Hlog_bridge].
    exists mb, decision_st_before.
    split.
    {
      exact Htry.
    }
    split.
    {
      exact Hslot_bool.
    }
    split.
    {
      exact Hvalid.
    }
    split.
    {
      exact Houtput.
    }
    {
      exact Hlog_bridge.
    }
  Qed.

  Theorem
    mcp_mvba_timer_event_fallback_vector_in_log_by_time_from_seen_valid
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    exists st_before slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       no_usable_fast_metablock
         s (mss_evidence slot_state_after_fallback) ->
       (forall u,
         In u validators ->
         node_is_honest u = true ->
         exists expected,
           fallback_vote_slot expected = s /\
           fallback_vote_voter expected = u /\
           fallback_vote_seen expected
             (mss_fallback_votes slot_state_after_fallback) = true) ->
       fallback_votes_valid
         (mss_fallback_votes slot_state_after_fallback) ->
       exists mb (decision_st_before : McpLocalStateT),
         try_fallback_metablock
           s (mss_fallback_votes slot_state_after_fallback) =
           Some mb /\
         metablock_for_slot s mb = true /\
         valid_mvba_input mb = true /\
         mcp_event_outputs v (MOutputMvbaPropose s mb) ev /\
         (active_participating s decision_st_before = true ->
          mss_mvba_invoked (get_slot_state s decision_st_before) = true ->
          slot_finalized s decision_st_before = false ->
          slot_number s =
            S (last_log_slot_number (mls_log decision_st_before)) ->
          exists pv,
            pv_slot pv = s /\
            proposal_vector_wf pv /\
            mcp_vector_in_log_by_time
              tr (te_time ev + mvba_latency) v pv)).
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hlog_wf_property Hev_in Htimer.
    destruct
      (mcp_mvba_timer_event_fallback_vector_in_log_by_time_adjacent
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) (s:=s) ev
         Hexec Henv Hin Helig Hhonest Hlog_wf_property Hev_in Htimer)
      as [st_before [slot_state_after_vote [sent_vote
        [slot_state_after_fallback [sent_fallback
          [Hvote_step [Hfallback_step Hbridge]]]]]]].
    exists st_before, slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      exact Hvote_step.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hno_fast Hseen Hvalid_votes.
    assert
      (Hquorum :
        @mcp_contains_fallback_quorum_for_slot
          Validator Root Sig validators valid_fallback_vote
          s (mss_fallback_votes slot_state_after_fallback)).
    {
      apply mcp_liveness_contains_fallback_quorum_from_honest_seen_valid.
      {
        exact (mcp_liveness_honest_quorum Henv).
      }
      {
        exact Hseen.
      }
      {
        intros u vote Hin_u Hhonest_u Hin_vote _ Hvoter.
        rewrite <- Hvoter.
        exact (Hvalid_votes vote Hin_vote).
      }
    }
    exact (Hbridge Hactive Hdeadline Hnot_invoked Hno_fast Hquorum).
  Qed.

  Theorem
    mcp_mvba_timer_event_vector_in_log_by_time_from_fast_or_fallback_seen
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    exists st_before slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       ((exists mb,
          fast_metablock_from_evidence
            s (mss_evidence slot_state_after_fallback) = Some mb /\
          valid_fast_metablock mb = true) \/
        (no_usable_fast_metablock
           s (mss_evidence slot_state_after_fallback) /\
         (forall u,
           In u validators ->
           node_is_honest u = true ->
           exists expected,
             fallback_vote_slot expected = s /\
             fallback_vote_voter expected = u /\
             fallback_vote_seen expected
               (mss_fallback_votes slot_state_after_fallback) = true) /\
         fallback_votes_valid
           (mss_fallback_votes slot_state_after_fallback))) ->
       exists decision_st_before : McpLocalStateT,
         active_participating s decision_st_before = true ->
         mss_mvba_invoked (get_slot_state s decision_st_before) = true ->
         slot_finalized s decision_st_before = false ->
         slot_number s =
           S (last_log_slot_number (mls_log decision_st_before)) ->
         exists pv,
           pv_slot pv = s /\
           proposal_vector_wf pv /\
           mcp_vector_in_log_by_time
             tr (te_time ev + mvba_latency) v pv).
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hlog_wf_property Hev_in Htimer.
    destruct
      (@mcp_honest_timer_event_runs_honest_handler
         tr net v (MTimerMvba s) ev
         Hexec Hhonest Hev_in Htimer)
      as [st_before [outputs [st_after [sent [timer_commands
        [new_packets [Hkind Hhandler]]]]]]].
    remember
      (@slot_vote_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators decrypt_share sign_entry
         v (local_clock v (te_time ev)) s
         (get_slot_state s st_before))
      as vote_step eqn:Hvote_step.
    destruct vote_step as [slot_state_after_vote sent_vote].
    symmetry in Hvote_step.
    remember
      (@slot_fallback_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry sign_fallback_slot
         v (local_clock v (te_time ev)) s slot_state_after_vote)
      as fallback_step eqn:Hfallback_step.
    destruct fallback_step as [slot_state_after_fallback sent_fallback].
    symmetry in Hfallback_step.
    exists st_before, slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      exact Hvote_step.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hbranch.
    unfold honest_timer_handler in Hhandler.
    unfold slot_phase_timer_step in Hhandler.
    unfold slot_phase_step in Hhandler.
    rewrite Hactive in Hhandler.
    rewrite Hvote_step in Hhandler.
    rewrite Hfallback_step in Hhandler.
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig _
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock
         (local_clock v (te_time ev)) s slot_state_after_fallback)
      as [slot_state_after_mvba outs_mvba] eqn:Hmvba_step.
    inversion Hhandler; subst; clear Hhandler.
    destruct Hbranch as [[mb [Hfast Hvalid_fast]]
                       | [Hno_fast [Hseen Hvalid_votes]]].
    {
      destruct
        (@mcp_liveness_slot_mvba_phase_step_outputs_fast_mvba
           (mcp_liveness_fast_metablock_mvba_valid Henv)
           (local_clock v (te_time ev)) s
           slot_state_after_fallback slot_state_after_mvba outputs mb
           Hmvba_step Hdeadline Hnot_invoked Hfast Hvalid_fast)
        as [Hvalid_mvba [Hin_output _]].
      assert (Hslot : metablock_slot mb = s).
      {
        unfold fast_metablock_from_evidence in Hfast.
        destruct
          (fast_evidence_for_proposers s (slot_proposers s)
             (mss_evidence slot_state_after_fallback))
          as [fast_evidence |] eqn:Hfast_evidence;
          inversion Hfast; subst; clear Hfast.
        reflexivity.
      }
      assert
        (Houtput :
          mcp_event_outputs v (MOutputMvbaPropose s mb) ev).
      {
        unfold mcp_event_outputs.
        destruct ev as [ev_time ev_kind].
        simpl in Hkind |- *.
        rewrite Hkind.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          exact Hin_output.
        }
      }
      assert
        (Hproposed :
          mcp_mvba_proposed_by_time tr (te_time ev) v s mb).
      {
        exists ev.
        split.
        {
          exact Hev_in.
        }
        split.
        {
          constructor.
        }
        {
          exact Houtput.
        }
      }
      destruct
        (mcp_mvba_proposed_by_time_vector_in_log_by_time_adjacent
           (GST:=GST) (ell:=ell)
           (conductor_open_lag:=conductor_open_lag)
           (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
           (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
           (tr:=tr) (net:=net) (v:=v) (s:=s)
           (mb:=mb) (t:=te_time ev)
           Hexec Henv Hin Helig Hhonest Hlog_wf_property
           Hproposed Hvalid_mvba Hslot)
        as [decision_st_before Hlog_bridge].
      exists decision_st_before.
      exact Hlog_bridge.
    }
    {
      assert
        (Hquorum :
          @mcp_contains_fallback_quorum_for_slot
            Validator Root Sig validators valid_fallback_vote
            s (mss_fallback_votes slot_state_after_fallback)).
      {
        apply mcp_liveness_contains_fallback_quorum_from_honest_seen_valid.
        {
          exact (mcp_liveness_honest_quorum Henv).
        }
        {
          exact Hseen.
        }
        {
          intros u vote Hin_u Hhonest_u Hin_vote _ Hvoter.
          rewrite <- Hvoter.
          exact (Hvalid_votes vote Hin_vote).
        }
      }
      destruct
        (@mcp_liveness_slot_mvba_phase_step_outputs_fallback_mvba
           (mcp_liveness_fallback_aggregation_complete Henv)
           (local_clock v (te_time ev)) s
           slot_state_after_fallback slot_state_after_mvba outputs
           Hmvba_step Hdeadline Hnot_invoked Hno_fast Hquorum)
        as [mb [Htry [Hslot_bool [Hvalid [Hin_output _]]]]].
      assert (Hslot : metablock_slot mb = s).
      {
        unfold metablock_for_slot in Hslot_bool.
        apply decidable.bool_decide_eq_true_1 in Hslot_bool.
        exact Hslot_bool.
      }
      assert
        (Houtput :
          mcp_event_outputs v (MOutputMvbaPropose s mb) ev).
      {
        unfold mcp_event_outputs.
        destruct ev as [ev_time ev_kind].
        simpl in Hkind |- *.
        rewrite Hkind.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          exact Hin_output.
        }
      }
      assert
        (Hproposed :
          mcp_mvba_proposed_by_time tr (te_time ev) v s mb).
      {
        exists ev.
        split.
        {
          exact Hev_in.
        }
        split.
        {
          constructor.
        }
        {
          exact Houtput.
        }
      }
      destruct
        (mcp_mvba_proposed_by_time_vector_in_log_by_time_adjacent
           (GST:=GST) (ell:=ell)
           (conductor_open_lag:=conductor_open_lag)
           (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
           (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
           (tr:=tr) (net:=net) (v:=v) (s:=s)
           (mb:=mb) (t:=te_time ev)
           Hexec Henv Hin Helig Hhonest Hlog_wf_property
           Hproposed Hvalid Hslot)
        as [decision_st_before Hlog_bridge].
      exists decision_st_before.
      exact Hlog_bridge.
    }
  Qed.

  Theorem
    mcp_mvba_timer_step_vector_in_log_by_time_from_fast_or_fallback_seen
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT)
      (pre_timer post_timer : list McpEventT)
      (net_before_timer net_after_timer : McpNetworkT)
      (st_before : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    tr = pre_timer ++ ev :: post_timer ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_timer pre_timer ->
    @timed_step McpTimedParamsT net_before_timer net_after_timer ev ->
    @timed_step_star McpTimedParamsT net_after_timer net post_timer ->
    tn_state net_before_timer v = McpHonestState st_before ->
    exists slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       ((exists mb,
          fast_metablock_from_evidence
            s (mss_evidence slot_state_after_fallback) = Some mb /\
          valid_fast_metablock mb = true) \/
        (no_usable_fast_metablock
           s (mss_evidence slot_state_after_fallback) /\
         (forall u,
           In u validators ->
           node_is_honest u = true ->
           exists expected,
             fallback_vote_slot expected = s /\
             fallback_vote_voter expected = u /\
             fallback_vote_seen expected
               (mss_fallback_votes slot_state_after_fallback) = true) /\
         fallback_votes_valid
           (mss_fallback_votes slot_state_after_fallback))) ->
       exists decision_st_before : McpLocalStateT,
         active_participating s decision_st_before = true ->
         mss_mvba_invoked (get_slot_state s decision_st_before) = true ->
         slot_finalized s decision_st_before = false ->
         slot_number s =
           S (last_log_slot_number (mls_log decision_st_before)) ->
         exists pv,
           pv_slot pv = s /\
           proposal_vector_wf pv /\
           mcp_vector_in_log_by_time
             tr (te_time ev + mvba_latency) v pv).
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hlog_wf_property Hev_in Htimer
      _Htr_timer _Hprefix_timer Hstep_timer _Hsuffix_timer Hstate_timer.
    destruct
      (mcp_honest_timer_step_event_runs_honest_handler
         (net_before:=net_before_timer) (net_after:=net_after_timer)
         (v:=v) (MTimerMvba s) (ev:=ev) (st_before:=st_before)
         Hhonest Hstep_timer Hstate_timer Htimer)
      as [outputs [st_after [sent [timer_commands [new_packets
        [Hkind Hhandler]]]]]].
    remember
      (@slot_vote_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators decrypt_share sign_entry
         v (local_clock v (te_time ev)) s
         (get_slot_state s st_before))
      as vote_step eqn:Hvote_step.
    destruct vote_step as [slot_state_after_vote sent_vote].
    symmetry in Hvote_step.
    remember
      (@slot_fallback_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry sign_fallback_slot
         v (local_clock v (te_time ev)) s slot_state_after_vote)
      as fallback_step eqn:Hfallback_step.
    destruct fallback_step as [slot_state_after_fallback sent_fallback].
    symmetry in Hfallback_step.
    exists slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      reflexivity.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hbranch.
    unfold honest_timer_handler in Hhandler.
    unfold slot_phase_timer_step in Hhandler.
    unfold slot_phase_step in Hhandler.
    rewrite Hactive in Hhandler.
    rewrite Hvote_step in Hhandler.
    rewrite Hfallback_step in Hhandler.
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig _
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock
         (local_clock v (te_time ev)) s slot_state_after_fallback)
      as [slot_state_after_mvba outs_mvba] eqn:Hmvba_step.
    inversion Hhandler; subst; clear Hhandler.
    destruct Hbranch as [[mb [Hfast Hvalid_fast]]
                       | [Hno_fast [Hseen Hvalid_votes]]].
    {
      destruct
        (@mcp_liveness_slot_mvba_phase_step_outputs_fast_mvba
           (mcp_liveness_fast_metablock_mvba_valid Henv)
           (local_clock v (te_time ev)) s
           slot_state_after_fallback slot_state_after_mvba outputs mb
           Hmvba_step Hdeadline Hnot_invoked Hfast Hvalid_fast)
        as [Hvalid_mvba [Hin_output _]].
      assert (Hslot : metablock_slot mb = s).
      {
        unfold fast_metablock_from_evidence in Hfast.
        destruct
          (fast_evidence_for_proposers s (slot_proposers s)
             (mss_evidence slot_state_after_fallback))
          as [fast_evidence |] eqn:Hfast_evidence;
          inversion Hfast; subst; clear Hfast.
        reflexivity.
      }
      assert
        (Houtput :
          mcp_event_outputs v (MOutputMvbaPropose s mb) ev).
      {
        unfold mcp_event_outputs.
        destruct ev as [ev_time ev_kind].
        simpl in Hkind |- *.
        rewrite Hkind.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          exact Hin_output.
        }
      }
      assert
        (Hproposed :
          mcp_mvba_proposed_by_time
            (pre_timer ++ ev :: post_timer) (te_time ev) v s mb).
      {
        exists ev.
        split.
        {
          exact Hev_in.
        }
        split.
        {
          constructor.
        }
        {
          exact Houtput.
        }
      }
      destruct
        (mcp_mvba_proposed_by_time_vector_in_log_by_time_adjacent
           (GST:=GST) (ell:=ell)
           (conductor_open_lag:=conductor_open_lag)
           (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
           (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
           (tr:=pre_timer ++ ev :: post_timer) (net:=net) (v:=v) (s:=s)
           (mb:=mb) (t:=te_time ev)
           Hexec Henv Hin Helig Hhonest Hlog_wf_property
           Hproposed Hvalid_mvba Hslot)
        as [decision_st_before Hlog_bridge].
      exists decision_st_before.
      exact Hlog_bridge.
    }
    {
      assert
        (Hquorum :
          @mcp_contains_fallback_quorum_for_slot
            Validator Root Sig validators valid_fallback_vote
            s (mss_fallback_votes slot_state_after_fallback)).
      {
        apply mcp_liveness_contains_fallback_quorum_from_honest_seen_valid.
        {
          exact (mcp_liveness_honest_quorum Henv).
        }
        {
          exact Hseen.
        }
        {
          intros u vote Hin_u Hhonest_u Hin_vote _ Hvoter.
          rewrite <- Hvoter.
          exact (Hvalid_votes vote Hin_vote).
        }
      }
      destruct
        (@mcp_liveness_slot_mvba_phase_step_outputs_fallback_mvba
           (mcp_liveness_fallback_aggregation_complete Henv)
           (local_clock v (te_time ev)) s
           slot_state_after_fallback slot_state_after_mvba outputs
           Hmvba_step Hdeadline Hnot_invoked Hno_fast Hquorum)
        as [mb [Htry [Hslot_bool [Hvalid [Hin_output _]]]]].
      assert (Hslot : metablock_slot mb = s).
      {
        unfold metablock_for_slot in Hslot_bool.
        apply decidable.bool_decide_eq_true_1 in Hslot_bool.
        exact Hslot_bool.
      }
      assert
        (Houtput :
          mcp_event_outputs v (MOutputMvbaPropose s mb) ev).
      {
        unfold mcp_event_outputs.
        destruct ev as [ev_time ev_kind].
        simpl in Hkind |- *.
        rewrite Hkind.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          exact Hin_output.
        }
      }
      assert
        (Hproposed :
          mcp_mvba_proposed_by_time
            (pre_timer ++ ev :: post_timer) (te_time ev) v s mb).
      {
        exists ev.
        split.
        {
          exact Hev_in.
        }
        split.
        {
          constructor.
        }
        {
          exact Houtput.
        }
      }
      destruct
        (mcp_mvba_proposed_by_time_vector_in_log_by_time_adjacent
           (GST:=GST) (ell:=ell)
           (conductor_open_lag:=conductor_open_lag)
           (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
           (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
           (tr:=pre_timer ++ ev :: post_timer) (net:=net) (v:=v) (s:=s)
           (mb:=mb) (t:=te_time ev)
           Hexec Henv Hin Helig Hhonest Hlog_wf_property
           Hproposed Hvalid Hslot)
        as [decision_st_before Hlog_bridge].
      exists decision_st_before.
      exact Hlog_bridge.
    }
  Qed.

  Theorem mcp_vote_timer_event_vote_packet_delivered_if_retained_with_split
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v dst : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest v ->
    @honest_node Validator node_is_honest dst ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerVote s) ev ->
    In dst validators ->
    exists pre_timer post_timer net_before_timer net_after_timer
      (st_before : McpLocalStateT),
      tr = pre_timer ++ ev :: post_timer /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before_timer pre_timer /\
      @timed_step McpTimedParamsT
        net_before_timer net_after_timer ev /\
      @timed_step_star McpTimedParamsT net_after_timer net post_timer /\
      tn_state net_before_timer v = McpHonestState st_before /\
      (active_participating s st_before = true ->
       slot_deadline s <= local_clock v (te_time ev) ->
       mss_own_vote_sent (get_slot_state s st_before) = false ->
       GST <= te_time ev ->
       gst_delivery_deadline GST network_delta (te_time ev) <= tn_time net ->
       exists p,
         @sent_in_trace McpTimedParamsT p tr /\
         In p (@event_sent_packets McpTimedParamsT ev) /\
         tp_sender p = v /\
         tp_src p = v /\
         tp_dst p = dst /\
         tp_body p =
           MMsgVote
             (vote_message_for decrypt_share sign_entry
                v s (get_slot_state s st_before)) /\
         tp_sent_at p = te_time ev /\
         (@packet_retained_by_bounded_queue McpTimedParamsT
            queue_capacity p
            (gst_delivery_deadline GST network_delta (te_time ev)) tr ->
          @delivered_in_trace_by McpTimedParamsT
            p (gst_delivery_deadline GST network_delta (te_time ev)) tr)).
  Proof.
    intros Hexec Henv Hhonest_sender Hhonest_dst Hin Htimer Hdst_in.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre_timer [post_timer [net_before_timer [net_after_timer
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest_sender.
      rewrite Hhonest_sender.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before_timer) (tr:=pre_timer)
         v (st:=initial_mcp_local_state)
         Hprefix Hinit_state)
      as [st_before Hstate_before].
    exists pre_timer, post_timer, net_before_timer, net_after_timer,
      st_before.
    split; [ exact Htr | ].
    split; [ exact Hprefix | ].
    split; [ exact Hstep | ].
    split; [ exact Hsuffix | ].
    split; [ exact Hstate_before | ].
    intros Hactive Hdeadline Hnot_voted Hpost_gst Hdeadline_reached.
    destruct
      (mcp_vote_timer_step_sends_vote_packet
         (net_before:=net_before_timer) (net_after:=net_after_timer)
         (v:=v) dst s (ev:=ev) (st_before:=st_before)
         Hhonest_sender Hstep Hstate_before Htimer Hdst_in
         Hactive Hdeadline Hnot_voted)
      as [p [Hevent [Hsender [Hsrc [Hdst_packet [Hbody Hsent_at]]]]]].
    exists p.
    repeat split.
    {
      unfold sent_in_trace.
      exists ev.
      split.
      {
        exact Hin.
      }
      {
        exact Hevent.
      }
    }
    {
      exact Hevent.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      exact Hbody.
    }
    {
      exact Hsent_at.
    }
    {
      intro Hretained.
      assert (Hreliable : mcp_reliable_packet p).
      {
        unfold mcp_reliable_packet.
        split.
        {
          pose proof Hhonest_sender as Hhonest_packet_sender.
          rewrite <- Hsender in Hhonest_packet_sender.
          exact Hhonest_packet_sender.
        }
        {
          pose proof Hhonest_dst as Hhonest_packet_dst.
          rewrite <- Hdst_packet in Hhonest_packet_dst.
          exact Hhonest_packet_dst.
        }
      }
      pose proof (mcp_liveness_bounded_queue_synchrony Henv) as Hsync.
      unfold bounded_queue_delivery_after in Hsync.
      assert (Hsent_trace : @sent_in_trace McpTimedParamsT p tr).
      {
        unfold sent_in_trace.
        exists ev.
        split.
        {
          exact Hin.
        }
        {
          exact Hevent.
        }
      }
      assert (Hpost_gst_packet : GST <= tp_sent_at p).
      {
        rewrite Hsent_at.
        exact Hpost_gst.
      }
      assert
        (Hdeadline_packet :
          gst_delivery_deadline GST network_delta (tp_sent_at p) <=
          tn_time net).
      {
        rewrite Hsent_at.
        exact Hdeadline_reached.
      }
      assert
        (Hretained_packet :
          @packet_retained_by_bounded_queue McpTimedParamsT
            queue_capacity p
            (gst_delivery_deadline GST network_delta (tp_sent_at p)) tr).
      {
        rewrite Hsent_at.
        exact Hretained.
      }
      pose proof
        (Hsync p Hsent_trace Hreliable Hpost_gst_packet
           Hdeadline_packet Hretained_packet)
        as Hdelivered.
      assert
        (Hdeadline_eq :
          gst_delivery_deadline GST network_delta (tp_sent_at p) =
          gst_delivery_deadline GST network_delta (te_time ev)).
      {
        rewrite Hsent_at.
        reflexivity.
      }
      rewrite <- Hdeadline_eq.
      exact Hdelivered.
    }
  Qed.

  Theorem mcp_vote_timer_event_vote_observed_if_retained_and_receiver_active
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v dst : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest v ->
    @honest_node Validator node_is_honest dst ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerVote s) ev ->
    In dst validators ->
    exists sender_st_before : McpLocalStateT,
      active_participating s sender_st_before = true ->
      slot_deadline s <= local_clock v (te_time ev) ->
      mss_own_vote_sent (get_slot_state s sender_st_before) = false ->
      GST <= te_time ev ->
      gst_delivery_deadline GST network_delta (te_time ev) <= tn_time net ->
      exists p,
        @sent_in_trace McpTimedParamsT p tr /\
        In p (@event_sent_packets McpTimedParamsT ev) /\
        tp_sender p = v /\
        tp_src p = v /\
        tp_dst p = dst /\
        tp_body p =
          MMsgVote
            (vote_message_for decrypt_share sign_entry
               v s (get_slot_state s sender_st_before)) /\
        tp_sent_at p = te_time ev /\
        (@packet_retained_by_bounded_queue McpTimedParamsT
           queue_capacity p
           (gst_delivery_deadline GST network_delta (te_time ev)) tr ->
         exists deliver_ev deliver_outputs deliver_new_packets
           receiver_st_before receiver_st_after sent next_id next_id',
           In deliver_ev tr /\
           te_time deliver_ev <=
             gst_delivery_deadline GST network_delta (te_time ev) /\
           te_kind deliver_ev =
             @TimedEventDeliver
               McpTimedParamsT p deliver_outputs deliver_new_packets /\
           @honest_net_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _ _ _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries valid_chunk_message valid_vote_message
             valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate
             valid_fallback_vote valid_mvba_input valid_mvba_certificate
             try_fast_metablock try_fast_commit_certificate
             try_fallback_metablock
             (local_clock (tp_dst p) (te_time deliver_ev))
             (tp_dst p) (tp_src p) (tp_body p) receiver_st_before =
           (deliver_outputs, receiver_st_after, sent) /\
           @tag_packets_from McpTimedParamsT
             (te_time deliver_ev) next_id (tp_dst p) sent =
           (deliver_new_packets, next_id') /\
           (active_participating s receiver_st_before = true ->
            vote_seen
              (vote_message_for decrypt_share sign_entry
                 v s (get_slot_state s sender_st_before))
              (mss_votes (get_slot_state s receiver_st_after)) = true)).
  Proof.
    intros Hexec Henv Hhonest_sender Hhonest_dst Hin Htimer Hdst_in.
    destruct
      (mcp_vote_timer_event_vote_packet_delivered_if_retained_with_split
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) (dst:=dst) s ev
         Hexec Henv Hhonest_sender Hhonest_dst Hin Htimer Hdst_in)
      as [pre_timer Hsplit].
    destruct Hsplit as [post_timer Hsplit].
    destruct Hsplit as [net_before_timer Hsplit].
    destruct Hsplit as [net_after_timer Hsplit].
    destruct Hsplit as [sender_st_before Hsplit].
    destruct Hsplit as [_Htr Hsplit].
    destruct Hsplit as [_Hprefix Hsplit].
    destruct Hsplit as [_Hstep Hsplit].
    destruct Hsplit as [_Hsuffix Hsplit].
    destruct Hsplit as [_Hstate Hpacket].
    exists sender_st_before.
    intros Hactive Hdeadline Hnot_voted Hpost_gst Hdeadline_reached.
    destruct
      (Hpacket Hactive Hdeadline Hnot_voted Hpost_gst Hdeadline_reached)
      as [p [Hsent [Hevent [Hsender [Hsrc [Hdst_packet
        [Hbody [Hsent_at Hdelivered_if_retained]]]]]]]].
    exists p.
    repeat split.
    {
      exact Hsent.
    }
    {
      exact Hevent.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      exact Hbody.
    }
    {
      exact Hsent_at.
    }
    {
      intro Hretained.
      destruct (Hdelivered_if_retained Hretained)
        as [deliver_ev [Hin_deliver [Hdelivered_event Hdeliver_time]]].
      unfold delivered_in_event in Hdelivered_event.
      destruct (te_kind deliver_ev)
        as [p_del deliver_outputs deliver_new_packets
           | h inp outputs new_packets
           | h outputs new_packets timer_commands
           | h timer outputs new_packets timer_commands
           | p_drop
           |] eqn:Hdeliver_kind;
        try contradiction.
      subst p_del.
      set
        (vote :=
           vote_message_for decrypt_share sign_entry
             v s (get_slot_state s sender_st_before)).
      assert (Hbody_vote : tp_body p = MMsgVote vote).
      {
        subst vote.
        exact Hbody.
      }
      assert
        (Hmember :
          validator_member validators (vote_message_voter vote) = true).
      {
        subst vote.
        simpl.
        unfold validator_member.
        apply existsb_exists.
        exists v.
        split.
        {
          apply validators_all.
        }
        {
          apply decidable.bool_decide_eq_true_2.
          reflexivity.
        }
      }
      assert
        (Hvalid :
          valid_vote_message (vote_message_voter vote) vote = true).
      {
        subst vote.
        simpl.
        exact
          (mcp_liveness_honest_votes_verify
             Henv (v:=v) s
             (get_slot_state s sender_st_before) Hhonest_sender).
      }
      assert
        (Hhonest_packet_dst :
          @honest_node Validator node_is_honest (tp_dst p)).
      {
        rewrite Hdst_packet.
        exact Hhonest_dst.
      }
      destruct
        (mcp_liveness_honest_deliver_vote_packet_seen_if_active
           (tr:=tr) (net:=net) (p:=p) (outputs:=deliver_outputs)
           (new_packets:=deliver_new_packets) deliver_ev
           Hexec Hhonest_packet_dst Hin_deliver Hdeliver_kind
           Hbody_vote Hmember Hvalid)
        as [receiver_st_before [receiver_st_after [sent
          [next_id [next_id' [Hhandler [Htag Hseen_if_active]]]]]]].
      exists deliver_ev, deliver_outputs, deliver_new_packets,
        receiver_st_before, receiver_st_after, sent, next_id, next_id'.
      repeat split.
      {
        exact Hin_deliver.
      }
      {
        exact Hdeliver_time.
      }
      {
        exact Hdeliver_kind.
      }
      {
        exact Hhandler.
      }
      {
        exact Htag.
      }
      {
        intro Hreceiver_active.
        subst vote.
        exact (Hseen_if_active Hreceiver_active).
      }
    }
  Qed.

  Theorem mcp_fallback_timer_event_fallback_vote_packet_delivered_if_retained
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v dst : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest v ->
    @honest_node Validator node_is_honest dst ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerFallback s) ev ->
    In dst validators ->
    exists st_before slot_state_after_vote sent_vote,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      forall fallback_vote sent_chunks,
        @fallback_vote_and_messages_for
          Validator Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          sign_fallback_entry sign_fallback_slot
          v s slot_state_after_vote =
          (fallback_vote, sent_chunks) ->
        @active_participating
          Validator Payload Root Chunk MerkleProof Share Sig _
          s st_before = true ->
        slot_deadline s + phase_gap <= local_clock v (te_time ev) ->
        mss_path_vote slot_state_after_vote = PathVoteNone ->
        vote_quorum_reached validators (mss_votes slot_state_after_vote) =
          true ->
        GST <= te_time ev ->
        gst_delivery_deadline GST network_delta (te_time ev) <= tn_time net ->
        exists p,
          @sent_in_trace McpTimedParamsT p tr /\
          In p (@event_sent_packets McpTimedParamsT ev) /\
          tp_sender p = v /\
          tp_src p = v /\
          tp_dst p = dst /\
          tp_body p = MMsgFallbackVote fallback_vote /\
          tp_sent_at p = te_time ev /\
          (@packet_retained_by_bounded_queue McpTimedParamsT
             queue_capacity p
             (gst_delivery_deadline GST network_delta (te_time ev)) tr ->
           @delivered_in_trace_by McpTimedParamsT
             p (gst_delivery_deadline GST network_delta (te_time ev)) tr).
  Proof.
    intros Hexec Henv Hhonest_sender Hhonest_dst Hin Htimer Hdst_in.
    destruct
      (@mcp_fallback_timer_event_sends_fallback_vote_packet
         tr net v dst s ev
         Hexec Hhonest_sender Hin Htimer Hdst_in)
      as [st_before [slot_state_after_vote [sent_vote
        [Hvote_step Hpacket]]]].
    exists st_before, slot_state_after_vote, sent_vote.
    split.
    {
      exact Hvote_step.
    }
    intros fallback_vote sent_chunks Hfallback_vote Hactive Hdeadline
      Hpath Hquorum Hpost_gst Hdeadline_reached.
    destruct
      (Hpacket fallback_vote sent_chunks Hfallback_vote Hactive
         Hdeadline Hpath Hquorum)
      as [p [Hsent [Hevent [Hsender [Hsrc [Hdst_packet
        [Hbody Hsent_at]]]]]]].
    exists p.
    repeat split.
    {
      exact Hsent.
    }
    {
      exact Hevent.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      exact Hbody.
    }
    {
      exact Hsent_at.
    }
    {
      intro Hretained.
      rewrite <- Hsent_at in Hpost_gst.
      rewrite <- Hsent_at in Hdeadline_reached.
      rewrite <- Hsent_at in Hretained.
      rewrite <- Hsent_at.
      assert (Hreliable : mcp_reliable_packet p).
      {
        unfold mcp_reliable_packet.
        split.
        {
          pose proof Hhonest_sender as Hhonest_sender'.
          rewrite <- Hsender in Hhonest_sender'.
          exact Hhonest_sender'.
        }
        {
          pose proof Hhonest_dst as Hhonest_dst'.
          rewrite <- Hdst_packet in Hhonest_dst'.
          exact Hhonest_dst'.
        }
      }
      pose proof (mcp_liveness_bounded_queue_synchrony Henv) as Hsync.
      unfold bounded_queue_delivery_after in Hsync.
      eapply Hsync.
      {
        exact Hsent.
      }
      {
        exact Hreliable.
      }
      {
        exact Hpost_gst.
      }
      {
        exact Hdeadline_reached.
      }
      {
        exact Hretained.
      }
    }
  Qed.

  Theorem
    mcp_fallback_timer_event_fallback_vote_observed_if_retained_and_receiver_active
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v dst : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest v ->
    @honest_node Validator node_is_honest dst ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerFallback s) ev ->
    In dst validators ->
    exists st_before slot_state_after_vote sent_vote,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      forall fallback_vote sent_chunks,
        @fallback_vote_and_messages_for
          Validator Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          sign_fallback_entry sign_fallback_slot
          v s slot_state_after_vote =
          (fallback_vote, sent_chunks) ->
        @active_participating
          Validator Payload Root Chunk MerkleProof Share Sig _
          s st_before = true ->
        slot_deadline s + phase_gap <= local_clock v (te_time ev) ->
        mss_path_vote slot_state_after_vote = PathVoteNone ->
        vote_quorum_reached validators (mss_votes slot_state_after_vote) =
          true ->
        GST <= te_time ev ->
        gst_delivery_deadline GST network_delta (te_time ev) <= tn_time net ->
        exists p,
          @sent_in_trace McpTimedParamsT p tr /\
          In p (@event_sent_packets McpTimedParamsT ev) /\
          tp_sender p = v /\
          tp_src p = v /\
          tp_dst p = dst /\
          tp_body p = MMsgFallbackVote fallback_vote /\
          tp_sent_at p = te_time ev /\
          (@packet_retained_by_bounded_queue McpTimedParamsT
             queue_capacity p
             (gst_delivery_deadline GST network_delta (te_time ev)) tr ->
           exists deliver_ev deliver_outputs deliver_new_packets
             receiver_st_before receiver_st_after sent next_id next_id',
             In deliver_ev tr /\
             te_time deliver_ev <=
               gst_delivery_deadline GST network_delta (te_time ev) /\
             te_kind deliver_ev =
               @TimedEventDeliver
                 McpTimedParamsT p deliver_outputs deliver_new_packets /\
             @honest_net_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _ _ _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries valid_chunk_message valid_vote_message
               valid_fast_metablock valid_commit_vote
               valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input valid_mvba_certificate
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               (local_clock (tp_dst p) (te_time deliver_ev))
               (tp_dst p) (tp_src p) (tp_body p) receiver_st_before =
             (deliver_outputs, receiver_st_after, sent) /\
             @tag_packets_from McpTimedParamsT
               (te_time deliver_ev) next_id (tp_dst p) sent =
             (deliver_new_packets, next_id') /\
             (active_participating
                (fallback_vote_slot fallback_vote) receiver_st_before = true ->
              fallback_vote_seen fallback_vote
                (mss_fallback_votes
                   (get_slot_state
                      (fallback_vote_slot fallback_vote)
                      receiver_st_after)) = true)).
  Proof.
    intros Hexec Henv Hhonest_sender Hhonest_dst Hin Htimer Hdst_in.
    destruct
      (mcp_fallback_timer_event_fallback_vote_packet_delivered_if_retained
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) (dst:=dst) s ev
         Hexec Henv Hhonest_sender Hhonest_dst Hin Htimer Hdst_in)
      as [st_before [slot_state_after_vote [sent_vote
        [Hvote_step Hpacket]]]].
    exists st_before, slot_state_after_vote, sent_vote.
    split.
    {
      exact Hvote_step.
    }
    intros fallback_vote sent_chunks Hfallback_vote Hactive Hdeadline
      Hpath Hquorum Hpost_gst Hdeadline_reached.
    destruct
      (Hpacket fallback_vote sent_chunks Hfallback_vote Hactive
         Hdeadline Hpath Hquorum Hpost_gst Hdeadline_reached)
      as [p [Hsent [Hevent [Hsender [Hsrc [Hdst_packet
        [Hbody [Hsent_at Hdelivered_if_retained]]]]]]]].
    exists p.
    repeat split.
    {
      exact Hsent.
    }
    {
      exact Hevent.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      exact Hbody.
    }
    {
      exact Hsent_at.
    }
    {
      intro Hretained.
      destruct (Hdelivered_if_retained Hretained)
        as [deliver_ev [Hin_deliver [Hdelivered_event Hdeliver_time]]].
      unfold delivered_in_event in Hdelivered_event.
      destruct (te_kind deliver_ev)
        as [p_del deliver_outputs deliver_new_packets
           | h inp outputs new_packets
           | h outputs new_packets timer_commands
           | h timer outputs new_packets timer_commands
           | p_drop
           |] eqn:Hdeliver_kind;
        try contradiction.
      subst p_del.
      assert
        (Hvoter : fallback_vote_voter fallback_vote = v).
      {
        unfold fallback_vote_and_messages_for in Hfallback_vote.
        destruct
          (fallback_evidence_and_messages_for_proposers
             validators fallback_reencoded_chunk
             fallback_reencoded_merkle_proof fallback_decoded_root
             sign_fallback_entry v s
             slot_state_after_vote (slot_proposers s))
          as [evidence messages].
        inversion Hfallback_vote; subst; clear Hfallback_vote.
        reflexivity.
      }
      assert
        (Hmember :
          validator_member validators
            (fallback_vote_voter fallback_vote) = true).
      {
        rewrite Hvoter.
        unfold validator_member.
        apply existsb_exists.
        exists v.
        split.
        {
          apply validators_all.
        }
        {
          apply decidable.bool_decide_eq_true_2.
          reflexivity.
        }
      }
      assert
        (Hvalid :
          valid_fallback_vote
            (fallback_vote_voter fallback_vote) fallback_vote = true).
      {
        assert
          (Hfallback_for :
            @fallback_vote_for
              Validator Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _
              validators fallback_reencoded_chunk
              fallback_reencoded_merkle_proof fallback_decoded_root
              sign_fallback_entry sign_fallback_slot
              v s slot_state_after_vote = fallback_vote).
        {
          unfold fallback_vote_for.
          rewrite Hfallback_vote.
          reflexivity.
        }
        rewrite Hvoter.
        rewrite <- Hfallback_for.
        exact
          (mcp_liveness_honest_fallback_votes_verify
             Henv (v:=v) s slot_state_after_vote Hhonest_sender).
      }
      assert
        (Hhonest_packet_dst :
          @honest_node Validator node_is_honest (tp_dst p)).
      {
        rewrite Hdst_packet.
        exact Hhonest_dst.
      }
      destruct
        (mcp_liveness_honest_deliver_fallback_vote_packet_seen_if_active
           (tr:=tr) (net:=net) (p:=p) (outputs:=deliver_outputs)
           (new_packets:=deliver_new_packets) deliver_ev
           Hexec Hhonest_packet_dst Hin_deliver Hdeliver_kind
           Hbody Hmember Hvalid)
        as [receiver_st_before [receiver_st_after [sent
          [next_id [next_id' [Hhandler [Htag Hseen_if_active]]]]]]].
      exists deliver_ev, deliver_outputs, deliver_new_packets,
        receiver_st_before, receiver_st_after, sent, next_id, next_id'.
      repeat split.
      {
        exact Hin_deliver.
      }
      {
        exact Hdeliver_time.
      }
      {
        exact Hdeliver_kind.
      }
      {
        exact Hhandler.
      }
      {
        exact Htag.
      }
      {
        intro Hreceiver_active.
        exact (Hseen_if_active Hreceiver_active).
      }
    }
  Qed.

  Theorem
    mcp_fast_block_delivery_commit_vote_packet_delivered_if_retained
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (p_fast : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_fast : McpEventT)
      (s : SlotT) (mb : MetaBlockT) (dst : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest (tp_dst p_fast) ->
    @honest_node Validator node_is_honest dst ->
    In ev_fast tr ->
    te_kind ev_fast =
      @TimedEventDeliver McpTimedParamsT p_fast outputs new_packets ->
    tp_body p_fast = MMsgFastBlock s mb ->
    valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    In dst validators ->
    exists receiver_st_before : McpLocalStateT,
      active_participating s receiver_st_before = true ->
      mss_fast_block_sent (get_slot_state s receiver_st_before) = false ->
      mss_path_vote (get_slot_state s receiver_st_before) = PathVoteNone ->
      GST <= te_time ev_fast ->
      gst_delivery_deadline GST network_delta (te_time ev_fast) <=
        tn_time net ->
      exists p_commit,
        @sent_in_trace McpTimedParamsT p_commit tr /\
        In p_commit (@event_sent_packets McpTimedParamsT ev_fast) /\
        tp_sender p_commit = tp_dst p_fast /\
        tp_src p_commit = tp_dst p_fast /\
        tp_dst p_commit = dst /\
        tp_body p_commit =
          MMsgCommitVote
            (mkCommitVoteRecord
               s (tp_dst p_fast) (metablock_entries mb)
               (sign_commit_entries
                  (tp_dst p_fast) s (metablock_entries mb))) /\
        tp_sent_at p_commit = te_time ev_fast /\
        (@packet_retained_by_bounded_queue McpTimedParamsT
           queue_capacity p_commit
           (gst_delivery_deadline GST network_delta (te_time ev_fast)) tr ->
         @delivered_in_trace_by McpTimedParamsT
           p_commit
           (gst_delivery_deadline GST network_delta (te_time ev_fast)) tr).
  Proof.
    intros Hexec Henv Hhonest_sender Hhonest_dst Hin Hdeliver Hbody
      Hvalid Hslot Hdst.
    assert
      (Hfast_block_packet :
        exists receiver_st_before : McpLocalStateT,
          active_participating s receiver_st_before = true ->
          mss_fast_block_sent
            (get_slot_state s receiver_st_before) = false ->
          mss_path_vote
            (get_slot_state s receiver_st_before) = PathVoteNone ->
          exists p_commit,
            @sent_in_trace McpTimedParamsT p_commit tr /\
            In p_commit (@event_sent_packets McpTimedParamsT ev_fast) /\
            tp_sender p_commit = tp_dst p_fast /\
            tp_src p_commit = tp_dst p_fast /\
            tp_dst p_commit = dst /\
            tp_body p_commit =
              MMsgCommitVote
                (mkCommitVoteRecord
                   s (tp_dst p_fast) (metablock_entries mb)
                   (sign_commit_entries
                      (tp_dst p_fast) s (metablock_entries mb))) /\
            tp_sent_at p_commit = te_time ev_fast).
    {
      eapply mcp_liveness_honest_deliver_fast_block_commit_vote_packet_if_active.
      {
        exact Hexec.
      }
      {
        exact Hhonest_sender.
      }
      {
        exact Hin.
      }
      {
        exact Hdeliver.
      }
      {
        exact Hbody.
      }
      {
        exact Hvalid.
      }
      {
        exact Hslot.
      }
      {
        exact Hdst.
      }
    }
    destruct Hfast_block_packet as [receiver_st_before Hpacket].
    exists receiver_st_before.
    intros Hactive Hnot_sent Hpath Hpost_gst Hdeadline_reached.
    destruct (Hpacket Hactive Hnot_sent Hpath)
      as [p_commit [Hsent [Hevent [Hsender [Hsrc [Hdst_packet
        [Hbody_commit Hsent_at]]]]]]].
    exists p_commit.
    repeat split.
    {
      exact Hsent.
    }
    {
      exact Hevent.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      exact Hbody_commit.
    }
    {
      exact Hsent_at.
    }
    {
      intro Hretained.
      rewrite <- Hsent_at in Hpost_gst.
      rewrite <- Hsent_at in Hdeadline_reached.
      rewrite <- Hsent_at in Hretained.
      rewrite <- Hsent_at.
      assert (Hreliable : mcp_reliable_packet p_commit).
      {
        unfold mcp_reliable_packet.
        split.
        {
          pose proof Hhonest_sender as Hhonest_sender'.
          rewrite <- Hsender in Hhonest_sender'.
          exact Hhonest_sender'.
        }
        {
          pose proof Hhonest_dst as Hhonest_dst'.
          rewrite <- Hdst_packet in Hhonest_dst'.
          exact Hhonest_dst'.
        }
      }
      pose proof (mcp_liveness_bounded_queue_synchrony Henv) as Hsync.
      unfold bounded_queue_delivery_after in Hsync.
      eapply Hsync.
      {
        exact Hsent.
      }
      {
        exact Hreliable.
      }
      {
        exact Hpost_gst.
      }
      {
        exact Hdeadline_reached.
      }
      {
        exact Hretained.
      }
    }
  Qed.

  Theorem
    mcp_fast_block_delivery_commit_vote_observed_if_retained_and_receiver_active
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (p_fast : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_fast : McpEventT)
      (s : SlotT) (mb : MetaBlockT) (dst : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest (tp_dst p_fast) ->
    @honest_node Validator node_is_honest dst ->
    In ev_fast tr ->
    te_kind ev_fast =
      @TimedEventDeliver McpTimedParamsT p_fast outputs new_packets ->
    tp_body p_fast = MMsgFastBlock s mb ->
    valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    In dst validators ->
    exists fast_receiver_st_before : McpLocalStateT,
      active_participating s fast_receiver_st_before = true ->
      mss_fast_block_sent
        (get_slot_state s fast_receiver_st_before) = false ->
      mss_path_vote
        (get_slot_state s fast_receiver_st_before) = PathVoteNone ->
      GST <= te_time ev_fast ->
      gst_delivery_deadline GST network_delta (te_time ev_fast) <=
        tn_time net ->
      exists p_commit,
        @sent_in_trace McpTimedParamsT p_commit tr /\
        In p_commit (@event_sent_packets McpTimedParamsT ev_fast) /\
        tp_sender p_commit = tp_dst p_fast /\
        tp_src p_commit = tp_dst p_fast /\
        tp_dst p_commit = dst /\
        tp_body p_commit =
          MMsgCommitVote
            (mkCommitVoteRecord
               s (tp_dst p_fast) (metablock_entries mb)
               (sign_commit_entries
                  (tp_dst p_fast) s (metablock_entries mb))) /\
        tp_sent_at p_commit = te_time ev_fast /\
        (@packet_retained_by_bounded_queue McpTimedParamsT
           queue_capacity p_commit
           (gst_delivery_deadline GST network_delta (te_time ev_fast)) tr ->
         exists deliver_ev deliver_outputs deliver_new_packets
           receiver_st_before receiver_st_after sent next_id next_id',
           In deliver_ev tr /\
           te_time deliver_ev <=
             gst_delivery_deadline GST network_delta (te_time ev_fast) /\
           te_kind deliver_ev =
             @TimedEventDeliver
               McpTimedParamsT p_commit
               deliver_outputs deliver_new_packets /\
           @honest_net_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _ _ _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries valid_chunk_message valid_vote_message
             valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate
             valid_fallback_vote valid_mvba_input valid_mvba_certificate
             try_fast_metablock try_fast_commit_certificate
             try_fallback_metablock
             (local_clock (tp_dst p_commit) (te_time deliver_ev))
             (tp_dst p_commit) (tp_src p_commit)
             (tp_body p_commit) receiver_st_before =
           (deliver_outputs, receiver_st_after, sent) /\
           @tag_packets_from McpTimedParamsT
             (te_time deliver_ev) next_id (tp_dst p_commit) sent =
           (deliver_new_packets, next_id') /\
           (active_participating s receiver_st_before = true ->
            commit_vote_seen
              (mkCommitVoteRecord
                 s (tp_dst p_fast) (metablock_entries mb)
                 (sign_commit_entries
                    (tp_dst p_fast) s (metablock_entries mb)))
              (mss_commit_votes
                 (get_slot_state s receiver_st_before)) = false ->
            commit_vote_seen
              (mkCommitVoteRecord
                 s (tp_dst p_fast) (metablock_entries mb)
                 (sign_commit_entries
                    (tp_dst p_fast) s (metablock_entries mb)))
              (mss_commit_votes
                 (get_slot_state s receiver_st_after)) = true)).
  Proof.
    intros Hexec Henv Hhonest_sender Hhonest_dst Hin Hdeliver Hbody
      Hvalid Hslot Hdst.
    assert
      (Hfast_block_packet :
        exists fast_receiver_st_before : McpLocalStateT,
          active_participating s fast_receiver_st_before = true ->
          mss_fast_block_sent
            (get_slot_state s fast_receiver_st_before) = false ->
          mss_path_vote
            (get_slot_state s fast_receiver_st_before) = PathVoteNone ->
          GST <= te_time ev_fast ->
          gst_delivery_deadline GST network_delta (te_time ev_fast) <=
            tn_time net ->
          exists p_commit,
            @sent_in_trace McpTimedParamsT p_commit tr /\
            In p_commit (@event_sent_packets McpTimedParamsT ev_fast) /\
            tp_sender p_commit = tp_dst p_fast /\
            tp_src p_commit = tp_dst p_fast /\
            tp_dst p_commit = dst /\
            tp_body p_commit =
              MMsgCommitVote
                (mkCommitVoteRecord
                   s (tp_dst p_fast) (metablock_entries mb)
                   (sign_commit_entries
                      (tp_dst p_fast) s (metablock_entries mb))) /\
            tp_sent_at p_commit = te_time ev_fast /\
            (@packet_retained_by_bounded_queue McpTimedParamsT
               queue_capacity p_commit
               (gst_delivery_deadline GST network_delta (te_time ev_fast)) tr ->
             @delivered_in_trace_by McpTimedParamsT
               p_commit
               (gst_delivery_deadline GST network_delta (te_time ev_fast)) tr)).
    {
      eapply mcp_fast_block_delivery_commit_vote_packet_delivered_if_retained.
      {
        exact Hexec.
      }
      {
        exact Henv.
      }
      {
        exact Hhonest_sender.
      }
      {
        exact Hhonest_dst.
      }
      {
        exact Hin.
      }
      {
        exact Hdeliver.
      }
      {
        exact Hbody.
      }
      {
        exact Hvalid.
      }
      {
        exact Hslot.
      }
      {
        exact Hdst.
      }
    }
    destruct Hfast_block_packet as [fast_receiver_st_before Hpacket].
    exists fast_receiver_st_before.
    intros Hactive Hnot_sent Hpath Hpost_gst Hdeadline_reached.
    destruct
      (Hpacket Hactive Hnot_sent Hpath Hpost_gst Hdeadline_reached)
      as [p_commit [Hsent [Hevent [Hsender [Hsrc [Hdst_packet
        [Hbody_commit [Hsent_at Hdelivered_if_retained]]]]]]]].
    exists p_commit.
    repeat split.
    {
      exact Hsent.
    }
    {
      exact Hevent.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      exact Hbody_commit.
    }
    {
      exact Hsent_at.
    }
    {
      intro Hretained.
      destruct (Hdelivered_if_retained Hretained)
        as [deliver_ev [Hin_deliver [Hdelivered_event Hdeliver_time]]].
      unfold delivered_in_event in Hdelivered_event.
      destruct (te_kind deliver_ev)
        as [p_deliver deliver_outputs deliver_new_packets
           | h inp input_outputs input_packets
           | h startup_outputs startup_packets startup_timer_commands
           | h timer timer_outputs timer_packets timer_commands
           | p_drop
           |] eqn:Hdeliver_kind;
        try contradiction.
      subst p_deliver.
      set
        (vote :=
           mkCommitVoteRecord
             s (tp_dst p_fast) (metablock_entries mb)
             (sign_commit_entries
                (tp_dst p_fast) s (metablock_entries mb))).
      assert (Hbody_vote : tp_body p_commit = MMsgCommitVote vote).
      {
        subst vote.
        exact Hbody_commit.
      }
      assert
        (Hmember :
          validator_member validators (commit_vote_voter vote) = true).
      {
        subst vote.
        simpl.
        unfold validator_member.
        apply existsb_exists.
        exists (tp_dst p_fast).
        split.
        {
          apply validators_all.
        }
        {
          apply decidable.bool_decide_eq_true_2.
          reflexivity.
        }
      }
      assert
        (Hvalid_commit :
          valid_commit_vote (commit_vote_voter vote) vote = true).
      {
        subst vote.
        simpl.
        exact
          (mcp_liveness_honest_commit_votes_verify
             Henv (v:=tp_dst p_fast) s (metablock_entries mb)
             Hhonest_sender).
      }
      assert
        (Hhonest_packet_dst :
          @honest_node Validator node_is_honest (tp_dst p_commit)).
      {
        rewrite Hdst_packet.
        exact Hhonest_dst.
      }
      destruct
        (mcp_liveness_honest_deliver_commit_vote_packet_seen_if_active
           (tr:=tr) (net:=net) (p:=p_commit)
           (outputs:=deliver_outputs)
           (new_packets:=deliver_new_packets) deliver_ev
           Hexec Hhonest_packet_dst Hin_deliver Hdeliver_kind
           Hbody_vote Hmember Hvalid_commit)
        as [receiver_st_before [receiver_st_after [sent
          [next_id [next_id' [Hhandler [Htag Hseen_if_active]]]]]]].
      exists deliver_ev, deliver_outputs, deliver_new_packets,
        receiver_st_before, receiver_st_after, sent, next_id, next_id'.
      repeat split.
      {
        exact Hin_deliver.
      }
      {
        exact Hdeliver_time.
      }
      {
        exact Hdeliver_kind.
      }
      {
        exact Hhandler.
      }
      {
        exact Htag.
      }
      {
        intros Hreceiver_active Hnot_seen.
        subst vote.
        exact (Hseen_if_active Hreceiver_active Hnot_seen).
      }
    }
  Qed.

  Theorem mcp_liveness_conductor_open_schedules_phase_timers
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    exists ev,
      In ev tr /\
      mcp_open_slot_input_event v s ev /\
      mcp_event_outputs v (MOutputOpened s) ev /\
      mcp_slot_phase_timers_scheduled v s ev /\
      te_time ev <= slot_start network_delta s + conductor_open_lag.
  Proof.
    intros Hexec Henv Hin Helig Hhonest.
    destruct
      (mcp_liveness_conductor_opens_watched_slots
         Henv Hin Helig Hhonest)
      as [ev [Hev_in [Hinput [Hopened Htime]]]].
    exists ev.
    split; [ exact Hev_in | ].
    split; [ exact Hinput | ].
    split; [ exact Hopened | ].
    split.
    {
      eapply mcp_open_slot_input_event_schedules_phase_timers; eauto.
    }
    {
      exact Htime.
    }
  Qed.

  Lemma mcp_liveness_network_delta_le_watched_slot_deadline
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) :
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    network_delta <= slot_deadline s.
  Proof using Type.
    intros Henv Hin.
    pose proof (mcp_liveness_slot_schedule Henv) as Hschedule.
    pose proof (mcp_liveness_watched_slots_scheduled Henv s Hin) as Hslot.
    unfold mcp_slot_in_schedule, slot_in_schedule in Hslot.
    destruct Hslot as [_Hslot_number_pos Hslot_eq].
    destruct Hschedule as [Hschedule_wf _ Hfirst_deadline].
    unfold slot_schedule_wf in Hschedule_wf.
    destruct Hschedule_wf as [_ [_ Hdeadlines_monotone]].
    destruct (decide (slot_number s = 1)) as [Hfirst | Hlater].
    {
      rewrite <- Hslot_eq.
      rewrite Hfirst.
      exact Hfirst_deadline.
    }
    {
      rewrite <- Hslot_eq.
      transitivity (slot_deadline (slot_at 1)).
      {
        exact Hfirst_deadline.
      }
      {
        apply Hdeadlines_monotone; lia.
      }
    }
  Qed.

  Lemma mcp_liveness_conductor_open_before_vote_time
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    exists ev_open,
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      forall ev_vote : McpEventT,
        slot_deadline s <= te_time ev_vote ->
        te_time ev_open <= te_time ev_vote.
  Proof using Type.
    intros Hexec Henv Hin Helig Hhonest.
    pose proof (mcp_liveness_open_lag_within_network_delta Henv)
      as Hopen_lag.
    destruct
      (mcp_liveness_conductor_open_schedules_phase_timers
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=v)
         Hexec Henv Hin Helig Hhonest)
      as [ev_open [Hopen_in [Hinput [Hopened [_ Hopen_time]]]]].
    exists ev_open.
    split; [ exact Hopen_in | ].
    split; [ exact Hinput | ].
    split; [ exact Hopened | ].
    intros ev_vote Hvote_lower.
    pose proof
      (mcp_liveness_network_delta_le_watched_slot_deadline
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) s
         Henv Hin)
      as Hdeadline.
    assert (Hopen_before_deadline : te_time ev_open <= slot_deadline s).
    {
      transitivity (slot_start network_delta s + network_delta).
      {
        lia.
      }
      {
        unfold slot_start.
        rewrite PeanoNat.Nat.sub_add by exact Hdeadline.
        reflexivity.
      }
    }
    lia.
  Qed.

  Definition mcp_slot_phase_timer_for
      (s : SlotT) (tm : McpTimerT) : Prop :=
    tm = MTimerSlotStart s \/
    tm = MTimerVote s \/
    tm = MTimerFallback s \/
    tm = MTimerMvba s.

  Definition mcp_phase_timer_due_time
      (conductor_open_lag : nat) (s : SlotT) (tm : McpTimerT) : nat :=
    match tm with
    | MTimerSlotStart _ =>
        slot_start network_delta s + conductor_open_lag +
          2 * clock_epsilon
    | MTimerVote _ =>
        slot_start network_delta s + conductor_open_lag + phase_gap
    | MTimerFallback _ =>
        slot_start network_delta s + conductor_open_lag + 2 * phase_gap
    | MTimerMvba _ =>
        slot_start network_delta s + conductor_open_lag + 3 * phase_gap
    end.

  Definition mcp_phase_timer_guard_time
      (s : SlotT) (tm : McpTimerT) : nat :=
    match tm with
    | MTimerSlotStart _ =>
        slot_start network_delta s
    | MTimerVote _ =>
        slot_deadline s
    | MTimerFallback _ =>
        slot_deadline s + phase_gap
    | MTimerMvba _ =>
        slot_deadline s + 2 * phase_gap
    end.

  Lemma mcp_timer_fired_after_schedule_before_dec :
    forall v tm due_time ev_sched tr,
      { @timer_fired_after_schedule_before
          McpTimedParamsT v tm due_time ev_sched tr } +
      { ~ @timer_fired_after_schedule_before
          McpTimedParamsT v tm due_time ev_sched tr }.
  Proof.
    intros v tm due_time ev_sched tr.
    induction tr as [| ev tr IH].
    {
      right.
      intros [ev_fire [Hin _]].
      contradiction.
    }
    destruct IH as [Htail | Htail].
    {
      left.
      destruct Htail as [ev_fire [Hin Hfire]].
      exists ev_fire.
      split.
      {
        right.
        exact Hin.
      }
      {
        exact Hfire.
      }
    }
    destruct ev as [ev_time ev_kind].
    destruct ev_kind as
      [delivered outputs packets
      | h inp outputs packets timer_commands
      | h outputs packets timer_commands
      | h tm' outputs packets timer_commands
      | dropped
      | ];
      try
        (right;
         intros [ev_fire [[Heq | Hin] [Htimer_fire [Hge Hlt]]]];
         [subst ev_fire; simpl in Htimer_fire; contradiction
         | apply Htail; exists ev_fire; split; [exact Hin |];
           repeat split; assumption]).
    destruct (decide (h = v)) as [Heq_h | Hneq_h].
    {
      destruct (decide (tm' = tm)) as [Heq_tm | Hneq_tm].
      {
        destruct
          (decide
             (te_time ev_sched <= ev_time /\ ev_time < due_time))
          as [Htime | Hnot_time].
        {
          left.
          exists
            {|
              te_time := ev_time;
              te_kind :=
                TimedEventTimer h tm' outputs packets timer_commands;
            |}.
          split.
          {
            left.
            reflexivity.
          }
          {
            destruct Htime as [Hge Hlt].
            subst h tm'.
            simpl.
            repeat split; assumption.
          }
        }
        {
          right.
          intros [ev_fire [[Heq | Hin] [Htimer_fire [Hge Hlt]]]].
          {
            subst ev_fire.
            apply Hnot_time.
            simpl in *.
            split; assumption.
          }
          {
            apply Htail.
            exists ev_fire.
            split; [ exact Hin | ].
            repeat split; assumption.
          }
        }
      }
      {
        right.
        intros [ev_fire [[Heq | Hin] [Htimer_fire [Hge Hlt]]]].
        {
          subst ev_fire.
          simpl in Htimer_fire.
          destruct Htimer_fire as [_ Htm].
          contradiction.
        }
        {
          apply Htail.
          exists ev_fire.
          split; [ exact Hin | ].
          repeat split; assumption.
        }
      }
    }
    {
      right.
      intros [ev_fire [[Heq | Hin] [Htimer_fire [Hge Hlt]]]].
      {
        subst ev_fire.
        simpl in Htimer_fire.
        destruct Htimer_fire as [Hv _].
        contradiction.
      }
      {
        apply Htail.
        exists ev_fire.
        split; [ exact Hin | ].
        repeat split; assumption.
      }
    }
  Qed.

  Lemma mcp_liveness_phase_timer_guard_before_due
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (tm : McpTimerT) :
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_slot_phase_timer_for s tm ->
    mcp_phase_timer_guard_time s tm <=
      mcp_phase_timer_due_time conductor_open_lag s tm.
  Proof.
    intros Henv Hin Hphase_timer.
    assert
      (Hdeadline_start :
        slot_deadline s <= slot_start network_delta s + network_delta).
    {
      pose proof (mcp_liveness_slot_schedule Henv) as Hschedule.
      pose proof (mcp_liveness_watched_slots_scheduled Henv s Hin) as Hslot.
      unfold mcp_slot_in_schedule, slot_in_schedule in Hslot.
      destruct Hslot as [Hslot_number_pos Hslot_eq].
      destruct Hschedule as [Hschedule_wf _ Hfirst_deadline].
      unfold slot_schedule_wf in Hschedule_wf.
      destruct Hschedule_wf as [_ [_ Hdeadlines_monotone]].
      assert (Hnetwork_delta_deadline : network_delta <= slot_deadline s).
      {
        destruct (decide (slot_number s = 1)) as [Hfirst | Hlater].
        {
          rewrite <- Hslot_eq.
          rewrite Hfirst.
          exact Hfirst_deadline.
        }
        {
          rewrite <- Hslot_eq.
          transitivity (slot_deadline (slot_at 1)).
          {
            exact Hfirst_deadline.
          }
          {
            apply Hdeadlines_monotone; lia.
          }
        }
      }
      unfold slot_start.
      lia.
    }
    pose proof (mcp_liveness_phase_gap_sufficient Henv) as Hphase_gap.
    unfold mcp_timer_reaction_lag in Hphase_gap.
    unfold mcp_slot_phase_timer_for in Hphase_timer.
    unfold mcp_phase_timer_guard_time, mcp_phase_timer_due_time.
    destruct Hphase_timer as
      [Htimer | [Htimer | [Htimer | Htimer]]];
      subst tm;
    lia.
  Qed.

  Theorem mcp_liveness_open_phase_timer_fires_if_pending
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) (tm : McpTimerT)
      (ev_open : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    In ev_open tr ->
    mcp_open_slot_input_event v s ev_open ->
    mcp_event_outputs v (MOutputOpened s) ev_open ->
    te_time ev_open <= slot_start network_delta s + conductor_open_lag ->
    mcp_slot_phase_timer_for s tm ->
    ~ @timer_fired_after_schedule_before McpTimedParamsT
        v tm (mcp_phase_timer_due_time conductor_open_lag s tm) ev_open tr ->
    exists ev_fire,
      In ev_fire tr /\
      @event_timer McpTimedParamsT v tm ev_fire /\
      mcp_phase_timer_due_time conductor_open_lag s tm <=
        te_time ev_fire /\
      te_time ev_fire <=
        mcp_phase_timer_due_time conductor_open_lag s tm + timer_lag.
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hev_in Hinput Hopened Hopen_time
      Hphase_timer Hpending.
    set
      (due_time :=
        mcp_phase_timer_due_time conductor_open_lag s tm).
    assert (Hscheduled : mcp_slot_phase_timers_scheduled v s ev_open).
    {
      eapply mcp_open_slot_input_event_schedules_phase_timers; eauto.
    }
    unfold mcp_slot_phase_timers_scheduled in Hscheduled.
    destruct Hscheduled as
      [Hslot_start_timer
        [Hvote_timer [Hfallback_timer Hmvba_timer]]].
    assert
      (Htimer_scheduled :
        @event_schedules_timer McpTimedParamsT
          v
          (mcp_timer_deadline network_delta phase_gap clock_epsilon tm)
          tm ev_open).
    {
      unfold mcp_slot_phase_timer_for in Hphase_timer.
      destruct Hphase_timer as
        [Htimer | [Htimer | [Htimer | Htimer]]];
        subst tm; assumption.
    }
    assert
      (Hdeadline_start :
        slot_deadline s <= slot_start network_delta s + network_delta).
    {
      pose proof (mcp_liveness_slot_schedule Henv) as Hschedule.
      pose proof (mcp_liveness_watched_slots_scheduled Henv s Hin) as Hslot.
      unfold mcp_slot_in_schedule, slot_in_schedule in Hslot.
      destruct Hslot as [Hslot_number_pos Hslot_eq].
      destruct Hschedule as [Hschedule_wf _ Hfirst_deadline].
      unfold slot_schedule_wf in Hschedule_wf.
      destruct Hschedule_wf as [_ [_ Hdeadlines_monotone]].
      assert (Hnetwork_delta_deadline : network_delta <= slot_deadline s).
      {
        destruct (decide (slot_number s = 1)) as [Hfirst | Hlater].
        {
          rewrite <- Hslot_eq.
          rewrite Hfirst.
          exact Hfirst_deadline.
        }
        {
          rewrite <- Hslot_eq.
          transitivity (slot_deadline (slot_at 1)).
          {
            exact Hfirst_deadline.
          }
          {
            apply Hdeadlines_monotone; lia.
          }
        }
      }
      unfold slot_start.
      lia.
    }
    pose proof (mcp_liveness_timer_clock Henv) as Hclock.
    pose proof
      (local_clock_skew Hclock v due_time Hhonest)
      as [_ Hclock_lower].
    pose proof (local_clock_timer_fairness Hclock) as Hfairness.
    unfold bounded_local_timer_fairness in Hfairness.
    specialize
      (Hfairness
         v
         (mcp_timer_deadline
            network_delta phase_gap clock_epsilon tm)
         tm
         ev_open due_time Hev_in Htimer_scheduled).
    apply Hfairness.
    {
      unfold due_time.
      transitivity (slot_start network_delta s + conductor_open_lag).
      {
        exact Hopen_time.
      }
      {
        unfold mcp_phase_timer_due_time.
        destruct Hphase_timer as
          [Htimer | [Htimer | [Htimer | Htimer]]];
          subst tm;
        lia.
      }
    }
    {
      unfold mcp_timer_deadline.
      unfold due_time, mcp_phase_timer_due_time in *.
      pose proof (mcp_liveness_phase_gap_sufficient Henv) as Hphase_gap.
      unfold mcp_timer_reaction_lag in Hphase_gap.
      destruct Hphase_timer as
        [Htimer | [Htimer | [Htimer | Htimer]]];
        subst tm;
      lia.
    }
    {
      exact Hpending.
    }
    {
      pose proof
        (mcp_liveness_trace_reaches_deadline Henv Hin Helig)
        as Htrace_end.
      pose proof (mcp_liveness_phase_gap_sufficient Henv) as Hphase_gap.
      unfold due_time.
      unfold mcp_phase_timer_due_time.
      unfold mcp_liveness_observation_deadline in Htrace_end.
      unfold mcp_timer_reaction_lag in Hphase_gap.
      destruct Hphase_timer as
        [Htimer | [Htimer | [Htimer | Htimer]]];
        subst tm;
      lia.
    }
  Qed.

  Theorem mcp_liveness_open_phase_timer_fires
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) (tm : McpTimerT)
      (ev_open : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    In ev_open tr ->
    mcp_open_slot_input_event v s ev_open ->
    mcp_event_outputs v (MOutputOpened s) ev_open ->
    te_time ev_open <= slot_start network_delta s + conductor_open_lag ->
    mcp_slot_phase_timer_for s tm ->
    exists ev_fire,
      In ev_fire tr /\
      @event_timer McpTimedParamsT v tm ev_fire /\
      te_time ev_open <= te_time ev_fire /\
      mcp_phase_timer_guard_time s tm <= te_time ev_fire /\
      te_time ev_fire <=
        mcp_phase_timer_due_time conductor_open_lag s tm + timer_lag.
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hev_in Hinput Hopened Hopen_time
      Hphase_timer.
    set
      (due_time :=
        mcp_phase_timer_due_time conductor_open_lag s tm).
    destruct
      (mcp_timer_fired_after_schedule_before_dec
         v tm due_time ev_open tr)
      as [Halready | Hpending].
    {
      destruct Halready as [ev_fire [Hfire_in [Htimer [Hsched Hbefore]]]].
      exists ev_fire.
      split; [ exact Hfire_in | ].
      split; [ exact Htimer | ].
      split; [ exact Hsched | ].
      split.
      {
        pose proof (mcp_liveness_timer_clock Henv) as Hclock.
        pose proof
          (local_clock_timer_not_early
             Hclock v tm ev_fire Hhonest Hfire_in Htimer)
          as Hnot_early.
        pose proof
          (local_clock_skew Hclock v (te_time ev_fire) Hhonest)
          as [Hclock_upper _].
        unfold mcp_timer_deadline in Hnot_early.
        unfold mcp_phase_timer_guard_time.
        unfold mcp_slot_phase_timer_for in Hphase_timer.
        destruct tm as [s' | s' | s' | s']; simpl in *.
        {
          destruct Hphase_timer as
            [Htimer_case | [Htimer_case | [Htimer_case | Htimer_case]]];
            try discriminate.
          inversion Htimer_case; subst.
          assert
            (Hguard_sum :
              slot_start network_delta s + clock_epsilon <=
              te_time ev_fire + clock_epsilon).
          {
            etransitivity.
            {
              exact Hnot_early.
            }
            {
              exact Hclock_upper.
            }
          }
          clear Hnot_early Hclock_upper.
          lia.
        }
        {
          destruct Hphase_timer as
            [Htimer_case | [Htimer_case | [Htimer_case | Htimer_case]]];
            try discriminate.
          inversion Htimer_case; subst.
          assert
            (Hguard_sum :
              slot_deadline s + clock_epsilon <=
              te_time ev_fire + clock_epsilon).
          {
            etransitivity.
            {
              exact Hnot_early.
            }
            {
              exact Hclock_upper.
            }
          }
          clear Hnot_early Hclock_upper.
          lia.
        }
        {
          destruct Hphase_timer as
            [Htimer_case | [Htimer_case | [Htimer_case | Htimer_case]]];
            try discriminate.
          inversion Htimer_case; subst.
          assert
            (Hguard_sum :
              slot_deadline s + phase_gap + clock_epsilon <=
              te_time ev_fire + clock_epsilon).
          {
            etransitivity.
            {
              exact Hnot_early.
            }
            {
              exact Hclock_upper.
            }
          }
          clear Hnot_early Hclock_upper.
          lia.
        }
        {
          destruct Hphase_timer as
            [Htimer_case | [Htimer_case | [Htimer_case | Htimer_case]]];
            try discriminate.
          inversion Htimer_case; subst.
          assert
            (Hguard_sum :
              slot_deadline s + 2 * phase_gap + clock_epsilon <=
              te_time ev_fire + clock_epsilon).
          {
            etransitivity.
            {
              exact Hnot_early.
            }
            {
              exact Hclock_upper.
            }
          }
          clear Hnot_early Hclock_upper.
          lia.
        }
      }
      {
        unfold due_time in Hbefore.
        lia.
      }
    }
    {
      destruct
        (mcp_liveness_open_phase_timer_fires_if_pending
           (GST:=GST) (ell:=ell)
           (conductor_open_lag:=conductor_open_lag)
           (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
           (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
           (tr:=tr) (net:=net)
           (s:=s) (v:=v) (tm:=tm) (ev_open:=ev_open)
           Hexec Henv Hin Helig Hhonest Hev_in Hinput Hopened
           Hopen_time Hphase_timer Hpending)
        as [ev_fire [Hfire_in [Htimer [Hdue Hfire_time]]]].
      exists ev_fire.
      split; [ exact Hfire_in | ].
      split; [ exact Htimer | ].
      split.
      {
        transitivity due_time.
        {
          unfold due_time.
          unfold mcp_phase_timer_due_time.
          unfold mcp_slot_phase_timer_for in Hphase_timer.
          destruct Hphase_timer as
            [Htimer_case | [Htimer_case | [Htimer_case | Htimer_case]]];
            subst tm;
          lia.
        }
        {
          exact Hdue.
        }
      }
      split.
      {
        transitivity due_time.
        {
          unfold due_time.
          eapply mcp_liveness_phase_timer_guard_before_due; eauto.
        }
        {
          exact Hdue.
        }
      }
      {
        exact Hfire_time.
      }
    }
  Qed.

  Theorem mcp_liveness_open_vote_timer_fires
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    exists ev_open ev_vote_timer,
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      In ev_vote_timer tr /\
      @event_timer McpTimedParamsT v (MTimerVote s) ev_vote_timer /\
      te_time ev_open <= te_time ev_vote_timer /\
      slot_deadline s <= te_time ev_vote_timer /\
      slot_deadline s <= local_clock v (te_time ev_vote_timer) /\
      te_time ev_vote_timer <=
        slot_start network_delta s + conductor_open_lag + phase_gap +
          timer_lag.
  Proof.
    intros Hexec Henv Hin Helig Hhonest.
    destruct
      (mcp_liveness_conductor_open_schedules_phase_timers
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=v)
         Hexec Henv Hin Helig Hhonest)
      as [ev_open [Hopen_in [Hinput [Hopened [_ Hopen_time]]]]].
    assert (Hvote_timer_for : mcp_slot_phase_timer_for s (MTimerVote s)).
    {
      unfold mcp_slot_phase_timer_for.
      right.
      left.
      reflexivity.
    }
    destruct
      (@mcp_liveness_open_phase_timer_fires
         GST ell conductor_open_lag timer_lag mvba_latency
         active_slot_bound queue_capacity watched_slots tr net s v
         (MTimerVote s) ev_open
         Hexec Henv Hin Helig Hhonest Hopen_in Hinput Hopened
         Hopen_time Hvote_timer_for)
      as [ev_vote_timer [Hvote_in [Htimer
        [Hopen_before_vote [Hvote_global Hvote_time]]]]].
    exists ev_open, ev_vote_timer.
    split; [ exact Hopen_in | ].
    split; [ exact Hinput | ].
    split; [ exact Hopened | ].
    split; [ exact Hvote_in | ].
    split; [ exact Htimer | ].
    split; [ exact Hopen_before_vote | ].
    split; [ exact Hvote_global | ].
    split.
    {
      pose proof (mcp_liveness_timer_clock Henv) as Hclock.
      pose proof
        (local_clock_timer_not_early
           Hclock v (MTimerVote s) ev_vote_timer
           Hhonest Hvote_in Htimer)
        as Hnot_early.
      unfold mcp_timer_deadline in Hnot_early.
      simpl in Hnot_early.
      unfold local_time in Hnot_early.
      simpl in Hnot_early.
      transitivity (slot_deadline s + clock_epsilon).
      {
        lia.
      }
      {
        exact Hnot_early.
      }
    }
    {
      unfold mcp_phase_timer_due_time in Hvote_time.
      simpl in Hvote_time.
      lia.
    }
  Qed.

  Theorem mcp_liveness_open_fallback_timer_fires
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    exists ev_open ev_fallback_timer,
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      In ev_fallback_timer tr /\
      @event_timer McpTimedParamsT
        v (MTimerFallback s) ev_fallback_timer /\
      te_time ev_open <= te_time ev_fallback_timer /\
      slot_deadline s + phase_gap <= te_time ev_fallback_timer /\
      slot_deadline s + phase_gap <=
        local_clock v (te_time ev_fallback_timer) /\
      te_time ev_fallback_timer <=
        slot_start network_delta s + conductor_open_lag + 2 * phase_gap +
          timer_lag.
  Proof.
    intros Hexec Henv Hin Helig Hhonest.
    destruct
      (mcp_liveness_conductor_open_schedules_phase_timers
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=v)
         Hexec Henv Hin Helig Hhonest)
      as [ev_open [Hopen_in [Hinput [Hopened [_ Hopen_time]]]]].
    assert
      (Hfallback_timer_for :
        mcp_slot_phase_timer_for s (MTimerFallback s)).
    {
      unfold mcp_slot_phase_timer_for.
      right.
      right.
      left.
      reflexivity.
    }
    destruct
      (@mcp_liveness_open_phase_timer_fires
         GST ell conductor_open_lag timer_lag mvba_latency
         active_slot_bound queue_capacity watched_slots tr net s v
         (MTimerFallback s) ev_open
         Hexec Henv Hin Helig Hhonest Hopen_in Hinput Hopened
         Hopen_time Hfallback_timer_for)
      as [ev_fallback_timer [Hfallback_in [Htimer
        [Hopen_before_fallback [Hfallback_global Hfallback_time]]]]].
    exists ev_open, ev_fallback_timer.
    split; [ exact Hopen_in | ].
    split; [ exact Hinput | ].
    split; [ exact Hopened | ].
    split; [ exact Hfallback_in | ].
    split; [ exact Htimer | ].
    split; [ exact Hopen_before_fallback | ].
    split; [ exact Hfallback_global | ].
    split.
    {
      pose proof (mcp_liveness_timer_clock Henv) as Hclock.
      pose proof
        (local_clock_timer_not_early
           Hclock v (MTimerFallback s) ev_fallback_timer
           Hhonest Hfallback_in Htimer)
        as Hnot_early.
      unfold mcp_timer_deadline in Hnot_early.
      simpl in Hnot_early.
      unfold local_time in Hnot_early.
      simpl in Hnot_early.
      transitivity (slot_deadline s + phase_gap + clock_epsilon).
      {
        lia.
      }
      {
        exact Hnot_early.
      }
    }
    {
      unfold mcp_phase_timer_due_time in Hfallback_time.
      simpl in Hfallback_time.
      lia.
    }
  Qed.

  Theorem mcp_liveness_open_fallback_timer_fires_tight
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    exists ev_open ev_fallback_timer,
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      In ev_fallback_timer tr /\
      @event_timer McpTimedParamsT
        v (MTimerFallback s) ev_fallback_timer /\
      te_time ev_open <= te_time ev_fallback_timer /\
      slot_deadline s + phase_gap <= te_time ev_fallback_timer /\
      slot_deadline s + phase_gap <=
        local_clock v (te_time ev_fallback_timer) /\
      te_time ev_fallback_timer <=
        slot_deadline s + phase_gap + 2 * clock_epsilon + timer_lag.
  Proof using Type.
    intros Hexec Henv Hin Helig Hhonest.
    destruct
      (mcp_liveness_conductor_open_schedules_phase_timers
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=v)
         Hexec Henv Hin Helig Hhonest)
      as [ev_open [Hopen_in [Hinput [Hopened [Hscheduled Hopen_time]]]]].
    unfold mcp_slot_phase_timers_scheduled in Hscheduled.
    destruct Hscheduled as [_Hslot_start_timer
      [_Hvote_timer [Hfallback_timer _Hmvba_timer]]].
    set (due_time := slot_deadline s + phase_gap + 2 * clock_epsilon).
    destruct
      (mcp_timer_fired_after_schedule_before_dec
         v (MTimerFallback s) due_time ev_open tr)
      as [Halready | Hpending].
    {
      destruct Halready as [ev_fallback_timer
        [Hfallback_in [Htimer [Hopen_before Hbefore_due]]]].
      exists ev_open, ev_fallback_timer.
      split; [ exact Hopen_in | ].
      split; [ exact Hinput | ].
      split; [ exact Hopened | ].
      split; [ exact Hfallback_in | ].
      split; [ exact Htimer | ].
      split; [ exact Hopen_before | ].
      assert
        (Htimer_not_early :
          slot_deadline s + phase_gap + clock_epsilon <=
          local_clock v (te_time ev_fallback_timer)).
      {
        pose proof (mcp_liveness_timer_clock Henv) as Hclock.
        pose proof
          (local_clock_timer_not_early
             Hclock v (MTimerFallback s) ev_fallback_timer
             Hhonest Hfallback_in Htimer)
          as Hnot_early.
        unfold mcp_timer_deadline in Hnot_early.
        simpl in Hnot_early.
        exact Hnot_early.
      }
      split.
      {
        pose proof (mcp_liveness_timer_clock Henv) as Hclock.
        pose proof
          (local_clock_skew
             Hclock v (te_time ev_fallback_timer) Hhonest)
          as [Hclock_upper _].
        unfold local_time in Hclock_upper.
        simpl in Hclock_upper.
        lia.
      }
      split.
      {
        lia.
      }
      {
        unfold due_time in Hbefore_due.
        lia.
      }
    }
    {
      assert
        (Hdeadline_start :
          slot_deadline s = slot_start network_delta s + network_delta).
      {
        pose proof
          (mcp_liveness_network_delta_le_watched_slot_deadline
             (GST:=GST) (ell:=ell)
             (conductor_open_lag:=conductor_open_lag)
             (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
             (active_slot_bound:=active_slot_bound)
             (queue_capacity:=queue_capacity)
             (watched_slots:=watched_slots)
             (tr:=tr) (net:=net) s Henv Hin)
          as Hdeadline.
        unfold slot_start.
        lia.
      }
      pose proof (mcp_liveness_timer_clock Henv) as Hclock.
      pose proof (local_clock_timer_fairness Hclock) as Hfairness.
      unfold bounded_local_timer_fairness in Hfairness.
      specialize
        (Hfairness
           v
           (mcp_timer_deadline
              network_delta phase_gap clock_epsilon (MTimerFallback s))
           (MTimerFallback s) ev_open due_time
           Hopen_in Hfallback_timer).
      destruct Hfairness as [ev_fallback_timer
        [Hfallback_in [Htimer [Hdue Hfire_time]]]].
      {
        unfold due_time.
        rewrite Hdeadline_start.
        pose proof (mcp_liveness_open_lag_within_phase Henv) as Hopen_lag.
        unfold mcp_timer_reaction_lag in Hopen_lag.
        etransitivity.
        {
          exact Hopen_time.
        }
        {
          lia.
        }
      }
      {
        pose proof (local_clock_skew Hclock v due_time Hhonest)
          as [_ Hclock_lower].
        unfold mcp_timer_deadline.
        simpl.
        unfold due_time.
        unfold due_time in Hclock_lower.
        lia.
      }
      {
        exact Hpending.
      }
      {
        pose proof
          (mcp_liveness_trace_reaches_deadline Henv Hin Helig)
          as Htrace_end.
        pose proof (mcp_liveness_phase_gap_sufficient Henv) as Hphase_gap.
        unfold mcp_timer_reaction_lag in Hphase_gap.
        unfold due_time.
        rewrite Hdeadline_start.
        transitivity
          (mcp_liveness_observation_deadline
             network_delta phase_gap conductor_open_lag mvba_latency s).
        {
          unfold mcp_liveness_observation_deadline.
          lia.
        }
        {
          exact Htrace_end.
        }
      }
      exists ev_open, ev_fallback_timer.
      split; [ exact Hopen_in | ].
      split; [ exact Hinput | ].
      split; [ exact Hopened | ].
      split; [ exact Hfallback_in | ].
      split; [ exact Htimer | ].
      split.
      {
        pose proof (mcp_liveness_open_lag_within_phase Henv) as Hopen_lag.
        unfold mcp_timer_reaction_lag in Hopen_lag.
        transitivity
          (slot_deadline s + phase_gap + 2 * clock_epsilon).
        {
          rewrite Hdeadline_start.
          etransitivity.
          {
            exact Hopen_time.
          }
          {
            lia.
          }
        }
        {
          exact Hdue.
        }
      }
      split.
      {
        transitivity
          (slot_deadline s + phase_gap + 2 * clock_epsilon).
        {
          lia.
        }
        {
          exact Hdue.
        }
      }
      split.
      {
        pose proof
          (local_clock_timer_not_early
             Hclock v (MTimerFallback s) ev_fallback_timer
             Hhonest Hfallback_in Htimer)
          as Hnot_early.
        unfold mcp_timer_deadline in Hnot_early.
        simpl in Hnot_early.
        unfold local_time in Hnot_early.
        simpl in Hnot_early.
        transitivity
          (slot_deadline s + phase_gap + clock_epsilon).
        {
          lia.
        }
        {
          exact Hnot_early.
        }
      }
      {
        unfold due_time.
        unfold due_time in Hfire_time.
        exact Hfire_time.
      }
    }
  Qed.

  Theorem mcp_liveness_open_mvba_timer_fires
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    exists ev_open ev_mvba_timer,
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      In ev_mvba_timer tr /\
      @event_timer McpTimedParamsT v (MTimerMvba s) ev_mvba_timer /\
      te_time ev_open <= te_time ev_mvba_timer /\
      slot_deadline s + 2 * phase_gap <= te_time ev_mvba_timer /\
      slot_deadline s + 2 * phase_gap <=
        local_clock v (te_time ev_mvba_timer) /\
      te_time ev_mvba_timer <=
        slot_start network_delta s + conductor_open_lag + 3 * phase_gap +
          timer_lag.
  Proof using Type.
    intros Hexec Henv Hin Helig Hhonest.
    destruct
      (mcp_liveness_conductor_open_schedules_phase_timers
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=v)
         Hexec Henv Hin Helig Hhonest)
      as [ev_open [Hopen_in [Hinput [Hopened [_ Hopen_time]]]]].
    assert
      (Hmvba_timer_for :
        mcp_slot_phase_timer_for s (MTimerMvba s)).
    {
      unfold mcp_slot_phase_timer_for.
      right.
      right.
      right.
      reflexivity.
    }
    destruct
      (@mcp_liveness_open_phase_timer_fires
         GST ell conductor_open_lag timer_lag mvba_latency
         active_slot_bound queue_capacity watched_slots tr net s v
         (MTimerMvba s) ev_open
         Hexec Henv Hin Helig Hhonest Hopen_in Hinput Hopened
         Hopen_time Hmvba_timer_for)
      as [ev_mvba_timer [Hmvba_in [Htimer
        [Hopen_before_mvba [Hmvba_global Hmvba_time]]]]].
    exists ev_open, ev_mvba_timer.
    split; [ exact Hopen_in | ].
    split; [ exact Hinput | ].
    split; [ exact Hopened | ].
    split; [ exact Hmvba_in | ].
    split; [ exact Htimer | ].
    split; [ exact Hopen_before_mvba | ].
    split; [ exact Hmvba_global | ].
    split.
    {
      pose proof (mcp_liveness_timer_clock Henv) as Hclock.
      pose proof
        (local_clock_timer_not_early
           Hclock v (MTimerMvba s) ev_mvba_timer
           Hhonest Hmvba_in Htimer)
        as Hnot_early.
      unfold mcp_timer_deadline in Hnot_early.
      simpl in Hnot_early.
      unfold local_time in Hnot_early.
      simpl in Hnot_early.
      transitivity (slot_deadline s + 2 * phase_gap + clock_epsilon).
      {
        lia.
      }
      {
        exact Hnot_early.
      }
    }
    {
      unfold mcp_phase_timer_due_time in Hmvba_time.
      simpl in Hmvba_time.
      lia.
    }
  Qed.

  Lemma mcp_liveness_vote_delivery_before_mvba_timer_time
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (ev_vote_timer ev_delivery ev_mvba_timer : McpEventT) :
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    slot_deadline s <= te_time ev_vote_timer ->
    te_time ev_vote_timer <=
      slot_start network_delta s + conductor_open_lag + phase_gap +
        timer_lag ->
    te_time ev_delivery <=
      gst_delivery_deadline GST network_delta (te_time ev_vote_timer) ->
    slot_deadline s + 2 * phase_gap <= te_time ev_mvba_timer ->
    te_time ev_delivery < te_time ev_mvba_timer.
  Proof.
    intros Henv Hin Helig Hvote_lower Hvote_upper Hdeliver_time Hmvba_lower.
    assert (Hnetwork_delta_deadline : network_delta <= slot_deadline s).
    {
      pose proof (mcp_liveness_slot_schedule Henv) as Hschedule.
      pose proof (mcp_liveness_watched_slots_scheduled Henv s Hin) as Hslot.
      unfold mcp_slot_in_schedule, slot_in_schedule in Hslot.
      destruct Hslot as [_Hslot_number_pos Hslot_eq].
      destruct Hschedule as [Hschedule_wf _ Hfirst_deadline].
      unfold slot_schedule_wf in Hschedule_wf.
      destruct Hschedule_wf as [_ [_ Hdeadlines_monotone]].
      destruct (decide (slot_number s = 1)) as [Hfirst | Hlater].
      {
        rewrite <- Hslot_eq.
        rewrite Hfirst.
        exact Hfirst_deadline.
      }
      {
        rewrite <- Hslot_eq.
        transitivity (slot_deadline (slot_at 1)).
        {
          exact Hfirst_deadline.
        }
        {
          apply Hdeadlines_monotone; lia.
        }
      }
    }
    assert
      (Hdeadline_start :
        slot_deadline s = slot_start network_delta s + network_delta).
    {
      unfold slot_start.
      lia.
    }
    assert (Hvote_post_gst : GST <= te_time ev_vote_timer).
    {
      unfold mcp_liveness_slot_eligible in Helig.
      unfold slot_start in Helig.
      lia.
    }
    unfold gst_delivery_deadline in Hdeliver_time.
    rewrite PeanoNat.Nat.max_r in Hdeliver_time by lia.
    pose proof (mcp_liveness_open_lag_within_phase Henv) as Hphase_gap.
    unfold mcp_timer_reaction_lag in Hphase_gap.
    rewrite Hdeadline_start in Hmvba_lower.
    lia.
  Qed.

  Lemma mcp_liveness_fallback_delivery_before_mvba_timer_time
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT)
      (ev_fallback_timer ev_delivery ev_mvba_timer : McpEventT) :
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    slot_deadline s + phase_gap <= te_time ev_fallback_timer ->
    te_time ev_fallback_timer <=
      slot_deadline s + phase_gap + 2 * clock_epsilon + timer_lag ->
    te_time ev_delivery <=
      gst_delivery_deadline GST network_delta (te_time ev_fallback_timer) ->
    slot_deadline s + 2 * phase_gap <= te_time ev_mvba_timer ->
    te_time ev_delivery < te_time ev_mvba_timer.
  Proof.
    intros Henv _Hin Helig Hfallback_lower Hfallback_upper Hdeliver_time
      Hmvba_lower.
    assert (Hfallback_post_gst : GST <= te_time ev_fallback_timer).
    {
      transitivity (slot_start network_delta s).
      {
        unfold mcp_liveness_slot_eligible in Helig.
        lia.
      }
      {
        transitivity (slot_deadline s + phase_gap).
        {
          unfold slot_start.
          lia.
        }
        {
          exact Hfallback_lower.
        }
      }
    }
    unfold gst_delivery_deadline in Hdeliver_time.
    rewrite PeanoNat.Nat.max_r in Hdeliver_time by lia.
    pose proof (mcp_liveness_phase_gap_sufficient Henv) as Hphase_gap.
    unfold mcp_timer_reaction_lag in Hphase_gap.
    lia.
  Qed.

  Lemma mcp_liveness_log_wf_property_from_environment
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log.
  Proof.
    intros Hexec Henv v t log Hhonest Hlog_by_time.
    destruct Hlog_by_time as [ev [Hin [_Htime Hout]]].
    change (@event_outputs McpTimedParamsT v (MOutputLog log) ev) in Hout.
    unfold honest_node in Hhonest.
    eapply (mcp_timed_trace_log_outputs_wf (tr:=tr) (net:=net)).
    {
      exact Hexec.
    }
    {
      exact Hhonest.
    }
    {
      exact (mcp_liveness_da_recovery_wf Henv).
    }
    {
      exact Hin.
    }
    {
      exact Hout.
    }
  Qed.

  Theorem
    mcp_liveness_open_mvba_timer_vector_in_log_by_time_from_fast_or_fallback_seen
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    exists (ev_open ev_mvba_timer : McpEventT)
      (st_before : McpLocalStateT)
      (slot_state_after_vote : McpSlotStateT)
      (sent_vote : list (Validator * McpMessageT))
      (slot_state_after_fallback : McpSlotStateT)
      (sent_fallback : list (Validator * McpMessageT)),
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      In ev_mvba_timer tr /\
      @event_timer McpTimedParamsT v (MTimerMvba s) ev_mvba_timer /\
      slot_deadline s + 2 * phase_gap <= te_time ev_mvba_timer /\
      slot_deadline s + 2 * phase_gap <=
        local_clock v (te_time ev_mvba_timer) /\
      te_time ev_mvba_timer <=
        slot_start network_delta s + conductor_open_lag + 3 * phase_gap +
          timer_lag /\
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev_mvba_timer)) s
        (@get_slot_state
           Validator Payload Root Chunk MerkleProof Share Sig _ s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev_mvba_timer)) s
        slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       ((exists mb,
          fast_metablock_from_evidence
            s (mss_evidence slot_state_after_fallback) = Some mb /\
          valid_fast_metablock mb = true) \/
        (no_usable_fast_metablock
           s (mss_evidence slot_state_after_fallback) /\
         (forall u,
           In u validators ->
           node_is_honest u = true ->
           exists expected,
             fallback_vote_slot expected = s /\
             fallback_vote_voter expected = u /\
             fallback_vote_seen expected
               (mss_fallback_votes slot_state_after_fallback) = true) /\
         fallback_votes_valid
           (mss_fallback_votes slot_state_after_fallback))) ->
       exists decision_st_before : McpLocalStateT,
         active_participating s decision_st_before = true ->
         mss_mvba_invoked
           (@get_slot_state
              Validator Payload Root Chunk MerkleProof Share Sig
              _ s decision_st_before) = true ->
         @slot_finalized
           Validator Payload Root Chunk MerkleProof Share Sig _
           s decision_st_before = false ->
         slot_number s =
           S (last_log_slot_number (mls_log decision_st_before)) ->
         exists pv,
           pv_slot pv = s /\
           proposal_vector_wf pv /\
           mcp_vector_in_log_by_time
             tr
             (mcp_liveness_observation_deadline
                network_delta phase_gap conductor_open_lag mvba_latency s)
             v pv).
  Proof using Type EqDecision1.
    intros Hexec Henv Hin Helig Hhonest.
    pose proof
      (mcp_liveness_log_wf_property_from_environment
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net)
         Hexec Henv) as Hlog_wf_property.
    destruct
      (mcp_liveness_open_mvba_timer_fires
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
           (tr:=tr) (net:=net) (s:=s) (v:=v)
           Hexec Henv Hin Helig Hhonest)
        as [ev_open [ev_mvba_timer Hmvba_fire]].
      destruct Hmvba_fire as [Hopen_in Hmvba_fire].
      destruct Hmvba_fire as [Hinput Hmvba_fire].
      destruct Hmvba_fire as [Hopened Hmvba_fire].
      destruct Hmvba_fire as [Hmvba_in Hmvba_fire].
      destruct Hmvba_fire as [Htimer Hmvba_fire].
      destruct Hmvba_fire as [_Hopen_before_mvba Hmvba_fire].
      destruct Hmvba_fire as [Hmvba_global [Hmvba_local Hmvba_time]].
    destruct
      (mcp_mvba_timer_event_vector_in_log_by_time_from_fast_or_fallback_seen
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) (s:=s) ev_mvba_timer
         Hexec Henv Hin Helig Hhonest Hlog_wf_property Hmvba_in Htimer)
      as [st_before [slot_state_after_vote [sent_vote
        [slot_state_after_fallback [sent_fallback
          [Hvote_step [Hfallback_step Hbridge]]]]]]].
    exists ev_open, ev_mvba_timer, st_before, slot_state_after_vote,
      sent_vote, slot_state_after_fallback, sent_fallback.
    split; [ exact Hopen_in | ].
    split; [ exact Hinput | ].
    split; [ exact Hopened | ].
    split; [ exact Hmvba_in | ].
    split; [ exact Htimer | ].
    split; [ exact Hmvba_global | ].
    split; [ exact Hmvba_local | ].
    split; [ exact Hmvba_time | ].
    split; [ exact Hvote_step | ].
    split; [ exact Hfallback_step | ].
    intros Hactive Hnot_invoked Hbranch.
    destruct (Hbridge Hactive Hmvba_local Hnot_invoked Hbranch)
      as [decision_st_before Hdecision].
    exists decision_st_before.
    intros Hdecision_active Hmvba_invoked Hnot_finalized Hadjacent.
    destruct
      (Hdecision Hdecision_active Hmvba_invoked Hnot_finalized Hadjacent)
      as [pv [Hpv_slot [Hpv_wf Hlog]]].
    exists pv.
    split; [ exact Hpv_slot | ].
    split; [ exact Hpv_wf | ].
    eapply (mcp_vector_in_log_by_time_monotone
              (t:=te_time ev_mvba_timer + mvba_latency)
              (t':=mcp_liveness_observation_deadline
                    network_delta phase_gap conductor_open_lag
                    mvba_latency s)).
    {
      pose proof (mcp_liveness_phase_gap_sufficient Henv) as Hphase_gap.
      unfold mcp_liveness_observation_deadline.
      unfold mcp_phase_timer_due_time in Hmvba_time.
      simpl in Hmvba_time.
      unfold mcp_timer_reaction_lag in Hphase_gap.
      lia.
    }
    {
      exact Hlog.
    }
  Qed.

  Theorem mcp_liveness_open_vote_timer_vote_observed_if_retained
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v dst : Validator) (s : SlotT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    honest_node node_is_honest dst ->
    In dst validators ->
    exists ev_open ev_vote_timer (sender_st_before : McpLocalStateT),
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      In ev_vote_timer tr /\
      @event_timer McpTimedParamsT v (MTimerVote s) ev_vote_timer /\
      te_time ev_open <= te_time ev_vote_timer /\
      slot_deadline s <= te_time ev_vote_timer /\
      slot_deadline s <= local_clock v (te_time ev_vote_timer) /\
      te_time ev_vote_timer <=
        slot_start network_delta s + conductor_open_lag + phase_gap +
          timer_lag /\
      (active_participating s sender_st_before = true ->
       mss_own_vote_sent (get_slot_state s sender_st_before) = false ->
       exists p,
         @sent_in_trace McpTimedParamsT p tr /\
         In p (@event_sent_packets McpTimedParamsT ev_vote_timer) /\
         tp_sender p = v /\
         tp_src p = v /\
         tp_dst p = dst /\
         tp_body p =
           MMsgVote
             (vote_message_for decrypt_share sign_entry
                v s (get_slot_state s sender_st_before)) /\
         tp_sent_at p = te_time ev_vote_timer /\
         (@packet_retained_by_bounded_queue McpTimedParamsT
            queue_capacity p
            (gst_delivery_deadline GST network_delta
               (te_time ev_vote_timer)) tr ->
          exists deliver_ev deliver_outputs deliver_new_packets
            receiver_st_before receiver_st_after sent next_id next_id',
            In deliver_ev tr /\
            te_time deliver_ev <=
              gst_delivery_deadline GST network_delta
                (te_time ev_vote_timer) /\
            te_kind deliver_ev =
              @TimedEventDeliver
                McpTimedParamsT p deliver_outputs deliver_new_packets /\
            @honest_net_handler
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _ _ _ _ _
              validators phase_gap
              fallback_reencoded_chunk fallback_reencoded_merkle_proof
              decrypt_share recover_proposals fallback_decoded_root
              sign_entry sign_fallback_entry sign_fallback_slot
              sign_commit_entries valid_chunk_message valid_vote_message
              valid_fast_metablock valid_commit_vote
              valid_fast_commit_certificate
              valid_fallback_vote valid_mvba_input valid_mvba_certificate
              try_fast_metablock try_fast_commit_certificate
              try_fallback_metablock
              (local_clock (tp_dst p) (te_time deliver_ev))
              (tp_dst p) (tp_src p) (tp_body p) receiver_st_before =
            (deliver_outputs, receiver_st_after, sent) /\
            @tag_packets_from McpTimedParamsT
              (te_time deliver_ev) next_id (tp_dst p) sent =
            (deliver_new_packets, next_id') /\
            (active_participating s receiver_st_before = true ->
             vote_seen
               (vote_message_for decrypt_share sign_entry
                  v s (get_slot_state s sender_st_before))
               (mss_votes (get_slot_state s receiver_st_after)) = true))).
  Proof.
    intros Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in.
    destruct
      (mcp_liveness_open_vote_timer_fires
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
           (tr:=tr) (net:=net) (s:=s) (v:=v)
           Hexec Henv Hin Helig Hhonest_sender)
        as [ev_open [ev_vote_timer Hvote_fire]].
      destruct Hvote_fire as [Hopen_in Hvote_fire].
      destruct Hvote_fire as [Hinput Hvote_fire].
      destruct Hvote_fire as [Hopened Hvote_fire].
      destruct Hvote_fire as [Hvote_in Hvote_fire].
      destruct Hvote_fire as [Htimer Hvote_fire].
      destruct Hvote_fire as [Hopen_before_vote Hvote_fire].
      destruct Hvote_fire as [Hvote_global [Hvote_local Hvote_time]].
    destruct
      (mcp_vote_timer_event_vote_observed_if_retained_and_receiver_active
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) (dst:=dst) s ev_vote_timer
         Hexec Henv Hhonest_sender Hhonest_dst Hvote_in Htimer Hdst_in)
      as [sender_st_before Hvote_observed].
    exists ev_open, ev_vote_timer, sender_st_before.
    split; [ exact Hopen_in | ].
    split; [ exact Hinput | ].
    split; [ exact Hopened | ].
    split; [ exact Hvote_in | ].
    split; [ exact Htimer | ].
    split; [ exact Hopen_before_vote | ].
    split; [ exact Hvote_global | ].
    split; [ exact Hvote_local | ].
    split; [ exact Hvote_time | ].
    intros Hactive Hnot_voted.
    assert (Hpost_gst : GST <= te_time ev_vote_timer).
    {
      transitivity (slot_start network_delta s).
      {
        unfold mcp_liveness_slot_eligible in Helig.
        lia.
      }
      {
        transitivity (slot_deadline s).
        {
          unfold slot_start.
          lia.
        }
        {
          exact Hvote_global.
        }
      }
    }
    assert
      (Hdeadline_reached :
        gst_delivery_deadline GST network_delta (te_time ev_vote_timer) <=
        tn_time net).
    {
      pose proof
        (mcp_liveness_trace_reaches_deadline Henv Hin Helig)
        as Htrace_end.
      pose proof (mcp_liveness_phase_gap_sufficient Henv) as Hphase_gap.
      unfold mcp_timer_reaction_lag in Hphase_gap.
      assert
        (Hvote_before_observation_deadline :
          te_time ev_vote_timer <=
          mcp_liveness_observation_deadline
            network_delta phase_gap conductor_open_lag mvba_latency s).
      {
        unfold mcp_liveness_observation_deadline.
        lia.
      }
      assert (Hvote_before_trace_end : te_time ev_vote_timer <= tn_time net).
      {
        etransitivity.
        {
          exact Hvote_before_observation_deadline.
        }
        {
          exact Htrace_end.
        }
      }
      assert
        (Hvote_delivery_before_observation_deadline :
          te_time ev_vote_timer + network_delta <=
          mcp_liveness_observation_deadline
            network_delta phase_gap conductor_open_lag mvba_latency s).
      {
        unfold mcp_liveness_observation_deadline.
        lia.
      }
      assert
        (Hvote_delivery_before_trace_end :
          te_time ev_vote_timer + network_delta <= tn_time net).
      {
        etransitivity.
        {
          exact Hvote_delivery_before_observation_deadline.
        }
        {
          exact Htrace_end.
        }
      }
      unfold gst_delivery_deadline.
      apply PeanoNat.Nat.max_lub.
      {
        lia.
      }
      {
        exact Hvote_delivery_before_trace_end.
      }
    }
    destruct
      (Hvote_observed Hactive Hvote_local Hnot_voted
         Hpost_gst Hdeadline_reached)
      as [p Hp].
    exists p.
    exact Hp.
  Qed.

  Theorem
    mcp_liveness_open_fallback_timer_fallback_vote_observed_if_retained
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v dst : Validator) (s : SlotT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    honest_node node_is_honest dst ->
    In dst validators ->
    exists ev_open ev_fallback_timer st_before
      slot_state_after_vote sent_vote,
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      In ev_fallback_timer tr /\
        @event_timer McpTimedParamsT
          v (MTimerFallback s) ev_fallback_timer /\
        slot_deadline s + phase_gap <= te_time ev_fallback_timer /\
      slot_deadline s + phase_gap <=
        local_clock v (te_time ev_fallback_timer) /\
      te_time ev_fallback_timer <=
        slot_deadline s + phase_gap + 2 * clock_epsilon + timer_lag /\
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev_fallback_timer)) s
        (@get_slot_state
           Validator Payload Root Chunk MerkleProof Share Sig _ s st_before) =
        (slot_state_after_vote, sent_vote) /\
      forall fallback_vote sent_chunks,
        @fallback_vote_and_messages_for
          Validator Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          sign_fallback_entry sign_fallback_slot
          v s slot_state_after_vote =
          (fallback_vote, sent_chunks) ->
        @active_participating
          Validator Payload Root Chunk MerkleProof Share Sig _
          s st_before = true ->
        mss_path_vote slot_state_after_vote = PathVoteNone ->
        vote_quorum_reached validators (mss_votes slot_state_after_vote) =
          true ->
        exists p,
          @sent_in_trace McpTimedParamsT p tr /\
          In p (@event_sent_packets McpTimedParamsT ev_fallback_timer) /\
          tp_sender p = v /\
          tp_src p = v /\
          tp_dst p = dst /\
          tp_body p = MMsgFallbackVote fallback_vote /\
          tp_sent_at p = te_time ev_fallback_timer /\
          (@packet_retained_by_bounded_queue McpTimedParamsT
             queue_capacity p
             (gst_delivery_deadline GST network_delta
                (te_time ev_fallback_timer)) tr ->
           exists deliver_ev deliver_outputs deliver_new_packets
             receiver_st_before receiver_st_after sent next_id next_id',
             In deliver_ev tr /\
             te_time deliver_ev <=
               gst_delivery_deadline GST network_delta
                 (te_time ev_fallback_timer) /\
             te_kind deliver_ev =
               @TimedEventDeliver
                 McpTimedParamsT p deliver_outputs deliver_new_packets /\
             @honest_net_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _ _ _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries valid_chunk_message valid_vote_message
               valid_fast_metablock valid_commit_vote
               valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input valid_mvba_certificate
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               (local_clock (tp_dst p) (te_time deliver_ev))
               (tp_dst p) (tp_src p) (tp_body p) receiver_st_before =
             (deliver_outputs, receiver_st_after, sent) /\
             @tag_packets_from McpTimedParamsT
               (te_time deliver_ev) next_id (tp_dst p) sent =
             (deliver_new_packets, next_id') /\
             (active_participating
                (fallback_vote_slot fallback_vote) receiver_st_before = true ->
              fallback_vote_seen fallback_vote
                (mss_fallback_votes
                   (get_slot_state
                      (fallback_vote_slot fallback_vote)
                      receiver_st_after)) = true)).
    Proof.
      intros Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in.
      destruct
      (mcp_liveness_open_fallback_timer_fires_tight
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
           (tr:=tr) (net:=net) (s:=s) (v:=v)
           Hexec Henv Hin Helig Hhonest_sender)
        as [ev_open [ev_fallback_timer Hfallback_fire]].
      destruct Hfallback_fire as [Hopen_in Hfallback_fire].
      destruct Hfallback_fire as [Hinput Hfallback_fire].
      destruct Hfallback_fire as [Hopened Hfallback_fire].
      destruct Hfallback_fire as [Hfallback_in Hfallback_fire].
      destruct Hfallback_fire as [Htimer Hfallback_fire].
      destruct Hfallback_fire as [_Hopen_before_fallback Hfallback_fire].
      destruct Hfallback_fire as
        [Hfallback_global [Hfallback_local Hfallback_time]].
    destruct
      (mcp_fallback_timer_event_fallback_vote_observed_if_retained_and_receiver_active
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) (dst:=dst) s ev_fallback_timer
         Hexec Henv Hhonest_sender Hhonest_dst Hfallback_in Htimer Hdst_in)
      as [st_before [slot_state_after_vote [sent_vote
        [Hvote_step Hfallback_observed]]]].
    exists ev_open, ev_fallback_timer, st_before,
      slot_state_after_vote, sent_vote.
    split; [ exact Hopen_in | ].
    split; [ exact Hinput | ].
    split; [ exact Hopened | ].
    split; [ exact Hfallback_in | ].
    split; [ exact Htimer | ].
    split; [ exact Hfallback_global | ].
    split; [ exact Hfallback_local | ].
    split; [ exact Hfallback_time | ].
    split; [ exact Hvote_step | ].
    intros fallback_vote sent_chunks Hfallback_vote Hactive Hpath Hquorum.
    assert (Hpost_gst : GST <= te_time ev_fallback_timer).
    {
      transitivity (slot_start network_delta s).
      {
        unfold mcp_liveness_slot_eligible in Helig.
        lia.
      }
      {
        transitivity (slot_deadline s + phase_gap).
        {
          unfold slot_start.
          lia.
        }
        {
          exact Hfallback_global.
        }
      }
    }
    assert
      (Hdeadline_reached :
          gst_delivery_deadline GST network_delta
            (te_time ev_fallback_timer) <= tn_time net).
      {
      pose proof
        (mcp_liveness_trace_reaches_deadline Henv Hin Helig)
        as Htrace_end.
      pose proof (mcp_liveness_phase_gap_sufficient Henv) as Hphase_gap.
      unfold mcp_timer_reaction_lag in Hphase_gap.
      assert
        (Hdeadline_start :
          slot_deadline s <= slot_start network_delta s + network_delta).
      {
        pose proof
          (mcp_liveness_network_delta_le_watched_slot_deadline
             (GST:=GST) (ell:=ell)
             (conductor_open_lag:=conductor_open_lag)
             (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
             (active_slot_bound:=active_slot_bound)
             (queue_capacity:=queue_capacity)
             (watched_slots:=watched_slots)
             (tr:=tr) (net:=net) s
             Henv Hin)
          as Hdeadline.
        unfold slot_start.
        lia.
      }
      assert
        (Hfallback_delivery_before_observation_deadline :
          te_time ev_fallback_timer + network_delta <=
          mcp_liveness_observation_deadline
            network_delta phase_gap conductor_open_lag mvba_latency s).
      {
        unfold mcp_liveness_observation_deadline.
        lia.
      }
      assert
        (Hfallback_delivery_before_trace_end :
          te_time ev_fallback_timer + network_delta <= tn_time net).
      {
        etransitivity.
        {
          exact Hfallback_delivery_before_observation_deadline.
        }
        {
          exact Htrace_end.
        }
      }
      unfold gst_delivery_deadline.
      apply PeanoNat.Nat.max_lub.
      {
        lia.
      }
      {
        exact Hfallback_delivery_before_trace_end.
      }
    }
    destruct
      (Hfallback_observed fallback_vote sent_chunks Hfallback_vote Hactive
         Hfallback_local Hpath Hquorum Hpost_gst Hdeadline_reached)
      as [p Hp].
    exists p.
    exact Hp.
  Qed.

  Lemma mcp_liveness_packet_retained_from_honest_sender
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest (tp_sender p) ->
    GST <= tp_sent_at p ->
    @packet_retained_by_bounded_queue McpTimedParamsT
      queue_capacity p
      (gst_delivery_deadline GST network_delta (tp_sent_at p)) tr.
  Proof.
    intros Hexec Henv Hhonest_sender Hpost_gst.
    pose proof
      (mcp_liveness_honest_sender_packet_bound_for
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (sender:=tp_sender p)
         Hexec Henv Hhonest_sender)
      as Hsender_bound.
    pose proof
      (@packet_retained_by_bounded_queue_from_sender_bound
         McpTimedParamsT timed_init_network net tr
         (@mcp_liveness_sender_packet_budget
            Validator validators active_slot_bound)
         network_delta queue_capacity p Hexec Hsender_bound
         (mcp_liveness_queue_capacity_bound Henv))
      as Hretained.
    unfold gst_delivery_deadline.
    rewrite PeanoNat.Nat.max_r.
    {
      exact Hretained.
    }
    {
      lia.
    }
  Qed.

  Theorem mcp_liveness_open_vote_timer_vote_observed
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v dst : Validator) (s : SlotT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    honest_node node_is_honest dst ->
    In dst validators ->
    exists ev_open ev_vote_timer (sender_st_before : McpLocalStateT),
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      In ev_vote_timer tr /\
      @event_timer McpTimedParamsT v (MTimerVote s) ev_vote_timer /\
      te_time ev_open <= te_time ev_vote_timer /\
      slot_deadline s <= te_time ev_vote_timer /\
      slot_deadline s <= local_clock v (te_time ev_vote_timer) /\
      te_time ev_vote_timer <=
        slot_start network_delta s + conductor_open_lag + phase_gap +
          timer_lag /\
      (active_participating s sender_st_before = true ->
       mss_own_vote_sent (get_slot_state s sender_st_before) = false ->
       exists p deliver_ev deliver_outputs deliver_new_packets
         receiver_st_before receiver_st_after sent next_id next_id',
         @sent_in_trace McpTimedParamsT p tr /\
         In p (@event_sent_packets McpTimedParamsT ev_vote_timer) /\
         tp_sender p = v /\
         tp_src p = v /\
         tp_dst p = dst /\
         tp_body p =
           MMsgVote
             (vote_message_for decrypt_share sign_entry
                v s (get_slot_state s sender_st_before)) /\
         tp_sent_at p = te_time ev_vote_timer /\
         In deliver_ev tr /\
         te_time deliver_ev <=
           gst_delivery_deadline GST network_delta
             (te_time ev_vote_timer) /\
         te_kind deliver_ev =
           @TimedEventDeliver
             McpTimedParamsT p deliver_outputs deliver_new_packets /\
         @honest_net_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           (local_clock (tp_dst p) (te_time deliver_ev))
           (tp_dst p) (tp_src p) (tp_body p) receiver_st_before =
         (deliver_outputs, receiver_st_after, sent) /\
         @tag_packets_from McpTimedParamsT
           (te_time deliver_ev) next_id (tp_dst p) sent =
         (deliver_new_packets, next_id') /\
         (active_participating s receiver_st_before = true ->
          vote_seen
            (vote_message_for decrypt_share sign_entry
               v s (get_slot_state s sender_st_before))
            (mss_votes (get_slot_state s receiver_st_after)) = true)).
  Proof using EqDecision1.
    intros Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in.
    destruct
      (mcp_liveness_open_vote_timer_vote_observed_if_retained
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) (dst:=dst) (s:=s)
         Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in)
      as [ev_open Hopen_bridge].
    destruct Hopen_bridge as [ev_vote_timer Hopen_bridge].
    destruct Hopen_bridge as [sender_st_before Hopen_bridge].
    destruct Hopen_bridge as [Hopen_in Hopen_bridge].
    destruct Hopen_bridge as [Hinput Hopen_bridge].
    destruct Hopen_bridge as [Hopened Hopen_bridge].
    destruct Hopen_bridge as [Hvote_in Hopen_bridge].
    destruct Hopen_bridge as [Htimer Hopen_bridge].
    destruct Hopen_bridge as [Hopen_before_vote Hopen_bridge].
    destruct Hopen_bridge as [Hvote_global Hopen_bridge].
    destruct Hopen_bridge as [Hvote_local Hopen_bridge].
    destruct Hopen_bridge as [Hvote_time Hobserved].
    exists ev_open, ev_vote_timer, sender_st_before.
    split; [ exact Hopen_in | ].
    split; [ exact Hinput | ].
    split; [ exact Hopened | ].
    split; [ exact Hvote_in | ].
    split; [ exact Htimer | ].
    split; [ exact Hopen_before_vote | ].
    split; [ exact Hvote_global | ].
    split; [ exact Hvote_local | ].
    split; [ exact Hvote_time | ].
    intros Hactive Hnot_voted.
    destruct (Hobserved Hactive Hnot_voted) as [p Hpacket].
    destruct Hpacket as [Hsent Hpacket].
    destruct Hpacket as [Hin_event Hpacket].
    destruct Hpacket as [Hsender Hpacket].
    destruct Hpacket as [Hsrc Hpacket].
    destruct Hpacket as [Hdst_packet Hpacket].
    destruct Hpacket as [Hbody Hpacket].
    destruct Hpacket as [Hsent_at Hdeliver_if_retained].
    assert
      (Hpacket_sender_honest :
        @honest_node Validator node_is_honest (tp_sender p)).
    {
      rewrite Hsender.
      exact Hhonest_sender.
    }
    assert (Hpost_gst_packet : GST <= tp_sent_at p).
    {
      rewrite Hsent_at.
      transitivity (slot_start network_delta s).
      {
        unfold mcp_liveness_slot_eligible in Helig.
        lia.
      }
      {
        transitivity (slot_deadline s).
        {
          unfold slot_start.
          lia.
        }
        {
          exact Hvote_global.
        }
      }
    }
    pose proof
      (mcp_liveness_packet_retained_from_honest_sender
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) p
         Hexec Henv Hpacket_sender_honest Hpost_gst_packet)
      as Hretained.
    rewrite Hsent_at in Hretained.
    destruct (Hdeliver_if_retained Hretained) as [deliver_ev Hdeliver].
    destruct Hdeliver as [deliver_outputs Hdeliver].
    destruct Hdeliver as [deliver_new_packets Hdeliver].
    destruct Hdeliver as [receiver_st_before Hdeliver].
    destruct Hdeliver as [receiver_st_after Hdeliver].
    destruct Hdeliver as [sent Hdeliver].
    destruct Hdeliver as [next_id Hdeliver].
    destruct Hdeliver as [next_id' Hdeliver].
    destruct Hdeliver as [Hdeliver_in Hdeliver].
    destruct Hdeliver as [Hdeliver_time Hdeliver].
    destruct Hdeliver as [Hdeliver_kind Hdeliver].
    destruct Hdeliver as [Hhandler Hdeliver].
    destruct Hdeliver as [Htag Hseen_if_active].
    exists p, deliver_ev, deliver_outputs, deliver_new_packets,
      receiver_st_before, receiver_st_after, sent, next_id, next_id'.
    repeat split.
    {
      exact Hsent.
    }
    {
      exact Hin_event.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      exact Hbody.
    }
    {
      exact Hsent_at.
    }
    {
      exact Hdeliver_in.
    }
    {
      exact Hdeliver_time.
    }
    {
      exact Hdeliver_kind.
    }
    {
      exact Hhandler.
    }
    {
      exact Htag.
    }
    {
      exact Hseen_if_active.
    }
  Qed.

  Theorem
    mcp_liveness_open_fallback_timer_fallback_vote_observed
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v dst : Validator) (s : SlotT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    honest_node node_is_honest dst ->
    In dst validators ->
    exists ev_open ev_fallback_timer st_before
      slot_state_after_vote sent_vote,
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      In ev_fallback_timer tr /\
        @event_timer McpTimedParamsT
          v (MTimerFallback s) ev_fallback_timer /\
        slot_deadline s + phase_gap <= te_time ev_fallback_timer /\
      slot_deadline s + phase_gap <=
        local_clock v (te_time ev_fallback_timer) /\
      te_time ev_fallback_timer <=
        slot_deadline s + phase_gap + 2 * clock_epsilon + timer_lag /\
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev_fallback_timer)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      forall fallback_vote sent_chunks,
        @fallback_vote_and_messages_for
          Validator Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          sign_fallback_entry sign_fallback_slot
          v s slot_state_after_vote =
          (fallback_vote, sent_chunks) ->
        @active_participating
          Validator Payload Root Chunk MerkleProof Share Sig _
          s st_before = true ->
        mss_path_vote slot_state_after_vote = PathVoteNone ->
        vote_quorum_reached validators (mss_votes slot_state_after_vote) =
          true ->
        exists p deliver_ev deliver_outputs deliver_new_packets
          receiver_st_before receiver_st_after sent next_id next_id',
          @sent_in_trace McpTimedParamsT p tr /\
          In p (@event_sent_packets McpTimedParamsT ev_fallback_timer) /\
          tp_sender p = v /\
          tp_src p = v /\
          tp_dst p = dst /\
          tp_body p = MMsgFallbackVote fallback_vote /\
          tp_sent_at p = te_time ev_fallback_timer /\
          In deliver_ev tr /\
          te_time deliver_ev <=
            gst_delivery_deadline GST network_delta
              (te_time ev_fallback_timer) /\
          te_kind deliver_ev =
            @TimedEventDeliver
              McpTimedParamsT p deliver_outputs deliver_new_packets /\
          @honest_net_handler
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _ _ _ _ _
            validators phase_gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share recover_proposals fallback_decoded_root
            sign_entry sign_fallback_entry sign_fallback_slot
            sign_commit_entries valid_chunk_message valid_vote_message
            valid_fast_metablock valid_commit_vote
            valid_fast_commit_certificate
            valid_fallback_vote valid_mvba_input valid_mvba_certificate
            try_fast_metablock try_fast_commit_certificate
            try_fallback_metablock
            (local_clock (tp_dst p) (te_time deliver_ev))
            (tp_dst p) (tp_src p) (tp_body p) receiver_st_before =
          (deliver_outputs, receiver_st_after, sent) /\
          @tag_packets_from McpTimedParamsT
            (te_time deliver_ev) next_id (tp_dst p) sent =
          (deliver_new_packets, next_id') /\
          (active_participating
             (fallback_vote_slot fallback_vote) receiver_st_before = true ->
           fallback_vote_seen fallback_vote
             (mss_fallback_votes
                (get_slot_state
                   (fallback_vote_slot fallback_vote)
                   receiver_st_after)) = true).
  Proof.
    intros Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in.
    destruct
      (mcp_liveness_open_fallback_timer_fallback_vote_observed_if_retained
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) (dst:=dst) (s:=s)
         Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in)
      as [ev_open Hopen_bridge].
    destruct Hopen_bridge as [ev_fallback_timer Hopen_bridge].
    destruct Hopen_bridge as [st_before Hopen_bridge].
    destruct Hopen_bridge as [slot_state_after_vote Hopen_bridge].
    destruct Hopen_bridge as [sent_vote Hopen_bridge].
    destruct Hopen_bridge as [Hopen_in Hopen_bridge].
    destruct Hopen_bridge as [Hinput Hopen_bridge].
    destruct Hopen_bridge as [Hopened Hopen_bridge].
    destruct Hopen_bridge as [Hfallback_in Hopen_bridge].
    destruct Hopen_bridge as [Htimer Hopen_bridge].
    destruct Hopen_bridge as [Hfallback_global Hopen_bridge].
    destruct Hopen_bridge as [Hfallback_local Hopen_bridge].
    destruct Hopen_bridge as [Hfallback_time Hopen_bridge].
    destruct Hopen_bridge as [Hvote_step Hobserved].
    exists ev_open, ev_fallback_timer, st_before,
      slot_state_after_vote, sent_vote.
    split; [ exact Hopen_in | ].
    split; [ exact Hinput | ].
    split; [ exact Hopened | ].
    split; [ exact Hfallback_in | ].
    split; [ exact Htimer | ].
    split; [ exact Hfallback_global | ].
    split; [ exact Hfallback_local | ].
    split; [ exact Hfallback_time | ].
    split; [ exact Hvote_step | ].
    intros fallback_vote sent_chunks Hfallback_vote Hactive Hpath Hquorum.
    destruct
      (Hobserved fallback_vote sent_chunks Hfallback_vote Hactive
         Hpath Hquorum)
      as [p Hpacket].
    destruct Hpacket as [Hsent Hpacket].
    destruct Hpacket as [Hin_event Hpacket].
    destruct Hpacket as [Hsender Hpacket].
    destruct Hpacket as [Hsrc Hpacket].
    destruct Hpacket as [Hdst_packet Hpacket].
    destruct Hpacket as [Hbody Hpacket].
    destruct Hpacket as [Hsent_at Hdeliver_if_retained].
    assert
      (Hpacket_sender_honest :
        @honest_node Validator node_is_honest (tp_sender p)).
    {
      rewrite Hsender.
      exact Hhonest_sender.
    }
    assert (Hpost_gst_packet : GST <= tp_sent_at p).
    {
      rewrite Hsent_at.
      transitivity (slot_start network_delta s).
      {
        unfold mcp_liveness_slot_eligible in Helig.
        lia.
      }
      {
        transitivity (slot_deadline s + phase_gap).
        {
          unfold slot_start.
          lia.
        }
        {
          exact Hfallback_global.
        }
      }
    }
    pose proof
      (mcp_liveness_packet_retained_from_honest_sender
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) p
         Hexec Henv Hpacket_sender_honest Hpost_gst_packet)
      as Hretained.
    rewrite Hsent_at in Hretained.
    destruct (Hdeliver_if_retained Hretained) as [deliver_ev Hdeliver].
    destruct Hdeliver as [deliver_outputs Hdeliver].
    destruct Hdeliver as [deliver_new_packets Hdeliver].
    destruct Hdeliver as [receiver_st_before Hdeliver].
    destruct Hdeliver as [receiver_st_after Hdeliver].
    destruct Hdeliver as [sent Hdeliver].
    destruct Hdeliver as [next_id Hdeliver].
    destruct Hdeliver as [next_id' Hdeliver].
    destruct Hdeliver as [Hdeliver_in Hdeliver].
    destruct Hdeliver as [Hdeliver_time Hdeliver].
    destruct Hdeliver as [Hdeliver_kind Hdeliver].
    destruct Hdeliver as [Hhandler Hdeliver].
    destruct Hdeliver as [Htag Hseen_if_active].
    exists p, deliver_ev, deliver_outputs, deliver_new_packets,
      receiver_st_before, receiver_st_after, sent, next_id, next_id'.
    repeat split.
    {
      exact Hsent.
    }
    {
      exact Hin_event.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      exact Hbody.
    }
    {
      exact Hsent_at.
    }
    {
      exact Hdeliver_in.
    }
    {
      exact Hdeliver_time.
    }
    {
      exact Hdeliver_kind.
    }
    {
      exact Hhandler.
    }
    {
      exact Htag.
    }
    {
      exact Hseen_if_active.
    }
  Qed.

  Theorem mcp_liveness_fast_block_delivery_commit_vote_observed
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (p_fast : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_fast : McpEventT)
      (s : SlotT) (mb : MetaBlockT) (dst : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest (tp_dst p_fast) ->
    @honest_node Validator node_is_honest dst ->
    In ev_fast tr ->
    te_kind ev_fast =
      @TimedEventDeliver McpTimedParamsT p_fast outputs new_packets ->
    tp_body p_fast = MMsgFastBlock s mb ->
    valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    In dst validators ->
    exists fast_receiver_st_before : McpLocalStateT,
      active_participating s fast_receiver_st_before = true ->
      mss_fast_block_sent
        (get_slot_state s fast_receiver_st_before) = false ->
      mss_path_vote
        (get_slot_state s fast_receiver_st_before) = PathVoteNone ->
      GST <= te_time ev_fast ->
      gst_delivery_deadline GST network_delta (te_time ev_fast) <=
        tn_time net ->
      exists p_commit deliver_ev deliver_outputs deliver_new_packets
        receiver_st_before receiver_st_after sent next_id next_id',
        @sent_in_trace McpTimedParamsT p_commit tr /\
        In p_commit (@event_sent_packets McpTimedParamsT ev_fast) /\
        tp_sender p_commit = tp_dst p_fast /\
        tp_src p_commit = tp_dst p_fast /\
        tp_dst p_commit = dst /\
        tp_body p_commit =
          MMsgCommitVote
            (mkCommitVoteRecord
               s (tp_dst p_fast) (metablock_entries mb)
               (sign_commit_entries
                  (tp_dst p_fast) s (metablock_entries mb))) /\
        tp_sent_at p_commit = te_time ev_fast /\
        In deliver_ev tr /\
        te_time deliver_ev <=
          gst_delivery_deadline GST network_delta (te_time ev_fast) /\
        te_kind deliver_ev =
          @TimedEventDeliver
            McpTimedParamsT p_commit deliver_outputs deliver_new_packets /\
        @honest_net_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _ _ _ _ _
          validators phase_gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
          sign_entry sign_fallback_entry sign_fallback_slot
          sign_commit_entries valid_chunk_message valid_vote_message
          valid_fast_metablock valid_commit_vote
          valid_fast_commit_certificate
          valid_fallback_vote valid_mvba_input valid_mvba_certificate
          try_fast_metablock try_fast_commit_certificate
          try_fallback_metablock
          (local_clock (tp_dst p_commit) (te_time deliver_ev))
          (tp_dst p_commit) (tp_src p_commit)
          (tp_body p_commit) receiver_st_before =
        (deliver_outputs, receiver_st_after, sent) /\
        @tag_packets_from McpTimedParamsT
          (te_time deliver_ev) next_id (tp_dst p_commit) sent =
        (deliver_new_packets, next_id') /\
        (active_participating s receiver_st_before = true ->
         commit_vote_seen
           (mkCommitVoteRecord
              s (tp_dst p_fast) (metablock_entries mb)
              (sign_commit_entries
                 (tp_dst p_fast) s (metablock_entries mb)))
           (mss_commit_votes
              (get_slot_state s receiver_st_before)) = false ->
         commit_vote_seen
           (mkCommitVoteRecord
              s (tp_dst p_fast) (metablock_entries mb)
              (sign_commit_entries
                 (tp_dst p_fast) s (metablock_entries mb)))
           (mss_commit_votes
              (get_slot_state s receiver_st_after)) = true).
  Proof.
    intros Hexec Henv Hhonest_sender Hhonest_dst Hin Hdeliver Hbody
      Hvalid Hslot Hdst.
    destruct
      (mcp_fast_block_delivery_commit_vote_observed_if_retained_and_receiver_active
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (p_fast:=p_fast)
         (outputs:=outputs) (new_packets:=new_packets)
         (s:=s) (mb:=mb) (dst:=dst)
         ev_fast Hexec Henv Hhonest_sender Hhonest_dst Hin Hdeliver Hbody
         Hvalid Hslot Hdst)
      as [fast_receiver_st_before Hobserved_if_retained].
    exists fast_receiver_st_before.
    intros Hactive Hnot_sent Hpath Hpost_gst Hdeadline_reached.
    destruct
      (Hobserved_if_retained
         Hactive Hnot_sent Hpath Hpost_gst Hdeadline_reached)
      as [p_commit Hpacket].
    destruct Hpacket as [Hsent Hpacket].
    destruct Hpacket as [Hin_event Hpacket].
    destruct Hpacket as [Hsender Hpacket].
    destruct Hpacket as [Hsrc Hpacket].
    destruct Hpacket as [Hdst_packet Hpacket].
    destruct Hpacket as [Hbody_commit Hpacket].
    destruct Hpacket as [Hsent_at Hdeliver_if_retained].
    assert
      (Hpacket_sender_honest :
        @honest_node Validator node_is_honest (tp_sender p_commit)).
    {
      rewrite Hsender.
      exact Hhonest_sender.
    }
    assert (Hpost_gst_packet : GST <= tp_sent_at p_commit).
    {
      rewrite Hsent_at.
      exact Hpost_gst.
    }
    pose proof
      (mcp_liveness_packet_retained_from_honest_sender
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) p_commit
         Hexec Henv Hpacket_sender_honest Hpost_gst_packet)
      as Hretained.
    rewrite Hsent_at in Hretained.
    destruct (Hdeliver_if_retained Hretained) as [deliver_ev Hdeliver_info].
    destruct Hdeliver_info as [deliver_outputs Hdeliver_info].
    destruct Hdeliver_info as [deliver_new_packets Hdeliver_info].
    destruct Hdeliver_info as [receiver_st_before Hdeliver_info].
    destruct Hdeliver_info as [receiver_st_after Hdeliver_info].
    destruct Hdeliver_info as [sent Hdeliver_info].
    destruct Hdeliver_info as [next_id Hdeliver_info].
    destruct Hdeliver_info as [next_id' Hdeliver_info].
    destruct Hdeliver_info as [Hdeliver_in Hdeliver_info].
    destruct Hdeliver_info as [Hdeliver_time Hdeliver_info].
    destruct Hdeliver_info as [Hdeliver_kind Hdeliver_info].
    destruct Hdeliver_info as [Hhandler Hdeliver_info].
    destruct Hdeliver_info as [Htag Hseen_if_active].
    exists p_commit, deliver_ev, deliver_outputs, deliver_new_packets,
      receiver_st_before, receiver_st_after, sent, next_id, next_id'.
    repeat split.
    {
      exact Hsent.
    }
    {
      exact Hin_event.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      exact Hbody_commit.
    }
    {
      exact Hsent_at.
    }
    {
      exact Hdeliver_in.
    }
    {
      exact Hdeliver_time.
    }
    {
      exact Hdeliver_kind.
    }
    {
      exact Hhandler.
    }
    {
      exact Htag.
    }
    {
      exact Hseen_if_active.
    }
  Qed.

  Lemma mcp_liveness_lookup_slot_state_upsert_neq
      (s s' : SlotT) (slot_state : McpSlotStateT)
      (states : list (SlotT * McpSlotStateT)) :
    s <> s' ->
    lookup_slot_state s (upsert_slot_state s' slot_state states) =
    lookup_slot_state s states.
  Proof.
    intros Hneq.
    induction states as [| [key old_state] rest IH].
    {
      simpl.
      rewrite decidable.bool_decide_eq_false_2 by congruence.
      reflexivity.
    }
    {
      simpl.
      destruct (decide (key = s')) as [Hkey_s' | Hkey_ne_s'].
      {
        subst key.
        rewrite decidable.bool_decide_eq_true_2 by reflexivity.
        simpl.
        rewrite decidable.bool_decide_eq_false_2 by congruence.
        reflexivity.
      }
      {
        rewrite decidable.bool_decide_eq_false_2 by exact Hkey_ne_s'.
        simpl.
        destruct (decide (key = s)) as [Hkey_s | Hkey_ne_s].
        {
          subst key.
          rewrite decidable.bool_decide_eq_true_2 by reflexivity.
          reflexivity.
        }
        {
          rewrite decidable.bool_decide_eq_false_2 by exact Hkey_ne_s.
          exact IH.
        }
      }
    }
  Qed.

  Lemma mcp_liveness_get_put_slot_state_neq
      (s s' : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    s <> s' ->
    get_slot_state s (put_slot_state s' slot_state st) =
    get_slot_state s st.
  Proof.
    intros Hneq.
    unfold get_slot_state, put_slot_state.
    simpl.
    rewrite mcp_liveness_lookup_slot_state_upsert_neq by exact Hneq.
    reflexivity.
  Qed.

  Lemma mcp_liveness_record_vote_preserves_vote_seen
      (old vote : VoteMessageT) (slot_state : McpSlotStateT) :
    vote_seen old (mss_votes slot_state) = true ->
    vote_seen old (mss_votes (record_vote vote slot_state)) = true.
  Proof.
    intros Hseen.
    unfold record_vote.
    destruct (vote_seen vote (mss_votes slot_state)).
    {
      exact Hseen.
    }
    {
      simpl.
      apply mcp_liveness_vote_seen_cons_preserved.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_record_vote_preserves_fallback_vote_seen
      (incoming_vote : VoteMessageT) (slot_state : McpSlotStateT)
      (vote : FallbackVoteMessageT) :
    fallback_vote_seen vote (mss_fallback_votes slot_state) = true ->
    fallback_vote_seen vote
      (mss_fallback_votes (record_vote incoming_vote slot_state)) = true.
  Proof.
    intros Hseen.
    unfold record_vote.
    destruct (vote_seen incoming_vote (mss_votes slot_state));
      simpl; exact Hseen.
  Qed.

  Lemma mcp_liveness_record_fallback_vote_preserves_fallback_vote_seen
      (old vote : FallbackVoteMessageT) (slot_state : McpSlotStateT) :
    fallback_vote_seen old (mss_fallback_votes slot_state) = true ->
    fallback_vote_seen old
      (mss_fallback_votes (record_fallback_vote vote slot_state)) = true.
  Proof.
    intros Hseen.
    unfold record_fallback_vote.
    destruct (fallback_vote_seen vote (mss_fallback_votes slot_state)).
    {
      exact Hseen.
    }
    {
      simpl.
      apply mcp_liveness_fallback_vote_seen_cons_preserved.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_record_fallback_vote_preserves_vote_seen
      (incoming_vote : FallbackVoteMessageT) (slot_state : McpSlotStateT)
      (vote : VoteMessageT) :
    vote_seen vote (mss_votes slot_state) = true ->
    vote_seen vote
      (mss_votes (record_fallback_vote incoming_vote slot_state)) = true.
  Proof.
    intros Hseen.
    unfold record_fallback_vote.
    destruct
      (fallback_vote_seen incoming_vote (mss_fallback_votes slot_state));
      simpl; exact Hseen.
  Qed.

  Lemma mcp_liveness_record_chunk_preserves_vote_seen
      (eligible_for_vote : bool) (chunk : ChunkMessageT)
      (slot_state : McpSlotStateT) (vote : VoteMessageT) :
    vote_seen vote (mss_votes slot_state) = true ->
    vote_seen vote
      (mss_votes (record_chunk eligible_for_vote chunk slot_state)) = true.
  Proof.
    intros Hseen.
    unfold record_chunk.
    destruct (chunk_seen chunk (mss_chunks slot_state)).
    {
      exact Hseen.
    }
    {
      destruct eligible_for_vote.
      {
        destruct (chunk_seen chunk (mss_vote_chunks slot_state));
          simpl; exact Hseen.
      }
      {
        simpl.
        exact Hseen.
      }
    }
  Qed.

  Lemma mcp_liveness_record_chunk_preserves_fallback_vote_seen
      (eligible_for_vote : bool) (chunk : ChunkMessageT)
      (slot_state : McpSlotStateT) (vote : FallbackVoteMessageT) :
    fallback_vote_seen vote (mss_fallback_votes slot_state) = true ->
    fallback_vote_seen vote
      (mss_fallback_votes
         (record_chunk eligible_for_vote chunk slot_state)) = true.
  Proof.
    intros Hseen.
    unfold record_chunk.
    destruct (chunk_seen chunk (mss_chunks slot_state)).
    {
      exact Hseen.
    }
    {
      destruct eligible_for_vote.
      {
        destruct (chunk_seen chunk (mss_vote_chunks slot_state));
          simpl; exact Hseen.
      }
      {
        simpl.
        exact Hseen.
      }
    }
  Qed.

  Lemma mcp_liveness_record_commit_vote_preserves_vote_seen
      (commit_vote : CommitVoteRecordT) (slot_state : McpSlotStateT)
      (vote : VoteMessageT) :
    vote_seen vote (mss_votes slot_state) = true ->
    vote_seen vote
      (mss_votes (record_commit_vote commit_vote slot_state)) = true.
  Proof.
    intros Hseen.
    unfold record_commit_vote.
    destruct (commit_vote_seen commit_vote (mss_commit_votes slot_state));
      simpl; exact Hseen.
  Qed.

  Lemma mcp_liveness_record_commit_vote_preserves_fallback_vote_seen
      (commit_vote : CommitVoteRecordT) (slot_state : McpSlotStateT)
      (vote : FallbackVoteMessageT) :
    fallback_vote_seen vote (mss_fallback_votes slot_state) = true ->
    fallback_vote_seen vote
      (mss_fallback_votes (record_commit_vote commit_vote slot_state)) = true.
  Proof.
    intros Hseen.
    unfold record_commit_vote.
    destruct (commit_vote_seen commit_vote (mss_commit_votes slot_state));
      simpl; exact Hseen.
  Qed.

  Lemma mcp_liveness_process_fast_metablock_preserves_fallback_vote_seen
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    process_fast_metablock
      validators recover_proposals sign_commit_entries
      me s mb slot_state = (slot_state', outs, sent) ->
    fallback_vote_seen vote (mss_fallback_votes slot_state) = true ->
    fallback_vote_seen vote (mss_fallback_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold process_fast_metablock in Hstep.
    simpl in Hstep.
    destruct
      (decidable.bool_decide
         (mss_fast_block_sent slot_state = false)).
    {
      destruct
        (decidable.bool_decide
           (mss_path_vote slot_state = PathVoteNone)).
      {
        inversion Hstep; subst; clear Hstep.
        unfold set_path_vote_fast.
        apply mcp_liveness_record_commit_vote_preserves_fallback_vote_seen.
        simpl.
        exact Hseen.
      }
      {
        inversion Hstep; subst; clear Hstep.
        simpl.
        exact Hseen.
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      simpl.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_process_fast_metablock_and_due_mvba_preserves_fallback_vote_seen
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals sign_commit_entries
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outs, sent) ->
    fallback_vote_seen vote (mss_fallback_votes slot_state) = true ->
    fallback_vote_seen vote (mss_fallback_votes slot_state') = true.
  Proof.
    intros Hstep Hseen.
    unfold process_fast_metablock_and_due_mvba in Hstep.
    destruct
      (process_fast_metablock
         validators recover_proposals sign_commit_entries
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    inversion Hstep; subst; clear Hstep.
    eapply mcp_liveness_slot_mvba_phase_step_preserves_fallback_vote_seen.
    {
      exact Hmvba.
    }
    {
      eapply mcp_liveness_process_fast_metablock_preserves_fallback_vote_seen.
      {
        exact Hfast.
      }
      {
        exact Hseen.
      }
    }
  Qed.

  Lemma mcp_liveness_put_slot_state_preserves_vote_seen
      (updated_slot target_slot : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) (vote : VoteMessageT) :
    (target_slot = updated_slot ->
     vote_seen vote (mss_votes slot_state) = true) ->
    vote_seen vote (mss_votes (get_slot_state target_slot st)) = true ->
    vote_seen vote
      (mss_votes
         (get_slot_state target_slot
            (put_slot_state updated_slot slot_state st))) = true.
  Proof.
    intros Hupdated Hseen.
    destruct (decide (target_slot = updated_slot)) as [Heq | Hneq].
    {
      subst target_slot.
      rewrite mcp_liveness_get_put_slot_state_eq.
      apply Hupdated.
      reflexivity.
    }
    {
      rewrite mcp_liveness_get_put_slot_state_neq by exact Hneq.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_put_slot_state_preserves_fallback_vote_seen
      (updated_slot target_slot : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) (vote : FallbackVoteMessageT) :
    (target_slot = updated_slot ->
     fallback_vote_seen vote (mss_fallback_votes slot_state) = true) ->
    fallback_vote_seen vote
      (mss_fallback_votes (get_slot_state target_slot st)) = true ->
    fallback_vote_seen vote
      (mss_fallback_votes
         (get_slot_state target_slot
            (put_slot_state updated_slot slot_state st))) = true.
  Proof.
    intros Hupdated Hseen.
    destruct (decide (target_slot = updated_slot)) as [Heq | Hneq].
    {
      subst target_slot.
      rewrite mcp_liveness_get_put_slot_state_eq.
      apply Hupdated.
      reflexivity.
    }
    {
      rewrite mcp_liveness_get_put_slot_state_neq by exact Hneq.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_mark_slot_finalized_preserves_vote_seen
      (vote : VoteMessageT) (slot_state : McpSlotStateT) :
    vote_seen vote (mss_votes slot_state) = true ->
    vote_seen vote (mss_votes (mark_slot_finalized slot_state)) = true.
  Proof.
    intros Hseen.
    unfold mark_slot_finalized.
    simpl.
    exact Hseen.
  Qed.

  Lemma mcp_liveness_mark_slot_finalized_preserves_fallback_vote_seen
      (vote : FallbackVoteMessageT) (slot_state : McpSlotStateT) :
    fallback_vote_seen vote (mss_fallback_votes slot_state) = true ->
    fallback_vote_seen vote
      (mss_fallback_votes (mark_slot_finalized slot_state)) = true.
  Proof.
    intros Hseen.
    unfold mark_slot_finalized.
    simpl.
    exact Hseen.
  Qed.

  Lemma mcp_liveness_update_mark_finalized_preserves_vote_seen
      (s : SlotT) (vote : VoteMessageT) (st : McpLocalStateT) :
    vote_seen vote (mss_votes (get_slot_state s st)) = true ->
    vote_seen vote
      (mss_votes
         (get_slot_state s
            (update_slot_state s mark_slot_finalized st))) = true.
  Proof.
    intros Hseen.
    unfold update_slot_state.
    rewrite mcp_liveness_get_put_slot_state_eq.
    apply mcp_liveness_mark_slot_finalized_preserves_vote_seen.
    exact Hseen.
  Qed.

  Lemma mcp_liveness_update_mark_finalized_preserves_fallback_vote_seen
      (s : SlotT) (vote : FallbackVoteMessageT) (st : McpLocalStateT) :
    fallback_vote_seen vote
      (mss_fallback_votes (get_slot_state s st)) = true ->
    fallback_vote_seen vote
      (mss_fallback_votes
         (get_slot_state s
            (update_slot_state s mark_slot_finalized st))) = true.
  Proof.
    intros Hseen.
    unfold update_slot_state.
    rewrite mcp_liveness_get_put_slot_state_eq.
    apply mcp_liveness_mark_slot_finalized_preserves_fallback_vote_seen.
    exact Hseen.
  Qed.

  Lemma mcp_liveness_emit_update_mark_finalized_preserves_vote_seen
      (target_slot commit_slot : SlotT) (mb : MetaBlockT)
      (st commit_st : McpLocalStateT) (outs : list McpOutputT)
      (vote : VoteMessageT) :
    emit_commit_outputs recover_proposals commit_slot mb st =
      (outs, commit_st) ->
    vote_seen vote (mss_votes (get_slot_state target_slot st)) = true ->
    vote_seen vote
      (mss_votes
         (get_slot_state target_slot
            (update_slot_state commit_slot mark_slot_finalized commit_st))) =
      true.
  Proof.
    intros Hemit Hseen.
    assert
      (Hcommit_state :
        get_slot_state target_slot commit_st =
        get_slot_state target_slot st).
    {
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst; clear Hemit.
      unfold get_slot_state.
      simpl.
      reflexivity.
    }
    destruct (decide (target_slot = commit_slot)) as [Heq | Hneq].
    {
      subst target_slot.
      apply mcp_liveness_update_mark_finalized_preserves_vote_seen.
      rewrite Hcommit_state.
      exact Hseen.
    }
    {
      unfold update_slot_state.
      rewrite mcp_liveness_get_put_slot_state_neq by exact Hneq.
      rewrite Hcommit_state.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_emit_update_mark_finalized_preserves_fallback_vote_seen
      (target_slot commit_slot : SlotT) (mb : MetaBlockT)
      (st commit_st : McpLocalStateT) (outs : list McpOutputT)
      (vote : FallbackVoteMessageT) :
    emit_commit_outputs recover_proposals commit_slot mb st =
      (outs, commit_st) ->
    fallback_vote_seen vote
      (mss_fallback_votes (get_slot_state target_slot st)) = true ->
    fallback_vote_seen vote
      (mss_fallback_votes
         (get_slot_state target_slot
            (update_slot_state commit_slot mark_slot_finalized commit_st))) =
      true.
  Proof.
    intros Hemit Hseen.
    assert
      (Hcommit_state :
        get_slot_state target_slot commit_st =
        get_slot_state target_slot st).
    {
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst; clear Hemit.
      unfold get_slot_state.
      simpl.
      reflexivity.
    }
    destruct (decide (target_slot = commit_slot)) as [Heq | Hneq].
    {
      subst target_slot.
      apply mcp_liveness_update_mark_finalized_preserves_fallback_vote_seen.
      rewrite Hcommit_state.
      exact Hseen.
    }
    {
      unfold update_slot_state.
      rewrite mcp_liveness_get_put_slot_state_neq by exact Hneq.
      rewrite Hcommit_state.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_set_pending_proposals_get_slot_state
      (s : SlotT) (pending : list ProposalT) (st : McpLocalStateT) :
    get_slot_state s (set_pending_proposals pending st) =
    get_slot_state s st.
  Proof.
    unfold set_pending_proposals, get_slot_state.
    simpl.
    reflexivity.
  Qed.

  Lemma mcp_liveness_add_pending_proposal_get_slot_state
      (s : SlotT) (proposal : ProposalT) (st : McpLocalStateT) :
    get_slot_state s (add_pending_proposal proposal st) =
    get_slot_state s st.
  Proof.
    unfold add_pending_proposal.
    destruct
      (pending_proposal_seen proposal (mls_pending_proposals st)).
    {
      reflexivity.
    }
    {
      apply mcp_liveness_set_pending_proposals_get_slot_state.
    }
  Qed.

  Lemma mcp_liveness_mark_skipped_many_get_slot_state
      (s : SlotT) (slot_nos : list nat) (st : McpLocalStateT) :
    get_slot_state s (mark_skipped_many slot_nos st) =
    get_slot_state s st.
  Proof.
    unfold mark_skipped_many, get_slot_state.
    simpl.
    reflexivity.
  Qed.

  Lemma mcp_liveness_add_open_slot_get_slot_state
      (s opened : SlotT) (st : McpLocalStateT) :
    get_slot_state s (add_open_slot opened st) =
    get_slot_state s st.
  Proof.
    unfold add_open_slot.
    destruct (slot_opened opened st).
    {
      reflexivity.
    }
    {
      change
        (get_slot_state s
           (put_slot_state opened (get_slot_state opened st) st) =
         get_slot_state s st).
      destruct (decide (s = opened)) as [Heq | Hneq].
      {
        subst s.
        rewrite mcp_liveness_get_put_slot_state_eq.
        reflexivity.
      }
      {
        apply mcp_liveness_get_put_slot_state_neq.
        exact Hneq.
      }
    }
  Qed.

  Lemma mcp_liveness_open_slot_and_skip_lower_get_slot_state
      (s opened : SlotT) (st : McpLocalStateT) :
    get_slot_state s (open_slot_and_skip_lower opened st) =
    get_slot_state s st.
  Proof.
    unfold open_slot_and_skip_lower.
    rewrite mcp_liveness_mark_skipped_many_get_slot_state.
    apply mcp_liveness_add_open_slot_get_slot_state.
  Qed.

  Lemma mcp_liveness_emit_commit_outputs_get_slot_state
      (s commit_slot : SlotT) (mb : MetaBlockT)
      (st st' : McpLocalStateT) (outs : list McpOutputT) :
    emit_commit_outputs recover_proposals commit_slot mb st = (outs, st') ->
    get_slot_state s st' = get_slot_state s st.
  Proof.
    intros Hemit.
    unfold emit_commit_outputs in Hemit.
    inversion Hemit; subst; clear Hemit.
    unfold get_slot_state.
    simpl.
    reflexivity.
  Qed.

  Lemma mcp_liveness_slot_phase_step_other_slot_state
      (me : Validator) (now : LocalTime) (phase_slot s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    s <> phase_slot ->
    slot_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now phase_slot st = (outs, st', sent) ->
    get_slot_state s st' = get_slot_state s st.
  Proof.
    intros Hneq Hstep.
    unfold slot_phase_step in Hstep.
    destruct (active_participating phase_slot st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step validators decrypt_share sign_entry
           me now phase_slot (get_slot_state phase_slot st))
        as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           me now phase_slot slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now phase_slot slot_state2)
        as [slot_state3 outs_mvba].
      inversion Hstep; subst; clear Hstep.
      apply mcp_liveness_get_put_slot_state_neq.
      exact Hneq.
    }
    {
      inversion Hstep; subst; clear Hstep.
      reflexivity.
    }
  Qed.

  Lemma mcp_liveness_slot_phase_step_preserves_vote_seen_any_slot
      (me : Validator) (now : LocalTime) (phase_slot s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    slot_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now phase_slot st = (outs, st', sent) ->
    vote_seen vote (mss_votes (get_slot_state s st)) = true ->
    vote_seen vote (mss_votes (get_slot_state s st')) = true.
  Proof.
    intros Hstep Hseen.
    destruct (decide (s = phase_slot)) as [Heq | Hneq].
    {
      subst phase_slot.
      eapply mcp_liveness_slot_phase_step_preserves_vote_seen.
      {
        exact Hstep.
      }
      {
        exact Hseen.
      }
    }
    {
      pose proof
        (@mcp_liveness_slot_phase_step_other_slot_state
           me now phase_slot s st st' outs sent Hneq Hstep)
        as Hstate.
      rewrite Hstate.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_slot_phase_step_preserves_fallback_vote_seen_any_slot
      (me : Validator) (now : LocalTime) (phase_slot s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    slot_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now phase_slot st = (outs, st', sent) ->
    fallback_vote_seen vote
      (mss_fallback_votes (get_slot_state s st)) = true ->
    fallback_vote_seen vote
      (mss_fallback_votes (get_slot_state s st')) = true.
  Proof.
    intros Hstep Hseen.
    destruct (decide (s = phase_slot)) as [Heq | Hneq].
    {
      subst phase_slot.
      eapply mcp_liveness_slot_phase_step_preserves_fallback_vote_seen.
      {
        exact Hstep.
      }
      {
        exact Hseen.
      }
    }
    {
      pose proof
        (@mcp_liveness_slot_phase_step_other_slot_state
           me now phase_slot s st st' outs sent Hneq Hstep)
        as Hstate.
      rewrite Hstate.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_honest_timer_handler_preserves_vote_seen
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT))
      (s : SlotT) (vote : VoteMessageT) :
    @honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root sign_proposal_root sign_entry
      sign_fallback_entry sign_fallback_slot valid_fast_metablock
      valid_mvba_input try_fallback_metablock now me tm st =
    (outs, st', sent, timer_commands) ->
    vote_seen vote (mss_votes (get_slot_state s st)) = true ->
    vote_seen vote (mss_votes (get_slot_state s st')) = true.
  Proof.
    intros Hhandler Hseen.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [phase_slot | phase_slot | phase_slot | phase_slot].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (@partition_due_proposals
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof sign_proposal_root
           me now st (mls_pending_proposals st)).
      inversion Hhandler; subst; clear Hhandler.
      unfold set_pending_proposals.
      simpl.
      exact Hseen.
    }
    all:
      destruct
        (slot_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock me now phase_slot st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase;
      inversion Hhandler; subst; clear Hhandler;
      eapply mcp_liveness_slot_phase_step_preserves_vote_seen_any_slot;
      eauto.
  Qed.

  Lemma mcp_liveness_honest_timer_handler_preserves_fallback_vote_seen
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT))
      (s : SlotT) (vote : FallbackVoteMessageT) :
    @honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root sign_proposal_root sign_entry
      sign_fallback_entry sign_fallback_slot valid_fast_metablock
      valid_mvba_input try_fallback_metablock now me tm st =
    (outs, st', sent, timer_commands) ->
    fallback_vote_seen vote
      (mss_fallback_votes (get_slot_state s st)) = true ->
    fallback_vote_seen vote
      (mss_fallback_votes (get_slot_state s st')) = true.
  Proof.
    intros Hhandler Hseen.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [phase_slot | phase_slot | phase_slot | phase_slot].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (@partition_due_proposals
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof sign_proposal_root
           me now st (mls_pending_proposals st)).
      inversion Hhandler; subst; clear Hhandler.
      unfold set_pending_proposals.
      simpl.
      exact Hseen.
    }
    all:
      destruct
        (slot_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock me now phase_slot st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase;
      inversion Hhandler; subst; clear Hhandler;
      eapply
        mcp_liveness_slot_phase_step_preserves_fallback_vote_seen_any_slot;
      eauto.
  Qed.

  Lemma mcp_liveness_honest_input_handler_preserves_vote_seen
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (s : SlotT) (vote : VoteMessageT) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    vote_seen vote (mss_votes (get_slot_state s st)) = true ->
    vote_seen vote (mss_votes (get_slot_state s st')) = true.
  Proof.
    intros Hhandler Hseen.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | opened | decision_slot mb cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)).
      {
        inversion Hhandler; subst; clear Hhandler.
        rewrite mcp_liveness_add_pending_proposal_get_slot_state.
        exact Hseen.
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      destruct (slot_opened opened st || slot_resolved opened st).
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        rewrite mcp_liveness_open_slot_and_skip_lower_get_slot_state.
        exact Hseen.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = decision_slot /\
            active_participating decision_slot st = true /\
            mss_mvba_invoked (get_slot_state decision_slot st) = true /\
            slot_finalized decision_slot st = false)).
      {
        destruct
          (@emit_commit_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             recover_proposals decision_slot mb st)
          as [commit_outs commit_st] eqn:Hemit.
        inversion Hhandler; subst; clear Hhandler.
        destruct (decide (s = decision_slot)) as [Heq | Hneq].
        {
          subst s.
          apply mcp_liveness_update_mark_finalized_preserves_vote_seen.
          rewrite
            (mcp_liveness_emit_commit_outputs_get_slot_state
               decision_slot Hemit).
          exact Hseen.
        }
        {
          unfold update_slot_state.
          rewrite mcp_liveness_get_put_slot_state_neq by exact Hneq.
          rewrite
            (mcp_liveness_emit_commit_outputs_get_slot_state
               s Hemit).
          exact Hseen.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
  Qed.

  Lemma mcp_liveness_honest_input_handler_preserves_fallback_vote_seen
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (s : SlotT) (vote : FallbackVoteMessageT) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    fallback_vote_seen vote
      (mss_fallback_votes (get_slot_state s st)) = true ->
    fallback_vote_seen vote
      (mss_fallback_votes (get_slot_state s st')) = true.
  Proof.
    intros Hhandler Hseen.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | opened | decision_slot mb cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)).
      {
        inversion Hhandler; subst; clear Hhandler.
        rewrite mcp_liveness_add_pending_proposal_get_slot_state.
        exact Hseen.
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      destruct (slot_opened opened st || slot_resolved opened st).
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        rewrite mcp_liveness_open_slot_and_skip_lower_get_slot_state.
        exact Hseen.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = decision_slot /\
            active_participating decision_slot st = true /\
            mss_mvba_invoked (get_slot_state decision_slot st) = true /\
            slot_finalized decision_slot st = false)).
      {
        destruct
          (@emit_commit_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             recover_proposals decision_slot mb st)
          as [commit_outs commit_st] eqn:Hemit.
        inversion Hhandler; subst; clear Hhandler.
        destruct (decide (s = decision_slot)) as [Heq | Hneq].
        {
          subst s.
          apply
            mcp_liveness_update_mark_finalized_preserves_fallback_vote_seen.
          rewrite
            (mcp_liveness_emit_commit_outputs_get_slot_state
               decision_slot Hemit).
          exact Hseen.
        }
        {
          unfold update_slot_state.
          rewrite mcp_liveness_get_put_slot_state_neq by exact Hneq.
          rewrite
            (mcp_liveness_emit_commit_outputs_get_slot_state
               s Hemit).
          exact Hseen.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
  Qed.

  Lemma mcp_liveness_honest_net_handler_preserves_vote_seen
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (target_slot : SlotT) (seen_vote : VoteMessageT) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    vote_seen seen_vote
      (mss_votes (get_slot_state target_slot st)) = true ->
    vote_seen seen_vote
      (mss_votes (get_slot_state target_slot st')) = true.
  Proof.
    intros Hhandler Hseen.
    unfold honest_net_handler in Hhandler.
    destruct msg as
      [chunk | incoming_vote | fast_slot mb | incoming_commit_vote |
       qc_slot entries cert | incoming_fallback_vote | commit_slot mb cert].
    {
      destruct (valid_chunk_message chunk).
      {
        set
          (msg_slot :=
             chunk_header_slot (chunk_message_header chunk)) in *.
        set (slot_state := get_slot_state msg_slot st) in *.
        destruct
          (decidable.bool_decide
             (active_participating msg_slot st = true /\
              chunk_seen chunk (mss_chunks slot_state) = false)).
        {
          set
            (eligible_for_vote :=
               decidable.bool_decide (now < slot_deadline msg_slot)) in *.
          destruct
            (decidable.bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst; clear Hhandler;
            eapply mcp_liveness_put_slot_state_preserves_vote_seen.
          {
            intro Heq.
            subst target_slot.
            subst slot_state.
            apply mcp_liveness_record_chunk_preserves_vote_seen.
            exact Hseen.
          }
          {
            exact Hseen.
          }
          {
            intro Heq.
            subst target_slot.
            subst slot_state.
            apply mcp_liveness_record_chunk_preserves_vote_seen.
            exact Hseen.
          }
          {
            exact Hseen.
          }
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          exact Hseen.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      set (msg_slot := vote_message_slot incoming_vote) in *.
      set (slot_state0 := get_slot_state msg_slot st) in *.
      destruct
        (decidable.bool_decide
           (validator_member validators (vote_message_voter incoming_vote) =
            true /\
            valid_vote_message
              (vote_message_voter incoming_vote) incoming_vote = true /\
            active_participating msg_slot st = true)).
      {
        set
          (slot_state :=
             if vote_seen incoming_vote (mss_votes slot_state0)
             then slot_state0
             else record_vote incoming_vote slot_state0) in *.
        assert
          (Hslot_state_seen :
            target_slot = msg_slot ->
            vote_seen seen_vote (mss_votes slot_state) = true).
        {
          intro Heq.
          subst target_slot.
          unfold slot_state.
          destruct
            (vote_seen incoming_vote (mss_votes slot_state0)).
          {
            subst slot_state0.
            exact Hseen.
          }
          {
            subst slot_state0.
            apply mcp_liveness_record_vote_preserves_vote_seen.
            exact Hseen.
          }
        }
        destruct (try_fast_metablock msg_slot (mss_votes slot_state))
          as [mb|] eqn:Hfast.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot msg_slot mb = true /\
                valid_fast_metablock mb = true)).
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap recover_proposals sign_commit_entries
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now msg_slot mb slot_state)
              as [[slot_state_after outs_fast] sent_fast] eqn:Hprocess.
            inversion Hhandler; subst; clear Hhandler.
            eapply mcp_liveness_put_slot_state_preserves_vote_seen.
            {
              intro Heq.
              subst target_slot.
              eapply
                mcp_liveness_process_fast_metablock_and_due_mvba_preserves_vote_seen.
              {
                exact Hprocess.
              }
              {
                apply Hslot_state_seen.
                reflexivity.
              }
            }
            {
              exact Hseen.
            }
          }
          {
            set (st0 := put_slot_state msg_slot slot_state st) in *.
            destruct
              (slot_phase_step
                 validators phase_gap fallback_reencoded_chunk
                 fallback_reencoded_merkle_proof decrypt_share
                 fallback_decoded_root sign_entry sign_fallback_entry
                 sign_fallback_slot valid_fast_metablock valid_mvba_input
                 try_fallback_metablock me now msg_slot st0)
              as [[outs_phase st_after] sent_phase] eqn:Hphase.
            inversion Hhandler; subst; clear Hhandler.
            eapply mcp_liveness_slot_phase_step_preserves_vote_seen_any_slot.
            {
              exact Hphase.
            }
            {
              subst st0.
              eapply mcp_liveness_put_slot_state_preserves_vote_seen.
              {
                exact Hslot_state_seen.
              }
              {
                exact Hseen.
              }
            }
          }
        }
        {
          set (st0 := put_slot_state msg_slot slot_state st) in *.
          destruct
            (slot_phase_step
               validators phase_gap fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share
               fallback_decoded_root sign_entry sign_fallback_entry
               sign_fallback_slot valid_fast_metablock valid_mvba_input
               try_fallback_metablock me now msg_slot st0)
            as [[outs_phase st_after] sent_phase] eqn:Hphase.
          inversion Hhandler; subst; clear Hhandler.
          eapply mcp_liveness_slot_phase_step_preserves_vote_seen_any_slot.
          {
            exact Hphase.
          }
          {
            subst st0.
            eapply mcp_liveness_put_slot_state_preserves_vote_seen.
            {
              exact Hslot_state_seen.
            }
            {
              exact Hseen.
            }
          }
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = fast_slot /\
            active_participating fast_slot st = true)).
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals sign_commit_entries
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now fast_slot mb (get_slot_state fast_slot st))
          as [[slot_state_after outs_fast] sent_fast] eqn:Hprocess.
        inversion Hhandler; subst; clear Hhandler.
        eapply mcp_liveness_put_slot_state_preserves_vote_seen.
        {
          intro Heq.
          subst target_slot.
          eapply
            mcp_liveness_process_fast_metablock_and_due_mvba_preserves_vote_seen.
          {
            exact Hprocess.
          }
          {
            exact Hseen.
          }
        }
        {
          exact Hseen.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      set (msg_slot := commit_vote_slot incoming_commit_vote) in *.
      set (slot_state0 := get_slot_state msg_slot st) in *.
      destruct
        (decidable.bool_decide
           (validator_member validators
              (commit_vote_voter incoming_commit_vote) = true /\
            valid_commit_vote
              (commit_vote_voter incoming_commit_vote)
              incoming_commit_vote = true /\
            active_participating msg_slot st = true /\
            commit_vote_seen incoming_commit_vote
              (mss_commit_votes slot_state0) = false)).
      {
        set
          (slot_state :=
             record_commit_vote incoming_commit_vote slot_state0) in *.
        set (st0 := put_slot_state msg_slot slot_state st) in *.
        assert
          (Hseen_st0 :
            vote_seen seen_vote
              (mss_votes (get_slot_state target_slot st0)) = true).
        {
          subst st0.
          eapply mcp_liveness_put_slot_state_preserves_vote_seen.
          {
            intro Heq.
            subst target_slot.
            subst slot_state slot_state0.
            apply mcp_liveness_record_commit_vote_preserves_vote_seen.
            exact Hseen.
          }
          {
            exact Hseen.
          }
        }
        destruct
          (try_fast_commit_certificate
             msg_slot (commit_vote_entries incoming_commit_vote)
             (mss_commit_votes slot_state))
          as [fast_cert|] eqn:Hcert.
        {
          destruct
            (decidable.bool_decide
               (valid_fast_commit_certificate
                  msg_slot (commit_vote_entries incoming_commit_vote)
                  fast_cert = true)).
          {
            set
              (mb :=
                 mkMetaBlock
                   msg_slot
                   (List.map
                      (fun entry =>
                         (entry_proposer entry, EvidenceFastQC entry []))
                      (commit_vote_entries incoming_commit_vote))
                   None) in *.
            destruct
              (emit_commit_outputs recover_proposals msg_slot mb st0)
              as [commit_outs commit_st] eqn:Hemit.
            inversion Hhandler; subst; clear Hhandler.
            eapply mcp_liveness_emit_update_mark_finalized_preserves_vote_seen.
            {
              exact Hemit.
            }
            {
              exact Hseen_st0.
            }
          }
          {
            inversion Hhandler; subst; clear Hhandler.
            exact Hseen_st0.
          }
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          exact Hseen_st0.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_fast_commit_certificate qc_slot entries cert = true /\
            slot_finalized qc_slot st = false /\
            slot_skipped qc_slot st = false)).
      {
        set
          (mb :=
             mkMetaBlock
               qc_slot
               (List.map
                  (fun entry => (entry_proposer entry, EvidenceFastQC entry []))
                  entries)
               None) in *.
        destruct
          (emit_commit_outputs recover_proposals qc_slot mb st)
          as [commit_outs commit_st] eqn:Hemit.
        inversion Hhandler; subst; clear Hhandler.
        eapply mcp_liveness_emit_update_mark_finalized_preserves_vote_seen.
        {
          exact Hemit.
        }
        {
          exact Hseen.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      set (msg_slot := fallback_vote_slot incoming_fallback_vote) in *.
      set (slot_state0 := get_slot_state msg_slot st) in *.
      destruct
        (decidable.bool_decide
           (validator_member validators
              (fallback_vote_voter incoming_fallback_vote) = true /\
            valid_fallback_vote
              (fallback_vote_voter incoming_fallback_vote)
              incoming_fallback_vote = true /\
            active_participating msg_slot st = true /\
            fallback_vote_seen incoming_fallback_vote
              (mss_fallback_votes slot_state0) = false)).
      {
        set
          (slot_state :=
             record_fallback_vote incoming_fallback_vote slot_state0) in *.
        set (st0 := put_slot_state msg_slot slot_state st) in *.
        destruct
          (slot_phase_step
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock me now msg_slot st0)
          as [[outs_phase st_after] sent_phase] eqn:Hphase.
        inversion Hhandler; subst; clear Hhandler.
        eapply mcp_liveness_slot_phase_step_preserves_vote_seen_any_slot.
        {
          exact Hphase.
        }
        {
          subst st0.
          eapply mcp_liveness_put_slot_state_preserves_vote_seen.
          {
            intro Heq.
            subst target_slot.
            subst slot_state slot_state0.
            apply mcp_liveness_record_fallback_vote_preserves_vote_seen.
            exact Hseen.
          }
          {
            exact Hseen.
          }
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = commit_slot /\
            slot_finalized commit_slot st = false /\
            slot_skipped commit_slot st = false)).
      {
        destruct
          (emit_commit_outputs recover_proposals commit_slot mb st)
          as [commit_outs commit_st] eqn:Hemit.
        inversion Hhandler; subst; clear Hhandler.
        eapply mcp_liveness_emit_update_mark_finalized_preserves_vote_seen.
        {
          exact Hemit.
        }
        {
          exact Hseen.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
  Qed.

  Lemma mcp_liveness_honest_net_handler_preserves_fallback_vote_seen
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (target_slot : SlotT) (seen_vote : FallbackVoteMessageT) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    fallback_vote_seen seen_vote
      (mss_fallback_votes (get_slot_state target_slot st)) = true ->
    fallback_vote_seen seen_vote
      (mss_fallback_votes (get_slot_state target_slot st')) = true.
  Proof.
    intros Hhandler Hseen.
    unfold honest_net_handler in Hhandler.
    destruct msg as
      [chunk | incoming_vote | fast_slot mb | incoming_commit_vote |
       qc_slot entries cert | incoming_fallback_vote | commit_slot mb cert].
    {
      destruct (valid_chunk_message chunk).
      {
        set
          (msg_slot :=
             chunk_header_slot (chunk_message_header chunk)) in *.
        set (slot_state := get_slot_state msg_slot st) in *.
        destruct
          (decidable.bool_decide
             (active_participating msg_slot st = true /\
              chunk_seen chunk (mss_chunks slot_state) = false)).
        {
          set
            (eligible_for_vote :=
               decidable.bool_decide (now < slot_deadline msg_slot)) in *.
          destruct
            (decidable.bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst; clear Hhandler;
            eapply mcp_liveness_put_slot_state_preserves_fallback_vote_seen.
          {
            intro Heq.
            subst target_slot.
            subst slot_state.
            apply mcp_liveness_record_chunk_preserves_fallback_vote_seen.
            exact Hseen.
          }
          {
            exact Hseen.
          }
          {
            intro Heq.
            subst target_slot.
            subst slot_state.
            apply mcp_liveness_record_chunk_preserves_fallback_vote_seen.
            exact Hseen.
          }
          {
            exact Hseen.
          }
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          exact Hseen.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      set (msg_slot := vote_message_slot incoming_vote) in *.
      set (slot_state0 := get_slot_state msg_slot st) in *.
      destruct
        (decidable.bool_decide
           (validator_member validators (vote_message_voter incoming_vote) =
            true /\
            valid_vote_message
              (vote_message_voter incoming_vote) incoming_vote = true /\
            active_participating msg_slot st = true)).
      {
        set
          (slot_state :=
             if vote_seen incoming_vote (mss_votes slot_state0)
             then slot_state0
             else record_vote incoming_vote slot_state0) in *.
        assert
          (Hslot_state_seen :
            target_slot = msg_slot ->
            fallback_vote_seen seen_vote
              (mss_fallback_votes slot_state) = true).
        {
          intro Heq.
          subst target_slot.
          unfold slot_state.
          destruct
            (vote_seen incoming_vote (mss_votes slot_state0)).
          {
            subst slot_state0.
            exact Hseen.
          }
          {
            subst slot_state0.
            apply mcp_liveness_record_vote_preserves_fallback_vote_seen.
            exact Hseen.
          }
        }
        destruct (try_fast_metablock msg_slot (mss_votes slot_state))
          as [mb|] eqn:Hfast.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot msg_slot mb = true /\
                valid_fast_metablock mb = true)).
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap recover_proposals sign_commit_entries
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now msg_slot mb slot_state)
              as [[slot_state_after outs_fast] sent_fast] eqn:Hprocess.
            inversion Hhandler; subst; clear Hhandler.
            eapply mcp_liveness_put_slot_state_preserves_fallback_vote_seen.
            {
              intro Heq.
              subst target_slot.
              eapply
                mcp_liveness_process_fast_metablock_and_due_mvba_preserves_fallback_vote_seen.
              {
                exact Hprocess.
              }
              {
                apply Hslot_state_seen.
                reflexivity.
              }
            }
            {
              exact Hseen.
            }
          }
          {
            set (st0 := put_slot_state msg_slot slot_state st) in *.
            destruct
              (slot_phase_step
                 validators phase_gap fallback_reencoded_chunk
                 fallback_reencoded_merkle_proof decrypt_share
                 fallback_decoded_root sign_entry sign_fallback_entry
                 sign_fallback_slot valid_fast_metablock valid_mvba_input
                 try_fallback_metablock me now msg_slot st0)
              as [[outs_phase st_after] sent_phase] eqn:Hphase.
            inversion Hhandler; subst; clear Hhandler.
            eapply
              mcp_liveness_slot_phase_step_preserves_fallback_vote_seen_any_slot.
            {
              exact Hphase.
            }
            {
              subst st0.
              eapply mcp_liveness_put_slot_state_preserves_fallback_vote_seen.
              {
                exact Hslot_state_seen.
              }
              {
                exact Hseen.
              }
            }
          }
        }
        {
          set (st0 := put_slot_state msg_slot slot_state st) in *.
          destruct
            (slot_phase_step
               validators phase_gap fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share
               fallback_decoded_root sign_entry sign_fallback_entry
               sign_fallback_slot valid_fast_metablock valid_mvba_input
               try_fallback_metablock me now msg_slot st0)
            as [[outs_phase st_after] sent_phase] eqn:Hphase.
          inversion Hhandler; subst; clear Hhandler.
          eapply
            mcp_liveness_slot_phase_step_preserves_fallback_vote_seen_any_slot.
          {
            exact Hphase.
          }
          {
            subst st0.
            eapply mcp_liveness_put_slot_state_preserves_fallback_vote_seen.
            {
              exact Hslot_state_seen.
            }
            {
              exact Hseen.
            }
          }
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = fast_slot /\
            active_participating fast_slot st = true)).
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals sign_commit_entries
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now fast_slot mb (get_slot_state fast_slot st))
          as [[slot_state_after outs_fast] sent_fast] eqn:Hprocess.
        inversion Hhandler; subst; clear Hhandler.
        eapply mcp_liveness_put_slot_state_preserves_fallback_vote_seen.
        {
          intro Heq.
          subst target_slot.
          eapply
            mcp_liveness_process_fast_metablock_and_due_mvba_preserves_fallback_vote_seen.
          {
            exact Hprocess.
          }
          {
            exact Hseen.
          }
        }
        {
          exact Hseen.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      set (msg_slot := commit_vote_slot incoming_commit_vote) in *.
      set (slot_state0 := get_slot_state msg_slot st) in *.
      destruct
        (decidable.bool_decide
           (validator_member validators
              (commit_vote_voter incoming_commit_vote) = true /\
            valid_commit_vote
              (commit_vote_voter incoming_commit_vote)
              incoming_commit_vote = true /\
            active_participating msg_slot st = true /\
            commit_vote_seen incoming_commit_vote
              (mss_commit_votes slot_state0) = false)).
      {
        set
          (slot_state :=
             record_commit_vote incoming_commit_vote slot_state0) in *.
        set (st0 := put_slot_state msg_slot slot_state st) in *.
        assert
          (Hseen_st0 :
            fallback_vote_seen seen_vote
              (mss_fallback_votes (get_slot_state target_slot st0)) = true).
        {
          subst st0.
          eapply mcp_liveness_put_slot_state_preserves_fallback_vote_seen.
          {
            intro Heq.
            subst target_slot.
            subst slot_state slot_state0.
            apply
              mcp_liveness_record_commit_vote_preserves_fallback_vote_seen.
            exact Hseen.
          }
          {
            exact Hseen.
          }
        }
        destruct
          (try_fast_commit_certificate
             msg_slot (commit_vote_entries incoming_commit_vote)
             (mss_commit_votes slot_state))
          as [fast_cert|] eqn:Hcert.
        {
          destruct
            (decidable.bool_decide
               (valid_fast_commit_certificate
                  msg_slot (commit_vote_entries incoming_commit_vote)
                  fast_cert = true)).
          {
            set
              (mb :=
                 mkMetaBlock
                   msg_slot
                   (List.map
                      (fun entry =>
                         (entry_proposer entry, EvidenceFastQC entry []))
                      (commit_vote_entries incoming_commit_vote))
                   None) in *.
            destruct
              (emit_commit_outputs recover_proposals msg_slot mb st0)
              as [commit_outs commit_st] eqn:Hemit.
            inversion Hhandler; subst; clear Hhandler.
            eapply
              mcp_liveness_emit_update_mark_finalized_preserves_fallback_vote_seen.
            {
              exact Hemit.
            }
            {
              exact Hseen_st0.
            }
          }
          {
            inversion Hhandler; subst; clear Hhandler.
            exact Hseen_st0.
          }
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          exact Hseen_st0.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_fast_commit_certificate qc_slot entries cert = true /\
            slot_finalized qc_slot st = false /\
            slot_skipped qc_slot st = false)).
      {
        set
          (mb :=
             mkMetaBlock
               qc_slot
               (List.map
                  (fun entry => (entry_proposer entry, EvidenceFastQC entry []))
                  entries)
               None) in *.
        destruct
          (emit_commit_outputs recover_proposals qc_slot mb st)
          as [commit_outs commit_st] eqn:Hemit.
        inversion Hhandler; subst; clear Hhandler.
        eapply
          mcp_liveness_emit_update_mark_finalized_preserves_fallback_vote_seen.
        {
          exact Hemit.
        }
        {
          exact Hseen.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      set (msg_slot := fallback_vote_slot incoming_fallback_vote) in *.
      set (slot_state0 := get_slot_state msg_slot st) in *.
      destruct
        (decidable.bool_decide
           (validator_member validators
              (fallback_vote_voter incoming_fallback_vote) = true /\
            valid_fallback_vote
              (fallback_vote_voter incoming_fallback_vote)
              incoming_fallback_vote = true /\
            active_participating msg_slot st = true /\
            fallback_vote_seen incoming_fallback_vote
              (mss_fallback_votes slot_state0) = false)).
      {
        set
          (slot_state :=
             record_fallback_vote incoming_fallback_vote slot_state0) in *.
        set (st0 := put_slot_state msg_slot slot_state st) in *.
        destruct
          (slot_phase_step
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock me now msg_slot st0)
          as [[outs_phase st_after] sent_phase] eqn:Hphase.
        inversion Hhandler; subst; clear Hhandler.
        eapply
          mcp_liveness_slot_phase_step_preserves_fallback_vote_seen_any_slot.
        {
          exact Hphase.
        }
        {
          subst st0.
          eapply mcp_liveness_put_slot_state_preserves_fallback_vote_seen.
          {
            intro Heq.
            subst target_slot.
            subst slot_state slot_state0.
            apply mcp_liveness_record_fallback_vote_preserves_fallback_vote_seen.
            exact Hseen.
          }
          {
            exact Hseen.
          }
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = commit_slot /\
            slot_finalized commit_slot st = false /\
            slot_skipped commit_slot st = false)).
      {
        destruct
          (emit_commit_outputs recover_proposals commit_slot mb st)
          as [commit_outs commit_st] eqn:Hemit.
        inversion Hhandler; subst; clear Hhandler.
        eapply
          mcp_liveness_emit_update_mark_finalized_preserves_fallback_vote_seen.
        {
          exact Hemit.
        }
        {
          exact Hseen.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hseen.
      }
    }
  Qed.

  Ltac reduce_mcp_liveness_timed_handlers :=
    cbn
      [net_handlers input_handlers input_timer_commands startup_handler
       handle_timer local_time environment_local_time
       timed_protocol_params timed_environment_params
       McpTimedParamsT McpTimedProtocolParams McpTimedEnvironmentParams]
      in *.

  Lemma mcp_liveness_timed_step_preserves_vote_seen
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (target_slot : SlotT) (vote : VoteMessageT) :
    @honest_node Validator node_is_honest v ->
    @timed_step McpTimedParamsT net net' ev ->
    (exists st,
      tn_state net v = McpHonestState st /\
      vote_seen vote (mss_votes (get_slot_state target_slot st)) = true) ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      vote_seen vote (mss_votes (get_slot_state target_slot st')) = true.
  Proof.
    intros Hhonest Hstep Hseen_net.
    destruct Hseen_net as [st [Hstate Hseen]].
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_liveness_timed_handlers;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@honest_net_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _ _ _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries valid_chunk_message valid_vote_message
             valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote
             valid_mvba_input valid_mvba_certificate try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_liveness_honest_net_handler_preserves_vote_seen.
          {
            exact Hhonest_handler.
          }
          {
            exact Hseen.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hseen].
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
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_liveness_honest_input_handler_preserves_vote_seen.
          {
            exact Hhonest_handler.
          }
          {
            exact Hseen.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hseen].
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
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_liveness_honest_input_handler_preserves_vote_seen.
          {
            exact Hhonest_handler.
          }
          {
            exact Hseen.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hseen].
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exists st.
        split; [reflexivity | exact Hseen].
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hseen].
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
          (@honest_timer_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert
             _ validators network_delta phase_gap
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outputs' st_after] sent'] timer_commands']
          eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_liveness_honest_timer_handler_preserves_vote_seen.
          {
            exact Hhonest_handler.
          }
          {
            exact Hseen.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hseen].
      }
    }
    all:
      exists st;
      split; [exact Hstate | exact Hseen].
  Qed.

  Lemma mcp_liveness_timed_step_preserves_fallback_vote_seen
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (target_slot : SlotT) (vote : FallbackVoteMessageT) :
    @honest_node Validator node_is_honest v ->
    @timed_step McpTimedParamsT net net' ev ->
    (exists st,
      tn_state net v = McpHonestState st /\
      fallback_vote_seen vote
        (mss_fallback_votes (get_slot_state target_slot st)) = true) ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      fallback_vote_seen vote
        (mss_fallback_votes (get_slot_state target_slot st')) = true.
  Proof.
    intros Hhonest Hstep Hseen_net.
    destruct Hseen_net as [st [Hstate Hseen]].
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_liveness_timed_handlers;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@honest_net_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _ _ _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries valid_chunk_message valid_vote_message
             valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote
             valid_mvba_input valid_mvba_certificate try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply
            mcp_liveness_honest_net_handler_preserves_fallback_vote_seen.
          {
            exact Hhonest_handler.
          }
          {
            exact Hseen.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hseen].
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
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply
            mcp_liveness_honest_input_handler_preserves_fallback_vote_seen.
          {
            exact Hhonest_handler.
          }
          {
            exact Hseen.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hseen].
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
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply
            mcp_liveness_honest_input_handler_preserves_fallback_vote_seen.
          {
            exact Hhonest_handler.
          }
          {
            exact Hseen.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hseen].
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exists st.
        split; [reflexivity | exact Hseen].
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hseen].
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
          (@honest_timer_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert
             _ validators network_delta phase_gap
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outputs' st_after] sent'] timer_commands']
          eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply
            mcp_liveness_honest_timer_handler_preserves_fallback_vote_seen.
          {
            exact Hhonest_handler.
          }
          {
            exact Hseen.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hseen].
      }
    }
    all:
      exists st;
      split; [exact Hstate | exact Hseen].
  Qed.

  Lemma mcp_liveness_timed_step_star_preserves_vote_seen
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (target_slot : SlotT) (vote : VoteMessageT) :
    @honest_node Validator node_is_honest v ->
    @timed_step_star McpTimedParamsT net net' tr ->
    (exists st,
      tn_state net v = McpHonestState st /\
      vote_seen vote (mss_votes (get_slot_state target_slot st)) = true) ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      vote_seen vote (mss_votes (get_slot_state target_slot st')) = true.
  Proof.
    intros Hhonest Hstar Hseen.
    induction Hstar as [net0 | net1 net2 net3 ev rest Hstep Hsuffix IH].
    {
      exact Hseen.
    }
    {
      apply IH.
      eapply mcp_liveness_timed_step_preserves_vote_seen.
      {
        exact Hhonest.
      }
      {
        exact Hstep.
      }
      {
        exact Hseen.
      }
    }
  Qed.

  Lemma mcp_liveness_timed_step_star_preserves_fallback_vote_seen
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (target_slot : SlotT) (vote : FallbackVoteMessageT) :
    @honest_node Validator node_is_honest v ->
    @timed_step_star McpTimedParamsT net net' tr ->
    (exists st,
      tn_state net v = McpHonestState st /\
      fallback_vote_seen vote
        (mss_fallback_votes (get_slot_state target_slot st)) = true) ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      fallback_vote_seen vote
        (mss_fallback_votes (get_slot_state target_slot st')) = true.
  Proof.
    intros Hhonest Hstar Hseen.
    induction Hstar as [net0 | net1 net2 net3 ev rest Hstep Hsuffix IH].
    {
      exact Hseen.
    }
    {
      apply IH.
      eapply mcp_liveness_timed_step_preserves_fallback_vote_seen.
      {
        exact Hhonest.
      }
      {
        exact Hstep.
      }
      {
        exact Hseen.
      }
    }
  Qed.

  Lemma mcp_liveness_delivery_event_after_packet_sent
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_sent_at p < te_time ev.
  Proof.
    intros Hexec Hin Hkind.
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [_pre [_post [net_before [_net_after
        [_Hsplit [Hprefix [Hstep _Hsuffix]]]]]]].
    assert (Hsent_by_time : @packets_sent_by_time McpTimedParamsT net_before).
    {
      eapply timed_step_star_packets_sent_by_time.
      {
        apply timed_init_packets_sent_by_time.
      }
      {
        exact Hprefix.
      }
    }
    eapply timed_step_delivered_after_sent.
    {
      exact Hsent_by_time.
    }
    {
      exact Hstep.
    }
    {
      exact Hkind.
    }
  Qed.

  Lemma mcp_liveness_event_strictly_after_split_in_suffix
      (tr pre post : list McpEventT)
      (ev_middle ev : McpEventT)
      (net_initial net_before_middle net_after_middle : McpNetworkT) :
    tr = pre ++ ev_middle :: post ->
    @timed_step_star McpTimedParamsT net_initial net_before_middle pre ->
    @timed_step McpTimedParamsT
      net_before_middle net_after_middle ev_middle ->
    In ev tr ->
    te_time ev_middle < te_time ev ->
    In ev post.
  Proof.
    intros Htr Hprefix Hmiddle_step Hin Hafter.
    rewrite Htr in Hin.
    apply in_app_iff in Hin.
    destruct Hin as [Hin_pre | Hin_middle_or_post].
    {
      pose proof
        (@event_time_in_timed_step_star_bounds
           McpTimedParamsT net_initial net_before_middle pre ev
           Hprefix Hin_pre)
        as [_ Hpre_time].
      destruct (timed_step_time Hmiddle_step) as [Hmiddle_start _].
      lia.
    }
    {
      simpl in Hin_middle_or_post.
      destruct Hin_middle_or_post as [Heq | Hin_post].
      {
        subst ev.
        lia.
      }
      {
        exact Hin_post.
      }
    }
  Qed.

  Lemma mcp_liveness_delivered_vote_seen_persists_to_network
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (vote : VoteMessageT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgVote vote ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    exists st_before,
      @active_participating
        Validator Payload Root Chunk MerkleProof Share Sig _
        (vote_message_slot vote) st_before = true ->
      exists st_final,
        tn_state net (tp_dst p) = McpHonestState st_final /\
        vote_seen vote
          (mss_votes (get_slot_state (vote_message_slot vote) st_final)) =
        true.
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver Hbody Hmember Hvalid.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev
         Hexec Hhonest_dst Hin Hdeliver)
      as [_pre [_post [_net_before [_net_after
        [st_before [st_after [_sent [_next_id [_next_id'
          [_ [_ [_ [Hsuffix [_ [Hstate_after [Hhandler _Htag]]]]]]]]]]]]]]]].
    exists st_before.
    intros Hactive.
    assert
      (Hseen_after :
        vote_seen vote
          (mss_votes (get_slot_state (vote_message_slot vote) st_after)) =
        true).
    {
      rewrite Hbody in Hhandler.
      eapply mcp_liveness_honest_net_handler_vote_seen.
      {
        exact Hhandler.
      }
      {
        exact Hmember.
      }
      {
        exact Hvalid.
      }
      {
        exact Hactive.
      }
    }
    eapply mcp_liveness_timed_step_star_preserves_vote_seen.
    {
      exact Hhonest_dst.
    }
    {
      exact Hsuffix.
    }
    {
      exists st_after.
      split.
      {
        exact Hstate_after.
      }
      {
        exact Hseen_after.
      }
    }
  Qed.

  Lemma mcp_liveness_delivered_vote_seen_persists_to_later_event
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev deliver_later : McpEventT) (vote : VoteMessageT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgVote vote ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    In deliver_later tr ->
    te_time ev < te_time deliver_later ->
    exists receiver_st_before pre_later post_later
      net_before_later net_after_later st_later,
      tr = pre_later ++ deliver_later :: post_later /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before_later pre_later /\
      @timed_step McpTimedParamsT
        net_before_later net_after_later deliver_later /\
      @timed_step_star
        McpTimedParamsT net_after_later net post_later /\
      tn_state net_before_later (tp_dst p) = McpHonestState st_later /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         (vote_message_slot vote) receiver_st_before = true ->
       vote_seen vote
         (mss_votes (get_slot_state (vote_message_slot vote) st_later)) =
       true).
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver Hbody Hmember Hvalid
      Hlater_in Hlater_time.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev
         Hexec Hhonest_dst Hin Hdeliver)
      as [pre [post [net_before [net_after
        [receiver_st_before [receiver_st_after [sent [next_id [next_id'
          [Htr [Hprefix [Hstep [Hsuffix
            [_Hstate_before [Hstate_after [Hhandler _Htag]]]]]]]]]]]]]]]].
    assert (Hlater_post : In deliver_later post).
    {
      eapply mcp_liveness_event_strictly_after_split_in_suffix.
      {
        exact Htr.
      }
      {
        exact Hprefix.
      }
      {
        exact Hstep.
      }
      {
        exact Hlater_in.
      }
      {
        exact Hlater_time.
      }
    }
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT net_after net post deliver_later
         Hsuffix Hlater_post)
      as [between [post_later [net_before_later [net_after_later
        [Hpost [Hbetween [Hlater_step Hafter_later]]]]]]].
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=net_after) (net':=net_before_later) (tr:=between)
         (tp_dst p) (st:=receiver_st_after)
         Hbetween Hstate_after)
      as [st_later Hstate_later].
    set (pre_later := List.app pre (ev :: between)).
    exists receiver_st_before.
    exists pre_later.
    exists post_later.
    exists net_before_later.
    exists net_after_later.
    exists st_later.
    split.
    {
      subst pre_later.
      rewrite Htr.
      rewrite Hpost.
      rewrite <- app_assoc.
      reflexivity.
    }
    split.
    {
      eapply mcp_timed_step_star_app.
      {
        exact Hprefix.
      }
      {
        econstructor.
        {
          exact Hstep.
        }
        {
          exact Hbetween.
        }
      }
    }
    split.
    {
      exact Hlater_step.
    }
    split.
    {
      exact Hafter_later.
    }
    split.
    {
      exact Hstate_later.
    }
    intros Hactive.
    assert
      (Hseen_after :
        vote_seen vote
          (mss_votes
             (get_slot_state (vote_message_slot vote) receiver_st_after)) =
        true).
    {
      rewrite Hbody in Hhandler.
      eapply mcp_liveness_honest_net_handler_vote_seen.
      {
        exact Hhandler.
      }
      {
        exact Hmember.
      }
      {
        exact Hvalid.
      }
      {
        exact Hactive.
      }
    }
    destruct
      (mcp_liveness_timed_step_star_preserves_vote_seen
         (net:=net_after) (net':=net_before_later) (tr:=between)
         (v:=tp_dst p) (vote_message_slot vote) vote
         Hhonest_dst Hbetween)
      as [st_later' [Hstate_later' Hseen_later]].
    {
      exists receiver_st_after.
      split.
      {
        exact Hstate_after.
      }
      {
        exact Hseen_after.
      }
    }
    assert
      (Heq_state :
        @McpHonestState
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          st_later' =
        @McpHonestState
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          st_later).
    {
      transitivity (tn_state net_before_later (tp_dst p)).
      {
        symmetry.
        exact Hstate_later'.
      }
      {
        exact Hstate_later.
      }
      }
      inversion Heq_state; subst.
      exact Hseen_later.
  Qed.

  Lemma mcp_liveness_delivered_fallback_vote_seen_persists_to_network
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (vote : FallbackVoteMessageT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgFallbackVote vote ->
    validator_member validators (fallback_vote_voter vote) = true ->
    valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    exists st_before,
      @active_participating
        Validator Payload Root Chunk MerkleProof Share Sig _
        (fallback_vote_slot vote) st_before = true ->
      exists st_final,
        tn_state net (tp_dst p) = McpHonestState st_final /\
        fallback_vote_seen vote
          (mss_fallback_votes
             (get_slot_state (fallback_vote_slot vote) st_final)) =
        true.
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver Hbody Hmember Hvalid.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev
         Hexec Hhonest_dst Hin Hdeliver)
      as [_pre [_post [_net_before [_net_after
        [st_before [st_after [_sent [_next_id [_next_id'
          [_ [_ [_ [Hsuffix [_ [Hstate_after [Hhandler _Htag]]]]]]]]]]]]]]]].
    exists st_before.
    intros Hactive.
    assert
      (Hseen_after :
        fallback_vote_seen vote
          (mss_fallback_votes
             (get_slot_state (fallback_vote_slot vote) st_after)) =
        true).
    {
      rewrite Hbody in Hhandler.
      eapply mcp_liveness_honest_net_handler_fallback_vote_seen.
      {
        exact Hhandler.
      }
      {
        exact Hmember.
      }
      {
        exact Hvalid.
      }
      {
        exact Hactive.
      }
    }
    eapply mcp_liveness_timed_step_star_preserves_fallback_vote_seen.
    {
      exact Hhonest_dst.
    }
    {
      exact Hsuffix.
    }
    {
      exists st_after.
      split.
      {
        exact Hstate_after.
      }
      {
        exact Hseen_after.
      }
    }
  Qed.

  Lemma mcp_liveness_delivered_fallback_vote_seen_persists_to_later_event
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev deliver_later : McpEventT) (vote : FallbackVoteMessageT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgFallbackVote vote ->
    validator_member validators (fallback_vote_voter vote) = true ->
    valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    In deliver_later tr ->
    te_time ev < te_time deliver_later ->
    exists receiver_st_before pre_later post_later
      net_before_later net_after_later st_later,
      tr = pre_later ++ deliver_later :: post_later /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before_later pre_later /\
      @timed_step McpTimedParamsT
        net_before_later net_after_later deliver_later /\
      @timed_step_star
        McpTimedParamsT net_after_later net post_later /\
      tn_state net_before_later (tp_dst p) = McpHonestState st_later /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         (fallback_vote_slot vote) receiver_st_before = true ->
       fallback_vote_seen vote
         (mss_fallback_votes
            (get_slot_state (fallback_vote_slot vote) st_later)) = true).
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver Hbody Hmember Hvalid
      Hlater_in Hlater_time.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev
         Hexec Hhonest_dst Hin Hdeliver)
      as [pre [post [net_before [net_after
        [receiver_st_before [receiver_st_after [sent [next_id [next_id'
          [Htr [Hprefix [Hstep [Hsuffix
            [_Hstate_before [Hstate_after [Hhandler _Htag]]]]]]]]]]]]]]]].
    assert (Hlater_post : In deliver_later post).
    {
      eapply mcp_liveness_event_strictly_after_split_in_suffix.
      {
        exact Htr.
      }
      {
        exact Hprefix.
      }
      {
        exact Hstep.
      }
      {
        exact Hlater_in.
      }
      {
        exact Hlater_time.
      }
    }
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT net_after net post deliver_later
         Hsuffix Hlater_post)
      as [between [post_later [net_before_later [net_after_later
        [Hpost [Hbetween [Hlater_step Hafter_later]]]]]]].
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=net_after) (net':=net_before_later) (tr:=between)
         (tp_dst p) (st:=receiver_st_after)
         Hbetween Hstate_after)
      as [st_later Hstate_later].
    set (pre_later := List.app pre (ev :: between)).
    exists receiver_st_before.
    exists pre_later.
    exists post_later.
    exists net_before_later.
    exists net_after_later.
    exists st_later.
    split.
    {
      subst pre_later.
      rewrite Htr.
      rewrite Hpost.
      rewrite <- app_assoc.
      reflexivity.
    }
    split.
    {
      eapply mcp_timed_step_star_app.
      {
        exact Hprefix.
      }
      {
        econstructor.
        {
          exact Hstep.
        }
        {
          exact Hbetween.
        }
      }
    }
    split.
    {
      exact Hlater_step.
    }
    split.
    {
      exact Hafter_later.
    }
    split.
    {
      exact Hstate_later.
    }
    intros Hactive.
    assert
      (Hseen_after :
        fallback_vote_seen vote
          (mss_fallback_votes
             (get_slot_state
                (fallback_vote_slot vote) receiver_st_after)) = true).
    {
      rewrite Hbody in Hhandler.
      eapply mcp_liveness_honest_net_handler_fallback_vote_seen.
      {
        exact Hhandler.
      }
      {
        exact Hmember.
      }
      {
        exact Hvalid.
      }
      {
        exact Hactive.
      }
    }
    destruct
      (mcp_liveness_timed_step_star_preserves_fallback_vote_seen
         (net:=net_after) (net':=net_before_later) (tr:=between)
         (v:=tp_dst p) (fallback_vote_slot vote) vote
         Hhonest_dst Hbetween)
      as [st_later' [Hstate_later' Hseen_later]].
    {
      exists receiver_st_after.
      split.
      {
        exact Hstate_after.
      }
      {
        exact Hseen_after.
      }
    }
    assert
      (Heq_state :
        @McpHonestState
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          st_later' =
        @McpHonestState
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          st_later).
    {
      transitivity (tn_state net_before_later (tp_dst p)).
      {
        symmetry.
        exact Hstate_later'.
      }
      {
        exact Hstate_later.
      }
    }
    inversion Heq_state; subst.
    exact Hseen_later.
  Qed.

  Lemma mcp_liveness_event_strictly_before_split_in_prefix
      (tr pre post : list McpEventT)
      (ev_middle ev : McpEventT)
      (net_before_middle net_after_middle net_final : McpNetworkT) :
    tr = pre ++ ev_middle :: post ->
    @timed_step McpTimedParamsT
      net_before_middle net_after_middle ev_middle ->
    @timed_step_star McpTimedParamsT
      net_after_middle net_final post ->
    In ev tr ->
    te_time ev < te_time ev_middle ->
    In ev pre.
  Proof using Type.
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
    {
      pose proof
        (@event_time_in_timed_step_star_bounds
           McpTimedParamsT net_after_middle net_final post ev
           Hsuffix Hin_post) as [Hpost_lower _].
      destruct (timed_step_time Hmiddle_step) as [_ Hmiddle_time].
      lia.
    }
  Qed.

  Lemma mcp_liveness_opened_output_reflected_in_later_state_exact
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT)
      (ev_open ev_later : McpEventT)
      (pre_later post_later : list McpEventT)
      (net_before_later net_after_later : McpNetworkT)
      (st_later : McpLocalStateT) :
    @honest_node Validator node_is_honest v ->
    In ev_open tr ->
    mcp_event_outputs v (MOutputOpened s) ev_open ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT
      net_after_later net post_later ->
    tn_state net_before_later v = McpHonestState st_later ->
    te_time ev_open < te_time ev_later ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    slot_opened s st_later = true.
  Proof using Type.
    intros Hhonest Hopen_in Hopen_output Htr Hprefix Hlater_step
      Hsuffix Hstate_later Hbefore Hopened_schedule.
    assert (Hopen_in_prefix : In ev_open pre_later).
    {
      eapply mcp_liveness_event_strictly_before_split_in_prefix.
      {
        exact Htr.
      }
      {
        exact Hlater_step.
      }
      {
        exact Hsuffix.
      }
      {
        exact Hopen_in.
      }
      {
        exact Hbefore.
      }
    }
    assert
      (Hopened_prefix :
        mcp_slot_opened_by_time pre_later (tn_time net_before_later) v s).
    {
      exists ev_open.
      split.
      {
        exact Hopen_in_prefix.
      }
      split.
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             McpTimedParamsT
             (@timed_init_network McpTimedParamsT) net_before_later
             pre_later ev_open Hprefix Hopen_in_prefix) as [_ Hupper].
        exact Hupper.
      }
      {
        exact Hopen_output.
      }
    }
    eapply mcp_liveness_opened_by_network_time_reflected_in_state_exact.
    {
      exact Hprefix.
    }
    {
      exact Hhonest.
    }
    {
      exact Hstate_later.
    }
    {
      exact Hopened_prefix.
    }
    {
      intros opened Hopened_prefix_opened.
      apply Hopened_schedule.
      destruct Hopened_prefix_opened
        as [ev [Hin_pre [Htime_pre Hout]]].
      exists ev.
      split.
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_pre.
      }
      split.
      {
        destruct (timed_step_time Hlater_step) as [Hlater_start Hlater_time].
        pose proof (timed_step_star_time_monotone Hsuffix) as Hsuffix_time.
        lia.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma mcp_liveness_slot_number_opened_by_network_time_reflected_in_state
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (slot_no : nat) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    tn_state net v = McpHonestState st ->
    mcp_slot_number_opened_by_time tr (tn_time net) v slot_no ->
    slot_number_opened slot_no (mls_open_slots st) = true.
  Proof using Type.
    intros Hexec Hhonest Hstate Hopened_by_time.
    destruct Hopened_by_time as [s [Hslot_no Hopened_by_time]].
    destruct Hopened_by_time as [ev [Hin [_Htime Hout]]].
    destruct
      (@timed_step_star_event_step McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev Hexec Hin)
      as [pre [post [net_before [net_after
           [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=initial_mcp_local_state) v Hprefix Hinit_state)
      as [st_before Hstate_before].
    change (@event_outputs McpTimedParamsT v (MOutputOpened s) ev) in Hout.
    destruct
      (mcp_timed_step_opened_output_matches_post_state
         (net:=net_before) (net':=net_after) (ev:=ev)
         v (st:=st_before) s Hstep Hstate_before Hout)
      as [st_after [Hstate_after Hopened_after_number]].
    pose proof
      (mcp_timed_step_star_opened_slots_preserved_for_node
         (net:=net_after) (net':=net) (tr:=post)
         v (st:=st_after) (st':=st)
         Hsuffix Hstate_after Hstate)
      as Hpreserved.
    rewrite Hslot_no in Hopened_after_number.
    exact (Hpreserved slot_no Hopened_after_number).
  Qed.

  Lemma mcp_liveness_completed_state_reflected_in_prefix
      (pre : list McpEventT) (net_before : McpNetworkT)
      (v : Validator) (slot_no : nat) (st : McpLocalStateT) :
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before pre ->
    @honest_node Validator node_is_honest v ->
    tn_state net_before v = McpHonestState st ->
    slot_number_completed slot_no (mls_completed_slots st) = true ->
    exists ev,
      In ev pre /\
      @event_outputs McpTimedParamsT
        v (MOutputCompleted slot_no) ev.
  Proof using Type.
    intros Hprefix Hhonest Hstate Hcompleted.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_completed_slots_source_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=initial_mcp_local_state) (st':=st)
         v Hprefix Hinit_state Hstate slot_no Hcompleted)
      as [Hinitial | [ev [Hin Hout]]].
    {
      simpl in Hinitial.
      discriminate.
    }
    {
      exists ev.
      split.
      {
        exact Hin.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma mcp_liveness_skipped_state_reflected_in_prefix
      (pre : list McpEventT) (net_before : McpNetworkT)
      (v : Validator) (slot_no : nat) (st : McpLocalStateT) :
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before pre ->
    @honest_node Validator node_is_honest v ->
    tn_state net_before v = McpHonestState st ->
    slot_number_skipped slot_no (mls_skipped_slots st) = true ->
    mcp_slot_skipped_by_time pre (tn_time net_before) v slot_no.
  Proof using Type.
    intros Hprefix Hhonest Hstate Hskipped.
    assert
      (Hhonest_bool : node_is_honest v = true).
    {
      exact Hhonest.
    }
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_skipped_slots_source_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=initial_mcp_local_state) (st':=st)
         v Hprefix Hinit_state Hstate slot_no Hskipped)
      as [Hinitial | Hsource].
    {
      simpl in Hinitial.
      discriminate.
    }
    destruct Hsource as [pre_open Hsource].
    destruct Hsource as [post_open Hsource].
    destruct Hsource as [ev_open Hsource].
    destruct Hsource as [net_before_open Hsource].
    destruct Hsource as [net_after_open Hsource].
    destruct Hsource as [st_before_open Hsource].
    destruct Hsource as [opened Hsource].
    destruct Hsource as [Hpre Hsource].
    destruct Hsource as [Hprefix_open Hsource].
    destruct Hsource as [Hopen_step Hsource].
    destruct Hsource as [Hsuffix_open Hsource].
    destruct Hsource as [Hstate_before_open Hsource].
    destruct Hsource as [Hlt Hsource].
    destruct Hsource as [Hnot_opened Hsource].
    destruct Hsource as [Hnot_completed Hout_open].
    exists opened.
    exists ev_open.
    split.
    {
      exact Hlt.
    }
    split.
    {
      rewrite Hpre.
      apply in_app_iff.
      right.
      simpl.
      left.
      reflexivity.
    }
    split.
    {
      pose proof
        (@event_time_in_timed_step_star_bounds
           McpTimedParamsT
           (@timed_init_network McpTimedParamsT) net_before
           pre ev_open Hprefix) as [_ Hupper].
      {
        rewrite Hpre.
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      exact Hupper.
    }
    split.
    {
      exact Hout_open.
    }
    split.
    {
      intros [lower [ev_lower [Hlower_number
        [Hin_lower [Hlower_time Hout_lower]]]]].
      assert (Hin_lower_open_prefix : In ev_lower pre_open).
      {
        eapply mcp_liveness_event_strictly_before_split_in_prefix.
        {
          exact Hpre.
        }
        {
          exact Hopen_step.
        }
        {
          exact Hsuffix_open.
        }
        {
          exact Hin_lower.
        }
        {
          exact Hlower_time.
        }
      }
      assert
        (Hopened_by_time :
          mcp_slot_number_opened_by_time
            pre_open (tn_time net_before_open) v slot_no).
      {
        exists lower.
        split.
        {
          exact Hlower_number.
        }
        exists ev_lower.
        split.
        {
          exact Hin_lower_open_prefix.
        }
        split.
        {
          pose proof
            (@event_time_in_timed_step_star_bounds
               McpTimedParamsT
               (@timed_init_network McpTimedParamsT) net_before_open
               pre_open ev_lower Hprefix_open Hin_lower_open_prefix)
            as [_ Hlower_upper].
          exact Hlower_upper.
        }
        {
          exact Hout_lower.
        }
      }
      pose proof
        (mcp_liveness_slot_number_opened_by_network_time_reflected_in_state
           Hprefix_open Hhonest_bool Hstate_before_open Hopened_by_time)
        as Hopened_state.
      rewrite Hnot_opened in Hopened_state.
      discriminate.
    }
    {
      intros [ev_completed [Hin_completed
        [Hcompleted_time Hout_completed]]].
      assert (Hin_completed_open_prefix : In ev_completed pre_open).
      {
        eapply mcp_liveness_event_strictly_before_split_in_prefix.
        {
          exact Hpre.
        }
        {
          exact Hopen_step.
        }
        {
          exact Hsuffix_open.
        }
        {
          exact Hin_completed.
        }
        {
          exact Hcompleted_time.
        }
      }
      assert
        (Hcompleted_by_time :
          mcp_slot_completed_by_time
            pre_open (tn_time net_before_open) v slot_no).
      {
        exists ev_completed.
        split.
        {
          exact Hin_completed_open_prefix.
        }
        split.
        {
          pose proof
            (@event_time_in_timed_step_star_bounds
               McpTimedParamsT
               (@timed_init_network McpTimedParamsT) net_before_open
               pre_open ev_completed Hprefix_open
               Hin_completed_open_prefix)
            as [_ Hcompleted_upper].
          exact Hcompleted_upper.
        }
        {
          exact Hout_completed.
        }
      }
      pose proof
        (mcp_liveness_completed_by_network_time_reflected_in_state
           Hprefix_open Hhonest_bool Hstate_before_open
           Hcompleted_by_time)
        as Hcompleted_state.
      rewrite Hnot_completed in Hcompleted_state.
      discriminate.
    }
  Qed.

  Lemma mcp_liveness_skipped_prefix_reflected_by_later_time
      (tr pre_later post_later : list McpEventT)
      (ev_later : McpEventT)
      (net_before_later net_after_later net_final : McpNetworkT)
      (v : Validator) (slot_no : nat) :
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT
      net_after_later net_final post_later ->
    mcp_slot_skipped_by_time
      pre_later (tn_time net_before_later) v slot_no ->
    mcp_slot_skipped_by_time tr (te_time ev_later) v slot_no.
  Proof using Type.
    intros Htr Hprefix Hlater_step Hsuffix Hskipped_by_prefix.
    destruct Hskipped_by_prefix as [higher [ev_open
      [Hlt [Hin_open_prefix [Hopen_time [Hout_open
        [Hno_open Hno_completed]]]]]]].
    exists higher.
    exists ev_open.
    split.
    {
      exact Hlt.
    }
    split.
    {
      rewrite Htr.
      apply in_app_iff.
      left.
      exact Hin_open_prefix.
    }
    split.
    {
      destruct (timed_step_time Hlater_step) as [Hstep_time _].
      etransitivity.
      {
        exact Hopen_time.
      }
      {
        lia.
      }
    }
    split.
    {
      exact Hout_open.
    }
    split.
    {
      intros [lower [ev_lower [Hlower_number
        [Hin_lower [Hlower_time Hout_lower]]]]].
      assert (Hin_lower_prefix : In ev_lower pre_later).
      {
        eapply mcp_liveness_event_strictly_before_split_in_prefix.
        {
          exact Htr.
        }
        {
          exact Hlater_step.
        }
        {
          exact Hsuffix.
        }
        {
          exact Hin_lower.
        }
        {
          pose proof
            (@event_time_in_timed_step_star_bounds
               McpTimedParamsT
               (@timed_init_network McpTimedParamsT)
               net_before_later pre_later ev_open Hprefix
               Hin_open_prefix) as [_ Hopen_upper].
          destruct (timed_step_time Hlater_step) as [Hstep_time _].
          eapply PeanoNat.Nat.lt_le_trans.
          {
            exact Hlower_time.
          }
          apply PeanoNat.Nat.lt_le_incl.
          eapply PeanoNat.Nat.le_lt_trans.
          {
            exact Hopen_upper.
          }
          {
            exact Hstep_time.
          }
        }
      }
      apply Hno_open.
      exists lower.
      exists ev_lower.
      split.
      {
        exact Hlower_number.
      }
      split.
      {
        exact Hin_lower_prefix.
      }
      split.
      {
        exact Hlower_time.
      }
      {
        exact Hout_lower.
      }
    }
    {
      intros [ev_completed [Hin_completed
        [Hcompleted_time Hout_completed]]].
      assert (Hin_completed_prefix : In ev_completed pre_later).
      {
        eapply mcp_liveness_event_strictly_before_split_in_prefix.
        {
          exact Htr.
        }
        {
          exact Hlater_step.
        }
        {
          exact Hsuffix.
        }
        {
          exact Hin_completed.
        }
        {
          pose proof
            (@event_time_in_timed_step_star_bounds
               McpTimedParamsT
               (@timed_init_network McpTimedParamsT)
               net_before_later pre_later ev_open Hprefix
               Hin_open_prefix) as [_ Hopen_upper].
          destruct (timed_step_time Hlater_step) as [Hstep_time _].
          eapply PeanoNat.Nat.lt_le_trans.
          {
            exact Hcompleted_time.
          }
          apply PeanoNat.Nat.lt_le_incl.
          eapply PeanoNat.Nat.le_lt_trans.
          {
            exact Hopen_upper.
          }
          {
            exact Hstep_time.
          }
        }
      }
      apply Hno_completed.
      exists ev_completed.
      split.
      {
        exact Hin_completed_prefix.
      }
      split.
      {
        exact Hcompleted_time.
      }
      {
        exact Hout_completed.
      }
    }
  Qed.

  Lemma mcp_liveness_skipped_state_reflected_by_later_time
      (tr pre_later post_later : list McpEventT)
      (ev_later : McpEventT)
      (net_before_later net_after_later net_final : McpNetworkT)
      (v : Validator) (slot_no : nat) (st_later : McpLocalStateT) :
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT
      net_after_later net_final post_later ->
    @honest_node Validator node_is_honest v ->
    tn_state net_before_later v = McpHonestState st_later ->
    slot_number_skipped slot_no (mls_skipped_slots st_later) = true ->
    mcp_slot_skipped_by_time tr (te_time ev_later) v slot_no.
  Proof using Type.
    intros Htr Hprefix Hlater_step Hsuffix Hhonest Hstate Hskipped.
    apply
      (mcp_liveness_skipped_prefix_reflected_by_later_time
         (pre_later:=pre_later) (post_later:=post_later)
         (ev_later:=ev_later) (net_before_later:=net_before_later)
         (net_after_later:=net_after_later) (net_final:=net_final)).
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hlater_step.
    }
    {
      exact Hsuffix.
    }
    {
      eapply mcp_liveness_skipped_state_reflected_in_prefix.
      {
        exact Hprefix.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate.
      }
      {
        exact Hskipped.
      }
    }
  Qed.

  Lemma mcp_liveness_completed_state_reflected_by_later_time
      (tr pre_later post_later : list McpEventT)
      (ev_later : McpEventT)
      (net_before_later net_after_later : McpNetworkT)
      (v : Validator) (slot_no : nat) (st_later : McpLocalStateT) :
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @honest_node Validator node_is_honest v ->
    tn_state net_before_later v = McpHonestState st_later ->
    slot_number_completed slot_no (mls_completed_slots st_later) = true ->
    mcp_slot_completed_by_time tr (te_time ev_later) v slot_no.
  Proof using Type.
    intros Htr Hprefix Hlater_step Hhonest Hstate Hcompleted.
    destruct
      (mcp_liveness_completed_state_reflected_in_prefix
         slot_no Hprefix Hhonest Hstate Hcompleted)
      as [ev [Hin_pre Hout]].
    exists ev.
    split.
    {
      rewrite Htr.
      apply in_app_iff.
      left.
      exact Hin_pre.
    }
    split.
    {
      pose proof
        (@event_time_in_timed_step_star_bounds
           McpTimedParamsT
           (@timed_init_network McpTimedParamsT) net_before_later
           pre_later ev Hprefix Hin_pre) as [_ Hupper].
      destruct (timed_step_time Hlater_step) as [Hstep_time _].
      etransitivity.
      {
        exact Hupper.
      }
      {
        lia.
      }
    }
    {
      exact Hout.
    }
  Qed.

  Lemma mcp_liveness_completed_state_false_from_no_completed_by_later_time
      (tr pre_later post_later : list McpEventT)
      (ev_later : McpEventT)
      (net_before_later net_after_later : McpNetworkT)
      (v : Validator) (slot_no : nat) (st_later : McpLocalStateT) :
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @honest_node Validator node_is_honest v ->
    tn_state net_before_later v = McpHonestState st_later ->
    ~ mcp_slot_completed_by_time tr (te_time ev_later) v slot_no ->
    slot_number_completed slot_no (mls_completed_slots st_later) = false.
  Proof using Type.
    intros Htr Hprefix Hlater_step Hhonest Hstate Hno_completed.
    destruct
      (slot_number_completed slot_no (mls_completed_slots st_later))
      eqn:Hcompleted.
    {
      exfalso.
      apply Hno_completed.
      eapply mcp_liveness_completed_state_reflected_by_later_time.
      {
        exact Htr.
      }
      {
        exact Hprefix.
      }
      {
        exact Hlater_step.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate.
      }
      {
        exact Hcompleted.
      }
    }
    {
      reflexivity.
    }
  Qed.

  Lemma mcp_liveness_skipped_state_false_from_no_skipped_by_later_time
      (tr pre_later post_later : list McpEventT)
      (ev_later : McpEventT)
      (net_before_later net_after_later net_final : McpNetworkT)
      (v : Validator) (slot_no : nat) (st_later : McpLocalStateT) :
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT
      net_after_later net_final post_later ->
    @honest_node Validator node_is_honest v ->
    tn_state net_before_later v = McpHonestState st_later ->
    ~ mcp_slot_skipped_by_time tr (te_time ev_later) v slot_no ->
    slot_number_skipped slot_no (mls_skipped_slots st_later) = false.
  Proof using Type.
    intros Htr Hprefix Hlater_step Hsuffix Hhonest Hstate Hno_skipped.
    destruct
      (slot_number_skipped slot_no (mls_skipped_slots st_later))
      eqn:Hskipped.
    {
      exfalso.
      apply Hno_skipped.
      eapply mcp_liveness_skipped_state_reflected_by_later_time.
      {
        exact Htr.
      }
      {
        exact Hprefix.
      }
      {
        exact Hlater_step.
      }
      {
        exact Hsuffix.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate.
      }
      {
        exact Hskipped.
      }
    }
    {
      reflexivity.
    }
  Qed.

  Lemma mcp_liveness_active_participating_from_components
      (s : SlotT) (st : McpLocalStateT) :
    slot_opened s st = true ->
    slot_finalized s st = false ->
    slot_number_skipped (slot_number s) (mls_skipped_slots st) = false ->
    active_participating s st = true.
  Proof using Type.
    intros Hopened Hfinalized Hskipped.
    unfold active_participating, slot_skipped.
    rewrite Hopened.
    simpl.
    rewrite Hfinalized.
    simpl.
    rewrite Hskipped.
    reflexivity.
  Qed.

  Definition mcp_liveness_finalized_slots_completed_state
      (st : McpLocalStateT) : Prop :=
    forall s,
      slot_finalized s st = true ->
      slot_number_completed
        (slot_number s) (mls_completed_slots st) = true.

  Lemma mcp_liveness_slot_number_completed_cons_preserved
      (slot_no head : nat) (completed : list nat) :
    slot_number_completed slot_no completed = true ->
    slot_number_completed slot_no (head :: completed) = true.
  Proof using Type.
    intros Hcompleted.
    unfold slot_number_completed in *.
    simpl.
    destruct (decidable.bool_decide (head = slot_no)).
    {
      reflexivity.
    }
    {
      exact Hcompleted.
    }
  Qed.

  Lemma mcp_liveness_initial_finalized_slots_completed_state :
    mcp_liveness_finalized_slots_completed_state initial_mcp_local_state.
  Proof using Type.
    unfold mcp_liveness_finalized_slots_completed_state.
    intros s Hfinalized.
    unfold slot_finalized, get_slot_state in Hfinalized.
    simpl in Hfinalized.
    discriminate.
  Qed.

  Lemma mcp_liveness_put_slot_state_finalized_slots_completed_state
      (updated_slot : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    mcp_liveness_finalized_slots_completed_state st ->
    (mss_finalized slot_state = true ->
     slot_number_completed
       (slot_number updated_slot) (mls_completed_slots st) = true) ->
    mcp_liveness_finalized_slots_completed_state
      (put_slot_state updated_slot slot_state st).
  Proof using Type.
    intros Hstate Hupdated s Hfinalized.
    destruct (decide (s = updated_slot)) as [Heq | Hneq].
    {
      subst s.
      unfold slot_finalized in Hfinalized.
      rewrite mcp_liveness_get_put_slot_state_eq in Hfinalized.
      exact (Hupdated Hfinalized).
    }
    {
      unfold slot_finalized in Hfinalized.
      rewrite mcp_liveness_get_put_slot_state_neq in Hfinalized
        by exact Hneq.
      exact (Hstate s Hfinalized).
    }
  Qed.

  Lemma mcp_liveness_update_slot_state_finalized_slots_completed_state
      (updated_slot : SlotT)
      (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    mcp_liveness_finalized_slots_completed_state st ->
    (mss_finalized (f (get_slot_state updated_slot st)) = true ->
     slot_number_completed
       (slot_number updated_slot) (mls_completed_slots st) = true) ->
    mcp_liveness_finalized_slots_completed_state
      (update_slot_state updated_slot f st).
  Proof using Type.
    unfold update_slot_state.
    apply mcp_liveness_put_slot_state_finalized_slots_completed_state.
  Qed.

  Lemma mcp_liveness_emit_commit_outputs_finalized_slots_completed_state
      (commit_slot : SlotT) (mb : MetaBlockT)
      (st st' : McpLocalStateT) (outs : list McpOutputT) :
    emit_commit_outputs recover_proposals commit_slot mb st = (outs, st') ->
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    intros Hemit Hstate s Hfinalized.
    unfold emit_commit_outputs in Hemit.
    inversion Hemit; subst st'; clear Hemit.
    simpl.
    apply mcp_liveness_slot_number_completed_cons_preserved.
    apply Hstate.
    exact Hfinalized.
  Qed.

  Lemma mcp_liveness_emit_update_mark_finalized_slots_completed_state
      (commit_slot : SlotT) (mb : MetaBlockT)
      (st commit_st : McpLocalStateT) (outs : list McpOutputT) :
    emit_commit_outputs
      recover_proposals commit_slot mb st = (outs, commit_st) ->
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state
      (update_slot_state commit_slot mark_slot_finalized commit_st).
  Proof using Type.
    intros Hemit Hstate.
    apply mcp_liveness_update_slot_state_finalized_slots_completed_state.
    {
      eapply mcp_liveness_emit_commit_outputs_finalized_slots_completed_state.
      {
        exact Hemit.
      }
      {
        exact Hstate.
      }
    }
    {
      intros _.
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst commit_st; clear Hemit.
      simpl.
      apply slot_number_completed_cons_true.
    }
  Qed.

  Lemma mcp_liveness_record_chunk_preserves_finalized
      (eligible_for_vote : bool) (chunk : ChunkMessageT)
      (slot_state : McpSlotStateT) :
    mss_finalized (record_chunk eligible_for_vote chunk slot_state) =
    mss_finalized slot_state.
  Proof using Type.
    unfold record_chunk.
    destruct (chunk_seen chunk (mss_chunks slot_state)).
    {
      reflexivity.
    }
    {
      destruct eligible_for_vote.
      {
        destruct (chunk_seen chunk (mss_vote_chunks slot_state));
          reflexivity.
      }
      {
        reflexivity.
      }
    }
  Qed.

  Lemma mcp_liveness_record_vote_preserves_finalized
      (vote : VoteMessageT) (slot_state : McpSlotStateT) :
    mss_finalized (record_vote vote slot_state) =
    mss_finalized slot_state.
  Proof using Type.
    unfold record_vote.
    destruct (vote_seen vote (mss_votes slot_state));
      reflexivity.
  Qed.

  Lemma mcp_liveness_record_commit_vote_preserves_finalized
      (vote : CommitVoteRecordT) (slot_state : McpSlotStateT) :
    mss_finalized (record_commit_vote vote slot_state) =
    mss_finalized slot_state.
  Proof using Type.
    unfold record_commit_vote.
    destruct (commit_vote_seen vote (mss_commit_votes slot_state));
      reflexivity.
  Qed.

  Lemma mcp_liveness_record_fallback_vote_preserves_finalized
      (vote : FallbackVoteMessageT) (slot_state : McpSlotStateT) :
    mss_finalized (record_fallback_vote vote slot_state) =
    mss_finalized slot_state.
  Proof using Type.
    unfold record_fallback_vote.
    destruct (fallback_vote_seen vote (mss_fallback_votes slot_state));
      reflexivity.
  Qed.

  Lemma mcp_liveness_set_path_vote_fast_preserves_finalized
      (slot_state : McpSlotStateT) :
    mss_finalized (set_path_vote_fast slot_state) =
    mss_finalized slot_state.
  Proof using Type.
    reflexivity.
  Qed.

  Lemma mcp_liveness_slot_vote_phase_step_preserves_finalized
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (sent : list (Validator * McpMessageT)) :
    slot_vote_phase_step validators decrypt_share sign_entry
      me now s slot_state = (slot_state', sent) ->
    mss_finalized slot_state' = mss_finalized slot_state.
  Proof using Type.
    unfold slot_vote_phase_step.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false));
      intros Hstep;
      inversion Hstep;
      reflexivity.
  Qed.

  Lemma mcp_liveness_slot_fallback_phase_step_preserves_finalized
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (sent : list (Validator * McpMessageT)) :
    slot_fallback_phase_step validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root sign_fallback_entry sign_fallback_slot
      me now s slot_state = (slot_state', sent) ->
    mss_finalized slot_state' = mss_finalized slot_state.
  Proof using Type.
    unfold slot_fallback_phase_step.
    destruct
      (decidable.bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true)).
    {
      intros Hstep.
      destruct (fallback_vote_and_messages_for
        validators fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        me s slot_state) as [fallback_vote sent_chunks];
      inversion Hstep;
      reflexivity.
    }
    {
      intros Hstep.
      inversion Hstep.
      reflexivity.
    }
  Qed.

  Lemma mcp_liveness_slot_mvba_phase_step_preserves_finalized
      (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state = (slot_state', outs) ->
    mss_finalized slot_state' = mss_finalized slot_state.
  Proof using Type.
    unfold slot_mvba_phase_step.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)).
    {
      destruct (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [fast_mb|].
      {
        destruct
          (decidable.bool_decide
             (valid_fast_metablock fast_mb = true /\
              valid_mvba_input fast_mb = true)).
        {
          intros Hstep.
          inversion Hstep.
          reflexivity.
        }
        {
          destruct
            (try_fallback_metablock s (mss_fallback_votes slot_state))
            as [fallback_mb|].
          {
            destruct
              (decidable.bool_decide
                 (metablock_for_slot s fallback_mb = true /\
                  valid_mvba_input fallback_mb = true));
              intros Hstep;
              inversion Hstep;
              reflexivity.
          }
          {
            intros Hstep.
            inversion Hstep.
            reflexivity.
          }
        }
      }
      {
        destruct
          (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [fallback_mb|].
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s fallback_mb = true /\
                valid_mvba_input fallback_mb = true));
            intros Hstep;
            inversion Hstep;
            reflexivity.
        }
        {
          intros Hstep.
          inversion Hstep.
          reflexivity.
        }
      }
    }
    {
      intros Hstep.
      inversion Hstep.
      reflexivity.
    }
  Qed.

  Lemma mcp_liveness_process_fast_metablock_preserves_finalized
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    process_fast_metablock
      validators recover_proposals sign_commit_entries
      me s mb slot_state = (slot_state', outs, sent) ->
    mss_finalized slot_state' = mss_finalized slot_state.
  Proof using Type.
    unfold process_fast_metablock.
    simpl.
    destruct
      (decidable.bool_decide (mss_fast_block_sent slot_state = false)).
    {
      destruct
        (decidable.bool_decide (mss_path_vote slot_state = PathVoteNone));
        intros Hstep;
        inversion Hstep;
        subst;
        simpl.
      {
        rewrite mcp_liveness_record_commit_vote_preserves_finalized.
        reflexivity.
      }
      {
        reflexivity.
      }
    }
    {
      intros Hstep.
      inversion Hstep.
      reflexivity.
    }
  Qed.

  Lemma mcp_liveness_process_fast_metablock_and_due_mvba_preserves_finalized
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals sign_commit_entries
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outs, sent) ->
    mss_finalized slot_state' = mss_finalized slot_state.
  Proof using Type.
    unfold process_fast_metablock_and_due_mvba.
    destruct
      (process_fast_metablock
         validators recover_proposals sign_commit_entries
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    intros Hstep.
    inversion Hstep; subst; clear Hstep.
    etransitivity.
    {
      eapply mcp_liveness_slot_mvba_phase_step_preserves_finalized.
      exact Hmvba.
    }
    {
      eapply mcp_liveness_process_fast_metablock_preserves_finalized.
      exact Hfast.
    }
  Qed.

  Lemma mcp_liveness_set_pending_proposals_finalized_slots_completed_state
      (pending : list ProposalT) (st : McpLocalStateT) :
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state
      (set_pending_proposals pending st).
  Proof using Type.
    intros Hstate s Hfinalized.
    unfold slot_finalized in Hfinalized.
    rewrite mcp_liveness_set_pending_proposals_get_slot_state in Hfinalized.
    change
      (slot_number_completed
         (slot_number s) (mls_completed_slots st) = true).
    exact (Hstate s Hfinalized).
  Qed.

  Lemma mcp_liveness_add_pending_proposal_finalized_slots_completed_state
      (proposal : ProposalT) (st : McpLocalStateT) :
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state
      (add_pending_proposal proposal st).
  Proof using Type.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    {
      exact (fun Hstate => Hstate).
    }
    {
      apply mcp_liveness_set_pending_proposals_finalized_slots_completed_state.
    }
  Qed.

  Lemma mcp_liveness_mark_skipped_many_finalized_slots_completed_state
      (slot_nos : list nat) (st : McpLocalStateT) :
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state
      (mark_skipped_many slot_nos st).
  Proof using Type.
    intros Hstate s Hfinalized.
    unfold slot_finalized in Hfinalized.
    rewrite mcp_liveness_mark_skipped_many_get_slot_state in Hfinalized.
    change
      (slot_number_completed
         (slot_number s) (mls_completed_slots st) = true).
    exact (Hstate s Hfinalized).
  Qed.

  Lemma mcp_liveness_add_open_slot_finalized_slots_completed_state
      (opened : SlotT) (st : McpLocalStateT) :
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state (add_open_slot opened st).
  Proof using Type.
    intros Hstate.
    unfold add_open_slot.
    destruct (slot_opened opened st).
    {
      exact Hstate.
    }
    {
      apply mcp_liveness_put_slot_state_finalized_slots_completed_state.
      {
        exact Hstate.
      }
      {
        intros Hfinalized.
        apply Hstate.
        unfold slot_finalized.
        exact Hfinalized.
      }
    }
  Qed.

  Lemma mcp_liveness_open_slot_and_skip_lower_finalized_slots_completed_state
      (opened : SlotT) (st : McpLocalStateT) :
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state
      (open_slot_and_skip_lower opened st).
  Proof using Type.
    unfold open_slot_and_skip_lower.
    intros Hstate.
    apply mcp_liveness_mark_skipped_many_finalized_slots_completed_state.
    apply mcp_liveness_add_open_slot_finalized_slots_completed_state.
    exact Hstate.
  Qed.

  Lemma mcp_liveness_slot_phase_step_finalized_slots_completed_state
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    slot_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step validators decrypt_share sign_entry
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba.
      intros Hstep Hstate.
      inversion Hstep; subst; clear Hstep.
      apply mcp_liveness_put_slot_state_finalized_slots_completed_state.
      {
        exact Hstate.
      }
      {
        intros Hfinalized.
        assert
          (Hmvba_finalized :
            mss_finalized slot_state3 = mss_finalized slot_state2).
        {
          eapply mcp_liveness_slot_mvba_phase_step_preserves_finalized.
          exact Hmvba.
        }
        assert
          (Hfallback_finalized :
            mss_finalized slot_state2 = mss_finalized slot_state1).
        {
          eapply mcp_liveness_slot_fallback_phase_step_preserves_finalized.
          exact Hfallback.
        }
        assert
          (Hvote_finalized :
            mss_finalized slot_state1 =
            mss_finalized (get_slot_state s st)).
        {
          eapply mcp_liveness_slot_vote_phase_step_preserves_finalized.
          exact Hvote.
        }
        rewrite Hmvba_finalized in Hfinalized.
        rewrite Hfallback_finalized in Hfinalized.
        rewrite Hvote_finalized in Hfinalized.
        apply Hstate.
        unfold slot_finalized.
        exact Hfinalized.
      }
    }
    {
      intros Hstep Hstate.
      inversion Hstep; subst; clear Hstep.
      exact Hstate.
    }
  Qed.

  Lemma mcp_liveness_slot_start_timer_step_finalized_slots_completed_state
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    slot_start_timer_step
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root me now s st =
      (outs, st', sent, timer_commands) ->
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    unfold slot_start_timer_step.
    destruct
      (partition_due_proposals validators network_delta proposal_root
         proposal_chunk proposal_merkle_proof sign_proposal_root
         me now st (mls_pending_proposals st))
      as [remaining sent_proposals].
    intros Hstep Hstate.
    inversion Hstep; subst; clear Hstep.
    apply mcp_liveness_set_pending_proposals_finalized_slots_completed_state.
    exact Hstate.
  Qed.

  Lemma mcp_liveness_slot_phase_timer_step_finalized_slots_completed_state
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    slot_phase_timer_step
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root sign_proposal_root sign_entry
      sign_fallback_entry sign_fallback_slot valid_fast_metablock
      valid_mvba_input try_fallback_metablock me now tm st =
      (outs, st', sent, timer_commands) ->
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    destruct tm as [s|s|s|s]; simpl.
    {
      eapply mcp_liveness_slot_start_timer_step_finalized_slots_completed_state.
    }
    all:
      intros Hstep Hstate;
      destruct
        (slot_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock me now s st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase;
      inversion Hstep; subst; clear Hstep;
      eapply mcp_liveness_slot_phase_step_finalized_slots_completed_state;
      eauto.
  Qed.

  Lemma mcp_liveness_honest_timer_handler_finalized_slots_completed_state
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root sign_proposal_root sign_entry
      sign_fallback_entry sign_fallback_slot valid_fast_metablock
      valid_mvba_input try_fallback_metablock now me tm st =
      (outs, st', sent, timer_commands) ->
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    unfold honest_timer_handler.
    apply mcp_liveness_slot_phase_timer_step_finalized_slots_completed_state.
  Qed.

  Lemma mcp_liveness_honest_startup_handler_finalized_slots_completed_state
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    honest_startup_handler me st = (outs, st', sent, timer_commands) ->
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    unfold honest_startup_handler.
    intros Hhandler Hstate.
    inversion Hhandler; subst; clear Hhandler.
    exact Hstate.
  Qed.

  Lemma mcp_liveness_honest_input_handler_finalized_slots_completed_state
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      me inp st = (outs, st', sent) ->
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    unfold honest_input_handler.
    destruct inp as [proposal|opened|decision_slot mb cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)).
      {
        intros Hhandler Hstate.
        inversion Hhandler; subst; clear Hhandler.
        apply mcp_liveness_add_pending_proposal_finalized_slots_completed_state.
        exact Hstate.
      }
      {
        intros Hhandler Hstate.
        inversion Hhandler; subst; clear Hhandler.
        exact Hstate.
      }
    }
    {
      destruct (slot_opened opened st || slot_resolved opened st).
      {
        intros Hhandler Hstate.
        inversion Hhandler; subst; clear Hhandler.
        exact Hstate.
      }
      {
        intros Hhandler Hstate.
        inversion Hhandler; subst; clear Hhandler.
        apply mcp_liveness_open_slot_and_skip_lower_finalized_slots_completed_state.
        exact Hstate.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = decision_slot /\
            active_participating decision_slot st = true /\
            mss_mvba_invoked (get_slot_state decision_slot st) = true /\
            slot_finalized decision_slot st = false)).
      {
        destruct
          (emit_commit_outputs recover_proposals decision_slot mb st)
          as [commit_outs commit_st] eqn:Hemit.
        intros Hhandler Hstate.
        inversion Hhandler; subst; clear Hhandler.
        eapply mcp_liveness_emit_update_mark_finalized_slots_completed_state.
        {
          exact Hemit.
        }
        {
          exact Hstate.
        }
      }
      {
        intros Hhandler Hstate.
        inversion Hhandler; subst; clear Hhandler.
        exact Hstate.
      }
    }
  Qed.

  Lemma mcp_liveness_put_slot_state_preserves_finalized_slots_completed_state
      (updated_slot : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    mcp_liveness_finalized_slots_completed_state st ->
    mss_finalized slot_state =
      mss_finalized (get_slot_state updated_slot st) ->
    mcp_liveness_finalized_slots_completed_state
      (put_slot_state updated_slot slot_state st).
  Proof using Type.
    intros Hstate Hfinalized_preserved.
    eapply mcp_liveness_put_slot_state_finalized_slots_completed_state.
    {
      exact Hstate.
    }
    {
      intros Hfinalized.
      rewrite Hfinalized_preserved in Hfinalized.
      apply Hstate.
      unfold slot_finalized.
      exact Hfinalized.
    }
  Qed.

  Lemma mcp_liveness_honest_net_handler_finalized_slots_completed_state
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    intros Hhandler Hstate.
    unfold honest_net_handler in Hhandler.
    destruct msg as
      [chunk | incoming_vote | fast_slot mb | incoming_commit_vote |
       qc_slot entries cert | incoming_fallback_vote | commit_slot mb cert].
    {
      destruct (valid_chunk_message chunk).
      {
        set
          (msg_slot :=
             chunk_header_slot (chunk_message_header chunk)) in *.
        set (slot_state := get_slot_state msg_slot st) in *.
        destruct
          (decidable.bool_decide
             (active_participating msg_slot st = true /\
              chunk_seen chunk (mss_chunks slot_state) = false)).
        {
          set
            (eligible_for_vote :=
               decidable.bool_decide (now < slot_deadline msg_slot)) in *.
          destruct
            (decidable.bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst; clear Hhandler;
            apply
              mcp_liveness_put_slot_state_preserves_finalized_slots_completed_state;
            try exact Hstate;
            subst slot_state;
            apply mcp_liveness_record_chunk_preserves_finalized.
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          exact Hstate.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hstate.
      }
    }
    {
      set (msg_slot := vote_message_slot incoming_vote) in *.
      set (slot_state0 := get_slot_state msg_slot st) in *.
      destruct
        (decidable.bool_decide
           (validator_member validators (vote_message_voter incoming_vote) =
            true /\
            valid_vote_message
              (vote_message_voter incoming_vote) incoming_vote = true /\
            active_participating msg_slot st = true)).
      {
        set
          (slot_state :=
             if vote_seen incoming_vote (mss_votes slot_state0)
             then slot_state0
             else record_vote incoming_vote slot_state0) in *.
        assert
          (Hslot_state_finalized :
            mss_finalized slot_state = mss_finalized slot_state0).
        {
          unfold slot_state.
          destruct (vote_seen incoming_vote (mss_votes slot_state0)).
          {
            reflexivity.
          }
          {
            apply mcp_liveness_record_vote_preserves_finalized.
          }
        }
        destruct (try_fast_metablock msg_slot (mss_votes slot_state))
          as [mb|] eqn:Hfast.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot msg_slot mb = true /\
                valid_fast_metablock mb = true)).
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap recover_proposals sign_commit_entries
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now msg_slot mb slot_state)
              as [[slot_state_after outs_fast] sent_fast] eqn:Hprocess.
            inversion Hhandler; subst; clear Hhandler.
            apply
              mcp_liveness_put_slot_state_preserves_finalized_slots_completed_state.
            {
              exact Hstate.
            }
            {
              subst slot_state0.
              etransitivity.
              {
                eapply
                  mcp_liveness_process_fast_metablock_and_due_mvba_preserves_finalized.
                exact Hprocess.
              }
              {
                exact Hslot_state_finalized.
              }
            }
          }
          {
            set (st0 := put_slot_state msg_slot slot_state st) in *.
            assert
              (Hst0 :
                mcp_liveness_finalized_slots_completed_state st0).
            {
              subst st0 slot_state0.
              eapply
                mcp_liveness_put_slot_state_preserves_finalized_slots_completed_state.
              {
                exact Hstate.
              }
              {
                exact Hslot_state_finalized.
              }
            }
            destruct
              (slot_phase_step
                 validators phase_gap fallback_reencoded_chunk
                 fallback_reencoded_merkle_proof decrypt_share
                 fallback_decoded_root sign_entry sign_fallback_entry
                 sign_fallback_slot valid_fast_metablock valid_mvba_input
                 try_fallback_metablock me now msg_slot st0)
              as [[outs_phase st_after] sent_phase] eqn:Hphase.
            inversion Hhandler; subst; clear Hhandler.
            eapply mcp_liveness_slot_phase_step_finalized_slots_completed_state;
              eauto.
          }
        }
        {
          set (st0 := put_slot_state msg_slot slot_state st) in *.
          assert
            (Hst0 :
              mcp_liveness_finalized_slots_completed_state st0).
          {
            subst st0 slot_state0.
            eapply
              mcp_liveness_put_slot_state_preserves_finalized_slots_completed_state.
            {
              exact Hstate.
            }
            {
              exact Hslot_state_finalized.
            }
          }
          destruct
            (slot_phase_step
               validators phase_gap fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share
               fallback_decoded_root sign_entry sign_fallback_entry
               sign_fallback_slot valid_fast_metablock valid_mvba_input
               try_fallback_metablock me now msg_slot st0)
            as [[outs_phase st_after] sent_phase] eqn:Hphase.
          inversion Hhandler; subst; clear Hhandler.
          eapply mcp_liveness_slot_phase_step_finalized_slots_completed_state;
            eauto.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hstate.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = fast_slot /\
            active_participating fast_slot st = true)).
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals sign_commit_entries
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now fast_slot mb (get_slot_state fast_slot st))
          as [[slot_state_after outs_fast] sent_fast] eqn:Hprocess.
        inversion Hhandler; subst; clear Hhandler.
        apply
          mcp_liveness_put_slot_state_preserves_finalized_slots_completed_state.
        {
          exact Hstate.
        }
        {
          eapply
            mcp_liveness_process_fast_metablock_and_due_mvba_preserves_finalized.
          exact Hprocess.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hstate.
      }
    }
    {
      set (msg_slot := commit_vote_slot incoming_commit_vote) in *.
      set (slot_state0 := get_slot_state msg_slot st) in *.
      destruct
        (decidable.bool_decide
           (validator_member validators
              (commit_vote_voter incoming_commit_vote) = true /\
            valid_commit_vote
              (commit_vote_voter incoming_commit_vote)
              incoming_commit_vote = true /\
            active_participating msg_slot st = true /\
            commit_vote_seen incoming_commit_vote
              (mss_commit_votes slot_state0) = false)).
      {
        set
          (slot_state :=
             record_commit_vote incoming_commit_vote slot_state0) in *.
        set (st0 := put_slot_state msg_slot slot_state st) in *.
        assert
          (Hst0 :
            mcp_liveness_finalized_slots_completed_state st0).
        {
          subst st0 slot_state slot_state0.
          eapply
            mcp_liveness_put_slot_state_preserves_finalized_slots_completed_state.
          {
            exact Hstate.
          }
          {
            apply mcp_liveness_record_commit_vote_preserves_finalized.
          }
        }
        destruct
          (try_fast_commit_certificate
             msg_slot (commit_vote_entries incoming_commit_vote)
             (mss_commit_votes slot_state))
          as [fast_cert|] eqn:Hcert.
        {
          destruct
            (decidable.bool_decide
               (valid_fast_commit_certificate
                  msg_slot (commit_vote_entries incoming_commit_vote)
                  fast_cert = true)).
          {
            set
              (mb :=
                 mkMetaBlock
                   msg_slot
                   (List.map
                      (fun entry =>
                         (entry_proposer entry, EvidenceFastQC entry []))
                      (commit_vote_entries incoming_commit_vote))
                   None) in *.
            destruct
              (emit_commit_outputs recover_proposals msg_slot mb st0)
              as [commit_outs commit_st] eqn:Hemit.
            inversion Hhandler; subst; clear Hhandler.
            eapply mcp_liveness_emit_update_mark_finalized_slots_completed_state.
            {
              exact Hemit.
            }
            {
              exact Hst0.
            }
          }
          {
            inversion Hhandler; subst; clear Hhandler.
            exact Hst0.
          }
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          exact Hst0.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hstate.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_fast_commit_certificate qc_slot entries cert = true /\
            slot_finalized qc_slot st = false /\
            slot_skipped qc_slot st = false)).
      {
        set
          (mb :=
             mkMetaBlock
               qc_slot
               (List.map
                  (fun entry => (entry_proposer entry, EvidenceFastQC entry []))
                  entries)
               None) in *.
        destruct
          (emit_commit_outputs recover_proposals qc_slot mb st)
          as [commit_outs commit_st] eqn:Hemit.
        inversion Hhandler; subst; clear Hhandler.
        eapply mcp_liveness_emit_update_mark_finalized_slots_completed_state.
        {
          exact Hemit.
        }
        {
          exact Hstate.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hstate.
      }
    }
    {
      set (msg_slot := fallback_vote_slot incoming_fallback_vote) in *.
      set (slot_state0 := get_slot_state msg_slot st) in *.
      destruct
        (decidable.bool_decide
           (validator_member validators
              (fallback_vote_voter incoming_fallback_vote) = true /\
            valid_fallback_vote
              (fallback_vote_voter incoming_fallback_vote)
              incoming_fallback_vote = true /\
            active_participating msg_slot st = true /\
            fallback_vote_seen incoming_fallback_vote
              (mss_fallback_votes slot_state0) = false)).
      {
        set
          (slot_state :=
             record_fallback_vote incoming_fallback_vote slot_state0) in *.
        set (st0 := put_slot_state msg_slot slot_state st) in *.
        assert
          (Hst0 :
            mcp_liveness_finalized_slots_completed_state st0).
        {
          subst st0 slot_state slot_state0.
          eapply
            mcp_liveness_put_slot_state_preserves_finalized_slots_completed_state.
          {
            exact Hstate.
          }
          {
            apply mcp_liveness_record_fallback_vote_preserves_finalized.
          }
        }
        destruct
          (slot_phase_step
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock me now msg_slot st0)
          as [[outs_phase st_after] sent_phase] eqn:Hphase.
        inversion Hhandler; subst; clear Hhandler.
        eapply mcp_liveness_slot_phase_step_finalized_slots_completed_state;
          eauto.
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hstate.
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = commit_slot /\
            slot_finalized commit_slot st = false /\
            slot_skipped commit_slot st = false)).
      {
        destruct
          (emit_commit_outputs recover_proposals commit_slot mb st)
          as [commit_outs commit_st] eqn:Hemit.
        inversion Hhandler; subst; clear Hhandler.
        eapply mcp_liveness_emit_update_mark_finalized_slots_completed_state.
        {
          exact Hemit.
        }
        {
          exact Hstate.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        exact Hstate.
      }
    }
  Qed.

  Lemma mcp_liveness_timed_step_preserves_finalized_slots_completed_state
      (net net' : McpNetworkT) (ev : McpEventT) (v : Validator) :
    @honest_node Validator node_is_honest v ->
    @timed_step McpTimedParamsT net net' ev ->
    (exists st,
      tn_state net v = McpHonestState st /\
      mcp_liveness_finalized_slots_completed_state st) ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    intros Hhonest Hstep Hstate_net.
    destruct Hstate_net as [st [Hstate_eq Hstate_inv]].
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_liveness_timed_handlers;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate_eq in Hhandler.
        cbn in Hhandler.
        destruct
          (@honest_net_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _ _ _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries valid_chunk_message valid_vote_message
             valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote
             valid_mvba_input valid_mvba_certificate try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_liveness_honest_net_handler_finalized_slots_completed_state.
          {
            exact Hhonest_handler.
          }
          {
            exact Hstate_inv.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate_eq | exact Hstate_inv].
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate_eq in Hhandler.
        cbn in Hhandler.
        destruct
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_liveness_honest_input_handler_finalized_slots_completed_state.
          {
            exact Hhonest_handler.
          }
          {
            exact Hstate_inv.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate_eq | exact Hstate_inv].
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate_eq in Hhandler.
        cbn in Hhandler.
        destruct
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_liveness_honest_input_handler_finalized_slots_completed_state.
          {
            exact Hhonest_handler.
          }
          {
            exact Hstate_inv.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate_eq | exact Hstate_inv].
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate_eq in Hhandler.
        cbn in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exists st.
        split.
        {
          reflexivity.
        }
        {
          exact Hstate_inv.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate_eq | exact Hstate_inv].
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate_eq in Hhandler.
        cbn in Hhandler.
        destruct
          (@honest_timer_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert
             _ validators network_delta phase_gap
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outputs' st_after] sent'] timer_commands']
          eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_liveness_honest_timer_handler_finalized_slots_completed_state.
          {
            exact Hhonest_handler.
          }
          {
            exact Hstate_inv.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate_eq | exact Hstate_inv].
      }
    }
    all:
      exists st;
      split; [exact Hstate_eq | exact Hstate_inv].
  Qed.

  Lemma mcp_liveness_timed_step_star_preserves_finalized_slots_completed_state
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) :
    @honest_node Validator node_is_honest v ->
    @timed_step_star McpTimedParamsT net net' tr ->
    (exists st,
      tn_state net v = McpHonestState st /\
      mcp_liveness_finalized_slots_completed_state st) ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    intros Hhonest Hstar Hstate.
    induction Hstar as [net0 | net1 net2 net3 ev rest Hstep Hsuffix IH].
    {
      exact Hstate.
    }
    {
      apply IH.
      eapply mcp_liveness_timed_step_preserves_finalized_slots_completed_state.
      {
        exact Hhonest.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
    }
  Qed.

  Lemma mcp_liveness_initialized_finalized_slots_completed_state
      (tr : list McpEventT) (net : McpNetworkT) (v : Validator) :
    @honest_node Validator node_is_honest v ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    exists st,
      tn_state net v = McpHonestState st /\
      mcp_liveness_finalized_slots_completed_state st.
  Proof using Type.
    intros Hhonest Hexec.
    eapply mcp_liveness_timed_step_star_preserves_finalized_slots_completed_state.
    {
      exact Hhonest.
    }
    {
      exact Hexec.
    }
    {
      exists initial_mcp_local_state.
      split.
      {
        replace (tn_state (@timed_init_network McpTimedParamsT) v)
          with (@initial_node_state
            Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
            node_is_honest byzantine_init v)
          by reflexivity.
        unfold initial_node_state.
        unfold honest_node in Hhonest.
        rewrite Hhonest.
        reflexivity.
      }
      {
        apply mcp_liveness_initial_finalized_slots_completed_state.
      }
    }
  Qed.

  Lemma mcp_liveness_open_unresolved_state_components_by_later_time
      (tr pre_later post_later : list McpEventT)
      (ev_later : McpEventT)
      (net_before_later net_after_later net_final : McpNetworkT)
      (v : Validator) (s : SlotT) (st_later : McpLocalStateT) :
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT
      net_after_later net_final post_later ->
    @honest_node Validator node_is_honest v ->
    tn_state net_before_later v = McpHonestState st_later ->
    slot_opened s st_later = true ->
    ~ mcp_slot_completed_by_time
        tr (te_time ev_later) v (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr (te_time ev_later) v (slot_number s) ->
    slot_number_completed
      (slot_number s) (mls_completed_slots st_later) = false /\
    slot_finalized s st_later = false /\
    slot_number_skipped
      (slot_number s) (mls_skipped_slots st_later) = false /\
    active_participating s st_later = true.
  Proof using Type.
    intros Htr Hprefix Hlater_step Hsuffix Hhonest Hstate
      Hopened Hno_completed Hno_skipped.
    assert
      (Hcompleted_false :
        slot_number_completed
          (slot_number s) (mls_completed_slots st_later) = false).
    {
      eapply mcp_liveness_completed_state_false_from_no_completed_by_later_time.
      {
        exact Htr.
      }
      {
        exact Hprefix.
      }
      {
        exact Hlater_step.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate.
      }
      {
        exact Hno_completed.
      }
    }
    assert
      (Hskipped_false :
        slot_number_skipped
          (slot_number s) (mls_skipped_slots st_later) = false).
    {
      eapply mcp_liveness_skipped_state_false_from_no_skipped_by_later_time.
      {
        exact Htr.
      }
      {
        exact Hprefix.
      }
      {
        exact Hlater_step.
      }
      {
        exact Hsuffix.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate.
      }
      {
        exact Hno_skipped.
      }
    }
    assert (Hnot_finalized : slot_finalized s st_later = false).
    {
      destruct
        (slot_finalized s st_later)
        eqn:Hfinalized.
      {
        destruct
          (mcp_liveness_initialized_finalized_slots_completed_state
             (tr:=pre_later) (net:=net_before_later) (v:=v)
             Hhonest Hprefix)
          as [st_inv [Hstate_inv Hinv]].
        rewrite Hstate in Hstate_inv.
        inversion Hstate_inv; subst st_inv; clear Hstate_inv.
        pose proof (Hinv s Hfinalized) as Hcompleted_true.
        rewrite Hcompleted_false in Hcompleted_true.
        discriminate.
      }
      {
        reflexivity.
      }
    }
    split.
    {
      exact Hcompleted_false.
    }
    split.
    {
      exact Hnot_finalized.
    }
    split.
    {
      exact Hskipped_false.
    }
    {
      apply mcp_liveness_active_participating_from_components.
      {
        exact Hopened.
      }
      {
        exact Hnot_finalized.
      }
      {
        exact Hskipped_false.
      }
    }
  Qed.

  Lemma mcp_liveness_open_unresolved_state_components_by_time_bound
      (tr pre_later post_later : list McpEventT)
      (ev_later : McpEventT)
      (net_before_later net_after_later net_final : McpNetworkT)
      (v : Validator) (s : SlotT) (st_later : McpLocalStateT)
      (bound : nat) :
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT
      net_after_later net_final post_later ->
    @honest_node Validator node_is_honest v ->
    tn_state net_before_later v = McpHonestState st_later ->
    slot_opened s st_later = true ->
    te_time ev_later <= bound ->
    ~ mcp_slot_completed_by_time
        tr bound v (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr bound v (slot_number s) ->
    slot_number_completed
      (slot_number s) (mls_completed_slots st_later) = false /\
    slot_finalized s st_later = false /\
    slot_number_skipped
      (slot_number s) (mls_skipped_slots st_later) = false /\
    active_participating s st_later = true.
  Proof using Type.
    intros Htr Hprefix Hlater_step Hsuffix Hhonest Hstate Hopened
      Hbound Hno_completed Hno_skipped.
    eapply mcp_liveness_open_unresolved_state_components_by_later_time.
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hlater_step.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hhonest.
    }
    {
      exact Hstate.
    }
    {
      exact Hopened.
    }
    {
      eapply mcp_slot_not_completed_by_later_time.
      {
        exact Hbound.
      }
      {
        exact Hno_completed.
      }
    }
    {
      eapply mcp_slot_not_skipped_by_later_time.
      {
        exact Hbound.
      }
      {
        exact Hno_skipped.
      }
    }
  Qed.

  Lemma mcp_liveness_open_output_unresolved_state_components_by_time_bound
      (tr pre_later post_later : list McpEventT)
      (ev_open ev_later : McpEventT)
      (net_before_later net_after_later net_final : McpNetworkT)
      (v : Validator) (s : SlotT) (st_later : McpLocalStateT)
      (bound : nat) :
    @honest_node Validator node_is_honest v ->
    In ev_open tr ->
    mcp_event_outputs v (MOutputOpened s) ev_open ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT
      net_after_later net_final post_later ->
    tn_state net_before_later v = McpHonestState st_later ->
    te_time ev_open < te_time ev_later ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net_final) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    te_time ev_later <= bound ->
    ~ mcp_slot_completed_by_time
        tr bound v (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr bound v (slot_number s) ->
    slot_number_completed
      (slot_number s) (mls_completed_slots st_later) = false /\
    slot_finalized s st_later = false /\
    slot_number_skipped
      (slot_number s) (mls_skipped_slots st_later) = false /\
    active_participating s st_later = true.
  Proof using Type.
    intros Hhonest Hopen_in Hopen_output Htr Hprefix Hlater_step
      Hsuffix Hstate Hopen_before Hopened_schedule Hbound
      Hno_completed Hno_skipped.
    assert (Hopened : slot_opened s st_later = true).
    {
      eapply mcp_liveness_opened_output_reflected_in_later_state_exact.
      {
        exact Hhonest.
      }
      {
        exact Hopen_in.
      }
      {
        exact Hopen_output.
      }
      {
        exact Htr.
      }
      {
        exact Hprefix.
      }
      {
        exact Hlater_step.
      }
      {
        exact Hsuffix.
      }
      {
        exact Hstate.
      }
      {
        exact Hopen_before.
      }
      {
        exact Hopened_schedule.
      }
    }
    eapply mcp_liveness_open_unresolved_state_components_by_time_bound.
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hlater_step.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hhonest.
    }
    {
      exact Hstate.
    }
    {
      exact Hopened.
    }
    {
      exact Hbound.
    }
    {
      exact Hno_completed.
    }
    {
      exact Hno_skipped.
    }
  Qed.

  Lemma mcp_liveness_delivered_vote_seen_in_later_state_from_open_unresolved
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open ev_later : McpEventT)
      (vote : VoteMessageT) (bound : nat)
      (pre_later post_later : list McpEventT)
      (net_before_later net_after_later : McpNetworkT)
      (st_later : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star
      McpTimedParamsT net_after_later net post_later ->
    tn_state net_before_later (tp_dst p) = McpHonestState st_later ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgVote vote ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    In ev_open tr ->
    mcp_event_outputs
      (tp_dst p) (MOutputOpened (vote_message_slot vote)) ev_open ->
    te_time ev_open < te_time ev_delivery ->
    te_time ev_delivery < te_time ev_later ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) (tp_dst p) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    te_time ev_delivery <= bound ->
    ~ mcp_slot_completed_by_time
        tr bound (tp_dst p) (slot_number (vote_message_slot vote)) ->
    ~ mcp_slot_skipped_by_time
        tr bound (tp_dst p) (slot_number (vote_message_slot vote)) ->
    vote_seen vote
      (mss_votes (get_slot_state (vote_message_slot vote) st_later)) =
    true.
  Proof.
    intros Hexec Hhonest_dst Htr_later Hprefix_later Hlater_step
      Hsuffix_later Hstate_later Hin_delivery Hdelivery Hbody Hmember
      Hvalid Hopen_in Hopen_output Hopen_before_delivery
      Hdelivery_before_later Hopened_schedule Hdelivery_bound
      Hno_completed Hno_skipped.
    assert (Hin_delivery_prefix : In ev_delivery pre_later).
    {
      eapply mcp_liveness_event_strictly_before_split_in_prefix.
      {
        exact Htr_later.
      }
      {
        exact Hlater_step.
      }
      {
        exact Hsuffix_later.
      }
      {
        exact Hin_delivery.
      }
      {
        exact Hdelivery_before_later.
      }
    }
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT (@timed_init_network McpTimedParamsT)
         net_before_later pre_later ev_delivery
         Hprefix_later Hin_delivery_prefix)
      as [pre_delivery [between [net_before_delivery
        [net_after_delivery
          [Hpre_later [Hprefix_delivery
            [Hstep_delivery Hbetween]]]]]]].
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) (tp_dst p) =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) (tp_dst p))
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init (tp_dst p))
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest_dst.
      rewrite Hhonest_dst.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before_delivery)
         (tr:=pre_delivery) (tp_dst p)
         (st:=initial_mcp_local_state)
         Hprefix_delivery Hinit_state)
      as [receiver_st_before Hstate_before_delivery].
    destruct
      (mcp_honest_deliver_step_runs_honest_handler_with_packet_tags
         (net_before:=net_before_delivery)
         (net_after:=net_after_delivery)
         (p:=p) (outputs:=outputs) (new_packets:=new_packets)
         (ev:=ev_delivery) (st_before:=receiver_st_before)
         Hhonest_dst Hstep_delivery Hstate_before_delivery Hdelivery)
      as [receiver_st_after [sent [next_id'
        [Hstate_after_delivery [Hhandler _Htag]]]]].
    assert
      (Htr_delivery :
        tr =
        pre_delivery ++ ev_delivery :: between ++ ev_later :: post_later).
    {
      rewrite Htr_later.
      rewrite Hpre_later.
      rewrite <- app_assoc.
      reflexivity.
    }
    assert
      (Hsuffix_delivery :
        @timed_step_star McpTimedParamsT
          net_after_delivery net (between ++ ev_later :: post_later)).
    {
      eapply mcp_timed_step_star_app.
      {
        exact Hbetween.
      }
      {
        econstructor.
        {
          exact Hlater_step.
        }
        {
          exact Hsuffix_later.
        }
      }
    }
    destruct
      (mcp_liveness_open_output_unresolved_state_components_by_time_bound
         (tr:=tr) (pre_later:=pre_delivery)
         (post_later:=between ++ ev_later :: post_later)
         (ev_later:=ev_delivery)
         (net_before_later:=net_before_delivery)
         (net_after_later:=net_after_delivery) (net_final:=net)
         (v:=tp_dst p) (st_later:=receiver_st_before) (bound:=bound)
         ev_open (vote_message_slot vote) Hhonest_dst Hopen_in
         Hopen_output Htr_delivery Hprefix_delivery Hstep_delivery
         Hsuffix_delivery Hstate_before_delivery Hopen_before_delivery
         Hopened_schedule Hdelivery_bound Hno_completed Hno_skipped)
      as [_Hcompleted_false [_Hfinalized_false
        [_Hskipped_false Hactive_receiver]]].
    assert
      (Hseen_after :
        vote_seen vote
          (mss_votes
             (get_slot_state (vote_message_slot vote)
                receiver_st_after)) = true).
    {
      rewrite Hbody in Hhandler.
      eapply mcp_liveness_honest_net_handler_vote_seen.
      {
        exact Hhandler.
      }
      {
        exact Hmember.
      }
      {
        exact Hvalid.
      }
      {
        exact Hactive_receiver.
      }
    }
    destruct
      (mcp_liveness_timed_step_star_preserves_vote_seen
         (net:=net_after_delivery) (net':=net_before_later)
         (tr:=between) (v:=tp_dst p) (vote_message_slot vote) vote
         Hhonest_dst Hbetween)
      as [st_later' [Hstate_later' Hseen_later]].
    {
      exists receiver_st_after.
      split.
      {
        exact Hstate_after_delivery.
      }
      {
        exact Hseen_after.
      }
    }
    assert
      (Heq_state :
        @McpHonestState
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          st_later' =
        @McpHonestState
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          st_later).
    {
      transitivity (tn_state net_before_later (tp_dst p)).
      {
        symmetry.
        exact Hstate_later'.
      }
      {
        exact Hstate_later.
      }
    }
    inversion Heq_state; subst.
    exact Hseen_later.
  Qed.

  Lemma mcp_liveness_delivered_vote_seen_by_later_event_from_open_unresolved
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open ev_later : McpEventT)
      (vote : VoteMessageT) (bound : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgVote vote ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    In ev_open tr ->
    mcp_event_outputs
      (tp_dst p) (MOutputOpened (vote_message_slot vote)) ev_open ->
    te_time ev_open < te_time ev_delivery ->
    In ev_later tr ->
    te_time ev_delivery < te_time ev_later ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) (tp_dst p) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    te_time ev_delivery <= bound ->
    ~ mcp_slot_completed_by_time
        tr bound (tp_dst p) (slot_number (vote_message_slot vote)) ->
    ~ mcp_slot_skipped_by_time
        tr bound (tp_dst p) (slot_number (vote_message_slot vote)) ->
    exists pre_later post_later net_before_later net_after_later st_later,
      tr = pre_later ++ ev_later :: post_later /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before_later pre_later /\
      @timed_step McpTimedParamsT
        net_before_later net_after_later ev_later /\
      @timed_step_star
        McpTimedParamsT net_after_later net post_later /\
      tn_state net_before_later (tp_dst p) = McpHonestState st_later /\
      vote_seen vote
        (mss_votes (get_slot_state (vote_message_slot vote) st_later)) =
      true.
  Proof.
    intros Hexec Hhonest_dst Hin_delivery Hdelivery Hbody Hmember Hvalid
      Hopen_in Hopen_output Hopen_before Hlater_in Hlater_after
      Hopened_schedule Hdelivery_bound Hno_completed Hno_skipped.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev_delivery
         Hexec Hhonest_dst Hin_delivery Hdelivery)
      as [pre_delivery Hdelivery_info].
    destruct Hdelivery_info as [post_delivery Hdelivery_info].
    destruct Hdelivery_info as [net_before_delivery Hdelivery_info].
    destruct Hdelivery_info as [net_after_delivery Hdelivery_info].
    destruct Hdelivery_info as [receiver_st_before Hdelivery_info].
    destruct Hdelivery_info as [receiver_st_after Hdelivery_info].
    destruct Hdelivery_info as [sent Hdelivery_info].
    destruct Hdelivery_info as [next_id Hdelivery_info].
    destruct Hdelivery_info as [next_id' Hdelivery_info].
    destruct Hdelivery_info as [Htr_delivery Hdelivery_info].
    destruct Hdelivery_info as [Hprefix_delivery Hdelivery_info].
    destruct Hdelivery_info as [Hstep_delivery Hdelivery_info].
    destruct Hdelivery_info as [Hsuffix_delivery Hdelivery_info].
    destruct Hdelivery_info as [Hstate_before_delivery Hdelivery_info].
    destruct Hdelivery_info as [Hstate_after_delivery Hdelivery_info].
    destruct Hdelivery_info as [Hhandler _Htag].
    destruct
      (mcp_liveness_open_output_unresolved_state_components_by_time_bound
         (tr:=tr) (pre_later:=pre_delivery)
         (post_later:=post_delivery) (ev_later:=ev_delivery)
         (net_before_later:=net_before_delivery)
         (net_after_later:=net_after_delivery) (net_final:=net)
         (v:=tp_dst p) (st_later:=receiver_st_before) (bound:=bound)
         ev_open (vote_message_slot vote) Hhonest_dst Hopen_in
         Hopen_output Htr_delivery Hprefix_delivery Hstep_delivery
         Hsuffix_delivery Hstate_before_delivery Hopen_before
         Hopened_schedule Hdelivery_bound Hno_completed Hno_skipped)
      as [_Hcompleted_false [_Hfinalized_false
        [_Hskipped_false Hactive_receiver]]].
    assert
      (Hseen_after :
        vote_seen vote
          (mss_votes
             (get_slot_state (vote_message_slot vote)
                receiver_st_after)) = true).
    {
      rewrite Hbody in Hhandler.
      eapply mcp_liveness_honest_net_handler_vote_seen.
      {
        exact Hhandler.
      }
      {
        exact Hmember.
      }
      {
        exact Hvalid.
      }
      {
        exact Hactive_receiver.
      }
    }
    assert (Hlater_post : In ev_later post_delivery).
    {
      eapply mcp_liveness_event_strictly_after_split_in_suffix.
      {
        exact Htr_delivery.
      }
      {
        exact Hprefix_delivery.
      }
      {
        exact Hstep_delivery.
      }
      {
        exact Hlater_in.
      }
      {
        exact Hlater_after.
      }
    }
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT net_after_delivery net post_delivery ev_later
         Hsuffix_delivery Hlater_post)
      as [between [post_later [net_before_later [net_after_later
        [Hpost_delivery [Hbetween [Hlater_step Hafter_later]]]]]]].
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=net_after_delivery) (net':=net_before_later)
         (tr:=between) (tp_dst p) (st:=receiver_st_after)
         Hbetween Hstate_after_delivery)
      as [st_later Hstate_later].
    set (pre_later := List.app pre_delivery (ev_delivery :: between)).
    exists pre_later, post_later, net_before_later, net_after_later,
      st_later.
    split.
    {
      subst pre_later.
      rewrite Htr_delivery.
      rewrite Hpost_delivery.
      rewrite <- app_assoc.
      reflexivity.
    }
    split.
    {
      eapply mcp_timed_step_star_app.
      {
        exact Hprefix_delivery.
      }
      {
        econstructor.
        {
          exact Hstep_delivery.
        }
        {
          exact Hbetween.
        }
      }
    }
    split.
    {
      exact Hlater_step.
    }
    split.
    {
      exact Hafter_later.
    }
    split.
    {
      exact Hstate_later.
    }
    destruct
      (mcp_liveness_timed_step_star_preserves_vote_seen
         (net:=net_after_delivery) (net':=net_before_later)
         (tr:=between) (v:=tp_dst p) (vote_message_slot vote) vote
         Hhonest_dst Hbetween)
      as [st_later' [Hstate_later' Hseen_later]].
    {
      exists receiver_st_after.
      split.
      {
        exact Hstate_after_delivery.
      }
      {
        exact Hseen_after.
      }
    }
    assert
      (Heq_state :
        @McpHonestState
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          st_later' =
        @McpHonestState
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          st_later).
    {
      transitivity (tn_state net_before_later (tp_dst p)).
      {
        symmetry.
        exact Hstate_later'.
      }
      {
        exact Hstate_later.
      }
    }
    inversion Heq_state; subst.
    exact Hseen_later.
  Qed.

  Lemma mcp_liveness_delivered_vote_seen_at_mvba_timer_from_open_unresolved
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (sender dst : Validator) (s : SlotT)
      (ev_open ev_vote_timer ev_delivery ev_mvba_timer : McpEventT)
      (sender_st_before : McpLocalStateT)
      (p : @timed_packet McpTimedParamsT)
      (deliver_outputs : list McpOutputT)
      (deliver_new_packets : list (@timed_packet McpTimedParamsT)) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In ev_open tr ->
    mcp_event_outputs dst (MOutputOpened s) ev_open ->
    te_time ev_open <= te_time ev_vote_timer ->
    slot_deadline s <= te_time ev_vote_timer ->
    te_time ev_vote_timer <=
      slot_start network_delta s + conductor_open_lag + phase_gap +
        timer_lag ->
    In ev_delivery tr ->
    te_time ev_delivery <=
      gst_delivery_deadline GST network_delta (te_time ev_vote_timer) ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p
        deliver_outputs deliver_new_packets ->
    tp_body p =
      MMsgVote
        (vote_message_for decrypt_share sign_entry
           sender s (get_slot_state s sender_st_before)) ->
    tp_sent_at p = te_time ev_vote_timer ->
    tp_dst p = dst ->
    In ev_mvba_timer tr ->
    slot_deadline s + 2 * phase_gap <= te_time ev_mvba_timer ->
    ~ mcp_slot_completed_by_time
        tr (te_time ev_mvba_timer) dst (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr (te_time ev_mvba_timer) dst (slot_number s) ->
    exists pre_later post_later net_before_later net_after_later st_later,
      tr = pre_later ++ ev_mvba_timer :: post_later /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before_later pre_later /\
      @timed_step McpTimedParamsT
        net_before_later net_after_later ev_mvba_timer /\
      @timed_step_star
        McpTimedParamsT net_after_later net post_later /\
      tn_state net_before_later dst = McpHonestState st_later /\
      vote_seen
        (vote_message_for decrypt_share sign_entry
           sender s (get_slot_state s sender_st_before))
        (mss_votes (get_slot_state s st_later)) =
      true.
  Proof using Type.
    intros Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hopen_in
      Hopen_output Hopen_before_vote Hvote_lower Hvote_upper
      Hdelivery_in Hdelivery_time Hdelivery Hbody Hsent_at Hdst_packet
      Hmvba_in Hmvba_lower Hno_completed Hno_skipped.
    set
      (vote :=
         vote_message_for decrypt_share sign_entry
           sender s (get_slot_state s sender_st_before)).
    assert (Hbody_vote : tp_body p = MMsgVote vote).
    {
      subst vote.
      exact Hbody.
    }
    assert (Hvote_slot : vote_message_slot vote = s).
    {
      subst vote.
      reflexivity.
    }
    assert
      (Hmember :
        validator_member validators (vote_message_voter vote) = true).
    {
      subst vote.
      simpl.
      unfold validator_member.
      apply existsb_exists.
      exists sender.
      split.
      {
        apply validators_all.
      }
      {
        apply decidable.bool_decide_eq_true_2.
        reflexivity.
      }
    }
    assert
      (Hvalid :
        valid_vote_message (vote_message_voter vote) vote = true).
    {
      subst vote.
      simpl.
      exact
        (mcp_liveness_honest_votes_verify
           Henv (v:=sender) s
           (get_slot_state s sender_st_before) Hhonest_sender).
    }
    assert
      (Hhonest_packet_dst :
        @honest_node Validator node_is_honest (tp_dst p)).
    {
      rewrite Hdst_packet.
      exact Hhonest_dst.
    }
    assert (Hsend_before_delivery : tp_sent_at p < te_time ev_delivery).
    {
      eapply mcp_liveness_delivery_event_after_packet_sent.
      {
        exact Hexec.
      }
      {
        exact Hdelivery_in.
      }
      {
        exact Hdelivery.
      }
    }
    assert (Hopen_before_delivery : te_time ev_open < te_time ev_delivery).
    {
      rewrite Hsent_at in Hsend_before_delivery.
      lia.
    }
    assert (Hdelivery_before_mvba : te_time ev_delivery < te_time ev_mvba_timer).
    {
      eapply mcp_liveness_vote_delivery_before_mvba_timer_time.
      {
        exact Henv.
      }
      {
        exact Hin.
      }
      {
        exact Helig.
      }
      {
        exact Hvote_lower.
      }
      {
        exact Hvote_upper.
      }
      {
        exact Hdelivery_time.
      }
      {
        exact Hmvba_lower.
      }
    }
    destruct
      (mcp_liveness_delivered_vote_seen_by_later_event_from_open_unresolved
         (tr:=tr) (net:=net) (p:=p) (outputs:=deliver_outputs)
         (new_packets:=deliver_new_packets) (vote:=vote)
         (bound:=te_time ev_mvba_timer)
         ev_delivery ev_open ev_mvba_timer
         Hexec Hhonest_packet_dst Hdelivery_in Hdelivery Hbody_vote Hmember
         Hvalid Hopen_in)
      as [pre_later [post_later [net_before_later [net_after_later
        [st_later Hseen]]]]].
    {
      rewrite Hdst_packet.
      rewrite Hvote_slot.
      exact Hopen_output.
    }
    {
      exact Hopen_before_delivery.
    }
    {
      exact Hmvba_in.
    }
    {
      exact Hdelivery_before_mvba.
    }
    {
      intros opened Hopened_by_time.
      eapply mcp_liveness_conductor_honest_openings_scheduled.
      {
        exact Henv.
      }
      {
        exact Hhonest_packet_dst.
      }
      {
        exact Hopened_by_time.
      }
    }
    {
      lia.
    }
    {
      rewrite Hdst_packet.
      rewrite Hvote_slot.
      exact Hno_completed.
    }
    {
      rewrite Hdst_packet.
      rewrite Hvote_slot.
      exact Hno_skipped.
    }
    exists pre_later, post_later, net_before_later, net_after_later, st_later.
    destruct Hseen as [Hsplit [Hprefix [Hstep [Hsuffix [Hstate Hseen]]]]].
    split.
    {
      exact Hsplit.
    }
    split.
    {
      exact Hprefix.
    }
    split.
    {
      exact Hstep.
    }
    split.
    {
      exact Hsuffix.
    }
    split.
    {
      rewrite <- Hdst_packet.
      exact Hstate.
    }
    {
      subst vote.
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_honest_vote_seen_at_receiver_mvba_timer
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (sender dst : Validator) (s : SlotT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In dst validators ->
    exists ev_vote_timer ev_mvba_timer,
    exists sender_st_before : McpLocalStateT,
      In ev_vote_timer tr /\
      @event_timer McpTimedParamsT sender (MTimerVote s) ev_vote_timer /\
      In ev_mvba_timer tr /\
      @event_timer McpTimedParamsT dst (MTimerMvba s) ev_mvba_timer /\
      (active_participating s sender_st_before = true ->
       mss_own_vote_sent (get_slot_state s sender_st_before) = false ->
       ~ mcp_slot_completed_by_time
           tr (te_time ev_mvba_timer) dst (slot_number s) ->
       ~ mcp_slot_skipped_by_time
           tr (te_time ev_mvba_timer) dst (slot_number s) ->
       exists pre_later post_later net_before_later net_after_later st_later,
         tr = pre_later ++ ev_mvba_timer :: post_later /\
         @timed_step_star
           McpTimedParamsT (@timed_init_network McpTimedParamsT)
           net_before_later pre_later /\
         @timed_step McpTimedParamsT
           net_before_later net_after_later ev_mvba_timer /\
         @timed_step_star
           McpTimedParamsT net_after_later net post_later /\
         tn_state net_before_later dst = McpHonestState st_later /\
         vote_seen
           (vote_message_for decrypt_share sign_entry
              sender s (get_slot_state s sender_st_before))
           (mss_votes (get_slot_state s st_later)) = true).
  Proof using Type EqDecision1.
    intros Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in.
    destruct
      (mcp_liveness_open_vote_timer_vote_observed
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=sender) (dst:=dst) (s:=s)
         Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in)
      as [ev_open_sender [ev_vote_timer [sender_st_before Hvote_timer]]].
    destruct Hvote_timer as [_Hopen_sender_in Hvote_timer].
    destruct Hvote_timer as [_Hinput_sender Hvote_timer].
    destruct Hvote_timer as [_Hopened_sender Hvote_timer].
    destruct Hvote_timer as [Hvote_in Hvote_timer].
    destruct Hvote_timer as [Hvote_timer_event Hvote_timer].
    destruct Hvote_timer as [_Hopen_before_sender_vote Hvote_timer].
    destruct Hvote_timer as [Hvote_lower Hvote_timer].
    destruct Hvote_timer as [_Hvote_local Hvote_timer].
    destruct Hvote_timer as [Hvote_upper Hobserved].
    destruct
      (mcp_liveness_conductor_open_before_vote_time
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=dst)
         Hexec Henv Hin Helig Hhonest_dst)
      as [ev_open_dst [Hopen_dst_in [_Hinput_dst
        [Hopened_dst Hopen_dst_before_vote]]]].
    destruct
      (mcp_liveness_open_mvba_timer_fires
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=dst)
         Hexec Henv Hin Helig Hhonest_dst)
      as [_ev_open_mvba [ev_mvba_timer Hmvba_timer]].
    destruct Hmvba_timer as [_Hopen_mvba_in Hmvba_timer].
    destruct Hmvba_timer as [_Hinput_mvba Hmvba_timer].
    destruct Hmvba_timer as [_Hopened_mvba Hmvba_timer].
    destruct Hmvba_timer as [Hmvba_in Hmvba_timer].
    destruct Hmvba_timer as [Hmvba_timer_event Hmvba_timer].
    destruct Hmvba_timer as [_Hopen_before_mvba Hmvba_timer].
    destruct Hmvba_timer as [Hmvba_lower _Hmvba_rest].
    exists ev_vote_timer, ev_mvba_timer, sender_st_before.
    split; [ exact Hvote_in | ].
    split; [ exact Hvote_timer_event | ].
    split; [ exact Hmvba_in | ].
    split; [ exact Hmvba_timer_event | ].
    intros Hactive_sender Hnot_voted Hno_completed Hno_skipped.
    destruct
      (Hobserved Hactive_sender Hnot_voted)
      as [p [deliver_ev [deliver_outputs [deliver_new_packets
        [_receiver_st_before [_receiver_st_after [_sent [_next_id
          [_next_id' Hpacket]]]]]]]]].
    destruct Hpacket as [_Hsent Hpacket].
    destruct Hpacket as [_Hin_event Hpacket].
    destruct Hpacket as [_Hsender Hpacket].
    destruct Hpacket as [_Hsrc Hpacket].
    destruct Hpacket as [Hdst_packet Hpacket].
    destruct Hpacket as [Hbody Hpacket].
    destruct Hpacket as [Hsent_at Hpacket].
    destruct Hpacket as [Hdelivery_in Hpacket].
    destruct Hpacket as [Hdelivery_time Hpacket].
    destruct Hpacket as [Hdelivery_kind _Hpacket_rest].
    eapply mcp_liveness_delivered_vote_seen_at_mvba_timer_from_open_unresolved.
    {
      exact Hexec.
    }
    {
      exact Henv.
    }
    {
      exact Hin.
    }
    {
      exact Helig.
    }
    {
      exact Hhonest_sender.
    }
    {
      exact Hhonest_dst.
    }
    {
      exact Hopen_dst_in.
    }
    {
      exact Hopened_dst.
    }
    {
      exact (Hopen_dst_before_vote ev_vote_timer Hvote_lower).
    }
    {
      exact Hvote_lower.
    }
    {
      exact Hvote_upper.
    }
    {
      exact Hdelivery_in.
    }
    {
      exact Hdelivery_time.
    }
    {
      exact Hdelivery_kind.
    }
    {
      exact Hbody.
    }
    {
      exact Hsent_at.
    }
    {
      exact Hdst_packet.
    }
    {
      exact Hmvba_in.
    }
    {
      exact Hmvba_lower.
    }
    {
      exact Hno_completed.
    }
    {
      exact Hno_skipped.
    }
  Qed.

  Lemma mcp_liveness_honest_vote_seen_at_fixed_receiver_mvba_timer
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (sender dst : Validator) (s : SlotT)
      (ev_mvba_timer : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In dst validators ->
    In ev_mvba_timer tr ->
    @event_timer McpTimedParamsT dst (MTimerMvba s) ev_mvba_timer ->
    slot_deadline s + 2 * phase_gap <= te_time ev_mvba_timer ->
    exists ev_vote_timer,
    exists sender_st_before : McpLocalStateT,
      In ev_vote_timer tr /\
      @event_timer McpTimedParamsT sender (MTimerVote s) ev_vote_timer /\
      (active_participating s sender_st_before = true ->
       mss_own_vote_sent (get_slot_state s sender_st_before) = false ->
       ~ mcp_slot_completed_by_time
           tr (te_time ev_mvba_timer) dst (slot_number s) ->
       ~ mcp_slot_skipped_by_time
           tr (te_time ev_mvba_timer) dst (slot_number s) ->
       exists pre_later post_later net_before_later net_after_later st_later,
         tr = pre_later ++ ev_mvba_timer :: post_later /\
         @timed_step_star
           McpTimedParamsT (@timed_init_network McpTimedParamsT)
           net_before_later pre_later /\
         @timed_step McpTimedParamsT
           net_before_later net_after_later ev_mvba_timer /\
         @timed_step_star
           McpTimedParamsT net_after_later net post_later /\
         tn_state net_before_later dst = McpHonestState st_later /\
         vote_seen
           (vote_message_for decrypt_share sign_entry
              sender s (get_slot_state s sender_st_before))
           (mss_votes (get_slot_state s st_later)) = true).
  Proof using Type EqDecision1.
    intros Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in
      Hmvba_in _Hmvba_timer_event Hmvba_lower.
    destruct
      (mcp_liveness_open_vote_timer_vote_observed
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=sender) (dst:=dst) (s:=s)
         Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in)
      as [ev_open_sender [ev_vote_timer [sender_st_before Hvote_timer]]].
    destruct Hvote_timer as [_Hopen_sender_in Hvote_timer].
    destruct Hvote_timer as [_Hinput_sender Hvote_timer].
    destruct Hvote_timer as [_Hopened_sender Hvote_timer].
    destruct Hvote_timer as [Hvote_in Hvote_timer].
    destruct Hvote_timer as [Hvote_timer_event Hvote_timer].
    destruct Hvote_timer as [_Hopen_before_sender_vote Hvote_timer].
    destruct Hvote_timer as [Hvote_lower Hvote_timer].
    destruct Hvote_timer as [_Hvote_local Hvote_timer].
    destruct Hvote_timer as [Hvote_upper Hobserved].
    destruct
      (mcp_liveness_conductor_open_before_vote_time
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=dst)
         Hexec Henv Hin Helig Hhonest_dst)
      as [ev_open_dst [Hopen_dst_in [_Hinput_dst
        [Hopened_dst Hopen_dst_before_vote]]]].
    exists ev_vote_timer, sender_st_before.
    split; [ exact Hvote_in | ].
    split; [ exact Hvote_timer_event | ].
    intros Hactive_sender Hnot_voted Hno_completed Hno_skipped.
    destruct
      (Hobserved Hactive_sender Hnot_voted)
      as [p [deliver_ev [deliver_outputs [deliver_new_packets
        [_receiver_st_before [_receiver_st_after [_sent [_next_id
          [_next_id' Hpacket]]]]]]]]].
    destruct Hpacket as [_Hsent Hpacket].
    destruct Hpacket as [_Hin_event Hpacket].
    destruct Hpacket as [_Hsender Hpacket].
    destruct Hpacket as [_Hsrc Hpacket].
    destruct Hpacket as [Hdst_packet Hpacket].
    destruct Hpacket as [Hbody Hpacket].
    destruct Hpacket as [Hsent_at Hpacket].
    destruct Hpacket as [Hdelivery_in Hpacket].
    destruct Hpacket as [Hdelivery_time Hpacket].
    destruct Hpacket as [Hdelivery_kind _Hpacket_rest].
    eapply mcp_liveness_delivered_vote_seen_at_mvba_timer_from_open_unresolved.
    {
      exact Hexec.
    }
    {
      exact Henv.
    }
    {
      exact Hin.
    }
    {
      exact Helig.
    }
    {
      exact Hhonest_sender.
    }
    {
      exact Hhonest_dst.
    }
    {
      exact Hopen_dst_in.
    }
    {
      exact Hopened_dst.
    }
    {
      exact (Hopen_dst_before_vote ev_vote_timer Hvote_lower).
    }
    {
      exact Hvote_lower.
    }
    {
      exact Hvote_upper.
    }
    {
      exact Hdelivery_in.
    }
    {
      exact Hdelivery_time.
    }
    {
      exact Hdelivery_kind.
    }
    {
      exact Hbody.
    }
    {
      exact Hsent_at.
    }
    {
      exact Hdst_packet.
    }
    {
      exact Hmvba_in.
    }
    {
      exact Hmvba_lower.
    }
    {
      exact Hno_completed.
    }
    {
      exact Hno_skipped.
    }
  Qed.

  Lemma mcp_liveness_later_state_active_from_open
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (dst : Validator) (s : SlotT)
      (ev_open ev_later : McpEventT)
      (pre_later post_later : list McpEventT)
      (net_before_later net_after_later : McpNetworkT)
      (st_before : McpLocalStateT) :
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    @honest_node Validator node_is_honest dst ->
    In ev_open tr ->
    mcp_event_outputs dst (MOutputOpened s) ev_open ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT net_after_later net post_later ->
    tn_state net_before_later dst = McpHonestState st_before ->
    te_time ev_open < te_time ev_later ->
    ~ mcp_slot_completed_by_time
        tr (te_time ev_later) dst (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr (te_time ev_later) dst (slot_number s) ->
    active_participating s st_before = true.
  Proof using Type.
    intros Henv Hhonest_dst Hopen_in Hopen_output Htr_timer
      Hprefix_timer Hstep_timer Hsuffix_timer Hstate_timer
      Hopen_before_later Hno_completed Hno_skipped.
    destruct
      (@mcp_liveness_open_output_unresolved_state_components_by_time_bound
         tr pre_later post_later ev_open ev_later
         net_before_later net_after_later net dst s st_before
         (te_time ev_later)
         Hhonest_dst Hopen_in Hopen_output
         Htr_timer Hprefix_timer Hstep_timer Hsuffix_timer
         Hstate_timer Hopen_before_later
         (fun opened Hopened_by_time =>
           mcp_liveness_conductor_honest_openings_scheduled
             Henv Hhonest_dst Hopened_by_time)
         (le_n (te_time ev_later))
         Hno_completed Hno_skipped)
      as [_Hcompleted_false [_Hfinalized_false
        [_Hskipped_false Hactive]]].
    {
      exact Hactive.
    }
  Qed.

  Theorem
    mcp_liveness_open_mvba_timer_vector_in_log_by_time_from_unresolved_fast_or_fallback_seen
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    exists (ev_open ev_mvba_timer : McpEventT)
      (st_before : McpLocalStateT)
      (slot_state_after_vote : McpSlotStateT)
      (sent_vote : list (Validator * McpMessageT))
      (slot_state_after_fallback : McpSlotStateT)
      (sent_fallback : list (Validator * McpMessageT)),
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      In ev_mvba_timer tr /\
      @event_timer McpTimedParamsT v (MTimerMvba s) ev_mvba_timer /\
      slot_deadline s + 2 * phase_gap <= te_time ev_mvba_timer /\
      slot_deadline s + 2 * phase_gap <=
        local_clock v (te_time ev_mvba_timer) /\
      te_time ev_mvba_timer <=
        slot_start network_delta s + conductor_open_lag + 3 * phase_gap +
          timer_lag /\
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev_mvba_timer)) s
        (@get_slot_state
           Validator Payload Root Chunk MerkleProof Share Sig _ s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev_mvba_timer)) s
        slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (~ mcp_slot_completed_by_time
           tr (te_time ev_mvba_timer) v (slot_number s) ->
       ~ mcp_slot_skipped_by_time
           tr (te_time ev_mvba_timer) v (slot_number s) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       ((exists mb,
          fast_metablock_from_evidence
            s (mss_evidence slot_state_after_fallback) = Some mb /\
          valid_fast_metablock mb = true) \/
        (no_usable_fast_metablock
           s (mss_evidence slot_state_after_fallback) /\
         (forall u,
           In u validators ->
           node_is_honest u = true ->
           exists expected,
             fallback_vote_slot expected = s /\
             fallback_vote_voter expected = u /\
             fallback_vote_seen expected
               (mss_fallback_votes slot_state_after_fallback) = true) /\
         fallback_votes_valid
           (mss_fallback_votes slot_state_after_fallback))) ->
       exists decision_st_before : McpLocalStateT,
         active_participating s decision_st_before = true ->
         mss_mvba_invoked
           (@get_slot_state
              Validator Payload Root Chunk MerkleProof Share Sig
              _ s decision_st_before) = true ->
         @slot_finalized
           Validator Payload Root Chunk MerkleProof Share Sig _
           s decision_st_before = false ->
         slot_number s =
           S (last_log_slot_number (mls_log decision_st_before)) ->
         exists pv,
           pv_slot pv = s /\
           proposal_vector_wf pv /\
           mcp_vector_in_log_by_time
             tr
             (mcp_liveness_observation_deadline
                network_delta phase_gap conductor_open_lag mvba_latency s)
             v pv).
  Proof using Type EqDecision1.
    intros Hexec Henv Hin Helig Hhonest.
    pose proof
      (mcp_liveness_log_wf_property_from_environment
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net)
         Hexec Henv) as Hlog_wf_property.
    destruct
      (mcp_liveness_conductor_open_schedules_phase_timers
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=v)
         Hexec Henv Hin Helig Hhonest)
      as [ev_open [Hopen_in [Hinput [Hopened [_Hscheduled Hopen_time]]]]].
    assert
      (Hmvba_timer_for :
        mcp_slot_phase_timer_for s (MTimerMvba s)).
    {
      unfold mcp_slot_phase_timer_for.
      right.
      right.
      right.
      reflexivity.
    }
    destruct
      (@mcp_liveness_open_phase_timer_fires
         GST ell conductor_open_lag timer_lag mvba_latency
         active_slot_bound queue_capacity watched_slots tr net s v
         (MTimerMvba s) ev_open
         Hexec Henv Hin Helig Hhonest Hopen_in Hinput Hopened
         Hopen_time Hmvba_timer_for)
      as [ev_mvba_timer [Hmvba_in [Htimer
        [Hopen_before_mvba [Hmvba_global Hmvba_time]]]]].
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT (@timed_init_network McpTimedParamsT) net tr
         ev_mvba_timer Hexec Hmvba_in)
      as [pre_timer [post_timer [net_before_timer [net_after_timer
        [Htr_timer [Hprefix_timer [Hstep_timer Hsuffix_timer]]]]]]].
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before_timer) (tr:=pre_timer) v
         (st:=initial_mcp_local_state)
         Hprefix_timer Hinit_state)
      as [st_before Hstate_timer].
    destruct
      (mcp_mvba_timer_step_vector_in_log_by_time_from_fast_or_fallback_seen
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) (s:=s)
         (ev:=ev_mvba_timer)
         (pre_timer:=pre_timer) (post_timer:=post_timer)
         (net_before_timer:=net_before_timer)
         (net_after_timer:=net_after_timer)
         (st_before:=st_before)
         Hexec Henv Hin Helig Hhonest Hlog_wf_property Hmvba_in Htimer
         Htr_timer Hprefix_timer Hstep_timer Hsuffix_timer Hstate_timer)
      as [slot_state_after_vote [sent_vote
        [slot_state_after_fallback [sent_fallback
          [Hvote_step [Hfallback_step Hbridge]]]]]].
    assert
      (Hmvba_local :
        slot_deadline s + 2 * phase_gap <=
        local_clock v (te_time ev_mvba_timer)).
    {
      pose proof (mcp_liveness_timer_clock Henv) as Hclock.
      pose proof
        (local_clock_timer_not_early
           Hclock v (MTimerMvba s) ev_mvba_timer
           Hhonest Hmvba_in Htimer)
        as Hnot_early.
      unfold mcp_timer_deadline in Hnot_early.
      simpl in Hnot_early.
      unfold local_time in Hnot_early.
      simpl in Hnot_early.
      transitivity (slot_deadline s + 2 * phase_gap + clock_epsilon).
      {
        lia.
      }
      {
        exact Hnot_early.
      }
    }
    assert
      (Hopen_strict : te_time ev_open < te_time ev_mvba_timer).
    {
      pose proof
        (mcp_liveness_network_delta_le_watched_slot_deadline
           (GST:=GST) (ell:=ell)
           (conductor_open_lag:=conductor_open_lag)
           (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
           (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
             (tr:=tr) (net:=net) s Henv Hin)
          as Hdelta_le_deadline.
        pose proof (mcp_liveness_open_lag_within_network_delta Henv)
          as Hopen_lag.
        pose proof (mcp_liveness_phase_gap_sufficient Henv) as Hphase_gap.
        assert
          (Hdeadline_start :
            slot_deadline s = slot_start network_delta s + network_delta).
      {
        unfold slot_start.
        rewrite PeanoNat.Nat.sub_add by exact Hdelta_le_deadline.
        reflexivity.
      }
      unfold mcp_timer_reaction_lag in Hphase_gap.
      assert (Hmvba_global_for_strict := Hmvba_global).
      unfold mcp_phase_timer_guard_time in Hmvba_global_for_strict.
      rewrite Hdeadline_start in Hmvba_global_for_strict.
      lia.
    }
    exists ev_open, ev_mvba_timer, st_before, slot_state_after_vote,
      sent_vote, slot_state_after_fallback, sent_fallback.
    split; [ exact Hopen_in | ].
    split; [ exact Hinput | ].
    split; [ exact Hopened | ].
    split; [ exact Hmvba_in | ].
    split; [ exact Htimer | ].
    split; [ exact Hmvba_global | ].
    split; [ exact Hmvba_local | ].
    split; [ exact Hmvba_time | ].
    split; [ exact Hvote_step | ].
    split; [ exact Hfallback_step | ].
    intros Hno_completed Hno_skipped Hnot_invoked Hbranch.
    assert (Hactive : active_participating s st_before = true).
    {
      eapply mcp_liveness_later_state_active_from_open.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        exact Hopen_in.
      }
      {
        exact Hopened.
      }
      {
        exact Htr_timer.
      }
      {
        exact Hprefix_timer.
      }
      {
        exact Hstep_timer.
      }
      {
        exact Hsuffix_timer.
      }
      {
        exact Hstate_timer.
      }
      {
        exact Hopen_strict.
      }
      {
        exact Hno_completed.
      }
      {
        exact Hno_skipped.
      }
    }
    destruct
      (Hbridge Hactive Hmvba_local Hnot_invoked Hbranch)
      as [decision_st_before Hdecision].
    exists decision_st_before.
    intros Hdecision_active Hmvba_invoked Hnot_finalized Hadjacent.
    destruct
      (Hdecision Hdecision_active Hmvba_invoked Hnot_finalized Hadjacent)
      as [pv [Hpv_slot [Hpv_wf Hlog]]].
    exists pv.
    split; [ exact Hpv_slot | ].
    split; [ exact Hpv_wf | ].
    eapply (mcp_vector_in_log_by_time_monotone
              (t:=te_time ev_mvba_timer + mvba_latency)
              (t':=mcp_liveness_observation_deadline
                    network_delta phase_gap conductor_open_lag
                    mvba_latency s)).
    {
      pose proof (mcp_liveness_phase_gap_sufficient Henv) as Hphase_gap.
      unfold mcp_liveness_observation_deadline.
      unfold mcp_phase_timer_due_time in Hmvba_time.
      simpl in Hmvba_time.
      unfold mcp_timer_reaction_lag in Hphase_gap.
      lia.
    }
    {
      exact Hlog.
    }
  Qed.

  Lemma mcp_liveness_honest_vote_seen_in_receiver_mvba_state
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (sender dst : Validator) (s : SlotT)
      (ev_mvba_timer : McpEventT)
      (pre_timer post_timer : list McpEventT)
      (net_before_timer net_after_timer : McpNetworkT)
      (st_before : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In dst validators ->
    tr = pre_timer ++ ev_mvba_timer :: post_timer ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_timer pre_timer ->
    @timed_step McpTimedParamsT
      net_before_timer net_after_timer ev_mvba_timer ->
    @timed_step_star McpTimedParamsT net_after_timer net post_timer ->
    tn_state net_before_timer dst = McpHonestState st_before ->
    In ev_mvba_timer tr ->
    @event_timer McpTimedParamsT dst (MTimerMvba s) ev_mvba_timer ->
    slot_deadline s + 2 * phase_gap <= te_time ev_mvba_timer ->
    exists ev_vote_timer,
    exists sender_st_before : McpLocalStateT,
      In ev_vote_timer tr /\
      @event_timer McpTimedParamsT sender (MTimerVote s) ev_vote_timer /\
      (active_participating s sender_st_before = true ->
       mss_own_vote_sent (get_slot_state s sender_st_before) = false ->
       ~ mcp_slot_completed_by_time
           tr (te_time ev_mvba_timer) dst (slot_number s) ->
       ~ mcp_slot_skipped_by_time
           tr (te_time ev_mvba_timer) dst (slot_number s) ->
       vote_seen
         (vote_message_for decrypt_share sign_entry
            sender s (get_slot_state s sender_st_before))
         (mss_votes (get_slot_state s st_before)) = true).
  Proof using Type EqDecision1.
    intros Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in
      Htr_timer Hprefix_timer Hstep_timer Hsuffix_timer
      Hstate_timer Hmvba_in _Hmvba_timer_event Hmvba_lower.
    destruct
      (mcp_liveness_open_vote_timer_vote_observed
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=sender) (dst:=dst) (s:=s)
         Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in)
      as [ev_open_sender [ev_vote_timer [sender_st_before Hvote_timer]]].
    destruct Hvote_timer as [_Hopen_sender_in Hvote_timer].
    destruct Hvote_timer as [_Hinput_sender Hvote_timer].
    destruct Hvote_timer as [_Hopened_sender Hvote_timer].
    destruct Hvote_timer as [Hvote_in Hvote_timer].
    destruct Hvote_timer as [Hvote_timer_event Hvote_timer].
    destruct Hvote_timer as [_Hopen_before_sender_vote Hvote_timer].
    destruct Hvote_timer as [Hvote_lower Hvote_timer].
    destruct Hvote_timer as [_Hvote_local Hvote_timer].
    destruct Hvote_timer as [Hvote_upper Hobserved].
    destruct
      (mcp_liveness_conductor_open_before_vote_time
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=dst)
         Hexec Henv Hin Helig Hhonest_dst)
      as [ev_open_dst [Hopen_dst_in [_Hinput_dst
        [Hopened_dst Hopen_dst_before_vote]]]].
    exists ev_vote_timer, sender_st_before.
    split; [ exact Hvote_in | ].
    split; [ exact Hvote_timer_event | ].
    intros Hactive_sender Hnot_voted Hno_completed Hno_skipped.
    destruct
      (Hobserved Hactive_sender Hnot_voted)
      as [p [deliver_ev [deliver_outputs [deliver_new_packets
        [_receiver_st_before [_receiver_st_after [_sent [_next_id
          [_next_id' Hpacket]]]]]]]]].
    destruct Hpacket as [_Hsent Hpacket].
    destruct Hpacket as [_Hin_event Hpacket].
    destruct Hpacket as [_Hsender Hpacket].
    destruct Hpacket as [_Hsrc Hpacket].
    destruct Hpacket as [Hdst_packet Hpacket].
    destruct Hpacket as [Hbody Hpacket].
    destruct Hpacket as [Hsent_at Hpacket].
    destruct Hpacket as [Hdelivery_in Hpacket].
    destruct Hpacket as [Hdelivery_time Hpacket].
    destruct Hpacket as [Hdelivery_kind _Hpacket_rest].
    assert
      (Hvote_body :
        vote_message_slot
          (vote_message_for decrypt_share sign_entry
             sender s (get_slot_state s sender_st_before)) = s).
    {
      reflexivity.
    }
    assert
      (Hmember :
        validator_member validators
          (vote_message_voter
             (vote_message_for decrypt_share sign_entry
                sender s (get_slot_state s sender_st_before))) = true).
    {
      simpl.
      unfold validator_member.
      apply existsb_exists.
      exists sender.
      split.
      {
        apply validators_all.
      }
      {
        apply decidable.bool_decide_eq_true_2.
        reflexivity.
      }
    }
    assert
      (Hvalid :
        valid_vote_message
          (vote_message_voter
             (vote_message_for decrypt_share sign_entry
                sender s (get_slot_state s sender_st_before)))
          (vote_message_for decrypt_share sign_entry
             sender s (get_slot_state s sender_st_before)) = true).
    {
      simpl.
      exact
        (mcp_liveness_honest_votes_verify
           Henv (v:=sender) s (get_slot_state s sender_st_before)
           Hhonest_sender).
    }
    assert (Hsend_before_delivery : tp_sent_at p < te_time deliver_ev).
    {
      eapply mcp_liveness_delivery_event_after_packet_sent.
      {
        exact Hexec.
      }
      {
        exact Hdelivery_in.
      }
      {
        exact Hdelivery_kind.
      }
    }
    assert (Hopen_before_delivery : te_time ev_open_dst < te_time deliver_ev).
    {
      rewrite Hsent_at in Hsend_before_delivery.
      apply Hopen_dst_before_vote in Hvote_lower.
      lia.
    }
    assert
      (Hdelivery_before_mvba : te_time deliver_ev < te_time ev_mvba_timer).
    {
      eapply mcp_liveness_vote_delivery_before_mvba_timer_time.
      {
        exact Henv.
      }
      {
        exact Hin.
      }
      {
        exact Helig.
      }
      {
        exact Hvote_lower.
      }
      {
        exact Hvote_upper.
      }
      {
        exact Hdelivery_time.
      }
      {
        exact Hmvba_lower.
      }
    }
    assert
      (Hhonest_packet_dst :
        @honest_node Validator node_is_honest (tp_dst p)).
    {
      rewrite Hdst_packet.
      exact Hhonest_dst.
    }
    eapply
      (@mcp_liveness_delivered_vote_seen_in_later_state_from_open_unresolved
         tr net p deliver_outputs deliver_new_packets
         deliver_ev ev_open_dst ev_mvba_timer
         (vote_message_for decrypt_share sign_entry
            sender s (get_slot_state s sender_st_before))
         (te_time ev_mvba_timer)
         pre_timer post_timer
         net_before_timer net_after_timer st_before).
    {
      exact Hexec.
    }
    {
      exact Hhonest_packet_dst.
    }
    {
      exact Htr_timer.
    }
    {
      exact Hprefix_timer.
    }
    {
      exact Hstep_timer.
    }
    {
      exact Hsuffix_timer.
    }
    {
      rewrite Hdst_packet.
      exact Hstate_timer.
    }
    {
      exact Hdelivery_in.
    }
    {
      exact Hdelivery_kind.
    }
    {
      exact Hbody.
    }
    {
      exact Hmember.
    }
    {
      exact Hvalid.
    }
    {
      exact Hopen_dst_in.
    }
    {
      rewrite Hvote_body.
      rewrite Hdst_packet.
      exact Hopened_dst.
    }
    {
      exact Hopen_before_delivery.
    }
    {
      exact Hdelivery_before_mvba.
    }
    {
      intros opened Hopened_by_time.
      eapply mcp_liveness_conductor_honest_openings_scheduled.
      {
        exact Henv.
      }
      {
        exact Hhonest_packet_dst.
      }
      {
        exact Hopened_by_time.
      }
    }
    {
      lia.
    }
    {
      rewrite Hvote_body.
      rewrite Hdst_packet.
      exact Hno_completed.
    }
    {
      rewrite Hvote_body.
      rewrite Hdst_packet.
      exact Hno_skipped.
    }
  Qed.

  Lemma
    mcp_liveness_delivered_fallback_vote_seen_in_later_state_from_open_unresolved
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open ev_later : McpEventT)
      (vote : FallbackVoteMessageT) (bound : nat)
      (pre_later post_later : list McpEventT)
      (net_before_later net_after_later : McpNetworkT)
      (st_later : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star
      McpTimedParamsT net_after_later net post_later ->
    tn_state net_before_later (tp_dst p) = McpHonestState st_later ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgFallbackVote vote ->
    validator_member validators (fallback_vote_voter vote) = true ->
    valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    In ev_open tr ->
    mcp_event_outputs
      (tp_dst p) (MOutputOpened (fallback_vote_slot vote)) ev_open ->
    te_time ev_open < te_time ev_delivery ->
    te_time ev_delivery < te_time ev_later ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) (tp_dst p) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    te_time ev_delivery <= bound ->
    ~ mcp_slot_completed_by_time
        tr bound (tp_dst p) (slot_number (fallback_vote_slot vote)) ->
    ~ mcp_slot_skipped_by_time
        tr bound (tp_dst p) (slot_number (fallback_vote_slot vote)) ->
    fallback_vote_seen vote
      (mss_fallback_votes
         (get_slot_state (fallback_vote_slot vote) st_later)) =
    true.
  Proof.
    intros Hexec Hhonest_dst Htr_later Hprefix_later Hlater_step
      Hsuffix_later Hstate_later Hin_delivery Hdelivery Hbody Hmember
      Hvalid Hopen_in Hopen_output Hopen_before_delivery
      Hdelivery_before_later Hopened_schedule Hdelivery_bound
      Hno_completed Hno_skipped.
    assert (Hin_delivery_prefix : In ev_delivery pre_later).
    {
      eapply mcp_liveness_event_strictly_before_split_in_prefix.
      {
        exact Htr_later.
      }
      {
        exact Hlater_step.
      }
      {
        exact Hsuffix_later.
      }
      {
        exact Hin_delivery.
      }
      {
        exact Hdelivery_before_later.
      }
    }
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT (@timed_init_network McpTimedParamsT)
         net_before_later pre_later ev_delivery
         Hprefix_later Hin_delivery_prefix)
      as [pre_delivery [between [net_before_delivery
        [net_after_delivery
          [Hpre_later [Hprefix_delivery
            [Hstep_delivery Hbetween]]]]]]].
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) (tp_dst p) =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) (tp_dst p))
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init (tp_dst p))
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest_dst.
      rewrite Hhonest_dst.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before_delivery)
         (tr:=pre_delivery) (tp_dst p)
         (st:=initial_mcp_local_state)
         Hprefix_delivery Hinit_state)
      as [receiver_st_before Hstate_before_delivery].
    destruct
      (mcp_honest_deliver_step_runs_honest_handler_with_packet_tags
         (net_before:=net_before_delivery)
         (net_after:=net_after_delivery)
         (p:=p) (outputs:=outputs) (new_packets:=new_packets)
         (ev:=ev_delivery) (st_before:=receiver_st_before)
         Hhonest_dst Hstep_delivery Hstate_before_delivery Hdelivery)
      as [receiver_st_after [sent [next_id'
        [Hstate_after_delivery [Hhandler _Htag]]]]].
    assert
      (Htr_delivery :
        tr =
        pre_delivery ++ ev_delivery :: between ++ ev_later :: post_later).
    {
      rewrite Htr_later.
      rewrite Hpre_later.
      rewrite <- app_assoc.
      reflexivity.
    }
    assert
      (Hsuffix_delivery :
        @timed_step_star McpTimedParamsT
          net_after_delivery net (between ++ ev_later :: post_later)).
    {
      eapply mcp_timed_step_star_app.
      {
        exact Hbetween.
      }
      {
        econstructor.
        {
          exact Hlater_step.
        }
        {
          exact Hsuffix_later.
        }
      }
    }
    destruct
      (mcp_liveness_open_output_unresolved_state_components_by_time_bound
         (tr:=tr) (pre_later:=pre_delivery)
         (post_later:=between ++ ev_later :: post_later)
         (ev_later:=ev_delivery)
         (net_before_later:=net_before_delivery)
         (net_after_later:=net_after_delivery) (net_final:=net)
         (v:=tp_dst p) (st_later:=receiver_st_before) (bound:=bound)
         ev_open (fallback_vote_slot vote) Hhonest_dst Hopen_in
         Hopen_output Htr_delivery Hprefix_delivery Hstep_delivery
         Hsuffix_delivery Hstate_before_delivery Hopen_before_delivery
         Hopened_schedule Hdelivery_bound Hno_completed Hno_skipped)
      as [_Hcompleted_false [_Hfinalized_false
        [_Hskipped_false Hactive_receiver]]].
    assert
      (Hseen_after :
        fallback_vote_seen vote
          (mss_fallback_votes
             (get_slot_state (fallback_vote_slot vote)
                receiver_st_after)) = true).
    {
      rewrite Hbody in Hhandler.
      eapply mcp_liveness_honest_net_handler_fallback_vote_seen.
      {
        exact Hhandler.
      }
      {
        exact Hmember.
      }
      {
        exact Hvalid.
      }
      {
        exact Hactive_receiver.
      }
    }
    destruct
      (mcp_liveness_timed_step_star_preserves_fallback_vote_seen
         (net:=net_after_delivery) (net':=net_before_later)
         (tr:=between) (v:=tp_dst p) (fallback_vote_slot vote) vote
         Hhonest_dst Hbetween)
      as [st_later' [Hstate_later' Hseen_later]].
    {
      exists receiver_st_after.
      split.
      {
        exact Hstate_after_delivery.
      }
      {
        exact Hseen_after.
      }
    }
    assert
      (Heq_state :
        @McpHonestState
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          st_later' =
        @McpHonestState
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          st_later).
    {
      transitivity (tn_state net_before_later (tp_dst p)).
      {
        symmetry.
        exact Hstate_later'.
      }
      {
        exact Hstate_later.
      }
    }
    inversion Heq_state; subst.
    exact Hseen_later.
  Qed.

  Lemma mcp_liveness_delivered_fallback_vote_seen_by_later_event_from_open_unresolved
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open ev_later : McpEventT)
      (vote : FallbackVoteMessageT) (bound : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgFallbackVote vote ->
    validator_member validators (fallback_vote_voter vote) = true ->
    valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    In ev_open tr ->
    mcp_event_outputs
      (tp_dst p) (MOutputOpened (fallback_vote_slot vote)) ev_open ->
    te_time ev_open < te_time ev_delivery ->
    In ev_later tr ->
    te_time ev_delivery < te_time ev_later ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) (tp_dst p) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    te_time ev_delivery <= bound ->
    ~ mcp_slot_completed_by_time
        tr bound (tp_dst p) (slot_number (fallback_vote_slot vote)) ->
    ~ mcp_slot_skipped_by_time
        tr bound (tp_dst p) (slot_number (fallback_vote_slot vote)) ->
    exists pre_later post_later net_before_later net_after_later st_later,
      tr = pre_later ++ ev_later :: post_later /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before_later pre_later /\
      @timed_step McpTimedParamsT
        net_before_later net_after_later ev_later /\
      @timed_step_star
        McpTimedParamsT net_after_later net post_later /\
      tn_state net_before_later (tp_dst p) = McpHonestState st_later /\
      fallback_vote_seen vote
        (mss_fallback_votes
           (get_slot_state (fallback_vote_slot vote) st_later)) =
      true.
  Proof.
    intros Hexec Hhonest_dst Hin_delivery Hdelivery Hbody Hmember Hvalid
      Hopen_in Hopen_output Hopen_before Hlater_in Hlater_after
      Hopened_schedule Hdelivery_bound Hno_completed Hno_skipped.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev_delivery
         Hexec Hhonest_dst Hin_delivery Hdelivery)
      as [pre_delivery Hdelivery_info].
    destruct Hdelivery_info as [post_delivery Hdelivery_info].
    destruct Hdelivery_info as [net_before_delivery Hdelivery_info].
    destruct Hdelivery_info as [net_after_delivery Hdelivery_info].
    destruct Hdelivery_info as [receiver_st_before Hdelivery_info].
    destruct Hdelivery_info as [receiver_st_after Hdelivery_info].
    destruct Hdelivery_info as [sent Hdelivery_info].
    destruct Hdelivery_info as [next_id Hdelivery_info].
    destruct Hdelivery_info as [next_id' Hdelivery_info].
    destruct Hdelivery_info as [Htr_delivery Hdelivery_info].
    destruct Hdelivery_info as [Hprefix_delivery Hdelivery_info].
    destruct Hdelivery_info as [Hstep_delivery Hdelivery_info].
    destruct Hdelivery_info as [Hsuffix_delivery Hdelivery_info].
    destruct Hdelivery_info as [Hstate_before_delivery Hdelivery_info].
    destruct Hdelivery_info as [Hstate_after_delivery Hdelivery_info].
    destruct Hdelivery_info as [Hhandler _Htag].
    destruct
      (mcp_liveness_open_output_unresolved_state_components_by_time_bound
         (tr:=tr) (pre_later:=pre_delivery)
         (post_later:=post_delivery) (ev_later:=ev_delivery)
         (net_before_later:=net_before_delivery)
         (net_after_later:=net_after_delivery) (net_final:=net)
         (v:=tp_dst p) (st_later:=receiver_st_before) (bound:=bound)
         ev_open (fallback_vote_slot vote) Hhonest_dst Hopen_in
         Hopen_output Htr_delivery Hprefix_delivery Hstep_delivery
         Hsuffix_delivery Hstate_before_delivery Hopen_before
         Hopened_schedule Hdelivery_bound Hno_completed Hno_skipped)
      as [_Hcompleted_false [_Hfinalized_false
        [_Hskipped_false Hactive_receiver]]].
    assert
      (Hseen_after :
        fallback_vote_seen vote
          (mss_fallback_votes
             (get_slot_state (fallback_vote_slot vote)
                receiver_st_after)) = true).
    {
      rewrite Hbody in Hhandler.
      eapply mcp_liveness_honest_net_handler_fallback_vote_seen.
      {
        exact Hhandler.
      }
      {
        exact Hmember.
      }
      {
        exact Hvalid.
      }
      {
        exact Hactive_receiver.
      }
    }
    assert (Hlater_post : In ev_later post_delivery).
    {
      eapply mcp_liveness_event_strictly_after_split_in_suffix.
      {
        exact Htr_delivery.
      }
      {
        exact Hprefix_delivery.
      }
      {
        exact Hstep_delivery.
      }
      {
        exact Hlater_in.
      }
      {
        exact Hlater_after.
      }
    }
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT net_after_delivery net post_delivery ev_later
         Hsuffix_delivery Hlater_post)
      as [between [post_later [net_before_later [net_after_later
        [Hpost_delivery [Hbetween [Hlater_step Hafter_later]]]]]]].
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=net_after_delivery) (net':=net_before_later)
         (tr:=between) (tp_dst p) (st:=receiver_st_after)
         Hbetween Hstate_after_delivery)
      as [st_later Hstate_later].
    set (pre_later := List.app pre_delivery (ev_delivery :: between)).
    exists pre_later, post_later, net_before_later, net_after_later,
      st_later.
    split.
    {
      subst pre_later.
      rewrite Htr_delivery.
      rewrite Hpost_delivery.
      rewrite <- app_assoc.
      reflexivity.
    }
    split.
    {
      eapply mcp_timed_step_star_app.
      {
        exact Hprefix_delivery.
      }
      {
        econstructor.
        {
          exact Hstep_delivery.
        }
        {
          exact Hbetween.
        }
      }
    }
    split.
    {
      exact Hlater_step.
    }
    split.
    {
      exact Hafter_later.
    }
    split.
    {
      exact Hstate_later.
    }
    destruct
      (mcp_liveness_timed_step_star_preserves_fallback_vote_seen
         (net:=net_after_delivery) (net':=net_before_later)
         (tr:=between) (v:=tp_dst p) (fallback_vote_slot vote) vote
         Hhonest_dst Hbetween)
      as [st_later' [Hstate_later' Hseen_later]].
    {
      exists receiver_st_after.
      split.
      {
        exact Hstate_after_delivery.
      }
      {
        exact Hseen_after.
      }
    }
    assert
      (Heq_state :
        @McpHonestState
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          st_later' =
        @McpHonestState
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          st_later).
    {
      transitivity (tn_state net_before_later (tp_dst p)).
      {
        symmetry.
        exact Hstate_later'.
      }
      {
        exact Hstate_later.
      }
    }
    inversion Heq_state; subst.
    exact Hseen_later.
    Qed.

  Lemma mcp_liveness_honest_fallback_vote_seen_at_receiver_mvba_timer
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (sender dst : Validator) (s : SlotT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In dst validators ->
    exists ev_fallback_timer ev_mvba_timer
      (sender_st_before : McpLocalStateT)
      (slot_state_after_vote : McpSlotStateT)
      (sent_vote : list (Validator * McpMessageT)),
      In ev_fallback_timer tr /\
      @event_timer McpTimedParamsT
        sender (MTimerFallback s) ev_fallback_timer /\
      In ev_mvba_timer tr /\
      @event_timer McpTimedParamsT dst (MTimerMvba s) ev_mvba_timer /\
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        sender (local_clock sender (te_time ev_fallback_timer)) s
        (get_slot_state s sender_st_before) =
        (slot_state_after_vote, sent_vote) /\
      forall fallback_vote sent_chunks,
        @fallback_vote_and_messages_for
          Validator Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          sign_fallback_entry sign_fallback_slot
          sender s slot_state_after_vote =
          (fallback_vote, sent_chunks) ->
        @active_participating
          Validator Payload Root Chunk MerkleProof Share Sig _
          s sender_st_before = true ->
        mss_path_vote slot_state_after_vote = PathVoteNone ->
        vote_quorum_reached validators (mss_votes slot_state_after_vote) =
          true ->
        ~ mcp_slot_completed_by_time
            tr (te_time ev_mvba_timer) dst (slot_number s) ->
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_mvba_timer) dst (slot_number s) ->
        exists pre_later post_later net_before_later net_after_later st_later,
          tr = pre_later ++ ev_mvba_timer :: post_later /\
          @timed_step_star
            McpTimedParamsT (@timed_init_network McpTimedParamsT)
            net_before_later pre_later /\
          @timed_step McpTimedParamsT
            net_before_later net_after_later ev_mvba_timer /\
          @timed_step_star
            McpTimedParamsT net_after_later net post_later /\
          tn_state net_before_later dst = McpHonestState st_later /\
          fallback_vote_seen fallback_vote
            (mss_fallback_votes
               (get_slot_state (fallback_vote_slot fallback_vote) st_later)) =
          true.
  Proof using Type.
    intros Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in.
    destruct
      (mcp_liveness_open_fallback_timer_fallback_vote_observed
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=sender) (dst:=dst) (s:=s)
         Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in)
      as [ev_open_sender [ev_fallback_timer [sender_st_before
        [slot_state_after_vote [sent_vote Hfallback_timer]]]]].
    destruct Hfallback_timer as [_Hopen_sender_in Hfallback_timer].
    destruct Hfallback_timer as [_Hinput_sender Hfallback_timer].
    destruct Hfallback_timer as [_Hopened_sender Hfallback_timer].
    destruct Hfallback_timer as [Hfallback_in Hfallback_timer].
    destruct Hfallback_timer as [Hfallback_timer_event Hfallback_timer].
    destruct Hfallback_timer as [Hfallback_lower Hfallback_timer].
    destruct Hfallback_timer as [_Hfallback_local Hfallback_timer].
    destruct Hfallback_timer as [Hfallback_upper Hfallback_timer].
    destruct Hfallback_timer as [Hvote_step Hobserved].
    destruct
      (mcp_liveness_conductor_open_before_vote_time
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=dst)
         Hexec Henv Hin Helig Hhonest_dst)
      as [ev_open_dst [Hopen_dst_in [_Hinput_dst
        [Hopened_dst Hopen_dst_before_vote]]]].
    assert
      (Hopen_dst_before_fallback :
        te_time ev_open_dst <= te_time ev_fallback_timer).
    {
      apply Hopen_dst_before_vote.
      transitivity (slot_deadline s + phase_gap).
      {
        lia.
      }
      {
        exact Hfallback_lower.
      }
    }
    destruct
      (mcp_liveness_open_mvba_timer_fires
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=dst)
         Hexec Henv Hin Helig Hhonest_dst)
      as [_ev_open_mvba [ev_mvba_timer Hmvba_timer]].
    destruct Hmvba_timer as [_Hopen_mvba_in Hmvba_timer].
    destruct Hmvba_timer as [_Hinput_mvba Hmvba_timer].
    destruct Hmvba_timer as [_Hopened_mvba Hmvba_timer].
    destruct Hmvba_timer as [Hmvba_in Hmvba_timer].
    destruct Hmvba_timer as [Hmvba_timer_event Hmvba_timer].
    destruct Hmvba_timer as [_Hopen_before_mvba Hmvba_timer].
    destruct Hmvba_timer as [Hmvba_lower _Hmvba_rest].
    exists ev_fallback_timer, ev_mvba_timer, sender_st_before,
      slot_state_after_vote, sent_vote.
    split; [ exact Hfallback_in | ].
    split; [ exact Hfallback_timer_event | ].
    split; [ exact Hmvba_in | ].
    split; [ exact Hmvba_timer_event | ].
    split; [ exact Hvote_step | ].
    intros fallback_vote sent_chunks Hfallback_vote Hactive_sender Hpath
      Hquorum Hno_completed Hno_skipped.
    destruct
      (Hobserved fallback_vote sent_chunks Hfallback_vote Hactive_sender
         Hpath Hquorum)
      as [p [deliver_ev [deliver_outputs [deliver_new_packets
        [receiver_st_before [receiver_st_after [sent [next_id
          [next_id' Hpacket]]]]]]]]].
    destruct Hpacket as [Hsent Hpacket].
    destruct Hpacket as [Hin_event Hpacket].
    destruct Hpacket as [Hsender Hpacket].
    destruct Hpacket as [Hsrc Hpacket].
    destruct Hpacket as [Hdst_packet Hpacket].
    destruct Hpacket as [Hbody Hpacket].
    destruct Hpacket as [Hsent_at Hpacket].
    destruct Hpacket as [Hdelivery_in Hpacket].
    destruct Hpacket as [Hdelivery_time Hpacket].
    destruct Hpacket as [Hdelivery_kind Hpacket].
    destruct Hpacket as [_Hhandler Hpacket].
    destruct Hpacket as [_Htag _Hseen_if_active].
    assert (Hfallback_slot : fallback_vote_slot fallback_vote = s).
    {
      unfold fallback_vote_and_messages_for in Hfallback_vote.
      destruct
        (fallback_evidence_and_messages_for_proposers
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sender s
           slot_state_after_vote (slot_proposers s))
        as [evidence messages].
      inversion Hfallback_vote; subst; clear Hfallback_vote.
      reflexivity.
    }
    assert (Hvoter : fallback_vote_voter fallback_vote = sender).
    {
      unfold fallback_vote_and_messages_for in Hfallback_vote.
      destruct
        (fallback_evidence_and_messages_for_proposers
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sender s
           slot_state_after_vote (slot_proposers s))
        as [evidence messages].
      inversion Hfallback_vote; subst; clear Hfallback_vote.
      reflexivity.
    }
    assert
      (Hmember :
        validator_member validators (fallback_vote_voter fallback_vote) =
        true).
    {
      rewrite Hvoter.
      unfold validator_member.
      apply existsb_exists.
      exists sender.
      split.
      {
        apply validators_all.
      }
      {
        apply decidable.bool_decide_eq_true_2.
        reflexivity.
      }
    }
    assert
      (Hvalid :
        valid_fallback_vote
          (fallback_vote_voter fallback_vote) fallback_vote = true).
    {
      assert
        (Hfallback_for :
          @fallback_vote_for
            Validator Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators fallback_reencoded_chunk
            fallback_reencoded_merkle_proof fallback_decoded_root
            sign_fallback_entry sign_fallback_slot
            sender s slot_state_after_vote = fallback_vote).
      {
        unfold fallback_vote_for.
        rewrite Hfallback_vote.
        reflexivity.
      }
      rewrite Hvoter.
      rewrite <- Hfallback_for.
      exact
        (mcp_liveness_honest_fallback_votes_verify
           Henv (v:=sender) s slot_state_after_vote Hhonest_sender).
    }
    assert
      (Hhonest_packet_dst :
        @honest_node Validator node_is_honest (tp_dst p)).
    {
      rewrite Hdst_packet.
      exact Hhonest_dst.
    }
    assert (Hsend_before_delivery : tp_sent_at p < te_time deliver_ev).
    {
      eapply mcp_liveness_delivery_event_after_packet_sent.
      {
        exact Hexec.
      }
      {
        exact Hdelivery_in.
      }
      {
        exact Hdelivery_kind.
      }
    }
    assert (Hopen_before_delivery : te_time ev_open_dst < te_time deliver_ev).
    {
      rewrite Hsent_at in Hsend_before_delivery.
      lia.
    }
    assert
      (Hdelivery_before_mvba : te_time deliver_ev < te_time ev_mvba_timer).
    {
      eapply mcp_liveness_fallback_delivery_before_mvba_timer_time.
      {
        exact Henv.
      }
      {
        exact Hin.
      }
      {
        exact Helig.
      }
      {
        exact Hfallback_lower.
      }
      {
        exact Hfallback_upper.
      }
      {
        exact Hdelivery_time.
      }
      {
        exact Hmvba_lower.
      }
    }
    destruct
      (mcp_liveness_delivered_fallback_vote_seen_by_later_event_from_open_unresolved
         (tr:=tr) (net:=net) (p:=p) (outputs:=deliver_outputs)
         (new_packets:=deliver_new_packets) (vote:=fallback_vote)
         (bound:=te_time ev_mvba_timer)
         deliver_ev ev_open_dst ev_mvba_timer
         Hexec Hhonest_packet_dst Hdelivery_in Hdelivery_kind Hbody Hmember
         Hvalid Hopen_dst_in)
      as [pre_later [post_later [net_before_later [net_after_later
        [st_later Hseen]]]]].
    {
      rewrite Hdst_packet.
      rewrite Hfallback_slot.
      exact Hopened_dst.
    }
    {
      exact Hopen_before_delivery.
    }
    {
      exact Hmvba_in.
    }
    {
      exact Hdelivery_before_mvba.
    }
    {
      intros opened Hopened_by_time.
      eapply mcp_liveness_conductor_honest_openings_scheduled.
      {
        exact Henv.
      }
      {
        exact Hhonest_packet_dst.
      }
      {
        exact Hopened_by_time.
      }
    }
    {
      lia.
    }
    {
      rewrite Hdst_packet.
      rewrite Hfallback_slot.
      exact Hno_completed.
    }
    {
      rewrite Hdst_packet.
      rewrite Hfallback_slot.
      exact Hno_skipped.
    }
    exists pre_later, post_later, net_before_later, net_after_later,
      st_later.
    destruct Hseen as [Hsplit [Hprefix [Hstep [Hsuffix [Hstate Hseen]]]]].
    split.
    {
      exact Hsplit.
    }
    split.
    {
      exact Hprefix.
    }
    split.
    {
      exact Hstep.
    }
    split.
    {
      exact Hsuffix.
    }
    split.
    {
      rewrite <- Hdst_packet.
      exact Hstate.
    }
    {
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_honest_fallback_vote_seen_at_fixed_receiver_mvba_timer
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (sender dst : Validator) (s : SlotT)
      (ev_mvba_timer : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In dst validators ->
    In ev_mvba_timer tr ->
    @event_timer McpTimedParamsT dst (MTimerMvba s) ev_mvba_timer ->
    slot_deadline s + 2 * phase_gap <= te_time ev_mvba_timer ->
    exists ev_fallback_timer
      (sender_st_before : McpLocalStateT)
      (slot_state_after_vote : McpSlotStateT)
      (sent_vote : list (Validator * McpMessageT)),
      In ev_fallback_timer tr /\
      @event_timer McpTimedParamsT
        sender (MTimerFallback s) ev_fallback_timer /\
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        sender (local_clock sender (te_time ev_fallback_timer)) s
        (get_slot_state s sender_st_before) =
        (slot_state_after_vote, sent_vote) /\
      forall fallback_vote sent_chunks,
        @fallback_vote_and_messages_for
          Validator Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          sign_fallback_entry sign_fallback_slot
          sender s slot_state_after_vote =
          (fallback_vote, sent_chunks) ->
        @active_participating
          Validator Payload Root Chunk MerkleProof Share Sig _
          s sender_st_before = true ->
        mss_path_vote slot_state_after_vote = PathVoteNone ->
        vote_quorum_reached validators (mss_votes slot_state_after_vote) =
          true ->
        ~ mcp_slot_completed_by_time
            tr (te_time ev_mvba_timer) dst (slot_number s) ->
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_mvba_timer) dst (slot_number s) ->
        exists pre_later post_later net_before_later net_after_later st_later,
          tr = pre_later ++ ev_mvba_timer :: post_later /\
          @timed_step_star
            McpTimedParamsT (@timed_init_network McpTimedParamsT)
            net_before_later pre_later /\
          @timed_step McpTimedParamsT
            net_before_later net_after_later ev_mvba_timer /\
          @timed_step_star
            McpTimedParamsT net_after_later net post_later /\
          tn_state net_before_later dst = McpHonestState st_later /\
          fallback_vote_seen fallback_vote
            (mss_fallback_votes
               (get_slot_state (fallback_vote_slot fallback_vote) st_later)) =
          true.
  Proof using Type.
    intros Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in
      Hmvba_in _Hmvba_timer_event Hmvba_lower.
    destruct
      (mcp_liveness_open_fallback_timer_fallback_vote_observed
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=sender) (dst:=dst) (s:=s)
         Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in)
      as [ev_open_sender [ev_fallback_timer [sender_st_before
        [slot_state_after_vote [sent_vote Hfallback_timer]]]]].
    destruct Hfallback_timer as [_Hopen_sender_in Hfallback_timer].
    destruct Hfallback_timer as [_Hinput_sender Hfallback_timer].
    destruct Hfallback_timer as [_Hopened_sender Hfallback_timer].
    destruct Hfallback_timer as [Hfallback_in Hfallback_timer].
    destruct Hfallback_timer as [Hfallback_timer_event Hfallback_timer].
    destruct Hfallback_timer as [Hfallback_lower Hfallback_timer].
    destruct Hfallback_timer as [_Hfallback_local Hfallback_timer].
    destruct Hfallback_timer as [Hfallback_upper Hfallback_timer].
    destruct Hfallback_timer as [Hvote_step Hobserved].
    destruct
      (mcp_liveness_conductor_open_before_vote_time
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=dst)
         Hexec Henv Hin Helig Hhonest_dst)
      as [ev_open_dst [Hopen_dst_in [_Hinput_dst
        [Hopened_dst Hopen_dst_before_vote]]]].
    assert
      (Hopen_dst_before_fallback :
        te_time ev_open_dst <= te_time ev_fallback_timer).
    {
      apply Hopen_dst_before_vote.
      transitivity (slot_deadline s + phase_gap).
      {
        lia.
      }
      {
        exact Hfallback_lower.
      }
    }
    exists ev_fallback_timer, sender_st_before, slot_state_after_vote,
      sent_vote.
    split; [ exact Hfallback_in | ].
    split; [ exact Hfallback_timer_event | ].
    split; [ exact Hvote_step | ].
    intros fallback_vote sent_chunks Hfallback_vote Hactive_sender Hpath
      Hquorum Hno_completed Hno_skipped.
    destruct
      (Hobserved fallback_vote sent_chunks Hfallback_vote Hactive_sender
         Hpath Hquorum)
      as [p [deliver_ev [deliver_outputs [deliver_new_packets
        [receiver_st_before [receiver_st_after [sent [next_id
          [next_id' Hpacket]]]]]]]]].
    destruct Hpacket as [Hsent Hpacket].
    destruct Hpacket as [Hin_event Hpacket].
    destruct Hpacket as [Hsender Hpacket].
    destruct Hpacket as [Hsrc Hpacket].
    destruct Hpacket as [Hdst_packet Hpacket].
    destruct Hpacket as [Hbody Hpacket].
    destruct Hpacket as [Hsent_at Hpacket].
    destruct Hpacket as [Hdelivery_in Hpacket].
    destruct Hpacket as [Hdelivery_time Hpacket].
    destruct Hpacket as [Hdelivery_kind Hpacket].
    destruct Hpacket as [_Hhandler Hpacket].
    destruct Hpacket as [_Htag _Hseen_if_active].
    assert (Hfallback_slot : fallback_vote_slot fallback_vote = s).
    {
      unfold fallback_vote_and_messages_for in Hfallback_vote.
      destruct
        (fallback_evidence_and_messages_for_proposers
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sender s
           slot_state_after_vote (slot_proposers s))
        as [evidence messages].
      inversion Hfallback_vote; subst; clear Hfallback_vote.
      reflexivity.
    }
    assert (Hvoter : fallback_vote_voter fallback_vote = sender).
    {
      unfold fallback_vote_and_messages_for in Hfallback_vote.
      destruct
        (fallback_evidence_and_messages_for_proposers
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sender s
           slot_state_after_vote (slot_proposers s))
        as [evidence messages].
      inversion Hfallback_vote; subst; clear Hfallback_vote.
      reflexivity.
    }
    assert
      (Hmember :
        validator_member validators (fallback_vote_voter fallback_vote) =
        true).
    {
      rewrite Hvoter.
      unfold validator_member.
      apply existsb_exists.
      exists sender.
      split.
      {
        apply validators_all.
      }
      {
        apply decidable.bool_decide_eq_true_2.
        reflexivity.
      }
    }
    assert
      (Hvalid :
        valid_fallback_vote
          (fallback_vote_voter fallback_vote) fallback_vote = true).
    {
      assert
        (Hfallback_for :
          @fallback_vote_for
            Validator Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators fallback_reencoded_chunk
            fallback_reencoded_merkle_proof fallback_decoded_root
            sign_fallback_entry sign_fallback_slot
            sender s slot_state_after_vote = fallback_vote).
      {
        unfold fallback_vote_for.
        rewrite Hfallback_vote.
        reflexivity.
      }
      rewrite Hvoter.
      rewrite <- Hfallback_for.
      exact
        (mcp_liveness_honest_fallback_votes_verify
           Henv (v:=sender) s slot_state_after_vote Hhonest_sender).
    }
    assert
      (Hhonest_packet_dst :
        @honest_node Validator node_is_honest (tp_dst p)).
    {
      rewrite Hdst_packet.
      exact Hhonest_dst.
    }
    assert (Hsend_before_delivery : tp_sent_at p < te_time deliver_ev).
    {
      eapply mcp_liveness_delivery_event_after_packet_sent.
      {
        exact Hexec.
      }
      {
        exact Hdelivery_in.
      }
      {
        exact Hdelivery_kind.
      }
    }
    assert (Hopen_before_delivery : te_time ev_open_dst < te_time deliver_ev).
    {
      rewrite Hsent_at in Hsend_before_delivery.
      lia.
    }
    assert
      (Hdelivery_before_mvba : te_time deliver_ev < te_time ev_mvba_timer).
    {
      eapply mcp_liveness_fallback_delivery_before_mvba_timer_time.
      {
        exact Henv.
      }
      {
        exact Hin.
      }
      {
        exact Helig.
      }
      {
        exact Hfallback_lower.
      }
      {
        exact Hfallback_upper.
      }
      {
        exact Hdelivery_time.
      }
      {
        exact Hmvba_lower.
      }
    }
    destruct
      (mcp_liveness_delivered_fallback_vote_seen_by_later_event_from_open_unresolved
         (tr:=tr) (net:=net) (p:=p) (outputs:=deliver_outputs)
         (new_packets:=deliver_new_packets) (vote:=fallback_vote)
         (bound:=te_time ev_mvba_timer)
         deliver_ev ev_open_dst ev_mvba_timer
         Hexec Hhonest_packet_dst Hdelivery_in Hdelivery_kind Hbody Hmember
         Hvalid Hopen_dst_in)
      as [pre_later [post_later [net_before_later [net_after_later
        [st_later Hseen]]]]].
    {
      rewrite Hdst_packet.
      rewrite Hfallback_slot.
      exact Hopened_dst.
    }
    {
      exact Hopen_before_delivery.
    }
    {
      exact Hmvba_in.
    }
    {
      exact Hdelivery_before_mvba.
    }
    {
      intros opened Hopened_by_time.
      eapply mcp_liveness_conductor_honest_openings_scheduled.
      {
        exact Henv.
      }
      {
        exact Hhonest_packet_dst.
      }
      {
        exact Hopened_by_time.
      }
    }
    {
      lia.
    }
    {
      rewrite Hdst_packet.
      rewrite Hfallback_slot.
      exact Hno_completed.
    }
    {
      rewrite Hdst_packet.
      rewrite Hfallback_slot.
      exact Hno_skipped.
    }
    exists pre_later, post_later, net_before_later, net_after_later,
      st_later.
    destruct Hseen as [Hsplit [Hprefix [Hstep [Hsuffix [Hstate Hseen]]]]].
    split.
    {
      exact Hsplit.
    }
    split.
    {
      exact Hprefix.
    }
    split.
    {
      exact Hstep.
    }
    split.
    {
      exact Hsuffix.
    }
    split.
    {
      rewrite <- Hdst_packet.
      exact Hstate.
    }
    {
      exact Hseen.
    }
  Qed.

  Lemma mcp_liveness_honest_fallback_vote_seen_in_receiver_mvba_state
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (sender dst : Validator) (s : SlotT)
      (ev_mvba_timer : McpEventT)
      (pre_timer post_timer : list McpEventT)
      (net_before_timer net_after_timer : McpNetworkT)
      (st_before : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In dst validators ->
    tr = pre_timer ++ ev_mvba_timer :: post_timer ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_timer pre_timer ->
    @timed_step McpTimedParamsT
      net_before_timer net_after_timer ev_mvba_timer ->
    @timed_step_star McpTimedParamsT net_after_timer net post_timer ->
    tn_state net_before_timer dst = McpHonestState st_before ->
    In ev_mvba_timer tr ->
    @event_timer McpTimedParamsT dst (MTimerMvba s) ev_mvba_timer ->
    slot_deadline s + 2 * phase_gap <= te_time ev_mvba_timer ->
    exists ev_fallback_timer
      (sender_st_before : McpLocalStateT)
      (slot_state_after_vote : McpSlotStateT)
      (sent_vote : list (Validator * McpMessageT)),
      In ev_fallback_timer tr /\
      @event_timer McpTimedParamsT
        sender (MTimerFallback s) ev_fallback_timer /\
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        sender (local_clock sender (te_time ev_fallback_timer)) s
        (get_slot_state s sender_st_before) =
        (slot_state_after_vote, sent_vote) /\
      forall fallback_vote sent_chunks,
        @fallback_vote_and_messages_for
          Validator Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          sign_fallback_entry sign_fallback_slot
          sender s slot_state_after_vote =
          (fallback_vote, sent_chunks) ->
        @active_participating
          Validator Payload Root Chunk MerkleProof Share Sig _
          s sender_st_before = true ->
        mss_path_vote slot_state_after_vote = PathVoteNone ->
        vote_quorum_reached validators (mss_votes slot_state_after_vote) =
          true ->
        ~ mcp_slot_completed_by_time
            tr (te_time ev_mvba_timer) dst (slot_number s) ->
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_mvba_timer) dst (slot_number s) ->
        fallback_vote_seen fallback_vote
          (mss_fallback_votes
             (get_slot_state (fallback_vote_slot fallback_vote)
             st_before)) = true.
  Proof using Type.
    intros Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in
      Htr_timer Hprefix_timer Hstep_timer Hsuffix_timer
      Hstate_timer Hmvba_in _Hmvba_timer_event Hmvba_lower.
    destruct
      (mcp_liveness_open_fallback_timer_fallback_vote_observed
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=sender) (dst:=dst) (s:=s)
         Hexec Henv Hin Helig Hhonest_sender Hhonest_dst Hdst_in)
      as [ev_open_sender [ev_fallback_timer [sender_st_before
        [slot_state_after_vote [sent_vote Hfallback_timer]]]]].
    destruct Hfallback_timer as [_Hopen_sender_in Hfallback_timer].
    destruct Hfallback_timer as [_Hinput_sender Hfallback_timer].
    destruct Hfallback_timer as [_Hopened_sender Hfallback_timer].
    destruct Hfallback_timer as [Hfallback_in Hfallback_timer].
    destruct Hfallback_timer as [Hfallback_timer_event Hfallback_timer].
    destruct Hfallback_timer as [Hfallback_lower Hfallback_timer].
    destruct Hfallback_timer as [_Hfallback_local Hfallback_timer].
    destruct Hfallback_timer as [Hfallback_upper Hfallback_timer].
    destruct Hfallback_timer as [Hvote_step Hobserved].
    destruct
      (mcp_liveness_conductor_open_before_vote_time
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=dst)
         Hexec Henv Hin Helig Hhonest_dst)
      as [ev_open_dst [Hopen_dst_in [_Hinput_dst
        [Hopened_dst Hopen_dst_before_vote]]]].
    assert
      (Hopen_dst_before_fallback :
        te_time ev_open_dst <= te_time ev_fallback_timer).
    {
      apply Hopen_dst_before_vote.
      transitivity (slot_deadline s + phase_gap).
      {
        lia.
      }
      {
        exact Hfallback_lower.
      }
    }
    exists ev_fallback_timer, sender_st_before, slot_state_after_vote,
      sent_vote.
    split; [ exact Hfallback_in | ].
    split; [ exact Hfallback_timer_event | ].
    split; [ exact Hvote_step | ].
    intros fallback_vote sent_chunks Hfallback_vote Hactive_sender Hpath
      Hquorum Hno_completed Hno_skipped.
    destruct
      (Hobserved fallback_vote sent_chunks Hfallback_vote Hactive_sender
         Hpath Hquorum)
      as [p [deliver_ev [deliver_outputs [deliver_new_packets
        [_receiver_st_before [_receiver_st_after [_sent [_next_id
          [_next_id' Hpacket]]]]]]]]].
    destruct Hpacket as [_Hsent Hpacket].
    destruct Hpacket as [_Hin_event Hpacket].
    destruct Hpacket as [_Hsender Hpacket].
    destruct Hpacket as [_Hsrc Hpacket].
    destruct Hpacket as [Hdst_packet Hpacket].
    destruct Hpacket as [Hbody Hpacket].
    destruct Hpacket as [Hsent_at Hpacket].
    destruct Hpacket as [Hdelivery_in Hpacket].
    destruct Hpacket as [Hdelivery_time Hpacket].
    destruct Hpacket as [Hdelivery_kind _Hpacket_rest].
    assert (Hfallback_slot : fallback_vote_slot fallback_vote = s).
    {
      unfold fallback_vote_and_messages_for in Hfallback_vote.
      destruct
        (fallback_evidence_and_messages_for_proposers
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sender s
           slot_state_after_vote (slot_proposers s))
        as [evidence messages].
      inversion Hfallback_vote; subst; clear Hfallback_vote.
      reflexivity.
    }
    assert (Hvoter : fallback_vote_voter fallback_vote = sender).
    {
      unfold fallback_vote_and_messages_for in Hfallback_vote.
      destruct
        (fallback_evidence_and_messages_for_proposers
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sender s
           slot_state_after_vote (slot_proposers s))
        as [evidence messages].
      inversion Hfallback_vote; subst; clear Hfallback_vote.
      reflexivity.
    }
    assert
      (Hmember :
        validator_member validators (fallback_vote_voter fallback_vote) =
        true).
    {
      rewrite Hvoter.
      unfold validator_member.
      apply existsb_exists.
      exists sender.
      split.
      {
        apply validators_all.
      }
      {
        apply decidable.bool_decide_eq_true_2.
        reflexivity.
      }
    }
    assert
      (Hvalid :
        valid_fallback_vote
          (fallback_vote_voter fallback_vote) fallback_vote = true).
    {
      assert
        (Hfallback_for :
          @fallback_vote_for
            Validator Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators fallback_reencoded_chunk
            fallback_reencoded_merkle_proof fallback_decoded_root
            sign_fallback_entry sign_fallback_slot
            sender s slot_state_after_vote = fallback_vote).
      {
        unfold fallback_vote_for.
        rewrite Hfallback_vote.
        reflexivity.
      }
      rewrite Hvoter.
      rewrite <- Hfallback_for.
      exact
        (mcp_liveness_honest_fallback_votes_verify
           Henv (v:=sender) s slot_state_after_vote Hhonest_sender).
    }
    assert (Hsend_before_delivery : tp_sent_at p < te_time deliver_ev).
    {
      eapply mcp_liveness_delivery_event_after_packet_sent.
      {
        exact Hexec.
      }
      {
        exact Hdelivery_in.
      }
      {
        exact Hdelivery_kind.
      }
    }
    assert (Hopen_before_delivery : te_time ev_open_dst < te_time deliver_ev).
    {
      rewrite Hsent_at in Hsend_before_delivery.
      lia.
    }
    assert
      (Hdelivery_before_mvba : te_time deliver_ev < te_time ev_mvba_timer).
    {
      eapply mcp_liveness_fallback_delivery_before_mvba_timer_time.
      {
        exact Henv.
      }
      {
        exact Hin.
      }
      {
        exact Helig.
      }
      {
        exact Hfallback_lower.
      }
      {
        exact Hfallback_upper.
      }
      {
        exact Hdelivery_time.
      }
      {
        exact Hmvba_lower.
      }
    }
    assert
      (Hhonest_packet_dst :
        @honest_node Validator node_is_honest (tp_dst p)).
    {
      rewrite Hdst_packet.
      exact Hhonest_dst.
    }
    eapply
      (@mcp_liveness_delivered_fallback_vote_seen_in_later_state_from_open_unresolved
         tr net p deliver_outputs deliver_new_packets
         deliver_ev ev_open_dst ev_mvba_timer fallback_vote
         (te_time ev_mvba_timer)
         pre_timer post_timer
         net_before_timer net_after_timer st_before).
    {
      exact Hexec.
    }
    {
      exact Hhonest_packet_dst.
    }
    {
      exact Htr_timer.
    }
    {
      exact Hprefix_timer.
    }
    {
      exact Hstep_timer.
    }
    {
      exact Hsuffix_timer.
    }
    {
      rewrite Hdst_packet.
      exact Hstate_timer.
    }
    {
      exact Hdelivery_in.
    }
    {
      exact Hdelivery_kind.
    }
    {
      exact Hbody.
    }
    {
      exact Hmember.
    }
    {
      exact Hvalid.
    }
    {
      exact Hopen_dst_in.
    }
    {
      rewrite Hfallback_slot.
      rewrite Hdst_packet.
      exact Hopened_dst.
    }
    {
      exact Hopen_before_delivery.
    }
    {
      exact Hdelivery_before_mvba.
    }
    {
      intros opened Hopened_by_time.
      eapply mcp_liveness_conductor_honest_openings_scheduled.
      {
        exact Henv.
      }
      {
        exact Hhonest_packet_dst.
      }
      {
        exact Hopened_by_time.
      }
    }
    {
      lia.
    }
    {
      rewrite Hfallback_slot.
      rewrite Hdst_packet.
      exact Hno_completed.
    }
    {
      rewrite Hfallback_slot.
      rewrite Hdst_packet.
      exact Hno_skipped.
    }
  Qed.

  Lemma mcp_liveness_watched_slot_not_skipped_after_open
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) (t : nat) :
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    ~ mcp_slot_skipped_by_time tr t v (slot_number s).
  Proof.
    intros Henv Hin Helig Hhonest Hskipped.
    destruct
      (mcp_liveness_conductor_opens_watched_slots
         Henv (s:=s) (v:=v) Hin Helig Hhonest)
      as [ev_open [Hopen_in [_Hinput [Hopened _Hopen_time]]]].
    apply
      (mcp_liveness_conductor_no_honest_open_skip_conflict
         Henv
         (v_open:=v) (v_skip:=v)
         (t_open:=te_time ev_open) (t_skip:=t)
         (slot_no:=slot_number s)).
    {
      exact Hhonest.
    }
    {
      exact Hhonest.
    }
    {
      exists s.
      split.
      {
        reflexivity.
      }
      exists ev_open.
      split.
      {
        exact Hopen_in.
      }
      split.
      {
        lia.
      }
      {
        exact Hopened.
      }
    }
    {
      exact Hskipped.
    }
  Qed.

  Lemma mcp_liveness_slot_number_completed_in
      (slot_no : nat) (completed : list nat) :
    slot_number_completed slot_no completed = true ->
    In slot_no completed.
  Proof.
    unfold slot_number_completed.
    intros Hcompleted.
    apply List.existsb_exists in Hcompleted.
    destruct Hcompleted as [candidate [Hin Hcandidate]].
    apply decidable.bool_decide_eq_true_1 in Hcandidate.
    subst candidate.
    exact Hin.
  Qed.

  Lemma mcp_liveness_slot_number_skipped_in
      (slot_no : nat) (skipped : list nat) :
    slot_number_skipped slot_no skipped = true ->
    In slot_no skipped.
  Proof.
    unfold slot_number_skipped.
    intros Hskipped.
    apply List.existsb_exists in Hskipped.
    destruct Hskipped as [candidate [Hin Hcandidate]].
    apply decidable.bool_decide_eq_true_1 in Hcandidate.
    subst candidate.
    exact Hin.
  Qed.

  Lemma mcp_liveness_slot_number_resolved_in
      (slot_no : nat) (completed skipped : list nat) :
    slot_number_resolved slot_no completed skipped = true ->
    In slot_no (completed ++ skipped).
  Proof.
    unfold slot_number_resolved.
    intros Hresolved.
    apply Bool.orb_true_iff in Hresolved.
    apply List.in_app_iff.
    destruct Hresolved as [Hcompleted | Hskipped].
    {
      left.
      eapply mcp_liveness_slot_number_completed_in.
      exact Hcompleted.
    }
    {
      right.
      eapply mcp_liveness_slot_number_skipped_in.
      exact Hskipped.
    }
  Qed.

  Lemma mcp_liveness_resolved_prefix_length_bound
      (next_slot target_slot : nat)
      (completed skipped : list nat) :
    (forall slot_no,
      next_slot <= slot_no ->
      slot_no < target_slot ->
      slot_number_resolved slot_no completed skipped = true) ->
    target_slot <= next_slot + length (completed ++ skipped).
  Proof.
    intros Hprefix.
    destruct (PeanoNat.Nat.leb target_slot next_slot) eqn:Hle_bool.
    {
      apply PeanoNat.Nat.leb_le in Hle_bool.
      lia.
    }
    apply PeanoNat.Nat.leb_gt in Hle_bool.
    assert
      (Hincl :
        List.incl
          (seq next_slot (target_slot - next_slot))
          (completed ++ skipped)).
    {
      intros slot_no Hin_seq.
      apply List.in_seq in Hin_seq.
      eapply mcp_liveness_slot_number_resolved_in.
      apply Hprefix; lia.
    }
    pose proof
      (@List.NoDup_incl_length
         nat
         (seq next_slot (target_slot - next_slot))
         (completed ++ skipped)
         (List.seq_NoDup (target_slot - next_slot) next_slot)
         Hincl) as Hlength.
    rewrite List.seq_length in Hlength.
    lia.
  Qed.

  Lemma mcp_liveness_resolved_prefix_cons_length_bound
      (next_slot target_slot : nat)
      (completed skipped : list nat) :
    (forall slot_no,
      next_slot <= slot_no ->
      slot_no < target_slot ->
      slot_number_resolved slot_no (target_slot :: completed) skipped = true) ->
    target_slot <
      next_slot + (length (target_slot :: completed) + length skipped).
  Proof.
    intros Hprefix.
    assert
      (Htail_prefix :
        forall slot_no,
          next_slot <= slot_no ->
          slot_no < target_slot ->
          slot_number_resolved slot_no completed skipped = true).
    {
      intros slot_no Hslot_ge Hslot_lt.
      specialize (Hprefix slot_no Hslot_ge Hslot_lt).
      unfold slot_number_resolved in Hprefix |- *.
      apply Bool.orb_true_iff in Hprefix.
      apply Bool.orb_true_iff.
      destruct Hprefix as [Hcompleted | Hskipped].
      {
        left.
        unfold slot_number_completed in Hcompleted |- *.
        simpl in Hcompleted.
        apply Bool.orb_true_iff in Hcompleted.
        destruct Hcompleted as [Hhead | Htail].
        {
          apply decidable.bool_decide_eq_true_1 in Hhead.
          lia.
        }
        {
          exact Htail.
        }
      }
      {
        right.
        exact Hskipped.
      }
    }
    pose proof
      (@mcp_liveness_resolved_prefix_length_bound
         next_slot target_slot completed skipped Htail_prefix) as Hlength.
    rewrite List.app_length in Hlength.
    simpl.
    lia.
  Qed.

  Lemma mcp_liveness_flush_completed_log_from_contains_resolved_vector
      (fuel next_slot target_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLog Validator Payload)
      (pv : ProposalVectorT) :
    next_slot <= target_slot ->
    target_slot < next_slot + fuel ->
    slot_number (pv_slot pv) = target_slot ->
    finalized_vector_for_slot target_slot finalized = Some pv ->
    slot_number_completed target_slot completed = true ->
    slot_number_skipped target_slot skipped = false ->
    (forall slot_no,
      next_slot <= slot_no ->
      slot_no < target_slot ->
      slot_number_resolved slot_no completed skipped = true) ->
    log_contains_vector pv
      (flush_completed_log_from
         fuel next_slot completed skipped finalized log).
  Proof.
    revert next_slot log.
    induction fuel as [|fuel IH]; intros next_slot log Hle Hfuel
      Hpv_slot Hfound Hcompleted Hnot_skipped Hprefix; simpl in *.
    {
      lia.
    }
    destruct (PeanoNat.Nat.eq_dec next_slot target_slot) as [Heq|Hneq].
    {
      subst target_slot.
      subst next_slot.
      unfold slot_number_resolved.
      rewrite Hcompleted.
      simpl.
      rewrite Hnot_skipped.
      rewrite Hfound.
      apply mcp_liveness_flush_completed_log_from_preserves_contains.
      apply mcp_liveness_log_contains_vector_app_singleton.
    }
    {
      assert (Hlt_next : next_slot < target_slot) by lia.
      assert
        (Hresolved :
          slot_number_resolved next_slot completed skipped = true).
      {
        apply Hprefix; lia.
      }
      rewrite Hresolved.
      destruct (slot_number_skipped next_slot skipped);
        [|destruct (finalized_vector_for_slot next_slot finalized)];
        eapply IH;
        try exact Hpv_slot;
        try exact Hfound;
        try exact Hcompleted;
        try exact Hnot_skipped;
        try lia.
      all: intros slot_no Hslot_ge Hslot_lt; apply Hprefix; lia.
    }
  Qed.

  Lemma mcp_emit_commit_outputs_resolved_log_contains
      (s : SlotT) (mb : MetaBlockT)
      (st st' : McpLocalStateT) (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      recover_proposals s mb st = (outs, st') ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    S (last_log_slot_number (mls_log st)) <= slot_number s ->
    slot_number s <
      S (last_log_slot_number (mls_log st)) +
      (length (slot_number s :: mls_completed_slots st) +
       length (mls_skipped_slots st)) ->
    slot_number_skipped (slot_number s) (mls_skipped_slots st) = false ->
    (forall slot_no,
      S (last_log_slot_number (mls_log st)) <= slot_no ->
      slot_no < slot_number s ->
      slot_number_resolved slot_no
        (slot_number s :: mls_completed_slots st)
        (mls_skipped_slots st) = true) ->
    exists pv log,
      pv = recover_proposals s (metablock_entries mb) /\
      In (MOutputFinalized pv) outs /\
      In (MOutputLog log) outs /\
      log_contains_vector pv log.
  Proof.
    intros Hemit Hpv_slot Hnext Hfuel Hnot_skipped Hprefix.
    unfold emit_commit_outputs in Hemit.
    inversion Hemit; subst; clear Hemit.
    exists (recover_proposals s (metablock_entries mb)).
    exists
      (flush_completed_log
         (slot_number s :: mls_completed_slots st)
         (mls_skipped_slots st)
         (recover_proposals s (metablock_entries mb) ::
          mls_finalized_vectors st)
         (mls_log st)).
    split.
    {
      reflexivity.
    }
    split.
    {
      simpl.
      left.
      reflexivity.
    }
    split.
    {
      simpl.
      right.
      left.
      reflexivity.
    }
    {
      unfold flush_completed_log.
      eapply mcp_liveness_flush_completed_log_from_contains_resolved_vector.
      {
        exact Hnext.
      }
      {
        exact Hfuel.
      }
      {
        rewrite Hpv_slot.
        reflexivity.
      }
      {
        simpl.
        rewrite decidable.bool_decide_eq_true_2.
        {
          reflexivity.
        }
        {
          rewrite Hpv_slot.
          reflexivity.
        }
      }
      {
        apply slot_number_completed_cons_true.
      }
      {
        exact Hnot_skipped.
      }
      {
        exact Hprefix.
      }
    }
  Qed.

  Lemma mcp_emit_commit_outputs_resolved_log_contains_from_prefix
      (s : SlotT) (mb : MetaBlockT)
      (st st' : McpLocalStateT) (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      recover_proposals s mb st = (outs, st') ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    S (last_log_slot_number (mls_log st)) <= slot_number s ->
    slot_number_skipped (slot_number s) (mls_skipped_slots st) = false ->
    (forall slot_no,
      S (last_log_slot_number (mls_log st)) <= slot_no ->
      slot_no < slot_number s ->
      slot_number_resolved slot_no
        (slot_number s :: mls_completed_slots st)
        (mls_skipped_slots st) = true) ->
    exists pv log,
      pv = recover_proposals s (metablock_entries mb) /\
      In (MOutputFinalized pv) outs /\
      In (MOutputLog log) outs /\
      log_contains_vector pv log.
  Proof.
    intros Hemit Hpv_slot Hnext Hnot_skipped Hprefix.
    eapply mcp_emit_commit_outputs_resolved_log_contains.
    {
      exact Hemit.
    }
    {
      exact Hpv_slot.
    }
    {
      exact Hnext.
    }
    {
      exact
        (@mcp_liveness_resolved_prefix_cons_length_bound
           (S (last_log_slot_number (mls_log st)))
           (slot_number s)
           (mls_completed_slots st)
           (mls_skipped_slots st)
           Hprefix).
    }
    {
      exact Hnot_skipped.
    }
    {
      exact Hprefix.
    }
  Qed.

  Theorem mcp_honest_net_handler_commit_resolved_log_contains
      (now : LocalTime) (me src : Validator)
      (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src (MMsgCommit s mb cert) st = (outs, st', sent) ->
    valid_mvba_input mb = true ->
    valid_mvba_certificate mb cert = true ->
    metablock_slot mb = s ->
    slot_finalized s st = false ->
    slot_skipped s st = false ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    S (last_log_slot_number (mls_log st)) <= slot_number s ->
    (forall slot_no,
      S (last_log_slot_number (mls_log st)) <= slot_no ->
      slot_no < slot_number s ->
      slot_number_resolved slot_no
        (slot_number s :: mls_completed_slots st)
        (mls_skipped_slots st) = true) ->
    exists pv log,
      pv = recover_proposals s (metablock_entries mb) /\
      In (MOutputFinalized pv) outs /\
      In (MOutputLog log) outs /\
      log_contains_vector pv log.
  Proof.
    intros Hhandler Hvalid Hcert Hslot Hnot_finalized Hnot_skipped
      Hpv_slot Hnext Hprefix.
    simpl in Hhandler.
    rewrite decidable.bool_decide_eq_true_2 in Hhandler.
    {
      destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals s mb st) as [commit_outs commit_st] eqn:Hemit.
      inversion Hhandler; subst; clear Hhandler.
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst; clear Hemit.
      exists (recover_proposals (metablock_slot mb) (metablock_entries mb)).
      exists
        (flush_completed_log
           (slot_number (metablock_slot mb) :: mls_completed_slots st)
           (mls_skipped_slots st)
           (recover_proposals (metablock_slot mb) (metablock_entries mb) ::
            mls_finalized_vectors st)
           (mls_log st)).
      split.
      {
        reflexivity.
      }
      split.
      {
        simpl.
        left.
        reflexivity.
      }
      split.
      {
        simpl.
        right.
        left.
        reflexivity.
      }
      {
        unfold flush_completed_log.
        eapply mcp_liveness_flush_completed_log_from_contains_resolved_vector.
        {
          exact Hnext.
        }
        {
          exact
            (@mcp_liveness_resolved_prefix_cons_length_bound
               (S (last_log_slot_number (mls_log st)))
               (slot_number (metablock_slot mb))
               (mls_completed_slots st)
               (mls_skipped_slots st)
               Hprefix).
        }
        {
          rewrite Hpv_slot.
          reflexivity.
        }
        {
          simpl.
          rewrite decidable.bool_decide_eq_true_2.
          {
            reflexivity.
          }
          {
            rewrite Hpv_slot.
            reflexivity.
          }
        }
        {
          apply slot_number_completed_cons_true.
        }
        {
          unfold slot_skipped in Hnot_skipped.
          exact Hnot_skipped.
        }
        {
          exact Hprefix.
        }
      }
    }
    {
      repeat split; assumption.
    }
  Qed.

  Theorem mcp_commit_delivery_event_resolved_vector_in_log_by_time
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator)
      (p : @timed_packet McpTimedParamsT) (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT)
      (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_dst p = v ->
    tp_body p = MMsgCommit s mb cert ->
    valid_mvba_input mb = true ->
    valid_mvba_certificate mb cert = true ->
    metablock_slot mb = s ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    exists st_before : McpLocalStateT,
      slot_finalized s st_before = false ->
      slot_skipped s st_before = false ->
      S (last_log_slot_number (mls_log st_before)) <= slot_number s ->
      (forall slot_no,
        S (last_log_slot_number (mls_log st_before)) <= slot_no ->
        slot_no < slot_number s ->
        slot_number_resolved slot_no
          (slot_number s :: mls_completed_slots st_before)
          (mls_skipped_slots st_before) = true) ->
      exists pv,
        pv = recover_proposals s (metablock_entries mb) /\
        mcp_vector_in_log_by_time tr (te_time ev) v pv.
  Proof using Type.
    intros Hexec Hhonest Hlog_wf_property Hin Hdeliver Hdst Hbody Hvalid
      Hcert Hslot Hpv_slot.
    assert
      (Hhonest_dst :
        @honest_node Validator node_is_honest (tp_dst p)).
    {
      rewrite Hdst.
      exact Hhonest.
    }
    destruct
      (@mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         tr net p outputs new_packets ev
         Hexec Hhonest_dst Hin Hdeliver)
      as [pre Hbridge].
    destruct Hbridge as [post Hbridge].
    destruct Hbridge as [net_before Hbridge].
    destruct Hbridge as [net_after Hbridge].
    destruct Hbridge as [st_before Hbridge].
    destruct Hbridge as [st_after Hbridge].
    destruct Hbridge as [sent Hbridge].
    destruct Hbridge as [next_id Hbridge].
    destruct Hbridge as [next_id' Hbridge].
    destruct Hbridge as
      [_Htr [_Hprefix [_Hstep [_Hsuffix
        [_Hstate_before [_Hstate_after [Hhandler _Htag]]]]]]].
    exists st_before.
    intros Hnot_finalized Hnot_skipped Hnext Hprefix.
    rewrite Hbody in Hhandler.
    destruct
      (@mcp_honest_net_handler_commit_resolved_log_contains
         (local_clock (tp_dst p) (te_time ev))
         (tp_dst p) (tp_src p) s mb cert
         st_before st_after outputs sent
         Hhandler Hvalid Hcert Hslot Hnot_finalized Hnot_skipped
         Hpv_slot Hnext Hprefix)
      as [pv [log [Hpv [Hfinalized [Hlog_output Hcontains]]]]].
    exists pv.
    split.
    {
      exact Hpv.
    }
    {
      destruct ev as [event_time event_kind].
      simpl in Hdeliver |- *.
      subst event_kind.
      assert
        (Hlog_by_time :
          mcp_log_output_by_time tr event_time v log).
      {
        unfold mcp_log_output_by_time.
        exists
          {|
            te_time := event_time;
            te_kind :=
              @TimedEventDeliver McpTimedParamsT
                p outputs new_packets;
          |}.
        split.
        {
          exact Hin.
        }
        split.
        {
          constructor.
        }
        {
          unfold mcp_event_outputs.
          simpl.
          split.
          {
            exact Hdst.
          }
          {
            exact Hlog_output.
          }
        }
      }
      unfold mcp_vector_in_log_by_time.
      exists log.
      split.
      {
        exact Hlog_by_time.
      }
      split.
      {
        exact
          (Hlog_wf_property v event_time log Hhonest Hlog_by_time).
      }
      {
        exact Hcontains.
      }
    }
  Qed.

  Theorem mcp_honest_input_handler_mvba_decision_resolved_log_contains
      (v : Validator) (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input
      valid_mvba_certificate
      v (MInputMvbaDecision s mb cert) st =
      (outs, st', sent) ->
    valid_mvba_input mb = true ->
    valid_mvba_certificate mb cert = true ->
    metablock_slot mb = s ->
    active_participating s st = true ->
    mss_mvba_invoked (get_slot_state s st) = true ->
    slot_finalized s st = false ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    S (last_log_slot_number (mls_log st)) <= slot_number s ->
    slot_number s <
      S (last_log_slot_number (mls_log st)) +
      (length (slot_number s :: mls_completed_slots st) +
       length (mls_skipped_slots st)) ->
    slot_number_skipped (slot_number s) (mls_skipped_slots st) = false ->
    (forall slot_no,
      S (last_log_slot_number (mls_log st)) <= slot_no ->
      slot_no < slot_number s ->
      slot_number_resolved slot_no
        (slot_number s :: mls_completed_slots st)
        (mls_skipped_slots st) = true) ->
    exists pv log,
      pv = recover_proposals s (metablock_entries mb) /\
      In (MOutputLog log) outs /\
      log_contains_vector pv log.
  Proof.
    intros Hhandler Hvalid Hcert Hslot Hactive Hmvba_invoked
      Hnot_finalized Hpv_slot Hnext Hfuel Hnot_skipped Hprefix.
    simpl in Hhandler.
    rewrite decidable.bool_decide_eq_true_2 in Hhandler.
    {
      destruct
        (@emit_commit_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           recover_proposals s mb st) as [commit_outs commit_st] eqn:Hemit.
      inversion Hhandler; subst; clear Hhandler.
      unfold emit_commit_outputs in Hemit.
      inversion Hemit; subst; clear Hemit.
      set (pv :=
        recover_proposals (metablock_slot mb) (metablock_entries mb)).
      exists pv.
      exists
        (flush_completed_log
           (slot_number (metablock_slot mb) :: mls_completed_slots st)
           (mls_skipped_slots st)
           (pv :: mls_finalized_vectors st)
           (mls_log st)).
      split.
      {
        subst pv.
        reflexivity.
      }
      split.
      {
        simpl.
        right.
        left.
        reflexivity.
      }
      {
        subst pv.
        unfold flush_completed_log.
        eapply mcp_liveness_flush_completed_log_from_contains_resolved_vector.
        {
          exact Hnext.
        }
        {
          exact Hfuel.
        }
        {
          rewrite Hpv_slot.
          reflexivity.
        }
        {
          simpl.
          rewrite decidable.bool_decide_eq_true_2.
          {
            reflexivity.
          }
          {
            rewrite Hpv_slot.
            reflexivity.
          }
        }
        {
          apply slot_number_completed_cons_true.
        }
        {
          exact Hnot_skipped.
        }
        {
          exact Hprefix.
        }
      }
    }
    {
      repeat split; assumption.
    }
  Qed.

  Theorem mcp_honest_input_handler_mvba_decision_resolved_log_contains_from_prefix
      (v : Validator) (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input
      valid_mvba_certificate
      v (MInputMvbaDecision s mb cert) st =
      (outs, st', sent) ->
    valid_mvba_input mb = true ->
    valid_mvba_certificate mb cert = true ->
    metablock_slot mb = s ->
    active_participating s st = true ->
    mss_mvba_invoked (get_slot_state s st) = true ->
    slot_finalized s st = false ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    S (last_log_slot_number (mls_log st)) <= slot_number s ->
    slot_number_skipped (slot_number s) (mls_skipped_slots st) = false ->
    (forall slot_no,
      S (last_log_slot_number (mls_log st)) <= slot_no ->
      slot_no < slot_number s ->
      slot_number_resolved slot_no
        (slot_number s :: mls_completed_slots st)
        (mls_skipped_slots st) = true) ->
    exists pv log,
      pv = recover_proposals s (metablock_entries mb) /\
      In (MOutputLog log) outs /\
      log_contains_vector pv log.
  Proof.
    intros Hhandler Hvalid Hcert Hslot Hactive Hmvba_invoked
      Hnot_finalized Hpv_slot Hnext Hnot_skipped Hprefix.
    eapply mcp_honest_input_handler_mvba_decision_resolved_log_contains.
    {
      exact Hhandler.
    }
    {
      exact Hvalid.
    }
    {
      exact Hcert.
    }
    {
      exact Hslot.
    }
    {
      exact Hactive.
    }
    {
      exact Hmvba_invoked.
    }
    {
      exact Hnot_finalized.
    }
    {
      exact Hpv_slot.
    }
    {
      exact Hnext.
    }
    {
      exact
        (@mcp_liveness_resolved_prefix_cons_length_bound
           (S (last_log_slot_number (mls_log st)))
           (slot_number s)
           (mls_completed_slots st)
           (mls_skipped_slots st)
           Hprefix).
    }
    {
      exact Hnot_skipped.
    }
    {
      exact Hprefix.
    }
  Qed.

  Lemma mcp_honest_input_handler_open_log_output
      (v : Validator) (opened : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input
      valid_mvba_certificate
      v (MInputOpenSlot opened) st =
      (outs, st', sent) ->
    In (MOutputOpened opened) outs ->
    In (MOutputLog (mls_log st')) outs.
  Proof using Type.
    intros Hhandler Hopened_output.
    simpl in Hhandler.
    destruct (slot_opened opened st || slot_resolved opened st)
      eqn:Hguard.
    {
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hopened_output.
      contradiction.
    }
    inversion Hhandler; subst; clear Hhandler.
    simpl.
    right.
    left.
    reflexivity.
  Qed.

  Theorem mcp_honest_input_handler_open_resolved_log_contains
      (v : Validator) (opened : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (log : McpLog Validator Payload)
      (target_slot : nat) (pv : ProposalVectorT) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals valid_mvba_input
      valid_mvba_certificate
      v (MInputOpenSlot opened) st =
      (outs, st', sent) ->
    In (MOutputLog log) outs ->
    S (last_log_slot_number (mls_log st)) <= target_slot ->
    target_slot <
      S (last_log_slot_number (mls_log st)) +
      (length (mls_completed_slots st') +
       length (mls_skipped_slots st')) ->
    slot_number (pv_slot pv) = target_slot ->
    finalized_vector_for_slot
      target_slot (mls_finalized_vectors st') = Some pv ->
    slot_number_completed
      target_slot (mls_completed_slots st') = true ->
    slot_number_skipped
      target_slot (mls_skipped_slots st') = false ->
    (forall slot_no,
      S (last_log_slot_number (mls_log st)) <= slot_no ->
      slot_no < target_slot ->
      slot_number_resolved slot_no
        (mls_completed_slots st') (mls_skipped_slots st') = true) ->
    log_contains_vector pv log.
  Proof.
    intros Hhandler Hlog_output Hnext Hfuel Hpv_slot Hfound Hcompleted
      Hnot_skipped Hprefix.
    simpl in Hhandler.
    destruct (slot_opened opened st || slot_resolved opened st)
      eqn:Hguard.
    {
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hlog_output.
      contradiction.
    }
    inversion Hhandler; subst; clear Hhandler.
    simpl in Hlog_output.
    destruct Hlog_output as [Hopened_output | [Hlog_output | []]].
    {
      discriminate.
    }
    inversion Hlog_output; subst log; clear Hlog_output.
    unfold open_slot_and_skip_lower in *.
    unfold mark_skipped_many in *.
    simpl in *.
    repeat rewrite add_open_slot_preserves_log in *.
    unfold flush_completed_log.
    eapply mcp_liveness_flush_completed_log_from_contains_resolved_vector.
    {
      exact Hnext.
    }
    {
      exact Hfuel.
    }
    {
      reflexivity.
    }
    {
      exact Hfound.
    }
    {
      exact Hcompleted.
    }
    {
      exact Hnot_skipped.
    }
    {
      exact Hprefix.
    }
  Qed.

  Theorem mcp_open_slot_input_event_resolved_vector_in_log_by_time
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (opened : SlotT) (ev : McpEventT)
      (target_slot : nat) (pv : ProposalVectorT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    In ev tr ->
    mcp_open_slot_input_event v opened ev ->
    mcp_event_outputs v (MOutputOpened opened) ev ->
    exists (st_before st_after : McpLocalStateT),
      S (last_log_slot_number (mls_log st_before)) <= target_slot ->
      target_slot <
        S (last_log_slot_number (mls_log st_before)) +
        (length (mls_completed_slots st_after) +
         length (mls_skipped_slots st_after)) ->
      slot_number (pv_slot pv) = target_slot ->
      finalized_vector_for_slot
        target_slot (mls_finalized_vectors st_after) = Some pv ->
      slot_number_completed
        target_slot (mls_completed_slots st_after) = true ->
      slot_number_skipped
        target_slot (mls_skipped_slots st_after) = false ->
      (forall slot_no,
        S (last_log_slot_number (mls_log st_before)) <= slot_no ->
        slot_no < target_slot ->
        slot_number_resolved slot_no
          (mls_completed_slots st_after)
          (mls_skipped_slots st_after) = true) ->
      mcp_vector_in_log_by_time tr (te_time ev) v pv.
  Proof using Type.
    intros Hexec Hhonest Hlog_wf_property Hin Hinput Hopened.
    destruct
      (mcp_honest_input_event_runs_honest_handler
         (tr:=tr) (net:=net) (v:=v)
         (MInputOpenSlot opened) ev Hexec Hhonest Hin Hinput)
      as [st_before [outputs [st_after [sent
        [new_packets [timer_commands [Hkind Hhandler]]]]]]].
    exists st_before, st_after.
    intros Hnext Hfuel Hpv_slot Hfound Hcompleted Hnot_skipped Hprefix.
    unfold mcp_event_outputs in Hopened.
    destruct ev as [event_time event_kind].
    simpl in Hkind, Hopened |- *.
    subst event_kind.
    simpl in Hopened.
    destruct Hopened as [_ Hopened_output].
    pose proof
      (@mcp_honest_input_handler_open_log_output
         v opened st_before st_after outputs sent
         Hhandler Hopened_output) as Hlog_output.
    pose proof
      (@mcp_honest_input_handler_open_resolved_log_contains
         v opened st_before st_after outputs sent
         (mls_log st_after) target_slot pv
         Hhandler Hlog_output Hnext Hfuel Hpv_slot Hfound Hcompleted
         Hnot_skipped Hprefix) as Hcontains.
    assert
      (Hlog_by_time :
        mcp_log_output_by_time tr event_time v (mls_log st_after)).
    {
      unfold mcp_log_output_by_time.
      exists
        {|
          te_time := event_time;
          te_kind :=
            @TimedEventInput McpTimedParamsT
              v (MInputOpenSlot opened) outputs
              new_packets timer_commands;
        |}.
      split.
      {
        exact Hin.
      }
      split.
      {
        simpl.
        lia.
      }
      {
        unfold mcp_event_outputs.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          exact Hlog_output.
        }
      }
    }
    unfold mcp_vector_in_log_by_time.
    exists (mls_log st_after).
    split.
    {
      exact Hlog_by_time.
    }
    split.
    {
      exact (Hlog_wf_property v event_time
               (mls_log st_after) Hhonest Hlog_by_time).
    }
    {
      exact Hcontains.
    }
  Qed.

  Theorem mcp_mvba_decision_input_by_time_vector_in_log_by_time_resolved
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert)
      (t : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    mcp_mvba_decision_input_by_time tr t v s mb cert ->
    valid_mvba_input mb = true ->
    valid_mvba_certificate mb cert = true ->
    metablock_slot mb = s ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    exists st_before : McpLocalStateT,
      active_participating s st_before = true ->
      mss_mvba_invoked (get_slot_state s st_before) = true ->
      slot_finalized s st_before = false ->
      S (last_log_slot_number (mls_log st_before)) <= slot_number s ->
      slot_number s <
        S (last_log_slot_number (mls_log st_before)) +
        (length (slot_number s :: mls_completed_slots st_before) +
         length (mls_skipped_slots st_before)) ->
      slot_number_skipped
        (slot_number s) (mls_skipped_slots st_before) = false ->
      (forall slot_no,
        S (last_log_slot_number (mls_log st_before)) <= slot_no ->
        slot_no < slot_number s ->
        slot_number_resolved slot_no
          (slot_number s :: mls_completed_slots st_before)
          (mls_skipped_slots st_before) = true) ->
      exists pv,
        pv = recover_proposals s (metablock_entries mb) /\
        mcp_vector_in_log_by_time tr t v pv.
  Proof.
    intros Hexec Hhonest Hlog_wf_property Hdecision Hvalid Hcert Hslot
      Hpv_slot.
    destruct Hdecision as [ev [Hin [Htime Hdecision]]].
    assert
      (Hinput :
        @event_input
          McpTimedParamsT v (MInputMvbaDecision s mb cert) ev).
    {
      unfold event_input.
      destruct ev as [ev_time ev_kind].
      simpl in Hdecision |- *.
      destruct ev_kind
        as [p outputs new_packets
           | h inp outputs new_packets timer_commands
           | h outputs new_packets timer_commands
           | h timer outputs new_packets timer_commands
           | p_drop
           |];
        simpl in Hdecision; try contradiction.
      destruct inp as [proposal | opened_slot | s' mb' cert'];
        try contradiction.
      destruct Hdecision as [Hh [Hs [Hmb Hcert_eq]]].
      subst h s' mb' cert'.
      split; reflexivity.
    }
    destruct
      (@mcp_honest_input_event_runs_honest_handler
         tr net v (MInputMvbaDecision s mb cert) ev
         Hexec Hhonest Hin Hinput)
      as [st_before [outputs [st_after [sent [new_packets
        [timer_commands [Hkind Hhandler]]]]]]].
    exists st_before.
    intros Hactive Hmvba_invoked Hnot_finalized Hnext Hfuel
      Hnot_skipped Hprefix.
    destruct
      (@mcp_honest_input_handler_mvba_decision_resolved_log_contains
         v s mb cert st_before st_after outputs sent
         Hhandler Hvalid Hcert Hslot Hactive Hmvba_invoked
         Hnot_finalized Hpv_slot Hnext Hfuel Hnot_skipped Hprefix)
      as [pv [log [Hpv [Hlog_output Hcontains]]]].
    destruct ev as [ev_time ev_kind].
    simpl in Hkind.
    assert
      (Hlog_by_time :
        mcp_log_output_by_time tr t v log).
    {
      unfold mcp_log_output_by_time.
      exists {| te_time := ev_time; te_kind := ev_kind |}.
      split.
      {
        exact Hin.
      }
      split.
      {
        exact Htime.
      }
      {
        unfold mcp_event_outputs.
        rewrite Hkind.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          exact Hlog_output.
        }
      }
    }
    pose proof
      (Hlog_wf_property v t log Hhonest Hlog_by_time)
      as Hlog_wf.
    exists pv.
    split.
    {
      exact Hpv.
    }
    {
      unfold mcp_vector_in_log_by_time.
      exists log.
      split; [ exact Hlog_by_time | ].
      split; [ exact Hlog_wf | exact Hcontains ].
    }
  Qed.

  Theorem mcp_mvba_decision_input_by_time_vector_in_log_by_time_resolved_from_prefix
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert)
      (t : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    mcp_mvba_decision_input_by_time tr t v s mb cert ->
    valid_mvba_input mb = true ->
    valid_mvba_certificate mb cert = true ->
    metablock_slot mb = s ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    exists st_before : McpLocalStateT,
      active_participating s st_before = true ->
      mss_mvba_invoked (get_slot_state s st_before) = true ->
      slot_finalized s st_before = false ->
      S (last_log_slot_number (mls_log st_before)) <= slot_number s ->
      slot_number_skipped
        (slot_number s) (mls_skipped_slots st_before) = false ->
      (forall slot_no,
        S (last_log_slot_number (mls_log st_before)) <= slot_no ->
        slot_no < slot_number s ->
        slot_number_resolved slot_no
          (slot_number s :: mls_completed_slots st_before)
          (mls_skipped_slots st_before) = true) ->
      exists pv,
        pv = recover_proposals s (metablock_entries mb) /\
        mcp_vector_in_log_by_time tr t v pv.
  Proof using Type.
    intros Hexec Hhonest Hlog_wf_property Hdecision Hvalid Hcert Hslot
      Hpv_slot.
    destruct
      (@mcp_mvba_decision_input_by_time_vector_in_log_by_time_resolved
         tr net v s mb cert t Hexec Hhonest Hlog_wf_property Hdecision
         Hvalid Hcert Hslot Hpv_slot)
      as [st_before Hbridge].
    exists st_before.
    intros Hactive Hmvba_invoked Hnot_finalized Hnext Hnot_skipped Hprefix.
    apply (Hbridge Hactive Hmvba_invoked Hnot_finalized Hnext).
    {
      exact
        (@mcp_liveness_resolved_prefix_cons_length_bound
           (S (last_log_slot_number (mls_log st_before)))
           (slot_number s)
           (mls_completed_slots st_before)
           (mls_skipped_slots st_before)
           Hprefix).
    }
    {
      exact Hnot_skipped.
    }
    {
      exact Hprefix.
    }
  Qed.

  Theorem mcp_mvba_proposed_by_time_vector_in_log_by_time_resolved
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (mb : MetaBlockT) (t : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    mcp_mvba_proposed_by_time tr t v s mb ->
    valid_mvba_input mb = true ->
    metablock_slot mb = s ->
    exists st_before : McpLocalStateT,
      active_participating s st_before = true ->
      mss_mvba_invoked (get_slot_state s st_before) = true ->
      slot_finalized s st_before = false ->
      S (last_log_slot_number (mls_log st_before)) <= slot_number s ->
      slot_number s <
        S (last_log_slot_number (mls_log st_before)) +
        (length (slot_number s :: mls_completed_slots st_before) +
         length (mls_skipped_slots st_before)) ->
      slot_number_skipped
        (slot_number s) (mls_skipped_slots st_before) = false ->
      (forall slot_no,
        S (last_log_slot_number (mls_log st_before)) <= slot_no ->
        slot_no < slot_number s ->
        slot_number_resolved slot_no
          (slot_number s :: mls_completed_slots st_before)
          (mls_skipped_slots st_before) = true) ->
      exists pv,
        pv_slot pv = s /\
        proposal_vector_wf pv /\
        mcp_vector_in_log_by_time tr (t + mvba_latency) v pv.
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hlog_wf_property Hproposed
      Hvalid Hslot.
    destruct
      (mcp_liveness_mvba_decisions
         Henv Hin Helig Hhonest Hproposed Hvalid)
      as [cert [Hcert Hdecision]].
    destruct
      (@mcp_mvba_decision_input_by_time_vector_in_log_by_time_resolved
         tr net v s mb cert (t + mvba_latency)
         Hexec Hhonest Hlog_wf_property Hdecision Hvalid Hcert Hslot
         (mcp_liveness_da_recovery_available
            Henv s (metablock_entries mb)))
      as [st_before Hlog_bridge].
    exists st_before.
    intros Hactive Hmvba_invoked Hnot_finalized Hnext Hfuel
      Hnot_skipped Hprefix.
    destruct
      (Hlog_bridge Hactive Hmvba_invoked Hnot_finalized Hnext Hfuel
         Hnot_skipped Hprefix)
      as [pv [Hpv Hlog]].
    exists pv.
    split.
    {
      rewrite Hpv.
      exact
        (mcp_liveness_da_recovery_available
           Henv s (metablock_entries mb)).
    }
    split.
    {
      rewrite Hpv.
      exact
        (mcp_liveness_da_recovery_wf Henv s (metablock_entries mb)).
    }
    {
      exact Hlog.
    }
  Qed.

  Theorem mcp_mvba_proposed_by_time_vector_in_log_by_time_resolved_from_prefix
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (mb : MetaBlockT) (t : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    mcp_mvba_proposed_by_time tr t v s mb ->
    valid_mvba_input mb = true ->
    metablock_slot mb = s ->
    exists st_before : McpLocalStateT,
      active_participating s st_before = true ->
      mss_mvba_invoked (get_slot_state s st_before) = true ->
      slot_finalized s st_before = false ->
      S (last_log_slot_number (mls_log st_before)) <= slot_number s ->
      slot_number_skipped
        (slot_number s) (mls_skipped_slots st_before) = false ->
      (forall slot_no,
        S (last_log_slot_number (mls_log st_before)) <= slot_no ->
        slot_no < slot_number s ->
        slot_number_resolved slot_no
          (slot_number s :: mls_completed_slots st_before)
          (mls_skipped_slots st_before) = true) ->
      exists pv,
        pv_slot pv = s /\
        proposal_vector_wf pv /\
        mcp_vector_in_log_by_time tr (t + mvba_latency) v pv.
  Proof using Type.
    intros Hexec Henv Hin Helig Hhonest Hlog_wf_property Hproposed
      Hvalid Hslot.
    destruct
      (mcp_liveness_mvba_decisions
         Henv Hin Helig Hhonest Hproposed Hvalid)
      as [cert [Hcert Hdecision]].
    destruct
      (@mcp_mvba_decision_input_by_time_vector_in_log_by_time_resolved_from_prefix
         tr net v s mb cert (t + mvba_latency)
         Hexec Hhonest Hlog_wf_property Hdecision Hvalid Hcert Hslot
         (mcp_liveness_da_recovery_available
            Henv s (metablock_entries mb)))
      as [st_before Hlog_bridge].
    exists st_before.
    intros Hactive Hmvba_invoked Hnot_finalized Hnext Hnot_skipped
      Hprefix.
    destruct
      (Hlog_bridge Hactive Hmvba_invoked Hnot_finalized Hnext
         Hnot_skipped Hprefix)
      as [pv [Hpv Hlog]].
    exists pv.
    split.
    {
      rewrite Hpv.
      exact
        (mcp_liveness_da_recovery_available
           Henv s (metablock_entries mb)).
    }
    split.
    {
      rewrite Hpv.
      exact
        (mcp_liveness_da_recovery_wf Henv s (metablock_entries mb)).
    }
    {
      exact Hlog.
    }
  Qed.

  Theorem mcp_mvba_timer_event_fast_vector_in_log_by_time_resolved
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT)
      (mb : MetaBlockT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    exists st_before slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       fast_metablock_from_evidence
         s (mss_evidence slot_state_after_fallback) = Some mb ->
       valid_fast_metablock mb = true ->
       exists decision_st_before : McpLocalStateT,
         metablock_slot mb = s /\
         valid_mvba_input mb = true /\
         mcp_event_outputs v (MOutputMvbaPropose s mb) ev /\
         (active_participating s decision_st_before = true ->
          mss_mvba_invoked (get_slot_state s decision_st_before) = true ->
          slot_finalized s decision_st_before = false ->
          S (last_log_slot_number (mls_log decision_st_before)) <=
            slot_number s ->
          slot_number s <
            S (last_log_slot_number (mls_log decision_st_before)) +
            (length (slot_number s ::
               mls_completed_slots decision_st_before) +
             length (mls_skipped_slots decision_st_before)) ->
          slot_number_skipped
            (slot_number s)
            (mls_skipped_slots decision_st_before) = false ->
          (forall slot_no,
            S (last_log_slot_number (mls_log decision_st_before)) <=
              slot_no ->
            slot_no < slot_number s ->
            slot_number_resolved slot_no
              (slot_number s ::
               mls_completed_slots decision_st_before)
              (mls_skipped_slots decision_st_before) = true) ->
          exists pv,
            pv_slot pv = s /\
            proposal_vector_wf pv /\
            mcp_vector_in_log_by_time
              tr (te_time ev + mvba_latency) v pv)).
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hlog_wf_property Hev_in Htimer.
    destruct
      (mcp_mvba_timer_event_fast_decision_input_by_time
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) ev mb
         Hexec Henv Hin Helig Hhonest Hev_in Htimer)
      as [st_before [slot_state_after_vote [sent_vote
        [slot_state_after_fallback [sent_fallback
          [Hvote_step [Hfallback_step Hfast_decision]]]]]]].
    exists st_before, slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      exact Hvote_step.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hfast Hvalid_fast.
    destruct
      (Hfast_decision Hactive Hdeadline Hnot_invoked Hfast Hvalid_fast)
      as [cert [Hslot [Hvalid [Hcert [Houtput Hdecision]]]]].
    destruct
      (@mcp_mvba_decision_input_by_time_vector_in_log_by_time_resolved
         tr net v s mb cert (te_time ev + mvba_latency)
         Hexec Hhonest Hlog_wf_property Hdecision Hvalid Hcert Hslot
         (mcp_liveness_da_recovery_available
            Henv s (metablock_entries mb)))
      as [decision_st_before Hlog_bridge].
    exists decision_st_before.
    split.
    {
      exact Hslot.
    }
    split.
    {
      exact Hvalid.
    }
    split.
    {
      exact Houtput.
    }
    intros Hdecision_active Hmvba_invoked Hnot_finalized Hnext Hfuel
      Hnot_skipped Hprefix.
    destruct
      (Hlog_bridge Hdecision_active Hmvba_invoked Hnot_finalized
         Hnext Hfuel Hnot_skipped Hprefix)
      as [pv [Hpv Hlog]].
    exists pv.
    split.
    {
      rewrite Hpv.
      exact
        (mcp_liveness_da_recovery_available
           Henv s (metablock_entries mb)).
    }
    split.
    {
      rewrite Hpv.
      exact
        (mcp_liveness_da_recovery_wf Henv s (metablock_entries mb)).
    }
    {
      exact Hlog.
    }
  Qed.

  Theorem mcp_mvba_timer_event_fallback_vector_in_log_by_time_resolved
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    exists st_before slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       no_usable_fast_metablock
         s (mss_evidence slot_state_after_fallback) ->
       @mcp_contains_fallback_quorum_for_slot
         Validator Root Sig validators valid_fallback_vote
         s (mss_fallback_votes slot_state_after_fallback) ->
       exists mb (decision_st_before : McpLocalStateT),
         try_fallback_metablock
           s (mss_fallback_votes slot_state_after_fallback) =
           Some mb /\
         metablock_for_slot s mb = true /\
         valid_mvba_input mb = true /\
         mcp_event_outputs v (MOutputMvbaPropose s mb) ev /\
         (active_participating s decision_st_before = true ->
          mss_mvba_invoked (get_slot_state s decision_st_before) = true ->
          slot_finalized s decision_st_before = false ->
          S (last_log_slot_number (mls_log decision_st_before)) <=
            slot_number s ->
          slot_number s <
            S (last_log_slot_number (mls_log decision_st_before)) +
            (length (slot_number s ::
               mls_completed_slots decision_st_before) +
             length (mls_skipped_slots decision_st_before)) ->
          slot_number_skipped
            (slot_number s)
            (mls_skipped_slots decision_st_before) = false ->
          (forall slot_no,
            S (last_log_slot_number (mls_log decision_st_before)) <=
              slot_no ->
            slot_no < slot_number s ->
            slot_number_resolved slot_no
              (slot_number s ::
               mls_completed_slots decision_st_before)
              (mls_skipped_slots decision_st_before) = true) ->
          exists pv,
            pv_slot pv = s /\
            proposal_vector_wf pv /\
            mcp_vector_in_log_by_time
              tr (te_time ev + mvba_latency) v pv)).
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hlog_wf_property Hev_in Htimer.
    destruct
      (mcp_mvba_timer_event_outputs_fallback_mvba
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v)
         s ev Hexec Henv Hhonest Hev_in Htimer)
      as [st_before [slot_state_after_vote [sent_vote
        [slot_state_after_fallback [sent_fallback
          [Hvote_step [Hfallback_step Hfallback_output]]]]]]].
    exists st_before, slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      exact Hvote_step.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hno_fast Hquorum.
    destruct
      (Hfallback_output
         Hactive Hdeadline Hnot_invoked Hno_fast Hquorum)
      as [mb [Htry [Hslot_bool [Hvalid Houtput]]]].
    assert
      (Hslot_eq : metablock_slot mb = s).
    {
      unfold metablock_for_slot in Hslot_bool.
      apply decidable.bool_decide_eq_true_1 in Hslot_bool.
      exact Hslot_bool.
    }
    assert
      (Hproposed :
        mcp_mvba_proposed_by_time tr (te_time ev) v s mb).
    {
      exists ev.
      split.
      {
        exact Hev_in.
      }
      split.
      {
        constructor.
      }
      {
        exact Houtput.
      }
    }
    destruct
      (mcp_mvba_proposed_by_time_vector_in_log_by_time_resolved
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) (s:=s)
         (mb:=mb) (t:=te_time ev)
         Hexec Henv Hin Helig Hhonest Hlog_wf_property
         Hproposed Hvalid Hslot_eq)
      as [decision_st_before Hlog_bridge].
    exists mb, decision_st_before.
    split.
    {
      exact Htry.
    }
    split.
    {
      exact Hslot_bool.
    }
    split.
    {
      exact Hvalid.
    }
    split.
    {
      exact Houtput.
    }
    {
      exact Hlog_bridge.
    }
  Qed.

  Theorem
    mcp_mvba_timer_event_fallback_vector_in_log_by_time_from_seen_valid_resolved
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    exists st_before slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       no_usable_fast_metablock
         s (mss_evidence slot_state_after_fallback) ->
       (forall u,
         In u validators ->
         node_is_honest u = true ->
         exists expected,
           fallback_vote_slot expected = s /\
           fallback_vote_voter expected = u /\
           fallback_vote_seen expected
             (mss_fallback_votes slot_state_after_fallback) = true) ->
       fallback_votes_valid
         (mss_fallback_votes slot_state_after_fallback) ->
       exists mb (decision_st_before : McpLocalStateT),
         try_fallback_metablock
           s (mss_fallback_votes slot_state_after_fallback) =
           Some mb /\
         metablock_for_slot s mb = true /\
         valid_mvba_input mb = true /\
         mcp_event_outputs v (MOutputMvbaPropose s mb) ev /\
         (active_participating s decision_st_before = true ->
          mss_mvba_invoked (get_slot_state s decision_st_before) = true ->
          slot_finalized s decision_st_before = false ->
          S (last_log_slot_number (mls_log decision_st_before)) <=
            slot_number s ->
          slot_number s <
            S (last_log_slot_number (mls_log decision_st_before)) +
            (length (slot_number s ::
               mls_completed_slots decision_st_before) +
             length (mls_skipped_slots decision_st_before)) ->
          slot_number_skipped
            (slot_number s)
            (mls_skipped_slots decision_st_before) = false ->
          (forall slot_no,
            S (last_log_slot_number (mls_log decision_st_before)) <=
              slot_no ->
            slot_no < slot_number s ->
            slot_number_resolved slot_no
              (slot_number s ::
               mls_completed_slots decision_st_before)
              (mls_skipped_slots decision_st_before) = true) ->
          exists pv,
            pv_slot pv = s /\
            proposal_vector_wf pv /\
            mcp_vector_in_log_by_time
              tr (te_time ev + mvba_latency) v pv)).
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hlog_wf_property Hev_in Htimer.
    destruct
      (mcp_mvba_timer_event_fallback_vector_in_log_by_time_resolved
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) (s:=s) ev
         Hexec Henv Hin Helig Hhonest Hlog_wf_property Hev_in Htimer)
      as [st_before [slot_state_after_vote [sent_vote
        [slot_state_after_fallback [sent_fallback
          [Hvote_step [Hfallback_step Hbridge]]]]]]].
    exists st_before, slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      exact Hvote_step.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hno_fast Hseen Hvalid_votes.
    assert
      (Hquorum :
        @mcp_contains_fallback_quorum_for_slot
          Validator Root Sig validators valid_fallback_vote
          s (mss_fallback_votes slot_state_after_fallback)).
    {
      apply mcp_liveness_contains_fallback_quorum_from_honest_seen_valid.
      {
        exact (mcp_liveness_honest_quorum Henv).
      }
      {
        exact Hseen.
      }
      {
        intros u vote Hin_u Hhonest_u Hin_vote _ Hvoter.
        rewrite <- Hvoter.
        exact (Hvalid_votes vote Hin_vote).
      }
    }
    exact (Hbridge Hactive Hdeadline Hnot_invoked Hno_fast Hquorum).
  Qed.

  Theorem
    mcp_mvba_timer_event_vector_in_log_by_time_from_fast_or_fallback_seen_resolved
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    exists st_before slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       ((exists mb,
          fast_metablock_from_evidence
            s (mss_evidence slot_state_after_fallback) = Some mb /\
          valid_fast_metablock mb = true) \/
        (no_usable_fast_metablock
           s (mss_evidence slot_state_after_fallback) /\
         (forall u,
           In u validators ->
           node_is_honest u = true ->
           exists expected,
             fallback_vote_slot expected = s /\
             fallback_vote_voter expected = u /\
             fallback_vote_seen expected
               (mss_fallback_votes slot_state_after_fallback) = true) /\
         fallback_votes_valid
           (mss_fallback_votes slot_state_after_fallback))) ->
       exists decision_st_before : McpLocalStateT,
         active_participating s decision_st_before = true ->
         mss_mvba_invoked (get_slot_state s decision_st_before) = true ->
         slot_finalized s decision_st_before = false ->
         S (last_log_slot_number (mls_log decision_st_before)) <=
           slot_number s ->
         slot_number s <
           S (last_log_slot_number (mls_log decision_st_before)) +
           (length (slot_number s ::
              mls_completed_slots decision_st_before) +
            length (mls_skipped_slots decision_st_before)) ->
         slot_number_skipped
           (slot_number s)
           (mls_skipped_slots decision_st_before) = false ->
         (forall slot_no,
           S (last_log_slot_number (mls_log decision_st_before)) <=
             slot_no ->
           slot_no < slot_number s ->
           slot_number_resolved slot_no
             (slot_number s :: mls_completed_slots decision_st_before)
             (mls_skipped_slots decision_st_before) = true) ->
         exists pv,
           pv_slot pv = s /\
           proposal_vector_wf pv /\
           mcp_vector_in_log_by_time
             tr (te_time ev + mvba_latency) v pv).
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hlog_wf_property Hev_in Htimer.
    destruct
      (@mcp_honest_timer_event_runs_honest_handler
         tr net v (MTimerMvba s) ev
         Hexec Hhonest Hev_in Htimer)
      as [st_before [outputs [st_after [sent [timer_commands
        [new_packets [Hkind Hhandler]]]]]]].
    remember
      (@slot_vote_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators decrypt_share sign_entry
         v (local_clock v (te_time ev)) s
         (get_slot_state s st_before))
      as vote_step eqn:Hvote_step.
    destruct vote_step as [slot_state_after_vote sent_vote].
    symmetry in Hvote_step.
    remember
      (@slot_fallback_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry sign_fallback_slot
         v (local_clock v (te_time ev)) s slot_state_after_vote)
      as fallback_step eqn:Hfallback_step.
    destruct fallback_step as [slot_state_after_fallback sent_fallback].
    symmetry in Hfallback_step.
    exists st_before, slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      exact Hvote_step.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hbranch.
    unfold honest_timer_handler in Hhandler.
    unfold slot_phase_timer_step in Hhandler.
    unfold slot_phase_step in Hhandler.
    rewrite Hactive in Hhandler.
    rewrite Hvote_step in Hhandler.
    rewrite Hfallback_step in Hhandler.
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig _
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock
         (local_clock v (te_time ev)) s slot_state_after_fallback)
      as [slot_state_after_mvba outs_mvba] eqn:Hmvba_step.
    inversion Hhandler; subst; clear Hhandler.
    destruct Hbranch as [[mb [Hfast Hvalid_fast]]
                       | [Hno_fast [Hseen Hvalid_votes]]].
    {
      destruct
        (@mcp_liveness_slot_mvba_phase_step_outputs_fast_mvba
           (mcp_liveness_fast_metablock_mvba_valid Henv)
           (local_clock v (te_time ev)) s
           slot_state_after_fallback slot_state_after_mvba outputs mb
           Hmvba_step Hdeadline Hnot_invoked Hfast Hvalid_fast)
        as [Hvalid_mvba [Hin_output _]].
      assert (Hslot : metablock_slot mb = s).
      {
        unfold fast_metablock_from_evidence in Hfast.
        destruct
          (fast_evidence_for_proposers s (slot_proposers s)
             (mss_evidence slot_state_after_fallback))
          as [fast_evidence |] eqn:Hfast_evidence;
          inversion Hfast; subst; clear Hfast.
        reflexivity.
      }
      assert
        (Houtput :
          mcp_event_outputs v (MOutputMvbaPropose s mb) ev).
      {
        unfold mcp_event_outputs.
        destruct ev as [ev_time ev_kind].
        simpl in Hkind |- *.
        rewrite Hkind.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          exact Hin_output.
        }
      }
      assert
        (Hproposed :
          mcp_mvba_proposed_by_time tr (te_time ev) v s mb).
      {
        exists ev.
        split.
        {
          exact Hev_in.
        }
        split.
        {
          constructor.
        }
        {
          exact Houtput.
        }
      }
      destruct
        (mcp_mvba_proposed_by_time_vector_in_log_by_time_resolved
           (GST:=GST) (ell:=ell)
           (conductor_open_lag:=conductor_open_lag)
           (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
           (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
           (tr:=tr) (net:=net) (v:=v) (s:=s)
           (mb:=mb) (t:=te_time ev)
           Hexec Henv Hin Helig Hhonest Hlog_wf_property
           Hproposed Hvalid_mvba Hslot)
        as [decision_st_before Hlog_bridge].
      exists decision_st_before.
      exact Hlog_bridge.
    }
    {
      assert
        (Hquorum :
          @mcp_contains_fallback_quorum_for_slot
            Validator Root Sig validators valid_fallback_vote
            s (mss_fallback_votes slot_state_after_fallback)).
      {
        apply mcp_liveness_contains_fallback_quorum_from_honest_seen_valid.
        {
          exact (mcp_liveness_honest_quorum Henv).
        }
        {
          exact Hseen.
        }
        {
          intros u vote Hin_u Hhonest_u Hin_vote _ Hvoter.
          rewrite <- Hvoter.
          exact (Hvalid_votes vote Hin_vote).
        }
      }
      destruct
        (@mcp_liveness_slot_mvba_phase_step_outputs_fallback_mvba
           (mcp_liveness_fallback_aggregation_complete Henv)
           (local_clock v (te_time ev)) s
           slot_state_after_fallback slot_state_after_mvba outputs
           Hmvba_step Hdeadline Hnot_invoked Hno_fast Hquorum)
        as [mb [Htry [Hslot_bool [Hvalid [Hin_output _]]]]].
      assert (Hslot : metablock_slot mb = s).
      {
        unfold metablock_for_slot in Hslot_bool.
        apply decidable.bool_decide_eq_true_1 in Hslot_bool.
        exact Hslot_bool.
      }
      assert
        (Houtput :
          mcp_event_outputs v (MOutputMvbaPropose s mb) ev).
      {
        unfold mcp_event_outputs.
        destruct ev as [ev_time ev_kind].
        simpl in Hkind |- *.
        rewrite Hkind.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          exact Hin_output.
        }
      }
      assert
        (Hproposed :
          mcp_mvba_proposed_by_time tr (te_time ev) v s mb).
      {
        exists ev.
        split.
        {
          exact Hev_in.
        }
        split.
        {
          constructor.
        }
        {
          exact Houtput.
        }
      }
      destruct
        (mcp_mvba_proposed_by_time_vector_in_log_by_time_resolved
           (GST:=GST) (ell:=ell)
           (conductor_open_lag:=conductor_open_lag)
           (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
           (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
           (tr:=tr) (net:=net) (v:=v) (s:=s)
           (mb:=mb) (t:=te_time ev)
           Hexec Henv Hin Helig Hhonest Hlog_wf_property
           Hproposed Hvalid Hslot)
        as [decision_st_before Hlog_bridge].
      exists decision_st_before.
      exact Hlog_bridge.
    }
  Qed.

  Theorem
    mcp_mvba_timer_step_vector_in_log_by_time_from_fast_or_fallback_seen_resolved
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT)
      (pre_timer post_timer : list McpEventT)
      (net_before_timer net_after_timer : McpNetworkT)
      (st_before : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    @honest_node Validator node_is_honest v ->
    (forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log) ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    tr = pre_timer ++ ev :: post_timer ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_timer pre_timer ->
    @timed_step McpTimedParamsT net_before_timer net_after_timer ev ->
    @timed_step_star McpTimedParamsT net_after_timer net post_timer ->
    tn_state net_before_timer v = McpHonestState st_before ->
    exists slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       ((exists mb,
          fast_metablock_from_evidence
            s (mss_evidence slot_state_after_fallback) = Some mb /\
          valid_fast_metablock mb = true) \/
        (no_usable_fast_metablock
           s (mss_evidence slot_state_after_fallback) /\
         (forall u,
           In u validators ->
           node_is_honest u = true ->
           exists expected,
             fallback_vote_slot expected = s /\
             fallback_vote_voter expected = u /\
             fallback_vote_seen expected
               (mss_fallback_votes slot_state_after_fallback) = true) /\
         fallback_votes_valid
           (mss_fallback_votes slot_state_after_fallback))) ->
       exists decision_st_before : McpLocalStateT,
         active_participating s decision_st_before = true ->
         mss_mvba_invoked (get_slot_state s decision_st_before) = true ->
         slot_finalized s decision_st_before = false ->
         S (last_log_slot_number (mls_log decision_st_before)) <=
           slot_number s ->
         slot_number s <
           S (last_log_slot_number (mls_log decision_st_before)) +
           (length (slot_number s ::
              mls_completed_slots decision_st_before) +
            length (mls_skipped_slots decision_st_before)) ->
         slot_number_skipped
           (slot_number s)
           (mls_skipped_slots decision_st_before) = false ->
         (forall slot_no,
           S (last_log_slot_number (mls_log decision_st_before)) <=
             slot_no ->
           slot_no < slot_number s ->
           slot_number_resolved slot_no
             (slot_number s :: mls_completed_slots decision_st_before)
             (mls_skipped_slots decision_st_before) = true) ->
         exists pv,
           pv_slot pv = s /\
           proposal_vector_wf pv /\
           mcp_vector_in_log_by_time
             tr (te_time ev + mvba_latency) v pv).
  Proof.
    intros Hexec Henv Hin Helig Hhonest Hlog_wf_property Hev_in Htimer
      _Htr_timer _Hprefix_timer Hstep_timer _Hsuffix_timer Hstate_timer.
    destruct
      (mcp_honest_timer_step_event_runs_honest_handler
         (net_before:=net_before_timer) (net_after:=net_after_timer)
         (v:=v) (MTimerMvba s) (ev:=ev) (st_before:=st_before)
         Hhonest Hstep_timer Hstate_timer Htimer)
      as [outputs [st_after [sent [timer_commands [new_packets
        [Hkind Hhandler]]]]]].
    remember
      (@slot_vote_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators decrypt_share sign_entry
         v (local_clock v (te_time ev)) s
         (get_slot_state s st_before))
      as vote_step eqn:Hvote_step.
    destruct vote_step as [slot_state_after_vote sent_vote].
    symmetry in Hvote_step.
    remember
      (@slot_fallback_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry sign_fallback_slot
         v (local_clock v (te_time ev)) s slot_state_after_vote)
      as fallback_step eqn:Hfallback_step.
    destruct fallback_step as [slot_state_after_fallback sent_fallback].
    symmetry in Hfallback_step.
    exists slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      reflexivity.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hbranch.
    unfold honest_timer_handler in Hhandler.
    unfold slot_phase_timer_step in Hhandler.
    unfold slot_phase_step in Hhandler.
    rewrite Hactive in Hhandler.
    rewrite Hvote_step in Hhandler.
    rewrite Hfallback_step in Hhandler.
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig _
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock
         (local_clock v (te_time ev)) s slot_state_after_fallback)
      as [slot_state_after_mvba outs_mvba] eqn:Hmvba_step.
    inversion Hhandler; subst; clear Hhandler.
    destruct Hbranch as [[mb [Hfast Hvalid_fast]]
                       | [Hno_fast [Hseen Hvalid_votes]]].
    {
      destruct
        (@mcp_liveness_slot_mvba_phase_step_outputs_fast_mvba
           (mcp_liveness_fast_metablock_mvba_valid Henv)
           (local_clock v (te_time ev)) s
           slot_state_after_fallback slot_state_after_mvba outputs mb
           Hmvba_step Hdeadline Hnot_invoked Hfast Hvalid_fast)
        as [Hvalid_mvba [Hin_output _]].
      assert (Hslot : metablock_slot mb = s).
      {
        unfold fast_metablock_from_evidence in Hfast.
        destruct
          (fast_evidence_for_proposers s (slot_proposers s)
             (mss_evidence slot_state_after_fallback))
          as [fast_evidence |] eqn:Hfast_evidence;
          inversion Hfast; subst; clear Hfast.
        reflexivity.
      }
      assert
        (Houtput :
          mcp_event_outputs v (MOutputMvbaPropose s mb) ev).
      {
        unfold mcp_event_outputs.
        destruct ev as [ev_time ev_kind].
        simpl in Hkind |- *.
        rewrite Hkind.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          exact Hin_output.
        }
      }
      assert
        (Hproposed :
          mcp_mvba_proposed_by_time
            (pre_timer ++ ev :: post_timer) (te_time ev) v s mb).
      {
        exists ev.
        split.
        {
          exact Hev_in.
        }
        split.
        {
          constructor.
        }
        {
          exact Houtput.
        }
      }
      destruct
        (mcp_mvba_proposed_by_time_vector_in_log_by_time_resolved
           (GST:=GST) (ell:=ell)
           (conductor_open_lag:=conductor_open_lag)
           (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
           (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
           (tr:=pre_timer ++ ev :: post_timer) (net:=net) (v:=v) (s:=s)
           (mb:=mb) (t:=te_time ev)
           Hexec Henv Hin Helig Hhonest Hlog_wf_property
           Hproposed Hvalid_mvba Hslot)
        as [decision_st_before Hlog_bridge].
      exists decision_st_before.
      exact Hlog_bridge.
    }
    {
      assert
        (Hquorum :
          @mcp_contains_fallback_quorum_for_slot
            Validator Root Sig validators valid_fallback_vote
            s (mss_fallback_votes slot_state_after_fallback)).
      {
        apply mcp_liveness_contains_fallback_quorum_from_honest_seen_valid.
        {
          exact (mcp_liveness_honest_quorum Henv).
        }
        {
          exact Hseen.
        }
        {
          intros u vote Hin_u Hhonest_u Hin_vote _ Hvoter.
          rewrite <- Hvoter.
          exact (Hvalid_votes vote Hin_vote).
        }
      }
      destruct
        (@mcp_liveness_slot_mvba_phase_step_outputs_fallback_mvba
           (mcp_liveness_fallback_aggregation_complete Henv)
           (local_clock v (te_time ev)) s
           slot_state_after_fallback slot_state_after_mvba outputs
           Hmvba_step Hdeadline Hnot_invoked Hno_fast Hquorum)
        as [mb [Htry [Hslot_bool [Hvalid [Hin_output _]]]]].
      assert (Hslot : metablock_slot mb = s).
      {
        unfold metablock_for_slot in Hslot_bool.
        apply decidable.bool_decide_eq_true_1 in Hslot_bool.
        exact Hslot_bool.
      }
      assert
        (Houtput :
          mcp_event_outputs v (MOutputMvbaPropose s mb) ev).
      {
        unfold mcp_event_outputs.
        destruct ev as [ev_time ev_kind].
        simpl in Hkind |- *.
        rewrite Hkind.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          exact Hin_output.
        }
      }
      assert
        (Hproposed :
          mcp_mvba_proposed_by_time
            (pre_timer ++ ev :: post_timer) (te_time ev) v s mb).
      {
        exists ev.
        split.
        {
          exact Hev_in.
        }
        split.
        {
          constructor.
        }
        {
          exact Houtput.
        }
      }
      destruct
        (mcp_mvba_proposed_by_time_vector_in_log_by_time_resolved
           (GST:=GST) (ell:=ell)
           (conductor_open_lag:=conductor_open_lag)
           (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
           (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
           (tr:=pre_timer ++ ev :: post_timer) (net:=net) (v:=v) (s:=s)
           (mb:=mb) (t:=te_time ev)
           Hexec Henv Hin Helig Hhonest Hlog_wf_property
           Hproposed Hvalid Hslot)
        as [decision_st_before Hlog_bridge].
      exists decision_st_before.
      exact Hlog_bridge.
    }
  Qed.

  Theorem
    mcp_liveness_open_mvba_timer_vector_in_log_by_time_from_unresolved_fast_or_fallback_seen_resolved
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    exists (ev_open ev_mvba_timer : McpEventT)
      (st_before : McpLocalStateT)
      (slot_state_after_vote : McpSlotStateT)
      (sent_vote : list (Validator * McpMessageT))
      (slot_state_after_fallback : McpSlotStateT)
      (sent_fallback : list (Validator * McpMessageT)),
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      In ev_mvba_timer tr /\
      @event_timer McpTimedParamsT v (MTimerMvba s) ev_mvba_timer /\
      slot_deadline s + 2 * phase_gap <= te_time ev_mvba_timer /\
      slot_deadline s + 2 * phase_gap <=
        local_clock v (te_time ev_mvba_timer) /\
      te_time ev_mvba_timer <=
        slot_start network_delta s + conductor_open_lag + 3 * phase_gap +
          timer_lag /\
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev_mvba_timer)) s
        (@get_slot_state
           Validator Payload Root Chunk MerkleProof Share Sig _ s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev_mvba_timer)) s
        slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (~ mcp_slot_completed_by_time
           tr (te_time ev_mvba_timer) v (slot_number s) ->
       ~ mcp_slot_skipped_by_time
           tr (te_time ev_mvba_timer) v (slot_number s) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       ((exists mb,
          fast_metablock_from_evidence
            s (mss_evidence slot_state_after_fallback) = Some mb /\
          valid_fast_metablock mb = true) \/
        (no_usable_fast_metablock
           s (mss_evidence slot_state_after_fallback) /\
         (forall u,
           In u validators ->
           node_is_honest u = true ->
           exists expected,
             fallback_vote_slot expected = s /\
             fallback_vote_voter expected = u /\
             fallback_vote_seen expected
               (mss_fallback_votes slot_state_after_fallback) = true) /\
         fallback_votes_valid
           (mss_fallback_votes slot_state_after_fallback))) ->
       exists decision_st_before : McpLocalStateT,
         active_participating s decision_st_before = true ->
         mss_mvba_invoked
           (@get_slot_state
              Validator Payload Root Chunk MerkleProof Share Sig
              _ s decision_st_before) = true ->
         @slot_finalized
           Validator Payload Root Chunk MerkleProof Share Sig _
           s decision_st_before = false ->
         S (last_log_slot_number (mls_log decision_st_before)) <=
           slot_number s ->
         slot_number s <
           S (last_log_slot_number (mls_log decision_st_before)) +
           (length (slot_number s ::
              mls_completed_slots decision_st_before) +
            length (mls_skipped_slots decision_st_before)) ->
         slot_number_skipped
           (slot_number s) (mls_skipped_slots decision_st_before) = false ->
         (forall slot_no,
           S (last_log_slot_number (mls_log decision_st_before)) <=
             slot_no ->
           slot_no < slot_number s ->
           slot_number_resolved slot_no
             (slot_number s :: mls_completed_slots decision_st_before)
             (mls_skipped_slots decision_st_before) = true) ->
         exists pv,
           pv_slot pv = s /\
           proposal_vector_wf pv /\
           mcp_vector_in_log_by_time
             tr
             (mcp_liveness_observation_deadline
                network_delta phase_gap conductor_open_lag mvba_latency s)
             v pv).
  Proof using Type EqDecision1.
    intros Hexec Henv Hin Helig Hhonest.
    pose proof
      (mcp_liveness_log_wf_property_from_environment
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net)
         Hexec Henv) as Hlog_wf_property.
    destruct
      (mcp_liveness_conductor_open_schedules_phase_timers
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=v)
         Hexec Henv Hin Helig Hhonest)
      as [ev_open [Hopen_in [Hinput [Hopened [_Hscheduled Hopen_time]]]]].
    assert
      (Hmvba_timer_for :
        mcp_slot_phase_timer_for s (MTimerMvba s)).
    {
      unfold mcp_slot_phase_timer_for.
      right.
      right.
      right.
      reflexivity.
    }
    destruct
      (@mcp_liveness_open_phase_timer_fires
         GST ell conductor_open_lag timer_lag mvba_latency
         active_slot_bound queue_capacity watched_slots tr net s v
         (MTimerMvba s) ev_open
         Hexec Henv Hin Helig Hhonest Hopen_in Hinput Hopened
         Hopen_time Hmvba_timer_for)
      as [ev_mvba_timer [Hmvba_in [Htimer
        [Hopen_before_mvba [Hmvba_global Hmvba_time]]]]].
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT (@timed_init_network McpTimedParamsT) net tr
         ev_mvba_timer Hexec Hmvba_in)
      as [pre_timer [post_timer [net_before_timer [net_after_timer
        [Htr_timer [Hprefix_timer [Hstep_timer Hsuffix_timer]]]]]]].
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before_timer) (tr:=pre_timer) v
         (st:=initial_mcp_local_state)
         Hprefix_timer Hinit_state)
      as [st_before Hstate_timer].
    destruct
      (mcp_mvba_timer_step_vector_in_log_by_time_from_fast_or_fallback_seen_resolved
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) (s:=s)
         (ev:=ev_mvba_timer)
         (pre_timer:=pre_timer) (post_timer:=post_timer)
         (net_before_timer:=net_before_timer)
         (net_after_timer:=net_after_timer)
         (st_before:=st_before)
         Hexec Henv Hin Helig Hhonest Hlog_wf_property Hmvba_in Htimer
         Htr_timer Hprefix_timer Hstep_timer Hsuffix_timer Hstate_timer)
      as [slot_state_after_vote [sent_vote
        [slot_state_after_fallback [sent_fallback
          [Hvote_step [Hfallback_step Hbridge]]]]]].
    assert
      (Hmvba_local :
        slot_deadline s + 2 * phase_gap <=
        local_clock v (te_time ev_mvba_timer)).
    {
      pose proof (mcp_liveness_timer_clock Henv) as Hclock.
      pose proof
        (local_clock_timer_not_early
           Hclock v (MTimerMvba s) ev_mvba_timer
           Hhonest Hmvba_in Htimer)
        as Hnot_early.
      unfold mcp_timer_deadline in Hnot_early.
      simpl in Hnot_early.
      unfold local_time in Hnot_early.
      simpl in Hnot_early.
      transitivity (slot_deadline s + 2 * phase_gap + clock_epsilon).
      {
        lia.
      }
      {
        exact Hnot_early.
      }
    }
    assert
      (Hopen_strict : te_time ev_open < te_time ev_mvba_timer).
    {
      pose proof
        (mcp_liveness_network_delta_le_watched_slot_deadline
           (GST:=GST) (ell:=ell)
           (conductor_open_lag:=conductor_open_lag)
           (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
           (active_slot_bound:=active_slot_bound)
           (queue_capacity:=queue_capacity)
           (watched_slots:=watched_slots)
             (tr:=tr) (net:=net) s Henv Hin)
          as Hdelta_le_deadline.
        pose proof (mcp_liveness_open_lag_within_network_delta Henv)
          as Hopen_lag.
        pose proof (mcp_liveness_phase_gap_sufficient Henv) as Hphase_gap.
        assert
          (Hdeadline_start :
            slot_deadline s = slot_start network_delta s + network_delta).
      {
        unfold slot_start.
        rewrite PeanoNat.Nat.sub_add by exact Hdelta_le_deadline.
        reflexivity.
      }
      unfold mcp_timer_reaction_lag in Hphase_gap.
      assert (Hmvba_global_for_strict := Hmvba_global).
      unfold mcp_phase_timer_guard_time in Hmvba_global_for_strict.
      rewrite Hdeadline_start in Hmvba_global_for_strict.
      lia.
    }
    exists ev_open, ev_mvba_timer, st_before, slot_state_after_vote,
      sent_vote, slot_state_after_fallback, sent_fallback.
    split; [ exact Hopen_in | ].
    split; [ exact Hinput | ].
    split; [ exact Hopened | ].
    split; [ exact Hmvba_in | ].
    split; [ exact Htimer | ].
    split; [ exact Hmvba_global | ].
    split; [ exact Hmvba_local | ].
    split; [ exact Hmvba_time | ].
    split; [ exact Hvote_step | ].
    split; [ exact Hfallback_step | ].
    intros Hno_completed Hno_skipped Hnot_invoked Hbranch.
    assert (Hactive : active_participating s st_before = true).
    {
      eapply mcp_liveness_later_state_active_from_open.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        exact Hopen_in.
      }
      {
        exact Hopened.
      }
      {
        exact Htr_timer.
      }
      {
        exact Hprefix_timer.
      }
      {
        exact Hstep_timer.
      }
      {
        exact Hsuffix_timer.
      }
      {
        exact Hstate_timer.
      }
      {
        exact Hopen_strict.
      }
      {
        exact Hno_completed.
      }
      {
        exact Hno_skipped.
      }
    }
    destruct
      (Hbridge Hactive Hmvba_local Hnot_invoked Hbranch)
      as [decision_st_before Hdecision].
    exists decision_st_before.
    intros Hdecision_active Hmvba_invoked Hnot_finalized Hnext Hfuel
      Hnot_skipped Hprefix.
    destruct
      (Hdecision Hdecision_active Hmvba_invoked Hnot_finalized
         Hnext Hfuel Hnot_skipped Hprefix)
      as [pv [Hpv_slot [Hpv_wf Hlog]]].
    exists pv.
    split; [ exact Hpv_slot | ].
    split; [ exact Hpv_wf | ].
    eapply (mcp_vector_in_log_by_time_monotone
              (t:=te_time ev_mvba_timer + mvba_latency)
              (t':=mcp_liveness_observation_deadline
                    network_delta phase_gap conductor_open_lag
                    mvba_latency s)).
    {
      pose proof (mcp_liveness_phase_gap_sufficient Henv) as Hphase_gap.
      unfold mcp_liveness_observation_deadline.
      unfold mcp_phase_timer_due_time in Hmvba_time.
      simpl in Hmvba_time.
      unfold mcp_timer_reaction_lag in Hphase_gap.
      lia.
    }
    {
      exact Hlog.
    }
  Qed.

  Theorem
    mcp_liveness_open_mvba_timer_vector_in_log_by_time_from_unresolved_fast_or_fallback_seen_resolved_prefix
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    exists (ev_open ev_mvba_timer : McpEventT)
      (st_before : McpLocalStateT)
      (slot_state_after_vote : McpSlotStateT)
      (sent_vote : list (Validator * McpMessageT))
      (slot_state_after_fallback : McpSlotStateT)
      (sent_fallback : list (Validator * McpMessageT)),
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      In ev_mvba_timer tr /\
      @event_timer McpTimedParamsT v (MTimerMvba s) ev_mvba_timer /\
      slot_deadline s + 2 * phase_gap <= te_time ev_mvba_timer /\
      slot_deadline s + 2 * phase_gap <=
        local_clock v (te_time ev_mvba_timer) /\
      te_time ev_mvba_timer <=
        slot_start network_delta s + conductor_open_lag + 3 * phase_gap +
          timer_lag /\
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev_mvba_timer)) s
        (@get_slot_state
           Validator Payload Root Chunk MerkleProof Share Sig _ s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev_mvba_timer)) s
        slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (~ mcp_slot_completed_by_time
           tr (te_time ev_mvba_timer) v (slot_number s) ->
       ~ mcp_slot_skipped_by_time
           tr (te_time ev_mvba_timer) v (slot_number s) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       ((exists mb,
          fast_metablock_from_evidence
            s (mss_evidence slot_state_after_fallback) = Some mb /\
          valid_fast_metablock mb = true) \/
        (no_usable_fast_metablock
           s (mss_evidence slot_state_after_fallback) /\
         (forall u,
           In u validators ->
           node_is_honest u = true ->
           exists expected,
             fallback_vote_slot expected = s /\
             fallback_vote_voter expected = u /\
             fallback_vote_seen expected
               (mss_fallback_votes slot_state_after_fallback) = true) /\
         fallback_votes_valid
           (mss_fallback_votes slot_state_after_fallback))) ->
       exists decision_st_before : McpLocalStateT,
         active_participating s decision_st_before = true ->
         mss_mvba_invoked
           (@get_slot_state
              Validator Payload Root Chunk MerkleProof Share Sig
              _ s decision_st_before) = true ->
         @slot_finalized
           Validator Payload Root Chunk MerkleProof Share Sig _
           s decision_st_before = false ->
         S (last_log_slot_number (mls_log decision_st_before)) <=
           slot_number s ->
         slot_number_skipped
           (slot_number s) (mls_skipped_slots decision_st_before) = false ->
         (forall slot_no,
           S (last_log_slot_number (mls_log decision_st_before)) <=
             slot_no ->
           slot_no < slot_number s ->
           slot_number_resolved slot_no
             (slot_number s :: mls_completed_slots decision_st_before)
             (mls_skipped_slots decision_st_before) = true) ->
         exists pv,
           pv_slot pv = s /\
           proposal_vector_wf pv /\
           mcp_vector_in_log_by_time
             tr
             (mcp_liveness_observation_deadline
                network_delta phase_gap conductor_open_lag mvba_latency s)
             v pv).
  Proof using Type EqDecision1.
    intros Hexec Henv Hin Helig Hhonest.
    destruct
      (mcp_liveness_open_mvba_timer_vector_in_log_by_time_from_unresolved_fast_or_fallback_seen_resolved
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=v)
         Hexec Henv Hin Helig Hhonest)
      as [ev_open [ev_mvba_timer [st_before
        [slot_state_after_vote [sent_vote
          [slot_state_after_fallback [sent_fallback Hbridge]]]]]]].
    exists ev_open, ev_mvba_timer, st_before, slot_state_after_vote,
      sent_vote, slot_state_after_fallback, sent_fallback.
    destruct Hbridge as [Hopen_in Hbridge].
    split; [ exact Hopen_in | ].
    destruct Hbridge as [Hinput Hbridge].
    split; [ exact Hinput | ].
    destruct Hbridge as [Hopened Hbridge].
    split; [ exact Hopened | ].
    destruct Hbridge as [Hmvba_in Hbridge].
    split; [ exact Hmvba_in | ].
    destruct Hbridge as [Htimer Hbridge].
    split; [ exact Htimer | ].
    destruct Hbridge as [Hmvba_global Hbridge].
    split; [ exact Hmvba_global | ].
    destruct Hbridge as [Hmvba_local Hbridge].
    split; [ exact Hmvba_local | ].
    destruct Hbridge as [Hmvba_time Hbridge].
    split; [ exact Hmvba_time | ].
    destruct Hbridge as [Hvote_step Hbridge].
    split; [ exact Hvote_step | ].
    destruct Hbridge as [Hfallback_step Hdecision_bridge].
    split; [ exact Hfallback_step | ].
    intros Hno_completed Hno_skipped Hnot_invoked Hbranch.
    destruct
      (Hdecision_bridge Hno_completed Hno_skipped Hnot_invoked Hbranch)
      as [decision_st_before Hdecision].
    exists decision_st_before.
    intros Hactive Hmvba_invoked Hnot_finalized Hnext
      Hnot_skipped Hprefix.
    apply
      (Hdecision Hactive Hmvba_invoked Hnot_finalized Hnext).
    {
      exact
        (@mcp_liveness_resolved_prefix_cons_length_bound
           (S (last_log_slot_number (mls_log decision_st_before)))
           (slot_number s)
           (mls_completed_slots decision_st_before)
           (mls_skipped_slots decision_st_before)
           Hprefix).
    }
    {
      exact Hnot_skipped.
    }
    {
      exact Hprefix.
    }
  Qed.

  Theorem
    mcp_liveness_open_mvba_timer_vector_in_log_by_time_from_unresolved_fast_or_fallback_seen_resolved_prefix_no_skip
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    exists (ev_open ev_mvba_timer : McpEventT)
      (st_before : McpLocalStateT)
      (slot_state_after_vote : McpSlotStateT)
      (sent_vote : list (Validator * McpMessageT))
      (slot_state_after_fallback : McpSlotStateT)
      (sent_fallback : list (Validator * McpMessageT)),
      In ev_open tr /\
      mcp_open_slot_input_event v s ev_open /\
      mcp_event_outputs v (MOutputOpened s) ev_open /\
      In ev_mvba_timer tr /\
      @event_timer McpTimedParamsT v (MTimerMvba s) ev_mvba_timer /\
      slot_deadline s + 2 * phase_gap <= te_time ev_mvba_timer /\
      slot_deadline s + 2 * phase_gap <=
        local_clock v (te_time ev_mvba_timer) /\
      te_time ev_mvba_timer <=
        slot_start network_delta s + conductor_open_lag + 3 * phase_gap +
          timer_lag /\
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev_mvba_timer)) s
        (@get_slot_state
           Validator Payload Root Chunk MerkleProof Share Sig _ s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev_mvba_timer)) s
        slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (~ mcp_slot_completed_by_time
           tr (te_time ev_mvba_timer) v (slot_number s) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       ((exists mb,
          fast_metablock_from_evidence
            s (mss_evidence slot_state_after_fallback) = Some mb /\
          valid_fast_metablock mb = true) \/
        (no_usable_fast_metablock
           s (mss_evidence slot_state_after_fallback) /\
         (forall u,
           In u validators ->
           node_is_honest u = true ->
           exists expected,
             fallback_vote_slot expected = s /\
             fallback_vote_voter expected = u /\
             fallback_vote_seen expected
               (mss_fallback_votes slot_state_after_fallback) = true) /\
         fallback_votes_valid
           (mss_fallback_votes slot_state_after_fallback))) ->
       exists decision_st_before : McpLocalStateT,
         active_participating s decision_st_before = true ->
         mss_mvba_invoked
           (@get_slot_state
              Validator Payload Root Chunk MerkleProof Share Sig
              _ s decision_st_before) = true ->
         @slot_finalized
           Validator Payload Root Chunk MerkleProof Share Sig _
           s decision_st_before = false ->
         S (last_log_slot_number (mls_log decision_st_before)) <=
           slot_number s ->
         slot_number_skipped
           (slot_number s) (mls_skipped_slots decision_st_before) = false ->
         (forall slot_no,
           S (last_log_slot_number (mls_log decision_st_before)) <=
             slot_no ->
           slot_no < slot_number s ->
           slot_number_resolved slot_no
             (slot_number s :: mls_completed_slots decision_st_before)
             (mls_skipped_slots decision_st_before) = true) ->
         exists pv,
           pv_slot pv = s /\
           proposal_vector_wf pv /\
           mcp_vector_in_log_by_time
             tr
             (mcp_liveness_observation_deadline
                network_delta phase_gap conductor_open_lag mvba_latency s)
             v pv).
  Proof using Type EqDecision1.
    intros Hexec Henv Hin Helig Hhonest.
    destruct
      (mcp_liveness_open_mvba_timer_vector_in_log_by_time_from_unresolved_fast_or_fallback_seen_resolved_prefix
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=v)
         Hexec Henv Hin Helig Hhonest)
      as [ev_open [ev_mvba_timer [st_before
        [slot_state_after_vote [sent_vote
          [slot_state_after_fallback [sent_fallback Hbridge]]]]]]].
    exists ev_open, ev_mvba_timer, st_before, slot_state_after_vote.
    exists sent_vote, slot_state_after_fallback, sent_fallback.
    destruct Hbridge as [Hopen_in Hbridge].
    split; [ exact Hopen_in | ].
    destruct Hbridge as [Hinput Hbridge].
    split; [ exact Hinput | ].
    destruct Hbridge as [Hopened Hbridge].
    split; [ exact Hopened | ].
    destruct Hbridge as [Hmvba_in Hbridge].
    split; [ exact Hmvba_in | ].
    destruct Hbridge as [Htimer Hbridge].
    split; [ exact Htimer | ].
    destruct Hbridge as [Hmvba_global Hbridge].
    split; [ exact Hmvba_global | ].
    destruct Hbridge as [Hmvba_local Hbridge].
    split; [ exact Hmvba_local | ].
    destruct Hbridge as [Hmvba_time Hbridge].
    split; [ exact Hmvba_time | ].
    destruct Hbridge as [Hvote_step Hbridge].
    split; [ exact Hvote_step | ].
    destruct Hbridge as [Hfallback_step Hdecision_bridge].
    split; [ exact Hfallback_step | ].
    intros Hno_completed Hnot_invoked Hbranch.
    assert
      (Hno_skipped :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_mvba_timer) v (slot_number s)).
    {
      eapply mcp_liveness_watched_slot_not_skipped_after_open.
      {
        exact Henv.
      }
      {
        exact Hin.
      }
      {
        exact Helig.
      }
      {
        exact Hhonest.
      }
    }
    destruct
      (Hdecision_bridge Hno_completed Hno_skipped Hnot_invoked Hbranch)
      as [decision_st_before Hdecision].
    exists decision_st_before.
    intros Hactive Hmvba_invoked Hnot_finalized Hnext Hnot_skipped Hprefix.
    exact
      (Hdecision Hactive Hmvba_invoked Hnot_finalized Hnext
         Hnot_skipped Hprefix).
  Qed.

End McpLivenessProofs.
