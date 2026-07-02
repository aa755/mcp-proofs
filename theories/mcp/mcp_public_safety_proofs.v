(**
  Public-facing MCP safety proofs.

  The low-level file [mcp_safety_proofs.v] proves facts directly over timed
  events and executable handlers.  This file packages those facts using the
  statement vocabulary from [mcp_theorem_statements.v].  At this stage it
  proves the well-formedness and append-only conjuncts of
  [mcp_safety_property], plus the certificate-provenance fact that every vector
  in an honest emitted log came from a valid fast or MVBA certificate.  The
  cross-validator consistency conjunct still requires the log-resolution bridge
  from local completed/skipped slots to trace-level Conductor observations.
*)

From Stdlib Require Import List.
From stdpp Require Import base.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpPublicSafetyProofs.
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
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpInputT : Type :=
    @McpInput Validator Payload Root Sig MvbaCert.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.

  Variable slot_at : nat -> SlotT.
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

  Theorem mcp_log_wf_property_holds
      (tr : list McpEventT) (net : McpNetworkT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @McpSafetyEnvironment
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      slot_at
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
      byzantine_startup_handler byzantine_timer_handler local_clock tr ->
    @mcp_log_wf_property
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      slot_at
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
      byzantine_startup_handler byzantine_timer_handler local_clock tr.
  Proof.
    intros Hexec Henv.
    destruct Henv as
      [_ Hfast_scheduled Hmvba_scheduled _ _ _ _ _ _
       Hrecover_slot Hrecover_wf].
    unfold mcp_log_wf_property.
    intros v t log Hhonest Hlog_by_time.
    destruct Hlog_by_time as [ev [Hin [Htime Hout]]].
    change
      (@event_outputs McpTimedParamsT v (MOutputLog log) ev)
      in Hout.
    unfold honest_node in Hhonest.
    split.
    {
      exact
        (@mcp_timed_trace_log_outputs_wf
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
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           byzantine_init byzantine_net_handler byzantine_input_handler
           byzantine_startup_handler byzantine_timer_handler local_clock
           tr net v ev log Hexec Hhonest
           Hrecover_wf
           Hin Hout).
    }
    {
      exact
        (@mcp_timed_trace_log_outputs_use_slots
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
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           byzantine_init byzantine_net_handler byzantine_input_handler
           byzantine_startup_handler byzantine_timer_handler local_clock
           (mcp_slot_in_schedule slot_at) tr net v ev log Hexec Hhonest
           Hrecover_slot Hfast_scheduled Hmvba_scheduled
           Hin Hout).
    }
  Qed.

  Theorem mcp_log_vectors_certified_property_holds
      (tr : list McpEventT) (net : McpNetworkT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_vectors_satisfy
        (recovered_vector_certified
           recover_proposals valid_fast_commit_certificate
           valid_mvba_certificate)
        log.
  Proof.
    intros Hexec v t log Hhonest Hlog_by_time.
    destruct Hlog_by_time as [ev [Hin [_ Hout]]].
    change
      (@event_outputs McpTimedParamsT v (MOutputLog log) ev)
      in Hout.
    unfold honest_node in Hhonest.
    eapply
      (@mcp_timed_trace_log_outputs_vectors_satisfy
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
         try_fast_metablock try_fast_commit_certificate
         try_fallback_metablock
         byzantine_init byzantine_net_handler byzantine_input_handler
         byzantine_startup_handler byzantine_timer_handler local_clock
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
    { exact Hin. }
    { exact Hout. }
  Qed.

  Theorem mcp_log_append_only_property_holds
      (tr : list McpEventT) (net : McpNetworkT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    mcp_log_append_only_property tr.
  Proof.
    intros Hexec.
    unfold mcp_log_append_only_property.
    intros v ev_earlier ev_later log_earlier log_later
      Hhonest Hin_earlier Hin_later Htime Hout_earlier Hout_later.
    change
      (@event_outputs McpTimedParamsT
         v (MOutputLog log_earlier) ev_earlier)
      in Hout_earlier.
    change
      (@event_outputs McpTimedParamsT
         v (MOutputLog log_later) ev_later)
      in Hout_later.
    unfold honest_node in Hhonest.
    exact
      (@mcp_timed_trace_log_outputs_append_only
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
         try_fast_metablock try_fast_commit_certificate
         try_fallback_metablock
         byzantine_init byzantine_net_handler byzantine_input_handler
         byzantine_startup_handler byzantine_timer_handler local_clock
         tr net v ev_earlier ev_later log_earlier log_later
         Hexec Hhonest Hin_earlier Hin_later Htime
         Hout_earlier Hout_later).
  Qed.

  Theorem mcp_log_consistency_property_holds_with_cross_conflict_free
      (tr : list McpEventT) (net : McpNetworkT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @McpSafetyEnvironment
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      slot_at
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
      byzantine_startup_handler byzantine_timer_handler local_clock tr ->
    (forall v1 v2 t1 t2 log1 log2
       completed1 skipped1 (finalized1 : list ProposalVectorT)
       completed2 skipped2 (finalized2 : list ProposalVectorT),
      @honest_node Validator node_is_honest v1 ->
      @honest_node Validator node_is_honest v2 ->
      mcp_log_output_by_time tr t1 v1 log1 ->
      mcp_log_output_by_time tr t2 v2 log2 ->
      log_slots_resolved log1 completed1 skipped1 ->
      completed_slots_have_finalized_vectors
        completed1 skipped1 finalized1 ->
      log_slots_resolved log2 completed2 skipped2 ->
      completed_slots_have_finalized_vectors
        completed2 skipped2 finalized2 ->
      completed_skipped_cross_conflict_free completed1 skipped2 /\
      completed_skipped_cross_conflict_free completed2 skipped1) ->
    @mcp_log_consistency_property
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
      byzantine_startup_handler byzantine_timer_handler local_clock tr.
  Proof.
    intros Hexec Henv Hcross.
    pose proof Henv as Henv_fields.
    destruct Henv_fields as
      [Hschedule _ _ _ _ _ Hfast_agree Hmvba_agree
       Hfast_mvba_agree Hrecover_slot _].
    unfold mcp_log_consistency_property.
    intros v1 v2 t1 t2 log1 log2
      Hhonest1 Hhonest2 Hlog_by_time1 Hlog_by_time2.
    pose proof Hlog_by_time1 as Hlog_by_time1_copy.
    pose proof Hlog_by_time2 as Hlog_by_time2_copy.
    destruct Hlog_by_time1 as [ev1 [Hin1 [_ Hout1]]].
    destruct Hlog_by_time2 as [ev2 [Hin2 [_ Hout2]]].
    change (@event_outputs McpTimedParamsT v1 (MOutputLog log1) ev1)
      in Hout1.
    change (@event_outputs McpTimedParamsT v2 (MOutputLog log2) ev2)
      in Hout2.
    pose proof Hhonest1 as Hhonest1_bool.
    pose proof Hhonest2 as Hhonest2_bool.
    unfold honest_node in Hhonest1_bool, Hhonest2_bool.
    destruct
      (mcp_timed_trace_log_outputs_resolution_observed
         (tr:=tr) (net:=net) v1 ev1 log1
         Hexec Hhonest1_bool Hrecover_slot Hin1 Hout1)
      as [completed1 [skipped1 [finalized1
        [Hresolved1 [Hcompleted_finalized1 _]]]]].
    destruct
      (mcp_timed_trace_log_outputs_resolution_observed
         (tr:=tr) (net:=net) v2 ev2 log2
         Hexec Hhonest2_bool Hrecover_slot Hin2 Hout2)
      as [completed2 [skipped2 [finalized2
        [Hresolved2 [Hcompleted_finalized2 _]]]]].
    pose proof
      (mcp_log_wf_property_holds
         (tr:=tr) (net:=net) Hexec Henv)
      as Hwf_property.
    destruct
      (Hwf_property v1 t1 log1 Hhonest1 Hlog_by_time1_copy)
      as [Hwf1 Huses1].
    destruct
      (Hwf_property v2 t2 log2 Hhonest2 Hlog_by_time2_copy)
      as [Hwf2 Huses2].
    pose proof
      (mcp_log_vectors_certified_property_holds
         (tr:=tr) (net:=net) (v:=v1) (t:=t1) (log:=log1)
         Hexec Hhonest1 Hlog_by_time1_copy)
      as Hcert1.
    pose proof
      (mcp_log_vectors_certified_property_holds
         (tr:=tr) (net:=net) (v:=v2) (t:=t2) (log:=log2)
         Hexec Hhonest2 Hlog_by_time2_copy)
      as Hcert2.
    destruct
      (Hcross v1 v2 t1 t2 log1 log2
         completed1 skipped1 finalized1 completed2 skipped2 finalized2
         Hhonest1 Hhonest2 Hlog_by_time1_copy Hlog_by_time2_copy
         Hresolved1 Hcompleted_finalized1 Hresolved2
         Hcompleted_finalized2)
      as [Hcross12 Hcross21].
    refine
      (@logs_consistent_from_resolved_certified
         Validator Payload Root Sig FastCommitCert MvbaCert _
         recover_proposals valid_fast_commit_certificate
         valid_mvba_certificate (mcp_slot_in_schedule slot_at)
         _ Hfast_agree Hmvba_agree Hfast_mvba_agree Hrecover_slot
         log1 log2 completed1 skipped1 completed2 skipped2
         Hresolved1 Hresolved2 Hwf1 Hwf2 Huses1 Huses2
         Hcert1 Hcert2 Hcross12 Hcross21).
    intros s s' Hs Hs' Hnum.
    unfold mcp_slot_in_schedule, slot_in_schedule in Hs, Hs'.
    destruct Hs as [_ Hs].
    destruct Hs' as [_ Hs'].
    rewrite <- Hs.
    rewrite <- Hs'.
    rewrite Hnum.
    reflexivity.
  Qed.
End McpPublicSafetyProofs.
