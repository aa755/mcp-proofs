(**
  Public MCP theorem adapters for the key-parametric adversary model.

  [mcp_public_safety_proofs.v] proves safety for the executable MCP model once
  the signature and Byzantine-handler hooks have already been instantiated.
  [mcp_parametric_theorem_statements.v] gives the public instantiation we want:
  honest signing uses validators' configured private keys, and Byzantine code is
  supplied by polymorphic handlers that initially receive only Byzantine keys.

  The safety theorem in this file connects those two layers.  The liveness
  theorem records the remaining public proof obligation after the finite-window
  progress argument in [mcp_liveness_proofs.v]: derive FastBlock honest-vote
  causality from the key-parametric adversary model and verifier soundness.
*)

From Stdlib Require Import List.
From stdpp Require Import base.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_public_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_parametric_theorem_statements.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpParametricPublicSafetyProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert PrivateKey : Type}.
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
  Let EntryT : Type := @Entry Validator Root.
  Let VoteMessageT (Sig0 : Type) : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Share Sig0.
  Let ChunkMessageT (Sig0 : Type) : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig0.
  Let CommitVoteRecordT (Sig0 : Type) : Type :=
    @CommitVoteRecord Validator Root Sig0.
  Let FallbackVoteMessageT (Sig0 : Type) : Type :=
    @FallbackVoteMessage Validator Root Sig0.
  Let MetaBlockT (Sig0 : Type) : Type :=
    @MetaBlock Validator Root Sig0.
  Let McpMessageT (Sig0 : Type) : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig0
      FastCommitCert MvbaCert.
  Let McpInputT (Sig0 : Type) : Type :=
    @McpInput Validator Payload Root Sig0 MvbaCert.
  Let McpOutputT (Sig0 : Type) : Type :=
    @McpOutput Validator Payload Root Sig0.
  Let McpTimerT : Type := @McpTimer Validator.

  Variable validators : list Validator.
  Hypothesis validators_all : forall v : Validator, In v validators.
  Hypothesis validators_nodup : List.NoDup validators.
  Variable node_is_honest : Validator -> bool.

  Variable network_delta phase_gap clock_epsilon : nat.
  Variable slot_at : nat -> SlotT.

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
    list (VoteMessageT Sig) -> list (ChunkMessageT Sig) -> option (Root * Sig).

  Variable validator_private_key : Validator -> PrivateKey.
  Variable sign_proposal_root_with_key :
    PrivateKey -> SlotT -> Root -> Sig.
  Variable sign_entry_with_key :
    PrivateKey -> EntryT -> Sig.
  Variable sign_fallback_entry_with_key :
    PrivateKey -> EntryT -> Sig.
  Variable sign_fallback_slot_with_key :
    PrivateKey -> SlotT -> Sig.
  Variable sign_commit_entries_with_key :
    PrivateKey -> SlotT -> list EntryT -> Sig.

  Variable valid_chunk_message : ChunkMessageT Sig -> bool.
  Variable valid_vote_message : Validator -> VoteMessageT Sig -> bool.
  Variable valid_fast_metablock : MetaBlockT Sig -> bool.
  Variable valid_commit_vote : Validator -> CommitVoteRecordT Sig -> bool.
  Variable valid_fast_commit_certificate :
    SlotT -> list EntryT -> FastCommitCert -> bool.
  Variable valid_fallback_vote : Validator -> FallbackVoteMessageT Sig -> bool.
  Variable valid_mvba_input : MetaBlockT Sig -> bool.
  Variable valid_mvba_certificate : MetaBlockT Sig -> MvbaCert -> bool.

  Variable try_fast_metablock :
    SlotT -> list (VoteMessageT Sig) -> option (MetaBlockT Sig).
  Variable try_fast_commit_certificate :
    SlotT -> list EntryT -> list (CommitVoteRecordT Sig) ->
    option FastCommitCert.
  Variable try_fallback_metablock :
    SlotT -> list (FallbackVoteMessageT Sig) -> option (MetaBlockT Sig).

  Variable byzantine_init :
    forall PrivateKey0 Sig0 : Type,
      list PrivateKey0 -> Validator -> McpByzantineData PrivateKey0 Sig0.
  Variable byzantine_net_handler :
    forall PrivateKey0 Sig0 : Type,
      (PrivateKey0 -> SlotT -> Root -> Sig0) ->
      (PrivateKey0 -> EntryT -> Sig0) ->
      (PrivateKey0 -> EntryT -> Sig0) ->
      (PrivateKey0 -> SlotT -> Sig0) ->
      (PrivateKey0 -> SlotT -> list EntryT -> Sig0) ->
      (ChunkMessageT Sig0 -> bool) ->
      (Validator -> VoteMessageT Sig0 -> bool) ->
      (MetaBlockT Sig0 -> bool) ->
      (Validator -> CommitVoteRecordT Sig0 -> bool) ->
      (Validator -> FallbackVoteMessageT Sig0 -> bool) ->
      (MetaBlockT Sig0 -> bool) ->
      (MetaBlockT Sig0 -> MvbaCert -> bool) ->
      Validator -> Validator -> McpMessageT Sig0 ->
      McpByzantineData PrivateKey0 Sig0 ->
      list (McpOutputT Sig0) * McpByzantineData PrivateKey0 Sig0 *
        list (Validator * McpMessageT Sig0).
  Variable byzantine_input_handler :
    forall PrivateKey0 Sig0 : Type,
      (PrivateKey0 -> SlotT -> Root -> Sig0) ->
      (PrivateKey0 -> EntryT -> Sig0) ->
      (PrivateKey0 -> EntryT -> Sig0) ->
      (PrivateKey0 -> SlotT -> Sig0) ->
      (PrivateKey0 -> SlotT -> list EntryT -> Sig0) ->
      (ChunkMessageT Sig0 -> bool) ->
      (Validator -> VoteMessageT Sig0 -> bool) ->
      (MetaBlockT Sig0 -> bool) ->
      (Validator -> CommitVoteRecordT Sig0 -> bool) ->
      (Validator -> FallbackVoteMessageT Sig0 -> bool) ->
      (MetaBlockT Sig0 -> bool) ->
      (MetaBlockT Sig0 -> MvbaCert -> bool) ->
      Validator -> McpInputT Sig0 ->
      McpByzantineData PrivateKey0 Sig0 ->
      list (McpOutputT Sig0) * McpByzantineData PrivateKey0 Sig0 *
        list (Validator * McpMessageT Sig0).
  Variable byzantine_startup_handler :
    forall PrivateKey0 Sig0 : Type,
      (PrivateKey0 -> SlotT -> Root -> Sig0) ->
      (PrivateKey0 -> EntryT -> Sig0) ->
      (PrivateKey0 -> EntryT -> Sig0) ->
      (PrivateKey0 -> SlotT -> Sig0) ->
      (PrivateKey0 -> SlotT -> list EntryT -> Sig0) ->
      (ChunkMessageT Sig0 -> bool) ->
      (Validator -> VoteMessageT Sig0 -> bool) ->
      (MetaBlockT Sig0 -> bool) ->
      (Validator -> CommitVoteRecordT Sig0 -> bool) ->
      (Validator -> FallbackVoteMessageT Sig0 -> bool) ->
      (MetaBlockT Sig0 -> bool) ->
      (MetaBlockT Sig0 -> MvbaCert -> bool) ->
      Validator -> McpByzantineData PrivateKey0 Sig0 ->
      list (McpOutputT Sig0) * McpByzantineData PrivateKey0 Sig0 *
        list (Validator * McpMessageT Sig0) *
        list (timer_command McpTimerT).
  Variable byzantine_timer_handler :
    forall PrivateKey0 Sig0 : Type,
      (PrivateKey0 -> SlotT -> Root -> Sig0) ->
      (PrivateKey0 -> EntryT -> Sig0) ->
      (PrivateKey0 -> EntryT -> Sig0) ->
      (PrivateKey0 -> SlotT -> Sig0) ->
      (PrivateKey0 -> SlotT -> list EntryT -> Sig0) ->
      (ChunkMessageT Sig0 -> bool) ->
      (Validator -> VoteMessageT Sig0 -> bool) ->
      (MetaBlockT Sig0 -> bool) ->
      (Validator -> CommitVoteRecordT Sig0 -> bool) ->
      (Validator -> FallbackVoteMessageT Sig0 -> bool) ->
      (MetaBlockT Sig0 -> bool) ->
      (MetaBlockT Sig0 -> MvbaCert -> bool) ->
      Validator -> McpTimerT ->
      McpByzantineData PrivateKey0 Sig0 ->
      list (McpOutputT Sig0) * McpByzantineData PrivateKey0 Sig0 *
        list (Validator * McpMessageT Sig0) *
        list (timer_command McpTimerT).

  Variable local_clock : Validator -> GlobalTime -> LocalTime.

  Let McpParametricTimedParamsT : TimedParams :=
    McpTimedParams
      (validators:=validators)
      validators_all validators_nodup node_is_honest network_delta
      phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      (mcp_validator_sign_entry
         validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      (mcp_parametric_byzantine_init
         validators node_is_honest validator_private_key byzantine_init)
      (mcp_parametric_byzantine_net_handler
         sign_proposal_root_with_key
         sign_entry_with_key sign_fallback_entry_with_key
         sign_fallback_slot_with_key sign_commit_entries_with_key
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fallback_vote
         valid_mvba_input valid_mvba_certificate
         byzantine_net_handler)
      (mcp_parametric_byzantine_input_handler
         sign_proposal_root_with_key
         sign_entry_with_key sign_fallback_entry_with_key
         sign_fallback_slot_with_key sign_commit_entries_with_key
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fallback_vote
         valid_mvba_input valid_mvba_certificate
         byzantine_input_handler)
      (mcp_parametric_byzantine_startup_handler
         sign_proposal_root_with_key
         sign_entry_with_key sign_fallback_entry_with_key
         sign_fallback_slot_with_key sign_commit_entries_with_key
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fallback_vote
         valid_mvba_input valid_mvba_certificate
         byzantine_startup_handler)
      (mcp_parametric_byzantine_timer_handler
         sign_proposal_root_with_key
         sign_entry_with_key sign_fallback_entry_with_key
         sign_fallback_slot_with_key sign_commit_entries_with_key
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fallback_vote
         valid_mvba_input valid_mvba_certificate
         byzantine_timer_handler)
      local_clock.

  Let McpParametricEventT : Type :=
    @timed_event McpParametricTimedParamsT.
  Let McpParametricNetworkT : Type :=
    @timed_network McpParametricTimedParamsT.
  Let McpParametricAdversaryEnvironmentT : Prop :=
    McpParametricAdversaryEnvironment
      try_fast_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler.

  Definition mcp_signature_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat) (sig : Sig) : Prop :=
    forall s signed,
      signed_entry_signature signed = sig ->
      entry_slot (signed_entry_entry signed) = s ->
      @honest_node Validator node_is_honest
        (signed_entry_voter signed) ->
      mcp_signed_entry_sent_by_signer_by_time tr t s signed.

  Definition mcp_fast_block_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (mb : MetaBlockT Sig) : Prop :=
    @MessageSigsSafe
      Validator Root Chunk MerkleProof Share
      FastCommitCert MvbaCert Sig
      (mcp_signature_vote_provenance_by_time tr t) (MMsgFastBlock s mb).

  Definition mcp_vote_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (vote : VoteMessageT Sig) : Prop :=
    @VoteMessage_R
      Validator Root Chunk MerkleProof Share
      Sig Sig
      (mcp_signature_safe_R
         (mcp_signature_vote_provenance_by_time tr t))
      vote vote.

  Lemma mcp_try_fast_metablock_sigs_safe_from_votes
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (votes : list (VoteMessageT Sig))
      (mb : MetaBlockT Sig) :
    McpParametricAdversaryEnvironmentT ->
    Forall
      (mcp_vote_sigs_safe_for_vote_provenance_by_time tr t)
      votes ->
    try_fast_metablock s votes = Some mb ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time tr t s mb.
  Proof.
    intros Henv Hvotes Htry.
    unfold mcp_fast_block_sigs_safe_for_vote_provenance_by_time.
    constructor.
    eapply mcp_parametric_try_fast_metablock.
    {
      exact Henv.
    }
    {
      exact Hvotes.
    }
    {
      exact Htry.
    }
  Qed.

  Lemma mcp_fast_block_honest_vote_causality_from_sent_fast_block_sigs_safe
      (tr : list McpParametricEventT) :
    (forall ev p s mb,
      In ev tr ->
      In p (@event_sent_packets McpParametricTimedParamsT ev) ->
      tp_body p = MMsgFastBlock s mb ->
      mcp_fast_block_sigs_safe_for_vote_provenance_by_time
        tr (te_time ev) s mb) ->
    mcp_fast_block_honest_vote_causality tr.
  Proof.
    intros Hsafe ev p sender s mb proposer entry votes signed
      Hev Hp _Hsender Hbody _Hvalid Hqc Hsigned_in Hhonest_signed.
    specialize (Hsafe ev p s mb Hev Hp Hbody).
    unfold mcp_fast_block_sigs_safe_for_vote_provenance_by_time
      in Hsafe.
    destruct Hqc as [_Hslot [_Hproposer [Hqc_in [_Hentry_proposer Hfast_qc]]]].
    destruct Hfast_qc as [Hentry_slot [_Hin_proposer
      [_Hquorum [_Hnodup Hvoters]]]].
    specialize (Hvoters signed Hsigned_in).
    destruct Hvoters as [Hsigned_entry _Hsigned_voter_in].
    pose proof
      (@message_fast_block_fast_qc_signature_safe
         Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert Sig
         (mcp_signature_vote_provenance_by_time tr (te_time ev))
         s mb proposer entry votes signed Hsafe Hqc_in Hsigned_in)
      as Hsig_safe.
    unfold mcp_signature_vote_provenance_by_time in Hsig_safe.
    eapply Hsig_safe.
    {
      reflexivity.
    }
    {
      rewrite Hsigned_entry.
      exact Hentry_slot.
    }
    {
      exact Hhonest_signed.
    }
  Qed.

  Theorem mcp_parametric_safety_statement_holds :
    @mcp_parametric_safety_statement
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert PrivateKey
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      validator_private_key
      sign_proposal_root_with_key sign_entry_with_key
      sign_fallback_entry_with_key sign_fallback_slot_with_key
      sign_commit_entries_with_key
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock.
  Proof.
    intros Hparametric.
    clear Hparametric.
    unfold mcp_parametric_safety_statement.
    apply mcp_safety_statement_holds.
  Qed.

  Theorem mcp_parametric_liveness_statement_holds_from_fast_block_causality :
    (McpParametricAdversaryEnvironmentT ->
      forall GST ell conductor_open_lag timer_lag mvba_latency
        active_slot_bound queue_capacity watched_slots
        (tr : list McpParametricEventT) (net : McpParametricNetworkT),
        @initialized_timed_execution McpParametricTimedParamsT tr net ->
        McpLivenessEnvironment
          slot_at GST ell conductor_open_lag timer_lag mvba_latency
          active_slot_bound queue_capacity watched_slots tr net ->
        mcp_fast_block_honest_vote_causality tr) ->
    @mcp_parametric_liveness_statement
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert PrivateKey
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      validator_private_key
      sign_proposal_root_with_key sign_entry_with_key
      sign_fallback_entry_with_key sign_fallback_slot_with_key
      sign_commit_entries_with_key
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock.
  Proof.
    intros Hcausality Hparametric.
    unfold mcp_parametric_liveness_statement.
    eapply mcp_liveness_statement_holds_from_fast_block_causality.
    intros GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net Hexec Henv.
    eapply Hcausality.
    {
      exact Hparametric.
    }
    {
      exact Hexec.
    }
    {
      exact Henv.
    }
  Qed.

  Theorem mcp_parametric_liveness_statement_holds_from_sent_fast_block_provenance :
    (McpParametricAdversaryEnvironmentT ->
      forall GST ell conductor_open_lag timer_lag mvba_latency
        active_slot_bound queue_capacity watched_slots
        (tr : list McpParametricEventT) (net : McpParametricNetworkT),
        @initialized_timed_execution McpParametricTimedParamsT tr net ->
        McpLivenessEnvironment
          slot_at GST ell conductor_open_lag timer_lag mvba_latency
          active_slot_bound queue_capacity watched_slots tr net ->
        mcp_sent_fast_block_vote_provenance tr) ->
    @mcp_parametric_liveness_statement
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert PrivateKey
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      validator_private_key
      sign_proposal_root_with_key sign_entry_with_key
      sign_fallback_entry_with_key sign_fallback_slot_with_key
      sign_commit_entries_with_key
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock.
  Proof.
    intros Hprovenance Hparametric.
    unfold mcp_parametric_liveness_statement.
    eapply mcp_liveness_statement_holds_from_sent_fast_block_provenance.
    intros GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net Hexec Henv.
    eapply Hprovenance.
    {
      exact Hparametric.
    }
    {
      exact Hexec.
    }
    {
      exact Henv.
    }
  Qed.

  Theorem mcp_parametric_liveness_statement_holds_from_trace_sent_message_vote_provenance :
    (McpParametricAdversaryEnvironmentT ->
      forall GST ell conductor_open_lag timer_lag mvba_latency
        active_slot_bound queue_capacity watched_slots
        (tr : list McpParametricEventT) (net : McpParametricNetworkT),
        @initialized_timed_execution McpParametricTimedParamsT tr net ->
        McpLivenessEnvironment
          slot_at GST ell conductor_open_lag timer_lag mvba_latency
          active_slot_bound queue_capacity watched_slots tr net ->
        mcp_trace_sent_message_vote_provenance tr) ->
    @mcp_parametric_liveness_statement
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert PrivateKey
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      validator_private_key
      sign_proposal_root_with_key sign_entry_with_key
      sign_fallback_entry_with_key sign_fallback_slot_with_key
      sign_commit_entries_with_key
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock.
  Proof.
    intros Htrace Hparametric.
    unfold mcp_parametric_liveness_statement.
    eapply mcp_liveness_statement_holds_from_fast_block_causality.
    intros GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net Hexec Henv.
    eapply mcp_fast_block_honest_vote_causality_from_trace_vote_provenance.
    eapply Htrace.
    {
      exact Hparametric.
    }
    {
      exact Hexec.
    }
    {
      exact Henv.
    }
  Qed.

  Theorem mcp_parametric_liveness_statement_holds_from_sent_fast_block_sigs_safe :
    (McpParametricAdversaryEnvironmentT ->
      forall GST ell conductor_open_lag timer_lag mvba_latency
        active_slot_bound queue_capacity watched_slots
        (tr : list McpParametricEventT) (net : McpParametricNetworkT),
        @initialized_timed_execution McpParametricTimedParamsT tr net ->
        McpLivenessEnvironment
          slot_at GST ell conductor_open_lag timer_lag mvba_latency
          active_slot_bound queue_capacity watched_slots tr net ->
        forall ev p s mb,
          In ev tr ->
          In p (@event_sent_packets McpParametricTimedParamsT ev) ->
          tp_body p = MMsgFastBlock s mb ->
          mcp_fast_block_sigs_safe_for_vote_provenance_by_time
            tr (te_time ev) s mb) ->
    @mcp_parametric_liveness_statement
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert PrivateKey
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      validator_private_key
      sign_proposal_root_with_key sign_entry_with_key
      sign_fallback_entry_with_key sign_fallback_slot_with_key
      sign_commit_entries_with_key
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock.
  Proof.
    intros Hsafe Hparametric.
    unfold mcp_parametric_liveness_statement.
    eapply mcp_liveness_statement_holds_from_fast_block_causality.
    intros GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net Hexec Henv.
    eapply mcp_fast_block_honest_vote_causality_from_sent_fast_block_sigs_safe.
    intros ev p s mb Hev Hp Hbody.
    eapply Hsafe.
    {
      exact Hparametric.
    }
    {
      exact Hexec.
    }
    {
      exact Henv.
    }
    {
      exact Hev.
    }
    {
      exact Hp.
    }
    {
      exact Hbody.
    }
  Qed.
End McpParametricPublicSafetyProofs.
