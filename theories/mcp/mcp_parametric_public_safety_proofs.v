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

From Stdlib Require Import Lia List.
From stdpp Require Import base decidable.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_timed_open.
Require Import monad.proofs.consensus.mcp.mcp_conductor_interface.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_public_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_parametric_theorem_statements.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.
Require Import Lens.Lens.

Set Implicit Arguments.
Set Default Goal Selector "!".
Import LensNotations.
#[local] Open Scope lens_scope.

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
    @VoteMessage Validator Root Chunk MerkleProof Sig0.
  Let ChunkMessageT (Sig0 : Type) : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig0.
  Let CommitVoteRecordT (Sig0 : Type) : Type :=
    @CommitVoteRecord Validator Root Share Sig0.
  Let FallbackVoteMessageT (Sig0 : Type) : Type :=
    @FallbackVoteMessage Validator Root Sig0.
  Let BufferedMcpMessageT (Sig0 : Type) : Type :=
    @BufferedMcpMessage
      Validator Root Chunk MerkleProof Share Sig0.
  Let EvidenceT (Sig0 : Type) : Type :=
    @Evidence Validator Root Sig0.
  Let MetaBlockT (Sig0 : Type) : Type :=
    @MetaBlock Validator Root Sig0.
  Let McpSlotStateT (Sig0 : Type) : Type :=
    @McpSlotState Validator Root Chunk MerkleProof Share Sig0.
  Let McpLocalStateT (Sig0 : Type) : Type :=
    @McpLocalState
      Validator Payload Root Chunk MerkleProof Share Sig0 FastCommitCert.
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
  Let acs_parametric_timed_open_replay_trace
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      : list McpParametricEventT :=
    @acs_timed_open_replay_trace
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert (McpByzantineData PrivateKey Sig)
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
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
      local_clock entries.
  Let McpSafetyModuleEnvironmentT : Prop :=
    @McpSafetyModuleEnvironment
      Validator Payload Root Share Sig FastCommitCert MvbaCert
      _ _ _ validators network_delta slot_at recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate valid_mvba_certificate.
  Let McpParametricAdversaryEnvironmentT : Prop :=
    @McpParametricAdversaryEnvironment
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert PrivateKey
      validators node_is_honest validator_private_key
      sign_proposal_root_with_key sign_entry_with_key
      sign_fallback_entry_with_key sign_fallback_slot_with_key
      sign_commit_entries_with_key
      try_fast_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler.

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
      Validator Root Chunk MerkleProof
      Sig Sig
      (mcp_signature_safe_R
         (mcp_signature_vote_provenance_by_time tr t))
      vote vote.

  Definition mcp_vote_message_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (vote : VoteMessageT Sig) : Prop :=
    mcp_message_vote_provenance_by_time tr t (MMsgVote vote).

  Definition mcp_slot_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (slot_state : McpSlotStateT Sig) : Prop :=
    Forall
      (mcp_vote_message_vote_provenance_by_time tr t)
      (mss_votes slot_state).

  Definition mcp_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (st : McpLocalStateT Sig) : Prop :=
    forall s,
      mcp_slot_votes_vote_provenance_by_time
        tr t (get_slot_state s st).

  Definition mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (slot_state : McpSlotStateT Sig) : Prop :=
    Forall
      (mcp_vote_sigs_safe_for_vote_provenance_by_time tr t)
      (mss_votes slot_state).

  Definition mcp_local_votes_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (st : McpLocalStateT Sig) : Prop :=
    forall s,
      mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
        tr t (get_slot_state s st).

  Definition mcp_chunk_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (chunk : ChunkMessageT Sig) : Prop :=
    @ChunkMessage_R
      Validator Root Chunk MerkleProof Sig Sig
      (mcp_signature_safe_R (mcp_signature_vote_provenance_by_time tr t))
      chunk chunk.

  Definition mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (slot_state : McpSlotStateT Sig) : Prop :=
    Forall
      (mcp_chunk_sigs_safe_for_vote_provenance_by_time tr t)
      (mss_chunks slot_state) /\
    Forall
      (mcp_chunk_sigs_safe_for_vote_provenance_by_time tr t)
      (mss_vote_chunks slot_state).

  Definition mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (st : McpLocalStateT Sig) : Prop :=
    forall s,
      mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
        tr t (get_slot_state s st).

  Definition mcp_evidence_item_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (item : Validator * EvidenceT Sig) : Prop :=
    @EvidenceItem_R Validator Root Sig Sig
      (mcp_signature_safe_R (mcp_signature_vote_provenance_by_time tr t))
      item item.

  Definition mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (slot_state : McpSlotStateT Sig) : Prop :=
    Forall
      (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
      (mss_evidence slot_state).

  Definition mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (st : McpLocalStateT Sig) : Prop :=
    forall s,
      mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
        tr t (get_slot_state s st).

  Definition mcp_fallback_commit_vote_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (vote : @FallbackCommitVoteRecord Validator Root Share Sig) : Prop :=
    @FallbackCommitVoteRecord_R Validator Root Share Sig Sig
      (mcp_signature_safe_R (mcp_signature_vote_provenance_by_time tr t))
      vote vote.

  Definition mcp_slot_fallback_commit_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (slot_state : McpSlotStateT Sig) : Prop :=
    Forall
      (mcp_fallback_commit_vote_sigs_safe_for_vote_provenance_by_time tr t)
      (mss_fallback_commit_votes slot_state).

  Definition mcp_local_fallback_commit_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (st : McpLocalStateT Sig) : Prop :=
    forall s,
      mcp_slot_fallback_commit_votes_sigs_safe
        tr t (get_slot_state s st).

  Definition mcp_message_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (msg : McpMessageT Sig) : Prop :=
    @MessageSigsSafe
      Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert Sig
      (mcp_signature_vote_provenance_by_time tr t) msg.

  Definition mcp_buffered_message_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (msg : BufferedMcpMessageT Sig) : Prop :=
    @BufferedMcpMessage_R
      Validator Root Chunk MerkleProof Share
      Sig Sig
      (mcp_signature_safe_R (mcp_signature_vote_provenance_by_time tr t))
      msg msg.

  Definition mcp_slot_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (slot_state : McpSlotStateT Sig) : Prop :=
    Forall
      (fun buffered =>
         mcp_buffered_message_sigs_safe_for_vote_provenance_by_time
           tr t (snd buffered))
      (mss_buffered_messages slot_state).

  Definition mcp_local_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (st : McpLocalStateT Sig) : Prop :=
    forall s,
      mcp_slot_buffered_messages_sigs_safe
        tr t (get_slot_state s st).

  Lemma mcp_buffered_message_sigs_safe_from_payload
      (tr : list McpParametricEventT) (t : nat)
      (msg : BufferedMcpMessageT Sig) :
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (buffered_mcp_message_payload
              (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert) msg) ->
    mcp_buffered_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Hsafe.
    destruct msg; simpl in Hsafe |- *;
      inversion Hsafe; subst;
      constructor;
      assumption.
  Qed.

  Lemma mcp_effective_received_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (src : Validator) (msg : McpMessageT Sig) :
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (erm_message (effective_received_message src msg)).
  Proof.
    intros Hsafe.
    destruct msg as
      [ chunk
      | vote
      | s mb
      | vote
      | s entries cert
      | vote
      | vote
      | s entries cert
      | s mb cert
      | original_src buffered ];
      try exact Hsafe.
    destruct buffered as
      [ vote
      | s mb
      | vote
      | vote
      | vote ];
      unfold mcp_message_sigs_safe_for_vote_provenance_by_time in *;
      inversion Hsafe; subst;
      match goal with
      | Hbuffered : BufferedMcpMessage_R _ _ _ |- _ =>
          inversion Hbuffered; subst
      end;
      constructor;
      assumption.
  Qed.

  Definition mcp_retained_certificate_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert) : Prop :=
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (retained_finalization_message cert).

  Definition mcp_local_retained_certificates_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (st : McpLocalStateT Sig) : Prop :=
    Forall
      (mcp_retained_certificate_sigs_safe tr t)
      (mls_finalization_certificates st).

  Lemma mcp_fast_block_evidence_sigs_safe_from_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (mb : MetaBlockT Sig) :
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (MMsgFastBlock s mb) ->
    Forall
      (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
      (metablock_evidence mb).
  Proof.
    intros Hmsg.
    unfold mcp_message_sigs_safe_for_vote_provenance_by_time in Hmsg.
    inversion Hmsg; subst.
    match goal with
    | Hmb : @MetaBlock_R _ _ _ _ _ _ _ |- _ =>
        destruct Hmb as [_Hslot Hevidence _Hfallback]
    end.
    apply Forall_forall.
    intros item Hin.
    unfold mcp_evidence_item_sigs_safe_for_vote_provenance_by_time.
    eapply forall2_self_in_rel.
    {
      exact Hevidence.
    }
    {
      exact Hin.
    }
  Qed.

  Definition mcp_byzantine_initial_key (key : PrivateKey) : Prop :=
    In key
      (mcp_byzantine_initial_keys
         validators node_is_honest validator_private_key).

  Definition mcp_parametric_node_state_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (st : @McpNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              (McpByzantineData PrivateKey Sig)) : Prop :=
    match st with
    | McpHonestState honest_state =>
        mcp_local_votes_sigs_safe_for_vote_provenance_by_time
          tr t honest_state
    | McpByzantineState byzantine_state =>
        @ByzantineStateSafe
          PrivateKey Sig
          mcp_byzantine_initial_key
          (mcp_signature_vote_provenance_by_time tr t)
          byzantine_state
    end.

  Definition mcp_parametric_network_state_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net : McpParametricNetworkT) : Prop :=
    forall v,
      mcp_parametric_node_state_sigs_safe tr t (tn_state net v).

  Definition mcp_parametric_node_state_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (st : @McpNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              (McpByzantineData PrivateKey Sig)) : Prop :=
    match st with
    | McpHonestState honest_state =>
        mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
          tr t honest_state
    | McpByzantineState byzantine_state =>
        @ByzantineStateSafe
          PrivateKey Sig
          mcp_byzantine_initial_key
          (mcp_signature_vote_provenance_by_time tr t)
          byzantine_state
    end.

  Definition mcp_parametric_network_state_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net : McpParametricNetworkT) : Prop :=
    forall v,
      mcp_parametric_node_state_chunks_sigs_safe tr t (tn_state net v).

  Definition mcp_parametric_node_state_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (st : @McpNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              (McpByzantineData PrivateKey Sig)) : Prop :=
    match st with
    | McpHonestState honest_state =>
        mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
          tr t honest_state
    | McpByzantineState byzantine_state =>
        @ByzantineStateSafe
          PrivateKey Sig
          mcp_byzantine_initial_key
          (mcp_signature_vote_provenance_by_time tr t)
          byzantine_state
    end.

  Definition mcp_parametric_network_state_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net : McpParametricNetworkT) : Prop :=
    forall v,
      mcp_parametric_node_state_evidence_sigs_safe tr t (tn_state net v).

  Definition mcp_parametric_node_state_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (st : @McpNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              (McpByzantineData PrivateKey Sig)) : Prop :=
    match st with
    | McpHonestState honest_state =>
        mcp_local_fallback_commit_votes_sigs_safe tr t honest_state
    | McpByzantineState byzantine_state =>
        @ByzantineStateSafe
          PrivateKey Sig
          mcp_byzantine_initial_key
          (mcp_signature_vote_provenance_by_time tr t)
          byzantine_state
    end.

  Definition mcp_parametric_network_state_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net : McpParametricNetworkT) : Prop :=
    forall v,
      mcp_parametric_node_state_fallback_commit_sigs_safe
        tr t (tn_state net v).

  Definition mcp_parametric_node_state_retained_certificates_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (st : @McpNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              (McpByzantineData PrivateKey Sig)) : Prop :=
    match st with
    | McpHonestState honest_state =>
        mcp_local_retained_certificates_sigs_safe tr t honest_state
    | McpByzantineState _ => True
    end.

  Definition mcp_parametric_network_state_retained_certificates_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net : McpParametricNetworkT) : Prop :=
    forall v,
      mcp_parametric_node_state_retained_certificates_sigs_safe
        tr t (tn_state net v).

  Definition mcp_parametric_node_state_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (st : @McpNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              (McpByzantineData PrivateKey Sig)) : Prop :=
    match st with
    | McpHonestState honest_state =>
        mcp_local_buffered_messages_sigs_safe tr t honest_state
    | McpByzantineState _ => True
    end.

  Definition mcp_parametric_network_state_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net : McpParametricNetworkT) : Prop :=
    forall v,
      mcp_parametric_node_state_buffered_messages_sigs_safe
        tr t (tn_state net v).

  Definition mcp_parametric_node_state_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (st : @McpNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              (McpByzantineData PrivateKey Sig)) : Prop :=
    match st with
    | McpHonestState honest_state =>
        mcp_local_votes_vote_provenance_by_time tr t honest_state
    | McpByzantineState _ => True
    end.

  Definition mcp_parametric_network_state_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (net : McpParametricNetworkT) : Prop :=
    forall v,
      mcp_parametric_node_state_vote_provenance_by_time
        tr t (tn_state net v).

  Definition mcp_parametric_network_state_shape_consistent
      (net : McpParametricNetworkT) : Prop :=
    forall v,
      match tn_state net v with
      | McpHonestState _ =>
          @honest_node Validator node_is_honest v
      | McpByzantineState _ =>
          node_is_honest v = false
      end.

  Definition mcp_parametric_network_packets_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net : McpParametricNetworkT) : Prop :=
    forall p,
      In p (tn_packets net) ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr t (tp_body p).

  Lemma mcp_byzantine_initial_keys_forall_in :
    Forall
      mcp_byzantine_initial_key
      (mcp_byzantine_initial_keys
         validators node_is_honest validator_private_key).
  Proof.
    apply Forall_forall.
    intros key Hin.
    exact Hin.
  Qed.

  Lemma mcp_honest_proposal_root_signature_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (signer : Validator) (s : SlotT) (root : Root) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest signer ->
    mcp_signature_vote_provenance_by_time
      tr t
      (sign_proposal_root_with_key
         (validator_private_key signer) s root).
  Proof.
    intros Henv Hhonest_signer s_signed signed Hsig _Hslot Hhonest.
    exfalso.
    eapply mcp_parametric_honest_proposal_root_not_honest_vote.
    {
      exact Henv.
    }
    {
      exact Hhonest_signer.
    }
    {
      exact Hhonest.
    }
    {
      exact Hsig.
    }
  Qed.

  Lemma mcp_honest_fallback_entry_signature_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (signer : Validator) (entry : EntryT) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest signer ->
    mcp_signature_vote_provenance_by_time
      tr t
      (sign_fallback_entry_with_key
         (validator_private_key signer) entry).
  Proof.
    intros Henv Hhonest_signer s_signed signed Hsig _Hslot Hhonest.
    exfalso.
    eapply mcp_parametric_honest_fallback_entry_not_honest_vote.
    {
      exact Henv.
    }
    {
      exact Hhonest_signer.
    }
    {
      exact Hhonest.
    }
    {
      exact Hsig.
    }
  Qed.

  Lemma mcp_honest_fallback_slot_signature_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (signer : Validator) (s : SlotT) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest signer ->
    mcp_signature_vote_provenance_by_time
      tr t
      (sign_fallback_slot_with_key
         (validator_private_key signer) s).
  Proof.
    intros Henv Hhonest_signer s_signed signed Hsig _Hslot Hhonest.
    exfalso.
    eapply mcp_parametric_honest_fallback_slot_not_honest_vote.
    {
      exact Henv.
    }
    {
      exact Hhonest_signer.
    }
    {
      exact Hhonest.
    }
    {
      exact Hsig.
    }
  Qed.

  Lemma mcp_honest_commit_entries_signature_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (signer : Validator) (s : SlotT) (entries : list EntryT) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest signer ->
    mcp_signature_vote_provenance_by_time
      tr t
      (sign_commit_entries_with_key
         (validator_private_key signer) s entries).
  Proof.
    intros Henv Hhonest_signer s_signed signed Hsig _Hslot Hhonest.
    exfalso.
    eapply mcp_parametric_honest_commit_entries_not_honest_vote.
    {
      exact Henv.
    }
    {
      exact Hhonest_signer.
    }
    {
      exact Hhonest.
    }
    {
      exact Hsig.
    }
  Qed.

  Lemma mcp_byzantine_proposal_root_signature_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (key : PrivateKey) (s : SlotT) (root : Root) :
    McpParametricAdversaryEnvironmentT ->
    In key
      (mcp_byzantine_initial_keys
         validators node_is_honest validator_private_key) ->
    mcp_signature_vote_provenance_by_time
      tr t (sign_proposal_root_with_key key s root).
  Proof.
    intros Henv Hkey s_signed signed Hsig _Hslot Hhonest.
    exfalso.
    eapply mcp_parametric_byzantine_proposal_root_not_honest_vote.
    {
      exact Henv.
    }
    {
      exact Hkey.
    }
    {
      exact Hhonest.
    }
    {
      exact Hsig.
    }
  Qed.

  Lemma mcp_byzantine_entry_signature_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (key : PrivateKey) (entry : EntryT) :
    McpParametricAdversaryEnvironmentT ->
    In key
      (mcp_byzantine_initial_keys
         validators node_is_honest validator_private_key) ->
    mcp_signature_vote_provenance_by_time
      tr t (sign_entry_with_key key entry).
  Proof.
    intros Henv Hkey s signed Hsig _Hslot Hhonest.
    exfalso.
    eapply mcp_parametric_byzantine_entry_not_honest_vote.
    {
      exact Henv.
    }
    {
      exact Hkey.
    }
    {
      exact Hhonest.
    }
    {
      exact Hsig.
    }
  Qed.

  Lemma mcp_byzantine_fallback_entry_signature_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (key : PrivateKey) (entry : EntryT) :
    McpParametricAdversaryEnvironmentT ->
    In key
      (mcp_byzantine_initial_keys
         validators node_is_honest validator_private_key) ->
    mcp_signature_vote_provenance_by_time
      tr t (sign_fallback_entry_with_key key entry).
  Proof.
    intros Henv Hkey s signed Hsig _Hslot Hhonest.
    exfalso.
    eapply mcp_parametric_byzantine_fallback_entry_not_honest_vote.
    {
      exact Henv.
    }
    {
      exact Hkey.
    }
    {
      exact Hhonest.
    }
    {
      exact Hsig.
    }
  Qed.

  Lemma mcp_byzantine_fallback_slot_signature_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (key : PrivateKey) (s : SlotT) :
    McpParametricAdversaryEnvironmentT ->
    In key
      (mcp_byzantine_initial_keys
         validators node_is_honest validator_private_key) ->
    mcp_signature_vote_provenance_by_time
      tr t (sign_fallback_slot_with_key key s).
  Proof.
    intros Henv Hkey s_signed signed Hsig _Hslot Hhonest.
    exfalso.
    eapply mcp_parametric_byzantine_fallback_slot_not_honest_vote.
    {
      exact Henv.
    }
    {
      exact Hkey.
    }
    {
      exact Hhonest.
    }
    {
      exact Hsig.
    }
  Qed.

  Lemma mcp_byzantine_commit_entries_signature_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (key : PrivateKey) (s : SlotT) (entries : list EntryT) :
    McpParametricAdversaryEnvironmentT ->
    In key
      (mcp_byzantine_initial_keys
         validators node_is_honest validator_private_key) ->
    mcp_signature_vote_provenance_by_time
      tr t (sign_commit_entries_with_key key s entries).
  Proof.
    intros Henv Hkey s_signed signed Hsig _Hslot Hhonest.
    exfalso.
    eapply mcp_parametric_byzantine_commit_entries_not_honest_vote.
    {
      exact Henv.
    }
    {
      exact Hkey.
    }
    {
      exact Hhonest.
    }
    {
      exact Hsig.
    }
  Qed.

  Lemma mcp_parametric_byzantine_init_safe
      (KeySafe : PrivateKey -> Prop)
      (SignatureSafe : Sig -> Prop) :
    (forall key slot root,
      KeySafe key ->
      SignatureSafe (sign_proposal_root_with_key key slot root)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_entry_with_key key entry)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_fallback_entry_with_key key entry)) ->
    (forall key slot,
      KeySafe key ->
      SignatureSafe (sign_fallback_slot_with_key key slot)) ->
    (forall key slot entries,
      KeySafe key ->
      SignatureSafe (sign_commit_entries_with_key key slot entries)) ->
    McpParametricAdversaryEnvironmentT ->
    forall v,
      Forall KeySafe
        (mcp_byzantine_initial_keys
           validators node_is_honest validator_private_key) ->
      @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe
        (mcp_parametric_byzantine_init
           validators node_is_honest validator_private_key byzantine_init v).
  Proof.
    intros Hsign_root Hsign_entry Hsign_fallback_entry
      Hsign_fallback_slot Hsign_commit Henv v Hkeys.
    unfold mcp_parametric_byzantine_init.
    eapply byzantine_init_safe.
    {
      exact valid_chunk_message.
    }
    {
      exact valid_vote_message.
    }
    {
      exact valid_fast_metablock.
    }
    {
      exact valid_commit_vote.
    }
    {
      exact valid_fallback_vote.
    }
    {
      exact valid_mvba_input.
    }
    {
      exact valid_mvba_certificate.
    }
    {
      exact Hsign_root.
    }
    {
      exact Hsign_entry.
    }
    {
      exact Hsign_fallback_entry.
    }
    {
      exact Hsign_fallback_slot.
    }
    {
      exact Hsign_commit.
    }
    {
      exact (mcp_parametric_byzantine_handlers Henv).
    }
    {
      exact Hkeys.
    }
  Qed.

  Lemma mcp_initial_local_votes_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat) :
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time
      tr t initial_mcp_local_state.
  Proof.
    intros s.
    unfold mcp_slot_votes_sigs_safe_for_vote_provenance_by_time.
    unfold get_slot_state, initial_mcp_local_state.
    simpl.
    constructor.
  Qed.

  Lemma mcp_initial_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat) :
    mcp_local_votes_vote_provenance_by_time
      tr t initial_mcp_local_state.
  Proof.
    intros s.
    unfold mcp_slot_votes_vote_provenance_by_time.
    unfold get_slot_state, initial_mcp_local_state.
    simpl.
    constructor.
  Qed.

  Lemma mcp_initial_local_chunks_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat) :
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
      tr t initial_mcp_local_state.
  Proof.
    intros s.
    unfold mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time.
    unfold get_slot_state, initial_mcp_local_state.
    simpl.
    split; constructor.
  Qed.

  Lemma mcp_initial_local_evidence_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat) :
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
      tr t initial_mcp_local_state.
  Proof.
    intros s.
    unfold mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time.
    unfold get_slot_state, initial_mcp_local_state.
    simpl.
    constructor.
  Qed.

  Lemma mcp_initial_local_fallback_commit_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat) :
    mcp_local_fallback_commit_votes_sigs_safe
      tr t initial_mcp_local_state.
  Proof.
    intros s.
    unfold mcp_slot_fallback_commit_votes_sigs_safe.
    unfold get_slot_state, initial_mcp_local_state.
    simpl.
    constructor.
  Qed.

  Lemma mcp_parametric_initial_network_state_sigs_safe
      (tr : list McpParametricEventT) (t : nat) :
    McpParametricAdversaryEnvironmentT ->
    mcp_parametric_network_state_sigs_safe
      tr t (@timed_init_network McpParametricTimedParamsT).
  Proof.
    intros Henv v.
    unfold mcp_parametric_network_state_sigs_safe.
    unfold mcp_parametric_node_state_sigs_safe.
    simpl.
    unfold initial_node_state.
    destruct (node_is_honest v) eqn:Hhonest.
    {
      apply mcp_initial_local_votes_sigs_safe_for_vote_provenance_by_time.
    }
    {
      eapply mcp_parametric_byzantine_init_safe.
      {
        intros key slot root Hkey.
        eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        intros key entry Hkey.
        eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        intros key entry Hkey.
        eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        intros key slot Hkey.
        eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        intros key slot entries Hkey.
        eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        exact Henv.
      }
      {
        apply mcp_byzantine_initial_keys_forall_in.
      }
    }
  Qed.

  Lemma mcp_parametric_initial_network_state_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat) :
    McpParametricAdversaryEnvironmentT ->
    mcp_parametric_network_state_chunks_sigs_safe
      tr t (@timed_init_network McpParametricTimedParamsT).
  Proof.
    intros Henv v.
    unfold mcp_parametric_network_state_chunks_sigs_safe.
    unfold mcp_parametric_node_state_chunks_sigs_safe.
    simpl.
    unfold initial_node_state.
    destruct (node_is_honest v) eqn:Hhonest.
    {
      apply mcp_initial_local_chunks_sigs_safe_for_vote_provenance_by_time.
    }
    {
      eapply mcp_parametric_byzantine_init_safe.
      {
        intros key slot root Hkey.
        eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        intros key entry Hkey.
        eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        intros key entry Hkey.
        eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        intros key slot Hkey.
        eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        intros key slot entries Hkey.
        eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        exact Henv.
      }
      {
        apply mcp_byzantine_initial_keys_forall_in.
      }
    }
  Qed.

  Lemma mcp_parametric_initial_network_state_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat) :
    McpParametricAdversaryEnvironmentT ->
    mcp_parametric_network_state_evidence_sigs_safe
      tr t (@timed_init_network McpParametricTimedParamsT).
  Proof.
    intros Henv v.
    unfold mcp_parametric_network_state_evidence_sigs_safe.
    unfold mcp_parametric_node_state_evidence_sigs_safe.
    simpl.
    unfold initial_node_state.
    destruct (node_is_honest v) eqn:Hhonest.
    {
      apply mcp_initial_local_evidence_sigs_safe_for_vote_provenance_by_time.
    }
    {
      eapply mcp_parametric_byzantine_init_safe.
      {
        intros key slot root Hkey.
        eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        intros key entry Hkey.
        eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        intros key entry Hkey.
        eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        intros key slot Hkey.
        eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        intros key slot entries Hkey.
        eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hkey.
        }
      }
      {
        exact Henv.
      }
      {
        apply mcp_byzantine_initial_keys_forall_in.
      }
    }
  Qed.

  Lemma mcp_parametric_initial_network_state_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat) :
    McpParametricAdversaryEnvironmentT ->
    mcp_parametric_network_state_fallback_commit_sigs_safe
      tr t (@timed_init_network McpParametricTimedParamsT).
  Proof.
    intros Henv v.
    unfold mcp_parametric_network_state_fallback_commit_sigs_safe.
    unfold mcp_parametric_node_state_fallback_commit_sigs_safe.
    simpl.
    unfold initial_node_state.
    destruct (node_is_honest v) eqn:Hhonest.
    {
      apply mcp_initial_local_fallback_commit_votes_sigs_safe.
    }
    {
      pose proof
        (mcp_parametric_initial_network_state_sigs_safe tr t Henv v)
        as Hsafe.
      unfold mcp_parametric_network_state_sigs_safe in Hsafe.
      unfold mcp_parametric_node_state_sigs_safe in Hsafe.
      simpl in Hsafe.
      unfold initial_node_state in Hsafe.
      rewrite Hhonest in Hsafe.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_parametric_initial_network_state_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat) :
    mcp_parametric_network_state_vote_provenance_by_time
      tr t (@timed_init_network McpParametricTimedParamsT).
  Proof.
    intros v.
    unfold mcp_parametric_network_state_vote_provenance_by_time.
    unfold mcp_parametric_node_state_vote_provenance_by_time.
    simpl.
    unfold initial_node_state.
    destruct (node_is_honest v).
    {
      apply mcp_initial_local_votes_vote_provenance_by_time.
    }
    {
      exact I.
    }
  Qed.

  Lemma mcp_parametric_initial_network_state_shape_consistent :
    mcp_parametric_network_state_shape_consistent
      (@timed_init_network McpParametricTimedParamsT).
  Proof.
    intros v.
    simpl.
    unfold initial_node_state.
    destruct (node_is_honest v) eqn:Hhonest.
    {
      unfold honest_node.
      exact Hhonest.
    }
    {
      reflexivity.
    }
  Qed.

  Lemma mcp_parametric_timed_step_preserves_network_state_shape_consistent
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT) :
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_parametric_network_state_shape_consistent net ->
    mcp_parametric_network_state_shape_consistent net'.
  Proof.
    intros Hstep Hshape v.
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
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        specialize (Hshape (tp_dst p)).
        destruct (tn_state net0 (tp_dst p)) as [honest_state | byz_state]
          eqn:Hstate.
        {
          cbn in Hhandler.
          destruct
            (honest_net_handler
               validators phase_gap fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share recover_proposals
               fallback_decoded_root
               (mcp_validator_sign_entry
                  validator_private_key sign_entry_with_key)
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_fallback_slot
                  validator_private_key sign_fallback_slot_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) honest_state)
            as [[outputs0 st_after] sent0] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          exact Hshape.
        }
        {
          cbn in Hhandler.
          destruct
            (mcp_parametric_byzantine_net_handler
               sign_proposal_root_with_key
               sign_entry_with_key sign_fallback_entry_with_key
               sign_fallback_slot_with_key sign_commit_entries_with_key
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fallback_vote
               valid_mvba_input valid_mvba_certificate
               byzantine_net_handler
               (tp_dst p) (tp_src p) (tp_body p) byz_state)
            as [[outputs0 st_after] sent0] eqn:Hbyz_handler.
          inversion Hhandler; subst; clear Hhandler.
          exact Hshape.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exact (Hshape v).
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        specialize (Hshape h).
        destruct (tn_state net0 h) as [honest_state | byz_state]
          eqn:Hstate.
        {
          cbn in Hhandler.
          destruct
            (honest_input_handler
               validators
               decrypt_share recover_proposals
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate h inp honest_state)
            as [[outputs0 st_after] sent0] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          exact Hshape.
        }
        {
          cbn in Hhandler.
          destruct
            (mcp_parametric_byzantine_input_handler
               sign_proposal_root_with_key
               sign_entry_with_key sign_fallback_entry_with_key
               sign_fallback_slot_with_key sign_commit_entries_with_key
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fallback_vote
               valid_mvba_input valid_mvba_certificate
               byzantine_input_handler h inp byz_state)
            as [[outputs0 st_after] sent0] eqn:Hbyz_handler.
          inversion Hhandler; subst; clear Hhandler.
          exact Hshape.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exact (Hshape v).
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        specialize (Hshape h).
        destruct (tn_state net0 h) as [honest_state | byz_state]
          eqn:Hstate.
        {
          cbn in Hhandler.
          destruct
            (honest_input_handler
               validators
               decrypt_share recover_proposals
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate h inp honest_state)
            as [[outputs0 st_after] sent0] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          exact Hshape.
        }
        {
          cbn in Hhandler.
          destruct
            (mcp_parametric_byzantine_input_handler
               sign_proposal_root_with_key
               sign_entry_with_key sign_fallback_entry_with_key
               sign_fallback_slot_with_key sign_commit_entries_with_key
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fallback_vote
               valid_mvba_input valid_mvba_certificate
               byzantine_input_handler h inp byz_state)
            as [[outputs0 st_after] sent0] eqn:Hbyz_handler.
          inversion Hhandler; subst; clear Hhandler.
          exact Hshape.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exact (Hshape v).
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        specialize (Hshape h).
        destruct (tn_state net0 h) as [honest_state | byz_state]
          eqn:Hstate.
        {
          cbn in Hhandler.
          inversion Hhandler; subst; clear Hhandler.
          exact Hshape.
        }
        {
          cbn in Hhandler.
          destruct
            (mcp_parametric_byzantine_startup_handler
               sign_proposal_root_with_key
               sign_entry_with_key sign_fallback_entry_with_key
               sign_fallback_slot_with_key sign_commit_entries_with_key
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fallback_vote
               valid_mvba_input valid_mvba_certificate
               byzantine_startup_handler h byz_state)
            as [[[outputs0 st_after] sent0] timer_commands0]
            eqn:Hbyz_handler.
          inversion Hhandler; subst; clear Hhandler.
          exact Hshape.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exact (Hshape v).
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        specialize (Hshape (st_owner scheduled)).
        destruct (tn_state net0 (st_owner scheduled))
          as [honest_state | byz_state] eqn:Hstate.
        {
          cbn in Hhandler.
          destruct
            (honest_timer_handler
               validators network_delta phase_gap
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               (mcp_validator_sign_proposal_root
                  validator_private_key sign_proposal_root_with_key)
               (mcp_validator_sign_entry
                  validator_private_key sign_entry_with_key)
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_fallback_slot
                  validator_private_key sign_fallback_slot_with_key)
               valid_fast_metablock valid_mvba_input try_fallback_metablock
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) honest_state)
            as [[[outputs0 st_after] sent0] timer_commands0]
            eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          exact Hshape.
        }
        {
          cbn in Hhandler.
          destruct
            (mcp_parametric_byzantine_timer_handler
               sign_proposal_root_with_key
               sign_entry_with_key sign_fallback_entry_with_key
               sign_fallback_slot_with_key sign_commit_entries_with_key
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fallback_vote
               valid_mvba_input valid_mvba_certificate
               byzantine_timer_handler
               (st_owner scheduled) (st_timer scheduled) byz_state)
            as [[[outputs0 st_after] sent0] timer_commands0]
            eqn:Hbyz_handler.
          inversion Hhandler; subst; clear Hhandler.
          exact Hshape.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exact (Hshape v).
      }
    }
    all:
      exact (Hshape v).
  Qed.

  Lemma mcp_parametric_timed_step_star_preserves_network_state_shape_consistent
      (net net' : McpParametricNetworkT) (tr : list McpParametricEventT) :
    @timed_step_star McpParametricTimedParamsT net net' tr ->
    mcp_parametric_network_state_shape_consistent net ->
    mcp_parametric_network_state_shape_consistent net'.
  Proof.
    intros Hsteps.
    induction Hsteps as [net0 | net1 net2 net3 ev tr0 Hstep _ IH].
    {
      intros Hshape.
      exact Hshape.
    }
    {
      intros Hshape.
      apply IH.
      eapply mcp_parametric_timed_step_preserves_network_state_shape_consistent.
      {
        exact Hstep.
      }
      {
        exact Hshape.
      }
    }
  Qed.

  Lemma mcp_parametric_initialized_network_state_shape_consistent
      (tr : list McpParametricEventT) (net : McpParametricNetworkT) :
    @initialized_timed_execution McpParametricTimedParamsT tr net ->
    mcp_parametric_network_state_shape_consistent net.
  Proof.
    intros Hexec.
    unfold initialized_timed_execution in Hexec.
    eapply mcp_parametric_timed_step_star_preserves_network_state_shape_consistent.
    {
      exact Hexec.
    }
    {
      apply mcp_parametric_initial_network_state_shape_consistent.
    }
  Qed.

  Lemma mcp_parametric_initial_network_packets_sigs_safe
      (tr : list McpParametricEventT) (t : nat) :
    mcp_parametric_network_packets_sigs_safe
      tr t (@timed_init_network McpParametricTimedParamsT).
  Proof.
    intros p Hin.
    simpl in Hin.
    contradiction.
  Qed.

  Lemma mcp_parametric_timed_step_preserves_network_packets_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT) :
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_parametric_network_packets_sigs_safe tr t net ->
    (forall p,
      In p (@event_sent_packets McpParametricTimedParamsT ev) ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr t (tp_body p)) ->
    mcp_parametric_network_packets_sigs_safe tr t net'.
  Proof.
    intros Hstep Hold Hnew p Hin.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent new_packets
        next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands new_packets
        next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands new_packets next_id'
        Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ];
      autorewrite with timed_network_state in Hin |- *.
    {
      apply in_app_or in Hin.
      destruct Hin as [Hin_new|Hin_old].
      {
        eapply Hnew.
        simpl.
        exact Hin_new.
      }
      {
        eapply Hold.
        rewrite Hpackets.
        apply in_or_app.
        apply in_app_or in Hin_old.
        destruct Hin_old as [Hin_pre|Hin_post].
        {
          left.
          exact Hin_pre.
        }
        {
          right.
          simpl.
          right.
          exact Hin_post.
        }
      }
    }
    all:
      try
        (apply in_app_or in Hin;
         destruct Hin as [Hin_new|Hin_old];
         [ eapply Hnew; simpl; exact Hin_new
         | eapply Hold; exact Hin_old ]).
    {
      eapply Hold.
      rewrite Hpackets.
      apply in_or_app.
      apply in_app_or in Hin.
      destruct Hin as [Hin_pre|Hin_post].
      {
        left.
        exact Hin_pre.
      }
      {
        right.
        simpl.
        right.
        exact Hin_post.
      }
    }
    {
      eapply Hold.
      exact Hin.
    }
  Qed.

  Lemma mcp_parametric_timed_step_star_preserves_network_packets_sigs_safe
      (tr_full : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (tr : list McpParametricEventT) :
    @timed_step_star McpParametricTimedParamsT net net' tr ->
    mcp_parametric_network_packets_sigs_safe tr_full t net ->
    (forall ev p,
      In ev tr ->
      In p (@event_sent_packets McpParametricTimedParamsT ev) ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr_full t (tp_body p)) ->
    mcp_parametric_network_packets_sigs_safe tr_full t net'.
  Proof.
    intros Hstar.
    induction Hstar as [net0 | net1 net2 net3 ev tr0 Hstep _ IH].
    {
      intros Hpackets _Hsent.
      exact Hpackets.
    }
    {
      intros Hpackets Hsent.
      apply IH.
      {
        eapply mcp_parametric_timed_step_preserves_network_packets_sigs_safe.
        {
          exact Hstep.
        }
        {
          exact Hpackets.
        }
        {
          intros p Hp.
          eapply Hsent.
          {
            simpl.
            left.
            reflexivity.
          }
          {
            exact Hp.
          }
        }
      }
      {
        intros ev0 p Hev Hp.
        eapply Hsent.
        {
          simpl.
          right.
          exact Hev.
        }
        {
          exact Hp.
        }
      }
    }
  Qed.

  Lemma mcp_parametric_initialized_network_packets_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net : McpParametricNetworkT) :
    @initialized_timed_execution McpParametricTimedParamsT tr net ->
    (forall ev p,
      In ev tr ->
      In p (@event_sent_packets McpParametricTimedParamsT ev) ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr t (tp_body p)) ->
    mcp_parametric_network_packets_sigs_safe tr t net.
  Proof.
    intros Hexec Hsent.
    unfold initialized_timed_execution in Hexec.
    eapply mcp_parametric_timed_step_star_preserves_network_packets_sigs_safe.
    {
      exact Hexec.
    }
    {
      apply mcp_parametric_initial_network_packets_sigs_safe.
    }
    {
      exact Hsent.
    }
  Qed.

  Lemma mcp_parametric_byzantine_net_handler_preserves_sigs_safe
      (KeySafe : PrivateKey -> Prop)
      (SignatureSafe : Sig -> Prop) :
    (forall key slot root,
      KeySafe key ->
      SignatureSafe (sign_proposal_root_with_key key slot root)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_entry_with_key key entry)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_fallback_entry_with_key key entry)) ->
    (forall key slot,
      KeySafe key ->
      SignatureSafe (sign_fallback_slot_with_key key slot)) ->
    (forall key slot entries,
      KeySafe key ->
      SignatureSafe (sign_commit_entries_with_key key slot entries)) ->
    McpParametricAdversaryEnvironmentT ->
    forall me src msg st outputs st' sent,
      @MessageSigsSafe
        Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
        Sig SignatureSafe msg ->
      @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st ->
      mcp_parametric_byzantine_net_handler
        sign_proposal_root_with_key
        sign_entry_with_key sign_fallback_entry_with_key
        sign_fallback_slot_with_key sign_commit_entries_with_key
        valid_chunk_message valid_vote_message valid_fast_metablock
        valid_commit_vote valid_fallback_vote
        valid_mvba_input valid_mvba_certificate
        byzantine_net_handler me src msg st = (outputs, st', sent) ->
      @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st' /\
      @SentMessagesSigsSafe
        Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
        Sig SignatureSafe sent.
  Proof.
    intros Hsign_root Hsign_entry Hsign_fallback_entry
      Hsign_fallback_slot Hsign_commit Henv me src msg st outputs st' sent
      Hmsg Hst Hhandler.
    unfold mcp_parametric_byzantine_net_handler in Hhandler.
    eapply byzantine_net_handler_preserves_safe.
    {
      exact Hsign_root.
    }
    {
      exact Hsign_entry.
    }
    {
      exact Hsign_fallback_entry.
    }
    {
      exact Hsign_fallback_slot.
    }
    {
      exact Hsign_commit.
    }
    {
      exact (mcp_parametric_byzantine_handlers Henv).
    }
    {
      exact Hmsg.
    }
    {
      exact Hst.
    }
    {
      exact Hhandler.
    }
  Qed.

  Lemma mcp_parametric_byzantine_input_handler_preserves_sigs_safe
      (KeySafe : PrivateKey -> Prop)
      (SignatureSafe : Sig -> Prop) :
    (forall key slot root,
      KeySafe key ->
      SignatureSafe (sign_proposal_root_with_key key slot root)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_entry_with_key key entry)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_fallback_entry_with_key key entry)) ->
    (forall key slot,
      KeySafe key ->
      SignatureSafe (sign_fallback_slot_with_key key slot)) ->
    (forall key slot entries,
      KeySafe key ->
      SignatureSafe (sign_commit_entries_with_key key slot entries)) ->
    McpParametricAdversaryEnvironmentT ->
    forall me inp st outputs st' sent,
      @InputSigsSafe
        Validator Payload Root MvbaCert Sig SignatureSafe inp ->
      @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st ->
      mcp_parametric_byzantine_input_handler
        sign_proposal_root_with_key
        sign_entry_with_key sign_fallback_entry_with_key
        sign_fallback_slot_with_key sign_commit_entries_with_key
        valid_chunk_message valid_vote_message valid_fast_metablock
        valid_commit_vote valid_fallback_vote
        valid_mvba_input valid_mvba_certificate
        byzantine_input_handler me inp st = (outputs, st', sent) ->
      @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st' /\
      @SentMessagesSigsSafe
        Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
        Sig SignatureSafe sent.
  Proof.
    intros Hsign_root Hsign_entry Hsign_fallback_entry
      Hsign_fallback_slot Hsign_commit Henv me inp st outputs st' sent
      Hinp Hst Hhandler.
    unfold mcp_parametric_byzantine_input_handler in Hhandler.
    eapply byzantine_input_handler_preserves_safe.
    {
      exact Hsign_root.
    }
    {
      exact Hsign_entry.
    }
    {
      exact Hsign_fallback_entry.
    }
    {
      exact Hsign_fallback_slot.
    }
    {
      exact Hsign_commit.
    }
    {
      exact (mcp_parametric_byzantine_handlers Henv).
    }
    {
      exact Hinp.
    }
    {
      exact Hst.
    }
    {
      exact Hhandler.
    }
  Qed.

  Lemma mcp_parametric_byzantine_startup_handler_preserves_sigs_safe
      (KeySafe : PrivateKey -> Prop)
      (SignatureSafe : Sig -> Prop) :
    (forall key slot root,
      KeySafe key ->
      SignatureSafe (sign_proposal_root_with_key key slot root)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_entry_with_key key entry)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_fallback_entry_with_key key entry)) ->
    (forall key slot,
      KeySafe key ->
      SignatureSafe (sign_fallback_slot_with_key key slot)) ->
    (forall key slot entries,
      KeySafe key ->
      SignatureSafe (sign_commit_entries_with_key key slot entries)) ->
    McpParametricAdversaryEnvironmentT ->
    forall me st outputs st' sent timer_commands,
      @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st ->
      mcp_parametric_byzantine_startup_handler
        sign_proposal_root_with_key
        sign_entry_with_key sign_fallback_entry_with_key
        sign_fallback_slot_with_key sign_commit_entries_with_key
        valid_chunk_message valid_vote_message valid_fast_metablock
        valid_commit_vote valid_fallback_vote
        valid_mvba_input valid_mvba_certificate
        byzantine_startup_handler me st =
        (outputs, st', sent, timer_commands) ->
      @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st' /\
      @SentMessagesSigsSafe
        Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
        Sig SignatureSafe sent.
  Proof.
    intros Hsign_root Hsign_entry Hsign_fallback_entry
      Hsign_fallback_slot Hsign_commit Henv me st outputs st' sent
      timer_commands Hst Hhandler.
    unfold mcp_parametric_byzantine_startup_handler in Hhandler.
    eapply byzantine_startup_handler_preserves_safe.
    {
      exact Hsign_root.
    }
    {
      exact Hsign_entry.
    }
    {
      exact Hsign_fallback_entry.
    }
    {
      exact Hsign_fallback_slot.
    }
    {
      exact Hsign_commit.
    }
    {
      exact (mcp_parametric_byzantine_handlers Henv).
    }
    {
      exact Hst.
    }
    {
      exact Hhandler.
    }
  Qed.

  Lemma mcp_parametric_byzantine_timer_handler_preserves_sigs_safe
      (KeySafe : PrivateKey -> Prop)
      (SignatureSafe : Sig -> Prop) :
    (forall key slot root,
      KeySafe key ->
      SignatureSafe (sign_proposal_root_with_key key slot root)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_entry_with_key key entry)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_fallback_entry_with_key key entry)) ->
    (forall key slot,
      KeySafe key ->
      SignatureSafe (sign_fallback_slot_with_key key slot)) ->
    (forall key slot entries,
      KeySafe key ->
      SignatureSafe (sign_commit_entries_with_key key slot entries)) ->
    McpParametricAdversaryEnvironmentT ->
    forall me tm st outputs st' sent timer_commands,
      @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st ->
      mcp_parametric_byzantine_timer_handler
        sign_proposal_root_with_key
        sign_entry_with_key sign_fallback_entry_with_key
        sign_fallback_slot_with_key sign_commit_entries_with_key
        valid_chunk_message valid_vote_message valid_fast_metablock
        valid_commit_vote valid_fallback_vote
        valid_mvba_input valid_mvba_certificate
        byzantine_timer_handler me tm st =
        (outputs, st', sent, timer_commands) ->
      @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st' /\
      @SentMessagesSigsSafe
        Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
        Sig SignatureSafe sent.
  Proof.
    intros Hsign_root Hsign_entry Hsign_fallback_entry
      Hsign_fallback_slot Hsign_commit Henv me tm st outputs st' sent
      timer_commands Hst Hhandler.
    unfold mcp_parametric_byzantine_timer_handler in Hhandler.
    eapply byzantine_timer_handler_preserves_safe.
    {
      exact Hsign_root.
    }
    {
      exact Hsign_entry.
    }
    {
      exact Hsign_fallback_entry.
    }
    {
      exact Hsign_fallback_slot.
    }
    {
      exact Hsign_commit.
    }
    {
      exact (mcp_parametric_byzantine_handlers Henv).
    }
    {
      exact Hst.
    }
    {
      exact Hhandler.
    }
  Qed.

  Lemma mcp_signature_vote_provenance_by_time_monotone
      (tr : list McpParametricEventT) (t t' : nat) (sig : Sig) :
    t <= t' ->
    mcp_signature_vote_provenance_by_time tr t sig ->
    mcp_signature_vote_provenance_by_time tr t' sig.
  Proof.
    intros Hle Hprov s signed Hsig Hslot Hhonest.
    eapply mcp_signed_entry_sent_by_signer_by_time_monotone.
    {
      exact Hle.
    }
    {
      eapply Hprov.
      {
        exact Hsig.
      }
      {
        exact Hslot.
      }
      {
        exact Hhonest.
      }
    }
  Qed.

  Lemma mcp_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall sigA sigB,
      mcp_signature_safe_R SignatureSafe sigA sigB ->
      mcp_signature_safe_R SignatureSafe' sigA sigB.
  Proof.
    intros Himpl sigA sigB Hsafe.
    destruct Hsafe as [Heq Hsig].
    split.
    {
      exact Heq.
    }
    {
      exact (Himpl sigB Hsig).
    }
  Qed.

  Lemma signed_entry_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall signedA signedB,
      @SignedEntry_R Validator Root Sig Sig
        (mcp_signature_safe_R SignatureSafe) signedA signedB ->
      @SignedEntry_R Validator Root Sig Sig
        (mcp_signature_safe_R SignatureSafe') signedA signedB.
  Proof.
    intros Himpl signedA signedB Hsigned.
    destruct Hsigned as [Hentry Hvoter Hsig].
    constructor.
    {
      exact Hentry.
    }
    {
      exact Hvoter.
    }
    {
      eapply mcp_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hsig.
      }
    }
  Qed.

  Lemma chunk_header_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall headerA headerB,
      @ChunkHeader_R Validator Root Sig Sig
        (mcp_signature_safe_R SignatureSafe) headerA headerB ->
      @ChunkHeader_R Validator Root Sig Sig
        (mcp_signature_safe_R SignatureSafe') headerA headerB.
  Proof.
    intros Himpl headerA headerB Hheader.
    destruct Hheader as [Hslot Hproposer Hroot Hsig].
    constructor.
    {
      exact Hslot.
    }
    {
      exact Hproposer.
    }
    {
      exact Hroot.
    }
    {
      eapply mcp_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hsig.
      }
    }
  Qed.

  Lemma chunk_message_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall chunkA chunkB,
      @ChunkMessage_R Validator Root Chunk MerkleProof Sig Sig
        (mcp_signature_safe_R SignatureSafe) chunkA chunkB ->
      @ChunkMessage_R Validator Root Chunk MerkleProof Sig Sig
        (mcp_signature_safe_R SignatureSafe') chunkA chunkB.
  Proof.
    intros Himpl chunkA chunkB Hchunk.
    destruct Hchunk as [Hheader Hrecipient Hchunk_payload Hproof].
    constructor.
    {
      eapply chunk_header_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hheader.
      }
    }
    {
      exact Hrecipient.
    }
    {
      exact Hchunk_payload.
    }
    {
      exact Hproof.
    }
  Qed.

  Lemma forall2_signed_entry_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall signedA signedB,
      Forall2
        (@SignedEntry_R Validator Root Sig Sig
          (mcp_signature_safe_R SignatureSafe))
        signedA signedB ->
      Forall2
        (@SignedEntry_R Validator Root Sig Sig
          (mcp_signature_safe_R SignatureSafe'))
        signedA signedB.
  Proof.
    intros Himpl signedA signedB Hforall.
    induction Hforall as [| signed1 signed2 signedA signedB
      Hsigned _ IH].
    {
      constructor.
    }
    {
      constructor.
      {
        eapply signed_entry_signature_safe_R_impl.
        {
          exact Himpl.
        }
        {
          exact Hsigned.
        }
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma forall2_chunk_message_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall chunksA chunksB,
      Forall2
        (@ChunkMessage_R Validator Root Chunk MerkleProof Sig Sig
          (mcp_signature_safe_R SignatureSafe))
        chunksA chunksB ->
      Forall2
        (@ChunkMessage_R Validator Root Chunk MerkleProof Sig Sig
          (mcp_signature_safe_R SignatureSafe'))
        chunksA chunksB.
  Proof.
    intros Himpl chunksA chunksB Hforall.
    induction Hforall as [| chunk1 chunk2 chunksA chunksB Hchunk _ IH].
    {
      constructor.
    }
    {
      constructor.
      {
        eapply chunk_message_signature_safe_R_impl.
        {
          exact Himpl.
        }
        {
          exact Hchunk.
        }
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma vote_message_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall voteA voteB,
      @VoteMessage_R Validator Root Chunk MerkleProof Sig Sig
        (mcp_signature_safe_R SignatureSafe) voteA voteB ->
      @VoteMessage_R Validator Root Chunk MerkleProof Sig Sig
        (mcp_signature_safe_R SignatureSafe') voteA voteB.
  Proof.
    intros Himpl voteA voteB Hvote.
    destruct Hvote as [Hslot Hvoter Hentries Hchunks].
    constructor.
    {
      exact Hslot.
    }
    {
      exact Hvoter.
    }
    {
      eapply forall2_signed_entry_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hentries.
      }
    }
    {
      eapply forall2_chunk_message_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hchunks.
      }
    }
  Qed.

  Lemma option_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall sigA sigB,
      @option_sig_R Sig Sig
        (mcp_signature_safe_R SignatureSafe) sigA sigB ->
      @option_sig_R Sig Sig
        (mcp_signature_safe_R SignatureSafe') sigA sigB.
  Proof.
    intros Himpl sigA sigB Hopt.
    destruct sigA as [sigA |], sigB as [sigB |];
      simpl in Hopt |- *; try contradiction; try exact I.
    eapply mcp_signature_safe_R_impl.
    {
      exact Himpl.
    }
    {
      exact Hopt.
    }
  Qed.

  Lemma fallback_path_vote_record_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall voteA voteB,
      @FallbackPathVoteRecord_R Validator Sig Sig
        (mcp_signature_safe_R SignatureSafe) voteA voteB ->
      @FallbackPathVoteRecord_R Validator Sig Sig
        (mcp_signature_safe_R SignatureSafe') voteA voteB.
  Proof.
    intros Himpl voteA voteB Hvote.
    destruct Hvote as [Hslot Hvoter Hsig].
    constructor.
    {
      exact Hslot.
    }
    {
      exact Hvoter.
    }
    {
      eapply mcp_signature_safe_R_impl; eauto.
    }
  Qed.

  Lemma option_list_fallback_path_vote_record_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall votesA votesB,
      option_list_R
        (@FallbackPathVoteRecord_R Validator Sig Sig
          (mcp_signature_safe_R SignatureSafe))
        votesA votesB ->
      option_list_R
        (@FallbackPathVoteRecord_R Validator Sig Sig
          (mcp_signature_safe_R SignatureSafe'))
        votesA votesB.
  Proof.
    intros Himpl votesA votesB Hvotes.
    destruct votesA as [votesA |], votesB as [votesB |];
      simpl in Hvotes |- *; try contradiction; try exact I.
    induction Hvotes as [| voteA voteB votesA votesB Hvote _ IH].
    {
      constructor.
    }
    {
      constructor.
      {
        eapply fallback_path_vote_record_signature_safe_R_impl; eauto.
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma evidence_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall evA evB,
      @Evidence_R Validator Root Sig Sig
        (mcp_signature_safe_R SignatureSafe) evA evB ->
      @Evidence_R Validator Root Sig Sig
        (mcp_signature_safe_R SignatureSafe') evA evB.
  Proof.
    intros Himpl evA evB Hev.
    induction Hev as
      [ entry votesA votesB Hvotes
      | entry voter sigA sigB proposer_sigA proposer_sigB
        Hsig Hproposer_sig
      | entry votesA votesB Hvotes
      | slot proposer root1 sig1A sig1B root2 sig2A sig2B Hsig1 Hsig2 ].
    {
      constructor.
      eapply forall2_signed_entry_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hvotes.
      }
    }
    {
      constructor.
      {
        eapply mcp_signature_safe_R_impl.
        {
          exact Himpl.
        }
        {
          exact Hsig.
        }
      }
      {
        eapply option_signature_safe_R_impl.
        {
          exact Himpl.
        }
        {
          exact Hproposer_sig.
        }
      }
    }
    {
      constructor.
      eapply forall2_signed_entry_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hvotes.
      }
    }
    {
      constructor.
      {
        eapply mcp_signature_safe_R_impl.
        {
          exact Himpl.
        }
        {
          exact Hsig1.
        }
      }
      {
        eapply mcp_signature_safe_R_impl.
        {
          exact Himpl.
        }
        {
          exact Hsig2.
        }
      }
    }
  Qed.

  Lemma evidence_item_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall itemA itemB,
      @EvidenceItem_R Validator Root Sig Sig
        (mcp_signature_safe_R SignatureSafe) itemA itemB ->
      @EvidenceItem_R Validator Root Sig Sig
        (mcp_signature_safe_R SignatureSafe') itemA itemB.
  Proof.
    intros Himpl itemA itemB Hitem.
    destruct Hitem as [Hproposer Hevidence].
    split.
    {
      exact Hproposer.
    }
    {
      eapply evidence_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hevidence.
      }
    }
  Qed.

  Lemma forall2_evidence_item_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall itemsA itemsB,
      Forall2
        (@EvidenceItem_R Validator Root Sig Sig
          (mcp_signature_safe_R SignatureSafe))
        itemsA itemsB ->
      Forall2
        (@EvidenceItem_R Validator Root Sig Sig
          (mcp_signature_safe_R SignatureSafe'))
        itemsA itemsB.
  Proof.
    intros Himpl itemsA itemsB Hitems.
    induction Hitems as [| itemA itemB itemsA itemsB Hitem _ IH].
    {
      constructor.
    }
    {
      constructor.
      {
        eapply evidence_item_signature_safe_R_impl.
        {
          exact Himpl.
        }
        {
          exact Hitem.
        }
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma metablock_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall mbA mbB,
      @MetaBlock_R Validator Root Sig Sig
        (mcp_signature_safe_R SignatureSafe) mbA mbB ->
      @MetaBlock_R Validator Root Sig Sig
        (mcp_signature_safe_R SignatureSafe') mbA mbB.
  Proof.
    intros Himpl mbA mbB Hmb.
    destruct Hmb as [Hslot Hevidence Hfallback].
    constructor.
    {
      exact Hslot.
    }
    {
      eapply forall2_evidence_item_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hevidence.
      }
    }
    {
      eapply option_list_fallback_path_vote_record_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hfallback.
      }
    }
  Qed.

  Lemma commit_vote_record_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall voteA voteB,
      @CommitVoteRecord_R Validator Root Share Sig Sig
        (mcp_signature_safe_R SignatureSafe) voteA voteB ->
      @CommitVoteRecord_R Validator Root Share Sig Sig
        (mcp_signature_safe_R SignatureSafe') voteA voteB.
  Proof.
    intros Himpl voteA voteB Hvote.
    destruct Hvote as [Hslot Hvoter Hentries Hsig Hshare].
    constructor.
    {
      exact Hslot.
    }
    {
      exact Hvoter.
    }
    {
      exact Hentries.
    }
    {
      eapply mcp_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hsig.
      }
    }
    {
      exact Hshare.
    }
  Qed.

  Lemma fallback_vote_message_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall voteA voteB,
      @FallbackVoteMessage_R Validator Root Sig Sig
        (mcp_signature_safe_R SignatureSafe) voteA voteB ->
      @FallbackVoteMessage_R Validator Root Sig Sig
        (mcp_signature_safe_R SignatureSafe') voteA voteB.
  Proof.
    intros Himpl voteA voteB Hvote.
    destruct Hvote as [Hslot Hvoter Hsig Hevidence].
    constructor.
    {
      exact Hslot.
    }
    {
      exact Hvoter.
    }
    {
      eapply mcp_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hsig.
      }
    }
    {
      eapply forall2_evidence_item_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hevidence.
      }
    }
  Qed.

  Lemma fallback_commit_vote_record_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall voteA voteB,
      @FallbackCommitVoteRecord_R Validator Root Share Sig Sig
        (mcp_signature_safe_R SignatureSafe) voteA voteB ->
      @FallbackCommitVoteRecord_R Validator Root Share Sig Sig
        (mcp_signature_safe_R SignatureSafe') voteA voteB.
  Proof.
    intros Himpl voteA voteB Hvote.
    destruct Hvote as [Hslot Hvoter Hentries Hdomain Hentries_sig Hshare].
    constructor.
    {
      exact Hslot.
    }
    {
      exact Hvoter.
    }
    {
      exact Hentries.
    }
    {
      eapply mcp_signature_safe_R_impl; eauto.
    }
    {
      eapply mcp_signature_safe_R_impl; eauto.
    }
    {
      exact Hshare.
    }
  Qed.

  Lemma forall2_fallback_commit_vote_record_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall votesA votesB,
      Forall2
        (@FallbackCommitVoteRecord_R Validator Root Share Sig Sig
          (mcp_signature_safe_R SignatureSafe))
        votesA votesB ->
      Forall2
        (@FallbackCommitVoteRecord_R Validator Root Share Sig Sig
          (mcp_signature_safe_R SignatureSafe'))
        votesA votesB.
  Proof.
    intros Himpl votesA votesB Hvotes.
    induction Hvotes as [| voteA voteB votesA votesB Hvote _ IH].
    {
      constructor.
    }
    {
      constructor.
      {
        eapply fallback_commit_vote_record_signature_safe_R_impl; eauto.
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma buffered_message_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall msgA msgB,
      @BufferedMcpMessage_R
        Validator Root Chunk MerkleProof Share
        Sig Sig (mcp_signature_safe_R SignatureSafe) msgA msgB ->
      @BufferedMcpMessage_R
        Validator Root Chunk MerkleProof Share
        Sig Sig (mcp_signature_safe_R SignatureSafe') msgA msgB.
  Proof.
    intros Himpl msgA msgB Hmsg.
    induction Hmsg as
      [ voteA voteB Hvote
      | s mbA mbB Hmb
      | voteA voteB Hvote
      | voteA voteB Hvote
      | voteA voteB Hvote ].
    {
      constructor.
      eapply vote_message_signature_safe_R_impl; eauto.
    }
    {
      constructor.
      eapply metablock_signature_safe_R_impl; eauto.
    }
    {
      constructor.
      eapply commit_vote_record_signature_safe_R_impl; eauto.
    }
    {
      constructor.
      eapply fallback_vote_message_signature_safe_R_impl; eauto.
    }
    {
      constructor.
      eapply fallback_commit_vote_record_signature_safe_R_impl; eauto.
    }
  Qed.

  Lemma message_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall msgA msgB,
      @McpMessage_R
        Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
        Sig Sig (mcp_signature_safe_R SignatureSafe) msgA msgB ->
      @McpMessage_R
        Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
        Sig Sig (mcp_signature_safe_R SignatureSafe') msgA msgB.
  Proof.
    intros Himpl msgA msgB Hmsg.
    induction Hmsg as
      [ chunkA chunkB Hchunk
      | voteA voteB Hvote
      | s mbA mbB Hmb
      | voteA voteB Hvote
      | s entries cert
      | voteA voteB Hvote
      | voteA voteB Hvote
      | s entries certA certB Hcert
      | s mbA mbB cert Hmb
      | original_src bufferedA bufferedB Hbuffered ].
    {
      constructor.
      eapply chunk_message_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hchunk.
      }
    }
    {
      constructor.
      eapply vote_message_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hvote.
      }
    }
    {
      constructor.
      eapply metablock_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hmb.
      }
    }
    {
      constructor.
      eapply commit_vote_record_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hvote.
      }
    }
    {
      constructor.
    }
    {
      constructor.
      eapply fallback_vote_message_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hvote.
      }
    }
    {
      constructor.
      eapply fallback_commit_vote_record_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hvote.
      }
    }
    {
      constructor.
      eapply forall2_fallback_commit_vote_record_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hcert.
      }
    }
    {
      constructor.
      eapply metablock_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hmb.
      }
    }
    {
      constructor.
      eapply buffered_message_signature_safe_R_impl; eauto.
    }
  Qed.

  Lemma input_signature_safe_R_impl
      (SignatureSafe SignatureSafe' : Sig -> Prop) :
    (forall sig, SignatureSafe sig -> SignatureSafe' sig) ->
    forall inpA inpB,
      @McpInput_R
        Validator Payload Root MvbaCert Sig Sig
        (mcp_signature_safe_R SignatureSafe) inpA inpB ->
      @McpInput_R
        Validator Payload Root MvbaCert Sig Sig
        (mcp_signature_safe_R SignatureSafe') inpA inpB.
  Proof.
    intros Himpl inpA inpB Hinp.
    induction Hinp as [proposal | s | s mbA mbB cert Hmb].
    {
      constructor.
    }
    {
      constructor.
    }
    {
      constructor.
      eapply metablock_signature_safe_R_impl.
      {
        exact Himpl.
      }
      {
        exact Hmb.
      }
    }
  Qed.

  Lemma mcp_vote_sigs_safe_for_vote_provenance_by_time_monotone
      (tr : list McpParametricEventT) (t t' : nat)
      (vote : VoteMessageT Sig) :
    t <= t' ->
    mcp_vote_sigs_safe_for_vote_provenance_by_time tr t vote ->
    mcp_vote_sigs_safe_for_vote_provenance_by_time tr t' vote.
  Proof.
    intros Hle Hvote.
    unfold mcp_vote_sigs_safe_for_vote_provenance_by_time in *.
    eapply vote_message_signature_safe_R_impl.
    {
      intros sig Hsig.
      eapply mcp_signature_vote_provenance_by_time_monotone.
      {
        exact Hle.
      }
      {
        exact Hsig.
      }
    }
    {
      exact Hvote.
    }
  Qed.

  Lemma mcp_vote_list_sigs_safe_for_vote_provenance_by_time_monotone
      (tr : list McpParametricEventT) (t t' : nat)
      (votes : list (VoteMessageT Sig)) :
    t <= t' ->
    Forall
      (mcp_vote_sigs_safe_for_vote_provenance_by_time tr t)
      votes ->
    Forall
      (mcp_vote_sigs_safe_for_vote_provenance_by_time tr t')
      votes.
  Proof.
    intros Hle Hvotes.
    induction Hvotes as [| vote votes Hvote _ IH].
    {
      constructor.
    }
    {
      constructor.
      {
        eapply mcp_vote_sigs_safe_for_vote_provenance_by_time_monotone.
        {
          exact Hle.
        }
        {
          exact Hvote.
        }
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma mcp_message_sigs_safe_for_vote_provenance_by_time_monotone
      (tr : list McpParametricEventT) (t t' : nat)
      (msg : McpMessageT Sig) :
    t <= t' ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t' msg.
  Proof.
    intros Hle Hmsg.
    unfold mcp_message_sigs_safe_for_vote_provenance_by_time in *.
    eapply message_signature_safe_R_impl.
    {
      intros sig Hsig.
      eapply mcp_signature_vote_provenance_by_time_monotone.
      {
        exact Hle.
      }
      {
        exact Hsig.
      }
    }
    {
      exact Hmsg.
    }
  Qed.

  Lemma mcp_evidence_item_sigs_safe_for_vote_provenance_by_time_monotone
      (tr : list McpParametricEventT) (t t' : nat)
      (item : Validator * EvidenceT Sig) :
    t <= t' ->
    mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t item ->
    mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t' item.
  Proof.
    intros Hle Hitem.
    unfold mcp_evidence_item_sigs_safe_for_vote_provenance_by_time in *.
    eapply evidence_item_signature_safe_R_impl.
    {
      intros sig Hsig.
      eapply mcp_signature_vote_provenance_by_time_monotone.
      {
        exact Hle.
      }
      {
        exact Hsig.
      }
    }
    {
      exact Hitem.
    }
  Qed.

  Lemma mcp_lookup_evidence_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (proposer : Validator) (old_evidence : EvidenceT Sig)
      (evidence : list (Validator * EvidenceT Sig)) :
    Forall
      (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
      evidence ->
    lookup_evidence proposer evidence = Some old_evidence ->
    mcp_evidence_item_sigs_safe_for_vote_provenance_by_time
      tr t (proposer, old_evidence).
  Proof.
    intros Hsafe.
    induction Hsafe as [| item evidence Hitem _ IH];
      intros Hlookup.
    {
      simpl in Hlookup.
      discriminate.
    }
    {
      destruct item as [p ev].
      simpl in Hlookup.
      case_bool_decide.
      {
        subst p.
        inversion Hlookup; subst old_evidence; clear Hlookup.
        exact Hitem.
      }
      {
        eapply IH.
        exact Hlookup.
      }
    }
  Qed.

  Lemma mcp_insert_evidence_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (item : Validator * EvidenceT Sig)
      (evidence : list (Validator * EvidenceT Sig)) :
    mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t item ->
    Forall
      (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
      evidence ->
    Forall
      (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
      (insert_evidence s item evidence).
  Proof.
    intros Hitem Hevidence.
    unfold insert_evidence.
    destruct item as [proposer ev].
    destruct (evidence_for_slot_proposer s proposer ev).
    {
      destruct (lookup_evidence proposer evidence) as [old |].
      {
        destruct (bool_decide (evidence_rank old < evidence_rank ev)).
        {
          constructor.
          {
            exact Hitem.
          }
          {
            exact Hevidence.
          }
        }
        {
          exact Hevidence.
        }
      }
      {
        constructor.
        {
          exact Hitem.
        }
        {
          exact Hevidence.
        }
      }
    }
    {
      exact Hevidence.
    }
  Qed.

  Lemma mcp_merge_evidence_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (items evidence : list (Validator * EvidenceT Sig)) :
    Forall
      (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
      items ->
    Forall
      (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
      evidence ->
    Forall
      (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
      (merge_evidence s items evidence).
  Proof.
    intros Hitems.
    revert evidence.
    induction Hitems as [| item items Hitem _ IH];
      intros evidence Hevidence.
    {
      exact Hevidence.
    }
    {
      simpl.
      eapply IH.
      eapply mcp_insert_evidence_sigs_safe_for_vote_provenance_by_time.
      {
        exact Hitem.
      }
      {
        exact Hevidence.
      }
    }
  Qed.

  Lemma mcp_insert_fallback_harvested_evidence_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (item : Validator * EvidenceT Sig)
      (evidence : list (Validator * EvidenceT Sig)) :
    mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t item ->
    Forall
      (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
      evidence ->
    Forall
      (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
      (insert_fallback_harvested_evidence s item evidence).
  Proof.
    intros Hitem Hevidence.
    unfold insert_fallback_harvested_evidence.
    destruct item as [proposer ev].
    destruct ev.
    {
      eapply mcp_insert_evidence_sigs_safe_for_vote_provenance_by_time.
      {
        exact Hitem.
      }
      {
        exact Hevidence.
      }
    }
    {
      exact Hevidence.
    }
    {
      exact Hevidence.
    }
    {
      exact Hevidence.
    }
  Qed.

  Lemma mcp_merge_fallback_harvested_evidence_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (items evidence : list (Validator * EvidenceT Sig)) :
    Forall
      (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
      items ->
    Forall
      (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
      evidence ->
    Forall
      (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
      (merge_fallback_harvested_evidence s items evidence).
  Proof.
    intros Hitems.
    revert evidence.
    induction Hitems as [| item items Hitem _ IH];
      intros evidence Hevidence.
    {
      exact Hevidence.
    }
    {
      simpl.
      eapply IH.
      eapply
        mcp_insert_fallback_harvested_evidence_sigs_safe_for_vote_provenance_by_time.
      {
        exact Hitem.
      }
      {
        exact Hevidence.
      }
    }
  Qed.

  Lemma mcp_input_sigs_safe_for_vote_provenance_by_time_monotone
      (tr : list McpParametricEventT) (t t' : nat)
      (inp : McpInputT Sig) :
    t <= t' ->
    mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp ->
    mcp_input_sigs_safe_for_vote_provenance_by_time tr t' inp.
  Proof.
    intros Hle Hinp.
    unfold mcp_input_sigs_safe_for_vote_provenance_by_time in *.
    eapply input_signature_safe_R_impl.
    {
      intros sig Hsig.
      eapply mcp_signature_vote_provenance_by_time_monotone.
      {
        exact Hle.
      }
      {
        exact Hsig.
      }
    }
    {
      exact Hinp.
    }
  Qed.

  Lemma mcp_record_vote_preserves_slot_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : VoteMessageT Sig) (slot_state : McpSlotStateT Sig) :
    mcp_vote_sigs_safe_for_vote_provenance_by_time tr t vote ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t (record_vote vote slot_state).
  Proof.
    intros Hvote Hslot.
    unfold mcp_slot_votes_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_vote.
    destruct (vote_seen vote (mss_votes slot_state)).
    {
      exact Hslot.
    }
    {
      simpl.
      constructor.
      {
        exact Hvote.
      }
      {
        exact Hslot.
      }
    }
  Qed.

  Lemma lookup_slot_state_upsert_same
      (s : SlotT) (slot_state : McpSlotStateT Sig)
      (states : list (SlotT * McpSlotStateT Sig)) :
    lookup_slot_state s (upsert_slot_state s slot_state states) =
    Some slot_state.
  Proof.
    induction states as [| [s' old_slot_state] states IH].
    {
      simpl.
      rewrite bool_decide_eq_true_2 by reflexivity.
      reflexivity.
    }
    {
      simpl.
      destruct (decide (s' = s)) as [Heq|Hneq].
      {
        subst s'.
        rewrite bool_decide_eq_true_2 by reflexivity.
        simpl.
        rewrite bool_decide_eq_true_2 by reflexivity.
        reflexivity.
      }
      {
        rewrite bool_decide_eq_false_2 by exact Hneq.
        simpl.
        rewrite bool_decide_eq_false_2 by exact Hneq.
        exact IH.
      }
    }
  Qed.

  Lemma lookup_slot_state_upsert_other
      (target s : SlotT) (slot_state : McpSlotStateT Sig)
      (states : list (SlotT * McpSlotStateT Sig)) :
    target <> s ->
    lookup_slot_state target (upsert_slot_state s slot_state states) =
    lookup_slot_state target states.
  Proof.
    intro Hneq.
    induction states as [| [s' old_slot_state] states IH].
    {
      simpl.
      rewrite bool_decide_eq_false_2.
      {
        reflexivity.
      }
      {
        intro Heq.
        apply Hneq.
        symmetry.
        exact Heq.
      }
    }
    {
      simpl.
      destruct (decide (s' = s)) as [Heq|Hs_ne].
      {
        subst s'.
        rewrite bool_decide_eq_true_2 by reflexivity.
        simpl.
        repeat rewrite bool_decide_eq_false_2.
        {
          reflexivity.
        }
        {
          intro Heq.
          apply Hneq.
          symmetry.
          exact Heq.
        }
      }
      {
        rewrite bool_decide_eq_false_2 by exact Hs_ne.
        simpl.
        destruct (decide (s' = target)) as [Heq|Ht_ne].
        {
          rewrite bool_decide_eq_true_2 by exact Heq.
          reflexivity.
        }
        {
          rewrite bool_decide_eq_false_2 by exact Ht_ne.
          exact IH.
        }
      }
    }
  Qed.

  Lemma mcp_put_slot_state_preserves_local_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (slot_state : McpSlotStateT Sig)
      (st : McpLocalStateT Sig) :
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time
      tr t (put_slot_state s slot_state st).
  Proof.
    intros Hlocal Hslot target.
    destruct (decide (target = s)) as [Heq|Hneq].
    {
      subst target.
      unfold get_slot_state, put_slot_state.
      simpl.
      rewrite lookup_slot_state_upsert_same.
      exact Hslot.
    }
    {
      unfold get_slot_state, put_slot_state.
      simpl.
      rewrite lookup_slot_state_upsert_other.
      {
        apply Hlocal.
      }
      {
        exact Hneq.
      }
    }
  Qed.

  Lemma mcp_buffer_message_for_slot_preserves_local_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (should_buffer : bool) (s : SlotT) (src : Validator)
      (msg : BufferedMcpMessageT Sig) (st : McpLocalStateT Sig) :
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time
      tr t (buffer_message_for_slot should_buffer s src msg st).
  Proof.
    intros Hlocal.
    unfold buffer_message_for_slot.
    eapply mcp_put_slot_state_preserves_local_votes_sigs_safe.
    {
      exact Hlocal.
    }
    {
      unfold mcp_slot_votes_sigs_safe_for_vote_provenance_by_time.
      unfold set_buffered_messages.
      simpl.
      apply Hlocal.
    }
  Qed.

  Lemma mcp_record_vote_preserves_local_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (vote : VoteMessageT Sig)
      (st : McpLocalStateT Sig) :
    mcp_vote_sigs_safe_for_vote_provenance_by_time tr t vote ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time
      tr t (put_slot_state s (record_vote vote (get_slot_state s st)) st).
  Proof.
    intros Hvote Hlocal.
    eapply mcp_put_slot_state_preserves_local_votes_sigs_safe.
    {
      apply Hlocal.
    }
    {
      eapply mcp_record_vote_preserves_slot_votes_sigs_safe.
      {
        exact Hvote.
      }
      {
        apply Hlocal.
      }
    }
  Qed.

  Lemma mcp_record_chunk_preserves_slot_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (eligible_for_vote : bool) (chunk : ChunkMessageT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t (record_chunk eligible_for_vote chunk slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_votes_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_chunk.
    destruct (chunk_seen chunk (mss_chunks slot_state)).
    {
      exact Hsafe.
    }
    {
      simpl.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_put_slot_state_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (slot_state : McpSlotStateT Sig)
      (st : McpLocalStateT Sig) :
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (put_slot_state s slot_state st).
  Proof.
    intros Hlocal Hslot target.
    destruct (decide (target = s)) as [Heq|Hneq].
    {
      subst target.
      unfold get_slot_state, put_slot_state.
      simpl.
      rewrite lookup_slot_state_upsert_same.
      exact Hslot.
    }
    {
      unfold get_slot_state, put_slot_state.
      simpl.
      rewrite lookup_slot_state_upsert_other.
      {
        apply Hlocal.
      }
      {
        exact Hneq.
      }
    }
  Qed.

  Lemma mcp_buffer_message_for_slot_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (should_buffer : bool) (s : SlotT) (src : Validator)
      (msg : BufferedMcpMessageT Sig) (st : McpLocalStateT Sig) :
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (buffer_message_for_slot should_buffer s src msg st).
  Proof.
    intros Hlocal.
    unfold buffer_message_for_slot.
    eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
    {
      exact Hlocal.
    }
    {
      unfold mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time.
      unfold set_buffered_messages.
      simpl.
      apply Hlocal.
    }
  Qed.

  Lemma mcp_put_slot_state_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (slot_state : McpSlotStateT Sig)
      (st : McpLocalStateT Sig) :
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (put_slot_state s slot_state st).
  Proof.
    intros Hlocal Hslot target.
    destruct (decide (target = s)) as [Heq|Hneq].
    {
      subst target.
      unfold get_slot_state, put_slot_state.
      simpl.
      rewrite lookup_slot_state_upsert_same.
      exact Hslot.
    }
    {
      unfold get_slot_state, put_slot_state.
      simpl.
      rewrite lookup_slot_state_upsert_other.
      {
        apply Hlocal.
      }
      {
        exact Hneq.
      }
    }
  Qed.

  Lemma mcp_buffer_message_for_slot_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (should_buffer : bool) (s : SlotT) (src : Validator)
      (msg : BufferedMcpMessageT Sig) (st : McpLocalStateT Sig) :
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (buffer_message_for_slot should_buffer s src msg st).
  Proof.
    intros Hlocal.
    unfold buffer_message_for_slot.
    eapply mcp_put_slot_state_preserves_local_evidence_sigs_safe.
    {
      exact Hlocal.
    }
    {
      unfold mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time.
      unfold set_buffered_messages.
      simpl.
      apply Hlocal.
    }
  Qed.

  Lemma mcp_put_slot_state_preserves_local_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (slot_state : McpSlotStateT Sig)
      (st : McpLocalStateT Sig) :
    mcp_local_buffered_messages_sigs_safe tr t st ->
    mcp_slot_buffered_messages_sigs_safe tr t slot_state ->
    mcp_local_buffered_messages_sigs_safe
      tr t (put_slot_state s slot_state st).
  Proof.
    intros Hlocal Hslot target.
    destruct (decide (target = s)) as [Heq|Hneq].
    {
      subst target.
      unfold get_slot_state, put_slot_state.
      simpl.
      rewrite lookup_slot_state_upsert_same.
      exact Hslot.
    }
    {
      unfold get_slot_state, put_slot_state.
      simpl.
      rewrite lookup_slot_state_upsert_other.
      {
        apply Hlocal.
      }
      {
        exact Hneq.
      }
    }
  Qed.

  Lemma mcp_buffer_message_for_slot_preserves_local_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (should_buffer : bool) (s : SlotT) (src : Validator)
      (msg : BufferedMcpMessageT Sig) (st : McpLocalStateT Sig) :
    mcp_buffered_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    mcp_local_buffered_messages_sigs_safe tr t st ->
    mcp_local_buffered_messages_sigs_safe
      tr t (buffer_message_for_slot should_buffer s src msg st).
  Proof.
    intros Hmsg Hlocal.
    unfold buffer_message_for_slot.
    eapply mcp_put_slot_state_preserves_local_buffered_messages_sigs_safe.
    {
      exact Hlocal.
    }
    {
      specialize (Hlocal s).
      unfold mcp_slot_buffered_messages_sigs_safe in *.
      unfold set_buffered_messages.
      destruct should_buffer; simpl.
      {
        constructor.
        {
          exact Hmsg.
        }
        {
          exact Hlocal.
        }
      }
      {
        exact Hlocal.
      }
    }
  Qed.

  Lemma mcp_record_chunk_preserves_slot_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (eligible : bool) (chunk : ChunkMessageT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_buffered_messages_sigs_safe tr t slot_state ->
    mcp_slot_buffered_messages_sigs_safe
      tr t (record_chunk eligible chunk slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_buffered_messages_sigs_safe in *.
    unfold record_chunk.
    destruct (chunk_seen chunk (mss_chunks slot_state)); simpl;
      exact Hsafe.
  Qed.

  Lemma mcp_record_vote_preserves_slot_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : VoteMessageT Sig) (slot_state : McpSlotStateT Sig) :
    mcp_slot_buffered_messages_sigs_safe tr t slot_state ->
    mcp_slot_buffered_messages_sigs_safe
      tr t (record_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_buffered_messages_sigs_safe in *.
    unfold record_vote.
    destruct (vote_seen vote (mss_votes slot_state)); simpl;
      exact Hsafe.
  Qed.

  Lemma mcp_record_commit_vote_preserves_slot_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : CommitVoteRecordT Sig) (slot_state : McpSlotStateT Sig) :
    mcp_slot_buffered_messages_sigs_safe tr t slot_state ->
    mcp_slot_buffered_messages_sigs_safe
      tr t (record_commit_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_buffered_messages_sigs_safe in *.
    unfold record_commit_vote.
    destruct (commit_vote_seen vote (mss_commit_votes slot_state)); simpl;
      exact Hsafe.
  Qed.

  Lemma mcp_record_fallback_vote_preserves_slot_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : FallbackVoteMessageT Sig) (slot_state : McpSlotStateT Sig) :
    mcp_slot_buffered_messages_sigs_safe tr t slot_state ->
    mcp_slot_buffered_messages_sigs_safe
      tr t (record_fallback_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_buffered_messages_sigs_safe in *.
    unfold record_fallback_vote.
    destruct (fallback_vote_seen vote (mss_fallback_votes slot_state)); simpl;
      exact Hsafe.
  Qed.

  Lemma mcp_record_fallback_commit_vote_preserves_slot_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : @FallbackCommitVoteRecord Validator Root Share Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_buffered_messages_sigs_safe tr t slot_state ->
    mcp_slot_buffered_messages_sigs_safe
      tr t (record_fallback_commit_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_buffered_messages_sigs_safe in *.
    unfold record_fallback_commit_vote.
    destruct
      (fallback_commit_vote_seen vote
         (mss_fallback_commit_votes slot_state));
      simpl;
      exact Hsafe.
  Qed.

  Lemma mcp_slot_vote_phase_step_preserves_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    slot_vote_phase_step
      validators decrypt_share
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      me now s slot_state = (slot_state', sent) ->
    mcp_slot_buffered_messages_sigs_safe tr t slot_state ->
    mcp_slot_buffered_messages_sigs_safe tr t slot_state'.
  Proof.
    intros Hstep Hsafe.
    unfold slot_vote_phase_step in Hstep.
    case_bool_decide;
      inversion Hstep; subst; clear Hstep;
      exact Hsafe.
  Qed.

  Lemma mcp_slot_fallback_phase_step_preserves_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    slot_fallback_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      me now s slot_state = (slot_state', sent) ->
    mcp_slot_buffered_messages_sigs_safe tr t slot_state ->
    mcp_slot_buffered_messages_sigs_safe tr t slot_state'.
  Proof.
    intros Hstep Hsafe.
    unfold slot_fallback_phase_step in Hstep.
    case_bool_decide.
    {
      destruct
        (fallback_vote_and_messages_for
           validators
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me s slot_state)
        as [fallback_vote sent_chunks].
      inversion Hstep; subst; clear Hstep.
      eapply
        mcp_record_fallback_vote_preserves_slot_buffered_messages_sigs_safe.
      exact Hsafe.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_slot_mvba_phase_step_preserves_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outputs : list (McpOutputT Sig)) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state = (slot_state', outputs) ->
    mcp_slot_buffered_messages_sigs_safe tr t slot_state ->
    mcp_slot_buffered_messages_sigs_safe tr t slot_state'.
  Proof.
    intros Hstep Hsafe.
    unfold slot_mvba_phase_step in Hstep.
    case_bool_decide.
    {
      destruct
        (try_fallback_metablock s (mss_fallback_votes slot_state))
        as [fallback_mb|] eqn:Hfallback.
      {
        case_bool_decide.
        all:
          destruct
            (fast_metablock_from_evidence s (mss_evidence slot_state))
            as [fast_mb|] eqn:Hfast.
        all: try case_bool_decide.
        all: inversion Hstep; subst; clear Hstep; exact Hsafe.
      }
      {
        destruct
          (fast_metablock_from_evidence s (mss_evidence slot_state))
          as [fast_mb|] eqn:Hfast.
        all: try case_bool_decide.
        all: inversion Hstep; subst; clear Hstep; exact Hsafe.
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_slot_phase_step_preserves_local_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    slot_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    mcp_local_buffered_messages_sigs_safe tr t st ->
    mcp_local_buffered_messages_sigs_safe tr t st'.
  Proof.
    intros Hstep Hsafe.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share
           (mcp_validator_sign_entry
              validator_private_key sign_entry_with_key)
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outputs_mvba] eqn:Hmvba.
      inversion Hstep; subst; clear Hstep.
      eapply mcp_put_slot_state_preserves_local_buffered_messages_sigs_safe.
      {
        exact Hsafe.
      }
      {
        eapply mcp_slot_mvba_phase_step_preserves_buffered_messages_sigs_safe.
        {
          exact Hmvba.
        }
        eapply
          mcp_slot_fallback_phase_step_preserves_buffered_messages_sigs_safe.
        {
          exact Hfallback.
        }
        eapply mcp_slot_vote_phase_step_preserves_buffered_messages_sigs_safe.
        {
          exact Hvote.
        }
        exact (Hsafe s).
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_process_fast_metablock_preserves_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (s : SlotT) (mb : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    process_fast_metablock
      validators recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      me s mb slot_state = (slot_state', outputs, sent) ->
    mcp_slot_buffered_messages_sigs_safe tr t slot_state ->
    mcp_slot_buffered_messages_sigs_safe tr t slot_state'.
  Proof.
    intros Hprocess Hsafe.
    unfold process_fast_metablock in Hprocess.
    case_bool_decide.
    {
      case_bool_decide.
      {
        inversion Hprocess; subst; clear Hprocess.
        unfold mcp_slot_buffered_messages_sigs_safe in *.
        unfold set_path_vote_fast, record_commit_vote.
        destruct
          (commit_vote_seen
             {|
               commit_vote_slot := s;
               commit_vote_voter := me;
               commit_vote_entries := metablock_entries mb;
               commit_vote_signature :=
                 mcp_validator_sign_commit_entries
                   validator_private_key sign_commit_entries_with_key
                   me s (metablock_entries mb);
             |}
             (mss_commit_votes slot_state)) eqn:Hseen;
          simpl;
          rewrite Hseen;
          simpl;
          exact Hsafe.
      }
      {
        inversion Hprocess; subst; clear Hprocess.
        exact Hsafe.
      }
    }
    {
      inversion Hprocess; subst; clear Hprocess.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_process_fast_metablock_and_due_mvba_preserves_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outputs, sent) ->
    mcp_slot_buffered_messages_sigs_safe tr t slot_state ->
    mcp_slot_buffered_messages_sigs_safe tr t slot_state'.
  Proof.
    intros Hprocess Hsafe.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock
         validators recover_proposals
         (mcp_validator_sign_commit_entries
            validator_private_key sign_commit_entries_with_key)
         me s mb slot_state)
      as [[slot_state1 outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outputs_mvba] eqn:Hmvba.
    inversion Hprocess; subst; clear Hprocess.
    eapply mcp_slot_mvba_phase_step_preserves_buffered_messages_sigs_safe.
    {
      exact Hmvba.
    }
    eapply mcp_process_fast_metablock_preserves_buffered_messages_sigs_safe.
    {
      exact Hfast.
    }
    exact Hsafe.
  Qed.

  Lemma mcp_remember_finalization_certificate_preserves_local_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st : McpLocalStateT Sig) :
    mcp_local_buffered_messages_sigs_safe tr t st ->
    mcp_local_buffered_messages_sigs_safe
      tr t (remember_finalization_certificate cert st).
  Proof.
    intros Hsafe.
    unfold mcp_local_buffered_messages_sigs_safe in *.
    intros s.
    exact (Hsafe s).
  Qed.

  Lemma mcp_finalize_retained_certificate_preserves_local_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    finalize_retained_certificate
      validators recover_proposals cert st = (outputs, st', sent) ->
    mcp_local_buffered_messages_sigs_safe tr t st ->
    mcp_local_buffered_messages_sigs_safe tr t st'.
  Proof.
    intros Hfinalize Hsafe.
    unfold finalize_retained_certificate, emit_finalization_outputs in Hfinalize.
    inversion Hfinalize; subst; clear Hfinalize.
    unfold update_slot_state.
    eapply mcp_put_slot_state_preserves_local_buffered_messages_sigs_safe.
    {
      exact Hsafe.
    }
    {
      unfold mcp_slot_buffered_messages_sigs_safe.
      unfold mark_slot_finalized.
      simpl.
      exact (Hsafe (retained_finalization_slot cert)).
    }
  Qed.

  Lemma mcp_record_vote_preserves_slot_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : VoteMessageT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (record_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_vote.
    destruct (vote_seen vote (mss_votes slot_state)).
    {
      exact Hsafe.
    }
    {
      simpl.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_record_commit_vote_preserves_slot_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : CommitVoteRecordT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (record_commit_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_commit_vote.
    destruct (commit_vote_seen vote (mss_commit_votes slot_state)).
    {
      exact Hsafe.
    }
    {
      simpl.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_record_chunk_preserves_slot_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (eligible_for_vote : bool) (chunk : ChunkMessageT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (record_chunk eligible_for_vote chunk slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_chunk.
    destruct (chunk_seen chunk (mss_chunks slot_state)).
    {
      exact Hsafe.
    }
    {
      simpl.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_record_fallback_vote_preserves_slot_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : FallbackVoteMessageT Sig)
      (slot_state : McpSlotStateT Sig) :
    @FallbackVoteMessage_R
      Validator Root Sig Sig
      (mcp_signature_safe_R
         (mcp_signature_vote_provenance_by_time tr t))
      vote vote ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (record_fallback_vote vote slot_state).
  Proof.
    intros Hvote Hsafe.
    unfold mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_fallback_vote.
    destruct (fallback_vote_seen vote (mss_fallback_votes slot_state)).
    {
      exact Hsafe.
    }
    {
      simpl.
      destruct Hvote as [_Hslot _Hvoter _Hsig Hevidence].
      eapply mcp_merge_fallback_harvested_evidence_sigs_safe_for_vote_provenance_by_time.
      {
        apply Forall_forall.
        intros item Hin.
        eapply
          (@forall2_self_in_rel
             (Validator * EvidenceT Sig)
             (@EvidenceItem_R Validator Root Sig Sig
                (mcp_signature_safe_R
                   (mcp_signature_vote_provenance_by_time tr t)))).
        {
          exact Hevidence.
        }
        {
          exact Hin.
        }
      }
      {
        exact Hsafe.
      }
    }
  Qed.

  Lemma mcp_mark_slot_finalized_preserves_slot_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (mark_slot_finalized slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time in *.
    unfold mark_slot_finalized.
    simpl.
    exact Hsafe.
  Qed.

  Lemma mcp_update_slot_state_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (f : McpSlotStateT Sig -> McpSlotStateT Sig)
      (st : McpLocalStateT Sig) :
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    (mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
       tr t (get_slot_state s st) ->
     mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
       tr t (f (get_slot_state s st))) ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (update_slot_state s f st).
  Proof.
    intros Hlocal Hf.
    unfold update_slot_state.
    eapply mcp_put_slot_state_preserves_local_evidence_sigs_safe.
    {
      exact Hlocal.
    }
    {
      apply Hf.
      apply Hlocal.
    }
  Qed.

  Lemma mcp_emit_commit_outputs_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (mb : MetaBlockT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig)) :
    emit_commit_outputs recover_proposals s mb st = (outs, st') ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hemit Hlocal target.
    unfold emit_commit_outputs in Hemit.
    inversion Hemit; subst outs st'; clear Hemit.
    unfold mcp_local_evidence_sigs_safe_for_vote_provenance_by_time in Hlocal.
    unfold get_slot_state.
    simpl.
    apply Hlocal.
  Qed.

  Lemma mcp_set_pending_proposals_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (pending : list ProposalT)
      (st : McpLocalStateT Sig) :
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (set_pending_proposals pending st).
  Proof.
    intros Hlocal s.
    unfold mcp_local_evidence_sigs_safe_for_vote_provenance_by_time in Hlocal.
    unfold get_slot_state, set_pending_proposals.
    simpl.
    apply Hlocal.
  Qed.

  Lemma mcp_add_pending_proposal_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (proposal : ProposalT)
      (st : McpLocalStateT Sig) :
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (add_pending_proposal proposal st).
  Proof.
    intros Hlocal.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    {
      exact Hlocal.
    }
    {
      apply mcp_set_pending_proposals_preserves_local_evidence_sigs_safe.
      exact Hlocal.
    }
  Qed.

  Lemma mcp_add_open_slot_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (st : McpLocalStateT Sig) :
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (add_open_slot s st).
  Proof.
    intros Hlocal.
    unfold add_open_slot.
    destruct (slot_opened s st).
    {
      exact Hlocal.
    }
    {
      fold (put_slot_state s (get_slot_state s st) st).
      eapply mcp_put_slot_state_preserves_local_evidence_sigs_safe.
      {
        exact Hlocal.
      }
      {
        apply Hlocal.
      }
    }
  Qed.

  Lemma mcp_mark_skipped_many_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (slot_nos : list nat) (st : McpLocalStateT Sig) :
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (mark_skipped_many slot_nos st).
  Proof.
    intros Hlocal s.
    unfold mcp_local_evidence_sigs_safe_for_vote_provenance_by_time in Hlocal.
    unfold get_slot_state, mark_skipped_many.
    simpl.
    apply Hlocal.
  Qed.

  Lemma mcp_open_slot_and_skip_lower_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (st : McpLocalStateT Sig) :
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (open_slot_and_skip_lower s st).
  Proof.
    intros Hlocal.
    unfold open_slot_and_skip_lower.
    apply mcp_mark_skipped_many_preserves_local_evidence_sigs_safe.
    apply mcp_add_open_slot_preserves_local_evidence_sigs_safe.
    exact Hlocal.
  Qed.

  Lemma mcp_add_open_slot_preserves_local_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (st : McpLocalStateT Sig) :
    mcp_local_buffered_messages_sigs_safe tr t st ->
    mcp_local_buffered_messages_sigs_safe tr t (add_open_slot s st).
  Proof.
    intros Hlocal.
    unfold add_open_slot.
    destruct (slot_opened s st).
    {
      exact Hlocal.
    }
    {
      fold (put_slot_state s (get_slot_state s st) st).
      eapply mcp_put_slot_state_preserves_local_buffered_messages_sigs_safe.
      {
        exact Hlocal.
      }
      {
        apply Hlocal.
      }
    }
  Qed.

  Lemma mcp_mark_skipped_many_preserves_local_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (slot_nos : list nat) (st : McpLocalStateT Sig) :
    mcp_local_buffered_messages_sigs_safe tr t st ->
    mcp_local_buffered_messages_sigs_safe
      tr t (mark_skipped_many slot_nos st).
  Proof.
    intros Hlocal s.
    unfold mcp_local_buffered_messages_sigs_safe in Hlocal.
    unfold get_slot_state, mark_skipped_many.
    simpl.
    apply Hlocal.
  Qed.

  Lemma mcp_open_slot_and_skip_lower_preserves_local_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (st : McpLocalStateT Sig) :
    mcp_local_buffered_messages_sigs_safe tr t st ->
    mcp_local_buffered_messages_sigs_safe
      tr t (open_slot_and_skip_lower s st).
  Proof.
    intros Hlocal.
    unfold open_slot_and_skip_lower.
    apply mcp_mark_skipped_many_preserves_local_buffered_messages_sigs_safe.
    apply mcp_add_open_slot_preserves_local_buffered_messages_sigs_safe.
    exact Hlocal.
  Qed.

  Lemma mcp_record_chunk_preserves_slot_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (eligible_for_vote : bool) (chunk : ChunkMessageT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_chunk_sigs_safe_for_vote_provenance_by_time tr t chunk ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (record_chunk eligible_for_vote chunk slot_state).
  Proof.
    intros Hchunk Hsafe.
    unfold mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_chunk.
    destruct Hsafe as [Hchunks Hvote_chunks].
    destruct (chunk_seen chunk (mss_chunks slot_state)).
    {
      split.
      {
        exact Hchunks.
      }
      {
        exact Hvote_chunks.
      }
    }
    {
      simpl.
      split.
      {
        constructor.
        {
          exact Hchunk.
        }
        {
          exact Hchunks.
        }
      }
      {
        destruct eligible_for_vote.
        {
          destruct (mss_own_vote_sent slot_state).
          {
            exact Hvote_chunks.
          }
          {
            simpl.
            destruct (chunk_seen chunk (mss_vote_chunks slot_state)).
            {
              exact Hvote_chunks.
            }
            {
              constructor.
              {
                exact Hchunk.
              }
              {
                exact Hvote_chunks.
              }
            }
          }
        }
        {
          exact Hvote_chunks.
        }
      }
    }
  Qed.

  Lemma mcp_record_chunk_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (eligible_for_vote : bool)
      (chunk : ChunkMessageT Sig) (st : McpLocalStateT Sig) :
    mcp_chunk_sigs_safe_for_vote_provenance_by_time tr t chunk ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
      tr t
      (put_slot_state
         s (record_chunk eligible_for_vote chunk (get_slot_state s st)) st).
  Proof.
    intros Hchunk Hlocal.
    eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
    {
      exact Hlocal.
    }
    {
      eapply mcp_record_chunk_preserves_slot_chunks_sigs_safe.
      {
        exact Hchunk.
      }
      {
        apply Hlocal.
      }
    }
  Qed.

  Lemma mcp_chunks_for_vote_preserves_chunk_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (s : SlotT)
      (chunks : list (ChunkMessageT Sig)) :
    Forall
      (mcp_chunk_sigs_safe_for_vote_provenance_by_time tr t)
      chunks ->
    Forall
      (mcp_chunk_sigs_safe_for_vote_provenance_by_time tr t)
      (chunks_for_vote me s chunks).
  Proof.
    intros Hchunks.
    unfold chunks_for_vote.
    apply Forall_forall.
    intros chunk Hin.
    apply filter_In in Hin.
    destruct Hin as [Hin _Hfilter].
    rewrite Forall_forall in Hchunks.
    eapply Hchunks.
    exact Hin.
  Qed.

  Lemma mcp_vote_message_for_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (s : SlotT)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    Forall
      (mcp_chunk_sigs_safe_for_vote_provenance_by_time tr t)
      (vote_message_chunks
         (vote_message_for decrypt_share
            (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
            me s slot_state)).
  Proof.
    intros Hslot.
    destruct Hslot as [_Hchunks Hvote_chunks].
    unfold vote_message_for.
    simpl.
    eapply mcp_chunks_for_vote_preserves_chunk_sigs_safe.
    exact Hvote_chunks.
  Qed.

  Lemma mcp_record_vote_preserves_slot_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : VoteMessageT Sig) (slot_state : McpSlotStateT Sig) :
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (record_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_vote.
    destruct (vote_seen vote (mss_votes slot_state)).
    {
      exact Hsafe.
    }
    {
      simpl.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_record_commit_vote_preserves_slot_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : CommitVoteRecordT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (record_commit_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_commit_vote.
    destruct (commit_vote_seen vote (mss_commit_votes slot_state)).
    {
      exact Hsafe.
    }
    {
      simpl.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_record_fallback_vote_preserves_slot_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : FallbackVoteMessageT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (record_fallback_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_fallback_vote.
    destruct (fallback_vote_seen vote (mss_fallback_votes slot_state)).
    {
      exact Hsafe.
    }
    {
      simpl.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_mark_slot_finalized_preserves_slot_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (mark_slot_finalized slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time in *.
    unfold mark_slot_finalized.
    simpl.
    exact Hsafe.
  Qed.

  Lemma mcp_update_slot_state_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (f : McpSlotStateT Sig -> McpSlotStateT Sig)
      (st : McpLocalStateT Sig) :
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    (mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
       tr t (get_slot_state s st) ->
     mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
       tr t (f (get_slot_state s st))) ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (update_slot_state s f st).
  Proof.
    intros Hlocal Hf.
    unfold update_slot_state.
    eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
    {
      exact Hlocal.
    }
    {
      apply Hf.
      apply Hlocal.
    }
  Qed.

  Lemma mcp_set_pending_proposals_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (pending : list ProposalT)
      (st : McpLocalStateT Sig) :
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (set_pending_proposals pending st).
  Proof.
    intros Hlocal s.
    unfold mcp_local_chunks_sigs_safe_for_vote_provenance_by_time in Hlocal.
    unfold get_slot_state, set_pending_proposals.
    simpl.
    apply Hlocal.
  Qed.

  Lemma mcp_add_pending_proposal_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (proposal : ProposalT)
      (st : McpLocalStateT Sig) :
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (add_pending_proposal proposal st).
  Proof.
    intros Hlocal.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    {
      exact Hlocal.
    }
    {
      apply mcp_set_pending_proposals_preserves_local_chunks_sigs_safe.
      exact Hlocal.
    }
  Qed.

  Lemma mcp_add_open_slot_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (st : McpLocalStateT Sig) :
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (add_open_slot s st).
  Proof.
    intros Hlocal.
    unfold add_open_slot.
    destruct (slot_opened s st).
    {
      exact Hlocal.
    }
    {
      fold (put_slot_state s (get_slot_state s st) st).
      eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
      {
        exact Hlocal.
      }
      {
        apply Hlocal.
      }
    }
  Qed.

  Lemma mcp_mark_skipped_many_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (slot_nos : list nat) (st : McpLocalStateT Sig) :
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (mark_skipped_many slot_nos st).
  Proof.
    intros Hlocal s.
    unfold mcp_local_chunks_sigs_safe_for_vote_provenance_by_time in Hlocal.
    unfold get_slot_state, mark_skipped_many.
    simpl.
    apply Hlocal.
  Qed.

  Lemma mcp_open_slot_and_skip_lower_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (st : McpLocalStateT Sig) :
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (open_slot_and_skip_lower s st).
  Proof.
    intros Hlocal.
    unfold open_slot_and_skip_lower.
    apply mcp_mark_skipped_many_preserves_local_chunks_sigs_safe.
    apply mcp_add_open_slot_preserves_local_chunks_sigs_safe.
    exact Hlocal.
  Qed.

  Lemma mcp_emit_commit_outputs_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (mb : MetaBlockT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig)) :
    emit_commit_outputs recover_proposals s mb st = (outs, st') ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hemit Hlocal target.
    unfold emit_commit_outputs in Hemit.
    inversion Hemit; subst outs st'; clear Hemit.
    unfold mcp_local_chunks_sigs_safe_for_vote_provenance_by_time in Hlocal.
    unfold get_slot_state.
    simpl.
    apply Hlocal.
  Qed.

  Lemma mcp_finalize_retained_certificate_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    finalize_retained_certificate validators recover_proposals cert st =
      (outs, st', sent) ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hfinalize Hlocal.
    unfold finalize_retained_certificate, emit_finalization_outputs
      in Hfinalize.
    inversion Hfinalize; subst outs st' sent; clear Hfinalize.
    eapply mcp_update_slot_state_preserves_local_chunks_sigs_safe.
    {
      intros target.
      unfold mcp_local_chunks_sigs_safe_for_vote_provenance_by_time in Hlocal.
      unfold get_slot_state.
      simpl.
      apply Hlocal.
    }
    {
      apply mcp_mark_slot_finalized_preserves_slot_chunks_sigs_safe.
    }
  Qed.

  Lemma mcp_finalize_retained_certificate_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    finalize_retained_certificate validators recover_proposals cert st =
      (outs, st', sent) ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hfinalize Hlocal.
    unfold finalize_retained_certificate, emit_finalization_outputs
      in Hfinalize.
    inversion Hfinalize; subst outs st' sent; clear Hfinalize.
    eapply mcp_update_slot_state_preserves_local_evidence_sigs_safe.
    {
      intros target.
      unfold mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
        in Hlocal.
      unfold get_slot_state.
      simpl.
      apply Hlocal.
    }
    {
      apply mcp_mark_slot_finalized_preserves_slot_evidence_sigs_safe.
    }
  Qed.

  Lemma mcp_record_commit_vote_preserves_slot_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : CommitVoteRecordT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t (record_commit_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_votes_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_commit_vote.
    destruct (commit_vote_seen vote (mss_commit_votes slot_state)).
    {
      exact Hsafe.
    }
    {
      simpl.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_record_fallback_vote_preserves_slot_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : FallbackVoteMessageT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t (record_fallback_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_votes_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_fallback_vote.
    destruct (fallback_vote_seen vote (mss_fallback_votes slot_state)).
    {
      exact Hsafe.
    }
    {
      simpl.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_mark_slot_finalized_preserves_slot_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t (mark_slot_finalized slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_votes_sigs_safe_for_vote_provenance_by_time in *.
    unfold mark_slot_finalized.
    simpl.
    exact Hsafe.
  Qed.

  Lemma mcp_update_slot_state_preserves_local_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (f : McpSlotStateT Sig -> McpSlotStateT Sig)
      (st : McpLocalStateT Sig) :
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    (mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
       tr t (get_slot_state s st) ->
     mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
       tr t (f (get_slot_state s st))) ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time
      tr t (update_slot_state s f st).
  Proof.
    intros Hlocal Hf.
    unfold update_slot_state.
    eapply mcp_put_slot_state_preserves_local_votes_sigs_safe.
    {
      exact Hlocal.
    }
    {
      apply Hf.
      apply Hlocal.
    }
  Qed.

  Lemma mcp_emit_commit_outputs_preserves_local_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (mb : MetaBlockT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig)) :
    emit_commit_outputs recover_proposals s mb st = (outs, st') ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hemit Hlocal.
    unfold emit_commit_outputs in Hemit.
    inversion Hemit; subst outs st'; clear Hemit.
    intros target.
    unfold mcp_local_votes_sigs_safe_for_vote_provenance_by_time in Hlocal.
    unfold get_slot_state.
    simpl.
    apply Hlocal.
  Qed.

  Lemma mcp_finalize_retained_certificate_preserves_local_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    finalize_retained_certificate validators recover_proposals cert st =
      (outs, st', sent) ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hfinalize Hlocal.
    unfold finalize_retained_certificate, emit_finalization_outputs
      in Hfinalize.
    inversion Hfinalize; subst outs st' sent; clear Hfinalize.
    eapply mcp_update_slot_state_preserves_local_votes_sigs_safe.
    {
      intros target.
      unfold mcp_local_votes_sigs_safe_for_vote_provenance_by_time in Hlocal.
      unfold get_slot_state.
      simpl.
      apply Hlocal.
    }
    {
      apply mcp_mark_slot_finalized_preserves_slot_votes_sigs_safe.
    }
  Qed.

  Lemma mcp_vote_packet_self_vote_provenance_by_time
      (tr : list McpParametricEventT) (ev : McpParametricEventT)
      (p : @timed_packet McpParametricTimedParamsT)
      (vote : VoteMessageT Sig) :
    In ev tr ->
    In p (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_sender p = vote_message_voter vote ->
    tp_src p = vote_message_voter vote ->
    tp_body p = MMsgVote vote ->
    tp_sent_at p = te_time ev ->
    mcp_vote_message_vote_provenance_by_time
      tr (te_time ev) vote.
  Proof.
    intros Hev Hp Hsender Hsrc Hbody Hsent_at.
    unfold mcp_vote_message_vote_provenance_by_time.
    eapply mcp_vote_packet_self_message_vote_provenance.
    {
      exact Hev.
    }
    {
      exact Hp.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hbody.
    }
    {
      exact Hsent_at.
    }
  Qed.

  Lemma mcp_forall_forall2_self
      {A : Type} (R : A -> A -> Prop) (xs : list A) :
    Forall (fun x => R x x) xs ->
    Forall2 R xs xs.
  Proof.
    induction 1 as [| x xs Hx _ IH].
    {
      constructor.
    }
    {
      constructor.
      {
        exact Hx.
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma mcp_forall2_self_forall
      {A : Type} (R : A -> A -> Prop) (xs : list A) :
    Forall2 R xs xs ->
    Forall (fun x => R x x) xs.
  Proof.
    revert xs.
    induction xs as [| x xs IH]; intros Hforall2.
    {
      constructor.
    }
    {
      inversion Hforall2; subst; clear Hforall2.
      constructor.
      {
        assumption.
      }
      {
        apply IH.
        assumption.
      }
    }
  Qed.

  Lemma mcp_vote_message_for_entries_sigs_safe_from_self_packet
      (tr : list McpParametricEventT) (ev : McpParametricEventT)
      (p : @timed_packet McpParametricTimedParamsT)
      (me : Validator) (s : SlotT) (slot_state : McpSlotStateT Sig) :
    McpParametricAdversaryEnvironmentT ->
    In ev tr ->
    In p (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_sender p = me ->
    tp_src p = me ->
    tp_body p =
      MMsgVote
        (vote_message_for decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me s slot_state) ->
    tp_sent_at p = te_time ev ->
    @honest_node Validator node_is_honest me ->
    Forall2
      (@SignedEntry_R Validator Root Sig Sig
        (mcp_signature_safe_R
           (mcp_signature_vote_provenance_by_time tr (te_time ev))))
      (vote_message_entries
         (vote_message_for decrypt_share
            (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
            me s slot_state))
      (vote_message_entries
         (vote_message_for decrypt_share
            (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
            me s slot_state)).
  Proof.
    intros Henv Hev Hp Hsender Hsrc Hbody Hsent_at Hhonest_me.
    apply mcp_forall_forall2_self.
    apply Forall_forall.
    intros signed0 Hin_signed0.
    unfold vote_message_for in Hin_signed0.
    simpl in Hin_signed0.
    unfold signed_entries_for_vote in Hin_signed0.
    apply in_map_iff in Hin_signed0.
    destruct Hin_signed0 as [proposer [Hsigned0 Hin_proposer]].
    subst signed0.
    constructor; simpl; try reflexivity.
    split.
    {
      reflexivity.
    }
    {
      unfold mcp_signature_vote_provenance_by_time.
      intros s_interpreted signed Hsig Hslot Hhonest_signed.
      pose proof
        (mcp_parametric_honest_entry_signature_binding
           (signer:=me)
           Henv
           (entry_for_proposer
              me s (mss_vote_chunks slot_state) proposer)
           signed Hhonest_me Hhonest_signed Hsig)
        as [Hvoter Hentry].
      assert
        (Hsigned :
          signed =
          mkSignedEntry
            (entry_for_proposer
               me s (mss_vote_chunks slot_state) proposer)
            me
            (sign_entry_with_key
               (validator_private_key me)
               (entry_for_proposer
                  me s (mss_vote_chunks slot_state) proposer))).
      {
        destruct signed as [entry_signed voter_signed sig_signed].
        simpl in *.
        subst.
        reflexivity.
      }
      subst signed.
      exists
        (vote_message_for decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me s slot_state).
      split.
      {
        unfold mcp_vote_message_carries_signed_entry.
        simpl.
        split.
        {
          simpl in Hslot.
          exact Hslot.
        }
        split.
        {
          unfold vote_message_for.
          simpl.
          unfold signed_entries_for_vote.
          apply in_map_iff.
          exists proposer.
          split.
          {
            reflexivity.
          }
          {
            exact Hin_proposer.
          }
        }
        {
          reflexivity.
        }
      }
      {
        unfold mcp_vote_message_sent_by_time.
        simpl.
        split.
        {
          reflexivity.
        }
        exists ev, p.
        split.
        {
          exact Hev.
        }
        split.
        {
          apply PeanoNat.Nat.le_refl.
        }
        split.
        {
          exact Hp.
        }
        split.
        {
          exact Hsender.
        }
        split.
        {
          exact Hsrc.
        }
        split.
        {
          exact Hbody.
        }
        {
          exact Hsent_at.
        }
      }
    }
  Qed.

  Lemma mcp_vote_message_for_sigs_safe_from_self_packet
      (tr : list McpParametricEventT) (ev : McpParametricEventT)
      (p : @timed_packet McpParametricTimedParamsT)
      (me : Validator) (s : SlotT) (slot_state : McpSlotStateT Sig) :
    McpParametricAdversaryEnvironmentT ->
    In ev tr ->
    In p (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_sender p = me ->
    tp_src p = me ->
    tp_body p =
      MMsgVote
        (vote_message_for decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me s slot_state) ->
    tp_sent_at p = te_time ev ->
    @honest_node Validator node_is_honest me ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr (te_time ev) slot_state ->
    mcp_vote_sigs_safe_for_vote_provenance_by_time
      tr (te_time ev)
      (vote_message_for decrypt_share
         (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
         me s slot_state).
  Proof.
    intros Henv Hev Hp Hsender Hsrc Hbody Hsent_at Hhonest_me Hchunks.
    unfold mcp_vote_sigs_safe_for_vote_provenance_by_time.
    constructor; simpl; try reflexivity.
    {
      eapply mcp_vote_message_for_entries_sigs_safe_from_self_packet.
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
        exact Hsender.
      }
      {
        exact Hsrc.
      }
      {
        exact Hbody.
      }
      {
        exact Hsent_at.
      }
      {
        exact Hhonest_me.
      }
    }
    {
      apply mcp_forall_forall2_self.
      eapply mcp_vote_message_for_chunks_sigs_safe.
      exact Hchunks.
    }
  Qed.

  Lemma mcp_vote_message_for_sigs_safe_from_self_packet_by_time
      (tr : list McpParametricEventT) (t : nat)
      (ev : McpParametricEventT)
      (p : @timed_packet McpParametricTimedParamsT)
      (me : Validator) (s : SlotT) (slot_state : McpSlotStateT Sig) :
    McpParametricAdversaryEnvironmentT ->
    te_time ev <= t ->
    In ev tr ->
    In p (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_sender p = me ->
    tp_src p = me ->
    tp_body p =
      MMsgVote
        (vote_message_for decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me s slot_state) ->
    tp_sent_at p = te_time ev ->
    @honest_node Validator node_is_honest me ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_vote_sigs_safe_for_vote_provenance_by_time
      tr t
      (vote_message_for decrypt_share
         (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
         me s slot_state).
  Proof.
    intros Henv Hle Hev Hp Hsender Hsrc Hbody Hsent_at Hhonest_me Hchunks.
    unfold mcp_vote_sigs_safe_for_vote_provenance_by_time.
    constructor; simpl; try reflexivity.
    {
      eapply forall2_signed_entry_signature_safe_R_impl.
      {
        intros sig Hsafe.
        eapply mcp_signature_vote_provenance_by_time_monotone.
        {
          exact Hle.
        }
        {
          exact Hsafe.
        }
      }
      {
        eapply mcp_vote_message_for_entries_sigs_safe_from_self_packet.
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
          exact Hsender.
        }
        {
          exact Hsrc.
        }
        {
          exact Hbody.
        }
        {
          exact Hsent_at.
        }
        {
          exact Hhonest_me.
        }
      }
    }
    {
      apply mcp_forall_forall2_self.
      eapply mcp_vote_message_for_chunks_sigs_safe.
      exact Hchunks.
    }
  Qed.

  Lemma mcp_record_vote_preserves_slot_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (vote : VoteMessageT Sig) (slot_state : McpSlotStateT Sig) :
    mcp_vote_message_vote_provenance_by_time tr t vote ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_vote_provenance_by_time
      tr t (record_vote vote slot_state).
  Proof.
    intros Hvote Hslot.
    unfold mcp_slot_votes_vote_provenance_by_time in *.
    unfold record_vote.
    destruct (vote_seen vote (mss_votes slot_state)).
    {
      exact Hslot.
    }
    {
      simpl.
      constructor.
      {
        exact Hvote.
      }
      {
        exact Hslot.
      }
    }
  Qed.

  Lemma mcp_put_slot_state_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (slot_state : McpSlotStateT Sig)
      (st : McpLocalStateT Sig) :
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state ->
    mcp_local_votes_vote_provenance_by_time
      tr t (put_slot_state s slot_state st).
  Proof.
    intros Hlocal Hslot target.
    destruct (decide (target = s)) as [Heq|Hneq].
    {
      subst target.
      unfold get_slot_state, put_slot_state.
      simpl.
      rewrite lookup_slot_state_upsert_same.
      exact Hslot.
    }
    {
      unfold get_slot_state, put_slot_state.
      simpl.
      rewrite lookup_slot_state_upsert_other.
      {
        apply Hlocal.
      }
      {
        exact Hneq.
      }
    }
  Qed.

  Lemma mcp_record_vote_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (vote : VoteMessageT Sig)
      (st : McpLocalStateT Sig) :
    mcp_vote_message_vote_provenance_by_time tr t vote ->
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time
      tr t (put_slot_state s (record_vote vote (get_slot_state s st)) st).
  Proof.
    intros Hvote Hlocal.
    eapply mcp_put_slot_state_preserves_local_votes_vote_provenance_by_time.
    {
      apply Hlocal.
    }
    {
      eapply mcp_record_vote_preserves_slot_votes_vote_provenance_by_time.
      {
        exact Hvote.
      }
      {
        apply Hlocal.
      }
    }
  Qed.

  Lemma mcp_record_chunk_preserves_slot_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (eligible_for_vote : bool) (chunk : ChunkMessageT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_votes_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_vote_provenance_by_time
      tr t (record_chunk eligible_for_vote chunk slot_state).
  Proof.
    intros Hprovenance.
    unfold mcp_slot_votes_vote_provenance_by_time in *.
    unfold record_chunk.
    destruct (chunk_seen chunk (mss_chunks slot_state)).
    {
      exact Hprovenance.
    }
    {
      simpl.
      exact Hprovenance.
    }
  Qed.

  Lemma mcp_record_commit_vote_preserves_slot_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (vote : CommitVoteRecordT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_votes_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_vote_provenance_by_time
      tr t (record_commit_vote vote slot_state).
  Proof.
    intros Hprovenance.
    unfold mcp_slot_votes_vote_provenance_by_time in *.
    unfold record_commit_vote.
    destruct (commit_vote_seen vote (mss_commit_votes slot_state)).
    {
      exact Hprovenance.
    }
    {
      simpl.
      exact Hprovenance.
    }
  Qed.

  Lemma mcp_record_fallback_vote_preserves_slot_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (vote : FallbackVoteMessageT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_votes_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_vote_provenance_by_time
      tr t (record_fallback_vote vote slot_state).
  Proof.
    intros Hprovenance.
    unfold mcp_slot_votes_vote_provenance_by_time in *.
    unfold record_fallback_vote.
    destruct (fallback_vote_seen vote (mss_fallback_votes slot_state)).
    {
      exact Hprovenance.
    }
    {
      simpl.
      exact Hprovenance.
    }
  Qed.

  Lemma mcp_record_fallback_commit_vote_preserves_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : @FallbackCommitVoteRecord Validator Root Share Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (MMsgFallbackCommitVote vote) ->
    mcp_slot_fallback_commit_votes_sigs_safe tr t slot_state ->
    mcp_slot_fallback_commit_votes_sigs_safe
      tr t (record_fallback_commit_vote vote slot_state).
  Proof.
    intros Hvote Hsafe.
    unfold mcp_message_sigs_safe_for_vote_provenance_by_time in Hvote.
    inversion Hvote; subst.
    match goal with
    | Hrel : @FallbackCommitVoteRecord_R _ _ _ _ _ _ _ |- _ =>
        unfold mcp_slot_fallback_commit_votes_sigs_safe;
        unfold record_fallback_commit_vote;
        destruct
          (fallback_commit_vote_seen
             vote (mss_fallback_commit_votes slot_state));
        simpl;
        [exact Hsafe | constructor; assumption]
    end.
  Qed.

  Lemma mcp_record_fallback_commit_vote_preserves_slot_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : @FallbackCommitVoteRecord Validator Root Share Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t (record_fallback_commit_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_votes_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_fallback_commit_vote.
    destruct
      (fallback_commit_vote_seen
         vote (mss_fallback_commit_votes slot_state));
      simpl;
      exact Hsafe.
  Qed.

  Lemma mcp_record_fallback_commit_vote_preserves_slot_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : @FallbackCommitVoteRecord Validator Root Share Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t (record_fallback_commit_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_fallback_commit_vote.
    destruct
      (fallback_commit_vote_seen
         vote (mss_fallback_commit_votes slot_state));
      simpl;
      exact Hsafe.
  Qed.

  Lemma mcp_record_fallback_commit_vote_preserves_slot_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : @FallbackCommitVoteRecord Validator Root Share Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time tr t slot_state ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t (record_fallback_commit_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time in *.
    unfold record_fallback_commit_vote.
    destruct
      (fallback_commit_vote_seen
         vote (mss_fallback_commit_votes slot_state));
      simpl;
      exact Hsafe.
  Qed.

  Lemma mcp_put_slot_state_preserves_local_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (slot_state : McpSlotStateT Sig)
      (st : McpLocalStateT Sig) :
    mcp_local_fallback_commit_votes_sigs_safe tr t st ->
    mcp_slot_fallback_commit_votes_sigs_safe tr t slot_state ->
    mcp_local_fallback_commit_votes_sigs_safe
      tr t (put_slot_state s slot_state st).
  Proof.
    intros Hlocal Hslot target.
    destruct (decide (target = s)) as [Heq | Hneq].
    {
      subst target.
      unfold get_slot_state, put_slot_state.
      simpl.
      rewrite lookup_slot_state_upsert_same.
      exact Hslot.
    }
    {
      unfold get_slot_state, put_slot_state.
      simpl.
      rewrite lookup_slot_state_upsert_other by exact Hneq.
      apply Hlocal.
    }
  Qed.

  Lemma mcp_buffer_message_for_slot_preserves_local_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (should_buffer : bool) (s : SlotT) (src : Validator)
      (msg : BufferedMcpMessageT Sig) (st : McpLocalStateT Sig) :
    mcp_local_fallback_commit_votes_sigs_safe tr t st ->
    mcp_local_fallback_commit_votes_sigs_safe
      tr t (buffer_message_for_slot should_buffer s src msg st).
  Proof.
    intros Hlocal.
    unfold buffer_message_for_slot.
    eapply mcp_put_slot_state_preserves_local_fallback_commit_sigs_safe.
    {
      exact Hlocal.
    }
    {
      unfold mcp_slot_fallback_commit_votes_sigs_safe.
      unfold set_buffered_messages.
      simpl.
      apply Hlocal.
    }
  Qed.

  Lemma mcp_update_slot_state_preserves_local_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (f : McpSlotStateT Sig -> McpSlotStateT Sig)
      (st : McpLocalStateT Sig) :
    mcp_local_fallback_commit_votes_sigs_safe tr t st ->
    (mcp_slot_fallback_commit_votes_sigs_safe
       tr t (get_slot_state s st) ->
     mcp_slot_fallback_commit_votes_sigs_safe
       tr t (f (get_slot_state s st))) ->
    mcp_local_fallback_commit_votes_sigs_safe
      tr t (update_slot_state s f st).
  Proof.
    intros Hlocal Hf.
    unfold update_slot_state.
    apply mcp_put_slot_state_preserves_local_fallback_commit_sigs_safe.
    {
      exact Hlocal.
    }
    {
      apply Hf.
      apply Hlocal.
    }
  Qed.

  Lemma mcp_emit_commit_outputs_preserves_local_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (mb : MetaBlockT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig)) :
    emit_commit_outputs recover_proposals s mb st = (outs, st') ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st'.
  Proof.
    intros Hemit Hlocal target.
    unfold emit_commit_outputs in Hemit.
    inversion Hemit; subst outs st'; clear Hemit.
    unfold get_slot_state.
    simpl.
    apply Hlocal.
  Qed.

  Lemma mcp_record_chunk_preserves_slot_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (eligible : bool) (chunk : ChunkMessageT Sig)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_fallback_commit_votes_sigs_safe tr t slot_state ->
    mcp_slot_fallback_commit_votes_sigs_safe
      tr t (record_chunk eligible chunk slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_fallback_commit_votes_sigs_safe in *.
    rewrite mcp_liveness_record_chunk_preserves_fallback_commit_votes.
    exact Hsafe.
  Qed.

  Lemma mcp_record_vote_preserves_slot_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : VoteMessageT Sig) (slot_state : McpSlotStateT Sig) :
    mcp_slot_fallback_commit_votes_sigs_safe tr t slot_state ->
    mcp_slot_fallback_commit_votes_sigs_safe
      tr t (record_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_fallback_commit_votes_sigs_safe in *.
    rewrite mcp_liveness_record_vote_preserves_fallback_commit_votes.
    exact Hsafe.
  Qed.

  Lemma mcp_record_commit_vote_preserves_slot_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : CommitVoteRecordT Sig) (slot_state : McpSlotStateT Sig) :
    mcp_slot_fallback_commit_votes_sigs_safe tr t slot_state ->
    mcp_slot_fallback_commit_votes_sigs_safe
      tr t (record_commit_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_fallback_commit_votes_sigs_safe in *.
    rewrite mcp_liveness_record_commit_vote_preserves_fallback_commit_votes.
    exact Hsafe.
  Qed.

  Lemma mcp_record_fallback_vote_preserves_slot_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : FallbackVoteMessageT Sig) (slot_state : McpSlotStateT Sig) :
    mcp_slot_fallback_commit_votes_sigs_safe tr t slot_state ->
    mcp_slot_fallback_commit_votes_sigs_safe
      tr t (record_fallback_vote vote slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_fallback_commit_votes_sigs_safe in *.
    rewrite mcp_liveness_record_fallback_vote_preserves_fallback_commit_votes.
    exact Hsafe.
  Qed.

  Lemma mcp_mark_slot_finalized_preserves_slot_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_fallback_commit_votes_sigs_safe tr t slot_state ->
    mcp_slot_fallback_commit_votes_sigs_safe
      tr t (mark_slot_finalized slot_state).
  Proof.
    intros Hsafe.
    unfold mcp_slot_fallback_commit_votes_sigs_safe in *.
    rewrite mcp_liveness_mark_finalized_preserves_fallback_commit_votes.
    exact Hsafe.
  Qed.

  Lemma mcp_try_fallback_commit_certificate_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (entries : list EntryT)
      (votes cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)) :
    Forall
      (mcp_fallback_commit_vote_sigs_safe_for_vote_provenance_by_time tr t)
      votes ->
    try_fallback_commit_certificate
      validators
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      s entries votes = Some cert ->
    Forall
      (mcp_fallback_commit_vote_sigs_safe_for_vote_provenance_by_time tr t)
      cert.
  Proof.
    intros Hvotes Htry.
    unfold try_fallback_commit_certificate in Htry.
    remember
      (select_fallback_commit_votes
         (mcp_validator_sign_fallback_entry
            validator_private_key sign_fallback_entry_with_key)
         (mcp_validator_sign_commit_entries
            validator_private_key sign_commit_entries_with_key)
         validators s entries votes)
      as selected eqn:Hselected in Htry.
    destruct
      (fallback_commit_certificate_valid
         validators
         (mcp_validator_sign_fallback_entry
            validator_private_key sign_fallback_entry_with_key)
         (mcp_validator_sign_commit_entries
            validator_private_key sign_commit_entries_with_key)
         s entries selected);
      try discriminate.
    inversion Htry; subst cert; clear Htry.
    subst selected.
    rewrite Forall_forall in Hvotes |- *.
    intros vote Hin.
    apply Hvotes.
    induction validators as [| validator rest IH] in Hin |- *.
    {
      inversion Hin.
    }
    simpl in Hin.
    destruct
      (List.find
         (fun candidate =>
            bool_decide
              (fallback_commit_vote_voter candidate = validator) &&
            fallback_commit_vote_matches
              (mcp_validator_sign_fallback_entry
                 validator_private_key sign_fallback_entry_with_key)
              (mcp_validator_sign_commit_entries
                 validator_private_key sign_commit_entries_with_key)
              s entries candidate)
         votes) as [selected |] eqn:Hfind.
    {
      destruct Hin as [Hin | Hin].
      {
        subst vote.
        apply List.find_some in Hfind as [Hselected _].
        exact Hselected.
      }
      {
        exact (IH Hin).
      }
    }
    {
      exact (IH Hin).
    }
  Qed.

  Lemma mcp_mark_slot_finalized_preserves_slot_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (slot_state : McpSlotStateT Sig) :
    mcp_slot_votes_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_vote_provenance_by_time
      tr t (mark_slot_finalized slot_state).
  Proof.
    intros Hprovenance.
    unfold mcp_slot_votes_vote_provenance_by_time in *.
    unfold mark_slot_finalized.
    simpl.
    exact Hprovenance.
  Qed.

  Lemma mcp_update_slot_state_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (f : McpSlotStateT Sig -> McpSlotStateT Sig)
      (st : McpLocalStateT Sig) :
    mcp_local_votes_vote_provenance_by_time tr t st ->
    (mcp_slot_votes_vote_provenance_by_time
       tr t (get_slot_state s st) ->
     mcp_slot_votes_vote_provenance_by_time
       tr t (f (get_slot_state s st))) ->
    mcp_local_votes_vote_provenance_by_time
      tr t (update_slot_state s f st).
  Proof.
    intros Hlocal Hf.
    unfold update_slot_state.
    eapply mcp_put_slot_state_preserves_local_votes_vote_provenance_by_time.
    {
      exact Hlocal.
    }
    {
      apply Hf.
      apply Hlocal.
    }
  Qed.

  Lemma mcp_set_pending_proposals_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (pending : list ProposalT)
      (st : McpLocalStateT Sig) :
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time
      tr t (set_pending_proposals pending st).
  Proof.
    intros Hlocal s.
    unfold mcp_local_votes_vote_provenance_by_time in Hlocal.
    unfold get_slot_state, set_pending_proposals.
    simpl.
    apply Hlocal.
  Qed.

  Lemma mcp_add_pending_proposal_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (proposal : ProposalT)
      (st : McpLocalStateT Sig) :
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time
      tr t (add_pending_proposal proposal st).
  Proof.
    intros Hlocal.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    {
      exact Hlocal.
    }
    {
      apply mcp_set_pending_proposals_preserves_local_votes_vote_provenance_by_time.
      exact Hlocal.
    }
  Qed.

  Lemma mcp_add_open_slot_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (st : McpLocalStateT Sig) :
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time tr t (add_open_slot s st).
  Proof.
    intros Hlocal.
    unfold add_open_slot.
    destruct (slot_opened s st).
    {
      exact Hlocal.
    }
    {
      fold (put_slot_state s (get_slot_state s st) st).
      eapply mcp_put_slot_state_preserves_local_votes_vote_provenance_by_time.
      {
        exact Hlocal.
      }
      {
        apply Hlocal.
      }
    }
  Qed.

  Lemma mcp_mark_skipped_many_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (slot_nos : list nat) (st : McpLocalStateT Sig) :
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time
      tr t (mark_skipped_many slot_nos st).
  Proof.
    intros Hlocal s.
    unfold mcp_local_votes_vote_provenance_by_time in Hlocal.
    unfold get_slot_state, mark_skipped_many.
    simpl.
    apply Hlocal.
  Qed.

  Lemma mcp_open_slot_and_skip_lower_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (st : McpLocalStateT Sig) :
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time
      tr t (open_slot_and_skip_lower s st).
  Proof.
    intros Hlocal.
    unfold open_slot_and_skip_lower.
    apply mcp_mark_skipped_many_preserves_local_votes_vote_provenance_by_time.
    apply mcp_add_open_slot_preserves_local_votes_vote_provenance_by_time.
    exact Hlocal.
  Qed.

  Lemma mcp_emit_commit_outputs_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (mb : MetaBlockT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig)) :
    emit_commit_outputs recover_proposals s mb st = (outs, st') ->
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time tr t st'.
  Proof.
    intros Hemit Hlocal target.
    unfold emit_commit_outputs in Hemit.
    inversion Hemit; subst outs st'; clear Hemit.
    unfold mcp_local_votes_vote_provenance_by_time in Hlocal.
    unfold get_slot_state.
    simpl.
    apply Hlocal.
  Qed.

  Lemma
      mcp_finalize_retained_certificate_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    finalize_retained_certificate validators recover_proposals cert st =
      (outs, st', sent) ->
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time tr t st'.
  Proof.
    intros Hfinalize Hlocal.
    unfold finalize_retained_certificate, emit_finalization_outputs
      in Hfinalize.
    inversion Hfinalize; subst outs st' sent; clear Hfinalize.
    eapply
      mcp_update_slot_state_preserves_local_votes_vote_provenance_by_time.
    {
      intros target.
      unfold mcp_local_votes_vote_provenance_by_time in Hlocal.
      unfold get_slot_state.
      simpl.
      apply Hlocal.
    }
    {
      apply
        mcp_mark_slot_finalized_preserves_slot_votes_vote_provenance_by_time.
    }
  Qed.

  Lemma mcp_honest_input_handler_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (inp : McpInputT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    honest_input_handler
      validators
      decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      me inp st = (outs, st', sent) ->
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | s_open | s_commit commit_mb commit_cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst outs st' sent; clear Hhandler.
      {
        apply mcp_add_pending_proposal_preserves_local_votes_vote_provenance_by_time.
        exact Hlocal.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct (slot_opened s_open st || slot_resolved s_open st).
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
      {
        remember (open_slot_and_skip_lower s_open st) as opened_state.
        destruct
          (finalization_certificate_for
             s_open (mls_finalization_certificates opened_state))
          as [cert|] eqn:Hcert.
        {
          destruct
            (retained_finalization_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_fast_commit_certificate cert)
            eqn:Hvalid.
          {
            destruct
              (finalize_retained_certificate
                 validators recover_proposals cert opened_state)
              as [[final_outputs final_state] final_sent]
              eqn:Hfinalize.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply
              mcp_finalize_retained_certificate_preserves_local_votes_vote_provenance_by_time.
            {
              exact Hfinalize.
            }
            {
              subst opened_state.
              apply
                mcp_open_slot_and_skip_lower_preserves_local_votes_vote_provenance_by_time.
              exact Hlocal.
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            subst opened_state.
            apply
              mcp_open_slot_and_skip_lower_preserves_local_votes_vote_provenance_by_time.
            exact Hlocal.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          subst opened_state.
          apply
            mcp_open_slot_and_skip_lower_preserves_local_votes_vote_provenance_by_time.
          exact Hlocal.
        }
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input commit_mb = true /\
            valid_mvba_certificate commit_mb commit_cert = true /\
            metablock_slot commit_mb = s_commit /\
            active_participating s_commit st = true /\
            mss_mvba_invoked (get_slot_state s_commit st) = true /\
            slot_finalized s_commit st = false)).
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
  Qed.

  Lemma mcp_honest_input_handler_preserves_local_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (inp : McpInputT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    honest_input_handler
      validators
      decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      me inp st = (outs, st', sent) ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | s_open | s_commit commit_mb commit_cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst outs st' sent; clear Hhandler.
      {
        unfold add_pending_proposal.
        destruct
          (pending_proposal_seen proposal (mls_pending_proposals st)).
        {
          exact Hlocal.
        }
        {
          intros target.
          unfold mcp_local_votes_sigs_safe_for_vote_provenance_by_time
            in Hlocal.
          unfold get_slot_state, set_pending_proposals.
          simpl.
          apply Hlocal.
        }
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct (slot_opened s_open st || slot_resolved s_open st).
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
      {
        remember (open_slot_and_skip_lower s_open st) as opened_state.
        destruct
          (finalization_certificate_for
             s_open (mls_finalization_certificates opened_state))
          as [cert|] eqn:Hcert.
        {
          destruct
            (retained_finalization_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_fast_commit_certificate cert)
            eqn:Hvalid.
          {
            destruct
              (finalize_retained_certificate
                 validators recover_proposals cert opened_state)
              as [[final_outputs final_state] final_sent]
              eqn:Hfinalize.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply
              mcp_finalize_retained_certificate_preserves_local_votes_sigs_safe.
            {
              exact Hfinalize.
            }
            {
              subst opened_state.
              unfold open_slot_and_skip_lower.
              intros target.
              unfold mcp_local_votes_sigs_safe_for_vote_provenance_by_time
                in Hlocal.
              unfold get_slot_state, mark_skipped_many.
              simpl.
              unfold add_open_slot.
              destruct (slot_opened s_open st).
              {
                apply Hlocal.
              }
              {
                unfold get_slot_state, put_slot_state.
                simpl.
                destruct (decide (target = s_open)) as [Heq | Hneq].
                {
                  subst target.
                  rewrite lookup_slot_state_upsert_same.
                  apply Hlocal.
                }
                {
                  rewrite lookup_slot_state_upsert_other.
                  {
                    apply Hlocal.
                  }
                  {
                    exact Hneq.
                  }
                }
              }
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            subst opened_state.
            unfold open_slot_and_skip_lower.
            intros target.
            unfold mcp_local_votes_sigs_safe_for_vote_provenance_by_time
              in Hlocal.
            unfold get_slot_state, mark_skipped_many.
            simpl.
            unfold add_open_slot.
            destruct (slot_opened s_open st).
            {
              apply Hlocal.
            }
            {
              unfold get_slot_state, put_slot_state.
              simpl.
              destruct (decide (target = s_open)) as [Heq | Hneq].
              {
                subst target.
                rewrite lookup_slot_state_upsert_same.
                apply Hlocal.
              }
              {
                rewrite lookup_slot_state_upsert_other.
                {
                  apply Hlocal.
                }
                {
                  exact Hneq.
                }
              }
            }
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          subst opened_state.
          unfold open_slot_and_skip_lower.
          intros target.
          unfold mcp_local_votes_sigs_safe_for_vote_provenance_by_time
            in Hlocal.
          unfold get_slot_state, mark_skipped_many.
          simpl.
          unfold add_open_slot.
          destruct (slot_opened s_open st).
          {
            apply Hlocal.
          }
          {
            unfold get_slot_state, put_slot_state.
            simpl.
            destruct (decide (target = s_open)) as [Heq | Hneq].
            {
              subst target.
              rewrite lookup_slot_state_upsert_same.
              apply Hlocal.
            }
            {
              rewrite lookup_slot_state_upsert_other.
              {
                apply Hlocal.
              }
              {
                exact Hneq.
              }
            }
          }
        }
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input commit_mb = true /\
            valid_mvba_certificate commit_mb commit_cert = true /\
            metablock_slot commit_mb = s_commit /\
            active_participating s_commit st = true /\
            mss_mvba_invoked (get_slot_state s_commit st) = true /\
            slot_finalized s_commit st = false)).
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
  Qed.

  Lemma mcp_honest_startup_handler_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    honest_startup_handler me st = (outs, st', sent, timer_commands) ->
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold honest_startup_handler in Hhandler.
    inversion Hhandler; subst outs st' sent timer_commands; clear Hhandler.
    exact Hlocal.
  Qed.

  Lemma mcp_honest_startup_handler_preserves_local_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    honest_startup_handler me st = (outs, st', sent, timer_commands) ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold honest_startup_handler in Hhandler.
    inversion Hhandler; subst outs st' sent timer_commands; clear Hhandler.
    exact Hlocal.
  Qed.

  Lemma mcp_honest_input_handler_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (inp : McpInputT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    honest_input_handler
      validators
      decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      me inp st = (outs, st', sent) ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | s_open | s_commit commit_mb commit_cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst outs st' sent; clear Hhandler.
      {
        apply mcp_add_pending_proposal_preserves_local_chunks_sigs_safe.
        exact Hlocal.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct (slot_opened s_open st || slot_resolved s_open st).
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
      {
        remember (open_slot_and_skip_lower s_open st) as opened_state.
        destruct
          (finalization_certificate_for
             s_open (mls_finalization_certificates opened_state))
          as [cert|] eqn:Hcert.
        {
          destruct
            (retained_finalization_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_fast_commit_certificate cert)
            eqn:Hvalid.
          {
            destruct
              (finalize_retained_certificate
                 validators recover_proposals cert opened_state)
              as [[final_outputs final_state] final_sent]
              eqn:Hfinalize.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply
              mcp_finalize_retained_certificate_preserves_local_chunks_sigs_safe.
            {
              exact Hfinalize.
            }
            {
              subst opened_state.
              apply
                mcp_open_slot_and_skip_lower_preserves_local_chunks_sigs_safe.
              exact Hlocal.
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            subst opened_state.
            apply mcp_open_slot_and_skip_lower_preserves_local_chunks_sigs_safe.
            exact Hlocal.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          subst opened_state.
          apply mcp_open_slot_and_skip_lower_preserves_local_chunks_sigs_safe.
          exact Hlocal.
        }
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input commit_mb = true /\
            valid_mvba_certificate commit_mb commit_cert = true /\
            metablock_slot commit_mb = s_commit /\
            active_participating s_commit st = true /\
            mss_mvba_invoked (get_slot_state s_commit st) = true /\
            slot_finalized s_commit st = false)).
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
  Qed.

  Lemma mcp_honest_startup_handler_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    honest_startup_handler me st = (outs, st', sent, timer_commands) ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold honest_startup_handler in Hhandler.
    inversion Hhandler; subst outs st' sent timer_commands; clear Hhandler.
    exact Hlocal.
  Qed.

  Lemma mcp_update_node_state_preserves_node_state_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (state :
        Validator ->
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (h : Validator)
      (d : @McpNodeState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             (McpByzantineData PrivateKey Sig)) :
    (forall v, mcp_parametric_node_state_vote_provenance_by_time
      tr t (state v)) ->
    mcp_parametric_node_state_vote_provenance_by_time tr t d ->
    forall v,
      mcp_parametric_node_state_vote_provenance_by_time
        tr t (@update_node_state McpParametricTimedParamsT state h d v).
  Proof.
    intros Hnet Hd v.
    destruct (decide (v = h)) as [Heq | Hneq].
    {
      subst v.
      rewrite update_node_state_eq.
      exact Hd.
    }
    {
      rewrite update_node_state_neq.
      {
        exact (Hnet v).
      }
      {
        exact Hneq.
      }
    }
  Qed.

  Lemma mcp_update_node_state_preserves_node_state_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (state :
        Validator ->
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (h : Validator)
      (d : @McpNodeState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             (McpByzantineData PrivateKey Sig)) :
    (forall v, mcp_parametric_node_state_sigs_safe tr t (state v)) ->
    mcp_parametric_node_state_sigs_safe tr t d ->
    forall v,
      mcp_parametric_node_state_sigs_safe
        tr t (@update_node_state McpParametricTimedParamsT state h d v).
  Proof.
    intros Hnet Hd v.
    destruct (decide (v = h)) as [Heq | Hneq].
    {
      subst v.
      rewrite update_node_state_eq.
      exact Hd.
    }
    {
      rewrite update_node_state_neq.
      {
        exact (Hnet v).
      }
      {
        exact Hneq.
      }
    }
  Qed.

  Lemma mcp_update_node_state_preserves_node_state_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (state :
        Validator ->
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (h : Validator)
      (d : @McpNodeState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             (McpByzantineData PrivateKey Sig)) :
    (forall v, mcp_parametric_node_state_chunks_sigs_safe
      tr t (state v)) ->
    mcp_parametric_node_state_chunks_sigs_safe tr t d ->
    forall v,
      mcp_parametric_node_state_chunks_sigs_safe
        tr t (@update_node_state McpParametricTimedParamsT state h d v).
  Proof.
    intros Hnet Hd v.
    destruct (decide (v = h)) as [Heq | Hneq].
    {
      subst v.
      rewrite update_node_state_eq.
      exact Hd.
    }
    {
      rewrite update_node_state_neq.
      {
        exact (Hnet v).
      }
      {
        exact Hneq.
      }
    }
  Qed.

  Lemma mcp_update_node_state_preserves_node_state_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (state :
        Validator ->
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (h : Validator)
      (d : @McpNodeState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             (McpByzantineData PrivateKey Sig)) :
    (forall v, mcp_parametric_node_state_evidence_sigs_safe
      tr t (state v)) ->
    mcp_parametric_node_state_evidence_sigs_safe tr t d ->
    forall v,
      mcp_parametric_node_state_evidence_sigs_safe
        tr t (@update_node_state McpParametricTimedParamsT state h d v).
  Proof.
    intros Hnet Hd v.
    destruct (decide (v = h)) as [Heq | Hneq].
    {
      subst v.
      rewrite update_node_state_eq.
      exact Hd.
    }
    {
      rewrite update_node_state_neq.
      {
        exact (Hnet v).
      }
      {
        exact Hneq.
      }
    }
  Qed.

  Lemma mcp_update_node_state_preserves_node_state_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (state :
        Validator ->
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (h : Validator)
      (d : @McpNodeState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             (McpByzantineData PrivateKey Sig)) :
    (forall v, mcp_parametric_node_state_fallback_commit_sigs_safe
      tr t (state v)) ->
    mcp_parametric_node_state_fallback_commit_sigs_safe tr t d ->
    forall v,
      mcp_parametric_node_state_fallback_commit_sigs_safe
        tr t (@update_node_state McpParametricTimedParamsT state h d v).
  Proof.
    intros Hnet Hd v.
    destruct (decide (v = h)) as [Heq | Hneq].
    {
      subst v.
      rewrite update_node_state_eq.
      exact Hd.
    }
    {
      rewrite update_node_state_neq.
      {
        exact (Hnet v).
      }
      {
        exact Hneq.
      }
    }
  Qed.

  Lemma mcp_parametric_input_step_preserves_network_state_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (inp : McpInputT Sig)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT)) :
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventInput McpParametricTimedParamsT
        h inp outputs new_packets timer_commands ->
    mcp_parametric_network_state_vote_provenance_by_time tr t net ->
    mcp_parametric_network_state_vote_provenance_by_time tr t net'.
  Proof.
    intros Hstep Hkind Hnet.
    destruct Hstep as
      [ net0 event_time pre post p outputs0 d sent new_packets0 next_id'
        Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    {
      destruct (tn_state net0 h) as [honest_state | byz_state]
        eqn:Hstate.
      {
        cbn in Hhandler.
        destruct
          (honest_input_handler
             validators
             decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate h inp honest_state)
          as [[outputs1 st_after] sent1] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        unfold mcp_parametric_network_state_vote_provenance_by_time.
        intro v.
        autorewrite with timed_network_state.
        refine
          (mcp_update_node_state_preserves_node_state_vote_provenance_by_time
             tr t (tn_state net0) h (McpHonestState st_after) _ _ v).
        {
          intro v0.
          exact (Hnet v0).
        }
        {
          cbn.
          eapply mcp_honest_input_handler_preserves_local_votes_vote_provenance_by_time.
          {
            exact Hhonest_handler.
          }
          {
            specialize (Hnet h).
            unfold mcp_parametric_node_state_vote_provenance_by_time
              in Hnet.
            rewrite Hstate in Hnet.
            exact Hnet.
          }
        }
      }
      {
        cbn in Hhandler.
        destruct
          (mcp_parametric_byzantine_input_handler
             sign_proposal_root_with_key
             sign_entry_with_key sign_fallback_entry_with_key
             sign_fallback_slot_with_key sign_commit_entries_with_key
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fallback_vote
             valid_mvba_input valid_mvba_certificate
             byzantine_input_handler h inp byz_state)
          as [[outputs1 st_after] sent1] eqn:Hbyz_handler.
        inversion Hhandler; subst; clear Hhandler.
        unfold mcp_parametric_network_state_vote_provenance_by_time.
        intro v.
        autorewrite with timed_network_state.
        refine
          (mcp_update_node_state_preserves_node_state_vote_provenance_by_time
             tr t (tn_state net0) h (McpByzantineState st_after) _ _ v).
        {
          intro v0.
          exact (Hnet v0).
        }
        {
          exact I.
        }
      }
    }
    {
      destruct (tn_state net0 h) as [honest_state | byz_state]
        eqn:Hstate.
      {
        cbn in Hhandler.
        destruct
          (honest_input_handler
             validators
             decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate h inp honest_state)
          as [[outputs1 st_after] sent1] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        unfold mcp_parametric_network_state_vote_provenance_by_time.
        intro v.
        autorewrite with timed_network_state.
        refine
          (mcp_update_node_state_preserves_node_state_vote_provenance_by_time
             tr t (tn_state net0) h (McpHonestState st_after) _ _ v).
        {
          intro v0.
          exact (Hnet v0).
        }
        {
          cbn.
          eapply mcp_honest_input_handler_preserves_local_votes_vote_provenance_by_time.
          {
            exact Hhonest_handler.
          }
          {
            specialize (Hnet h).
            unfold mcp_parametric_node_state_vote_provenance_by_time
              in Hnet.
            rewrite Hstate in Hnet.
            exact Hnet.
          }
        }
      }
      {
        cbn in Hhandler.
        destruct
          (mcp_parametric_byzantine_input_handler
             sign_proposal_root_with_key
             sign_entry_with_key sign_fallback_entry_with_key
             sign_fallback_slot_with_key sign_commit_entries_with_key
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fallback_vote
             valid_mvba_input valid_mvba_certificate
             byzantine_input_handler h inp byz_state)
          as [[outputs1 st_after] sent1] eqn:Hbyz_handler.
        inversion Hhandler; subst; clear Hhandler.
        unfold mcp_parametric_network_state_vote_provenance_by_time.
        intro v.
        autorewrite with timed_network_state.
        refine
          (mcp_update_node_state_preserves_node_state_vote_provenance_by_time
             tr t (tn_state net0) h (McpByzantineState st_after) _ _ v).
        {
          intro v0.
          exact (Hnet v0).
        }
        {
          exact I.
        }
      }
    }
  Qed.

  Lemma mcp_parametric_startup_step_preserves_network_state_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT)) :
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventStartup McpParametricTimedParamsT
        h outputs new_packets timer_commands ->
    mcp_parametric_network_state_vote_provenance_by_time tr t net ->
    mcp_parametric_network_state_vote_provenance_by_time tr t net'.
  Proof.
    intros Hstep Hkind Hnet.
    destruct Hstep as
      [ net0 event_time pre post p outputs0 d sent new_packets0 next_id'
        Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    destruct (tn_state net0 h) as [honest_state | byz_state] eqn:Hstate.
    {
      cbn in Hhandler.
      inversion Hhandler; subst; clear Hhandler.
      unfold mcp_parametric_network_state_vote_provenance_by_time.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_vote_provenance_by_time
           tr t (tn_state net0) h (McpHonestState honest_state) _ _ v).
      {
        intro v0.
        exact (Hnet v0).
      }
      {
        cbn.
        specialize (Hnet h).
        unfold mcp_parametric_node_state_vote_provenance_by_time in Hnet.
        rewrite Hstate in Hnet.
        exact Hnet.
      }
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_startup_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_startup_handler h byz_state)
        as [[[outputs1 st_after] sent1] timer_commands1]
        eqn:Hbyz_handler.
      inversion Hhandler; subst; clear Hhandler.
      unfold mcp_parametric_network_state_vote_provenance_by_time.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_vote_provenance_by_time
           tr t (tn_state net0) h (McpByzantineState st_after) _ _ v).
      {
        intro v0.
        exact (Hnet v0).
      }
      {
        exact I.
      }
    }
  Qed.

  Lemma mcp_parametric_input_step_preserves_network_state_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (inp : McpInputT Sig)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventInput McpParametricTimedParamsT
        h inp outputs new_packets timer_commands ->
    mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp ->
    mcp_parametric_network_state_sigs_safe tr t net ->
    mcp_parametric_network_state_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hkind Hinput_safe Hnet.
    destruct Hstep as
      [ net0 event_time pre post p outputs0 d sent new_packets0 next_id'
        Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    {
      destruct (tn_state net0 h) as [honest_state | byz_state]
        eqn:Hstate.
      {
        cbn in Hhandler.
        destruct
          (honest_input_handler
             validators
             decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate h inp honest_state)
          as [[outputs1 st_after] sent1] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        unfold mcp_parametric_network_state_sigs_safe.
        intro v.
        autorewrite with timed_network_state.
        refine
          (mcp_update_node_state_preserves_node_state_sigs_safe
             tr t (tn_state net0) h (McpHonestState st_after) _ _ v).
        {
          intro v0.
          exact (Hnet v0).
        }
        {
          cbn.
          eapply mcp_honest_input_handler_preserves_local_votes_sigs_safe.
          {
            exact Hhonest_handler.
          }
          {
            specialize (Hnet h).
            unfold mcp_parametric_node_state_sigs_safe in Hnet.
            rewrite Hstate in Hnet.
            exact Hnet.
          }
        }
      }
      {
        cbn in Hhandler.
        destruct
          (mcp_parametric_byzantine_input_handler
             sign_proposal_root_with_key
             sign_entry_with_key sign_fallback_entry_with_key
             sign_fallback_slot_with_key sign_commit_entries_with_key
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fallback_vote
             valid_mvba_input valid_mvba_certificate
             byzantine_input_handler h inp byz_state)
          as [[outputs1 st_after] sent1] eqn:Hbyz_handler.
        inversion Hhandler; subst; clear Hhandler.
        unfold mcp_parametric_network_state_sigs_safe.
        intro v.
        autorewrite with timed_network_state.
        refine
          (mcp_update_node_state_preserves_node_state_sigs_safe
             tr t (tn_state net0) h (McpByzantineState st_after) _ _ v).
        {
          intro v0.
          exact (Hnet v0).
        }
        {
          cbn.
          assert
            (@ByzantineStateSafe
               PrivateKey Sig
               mcp_byzantine_initial_key
               (mcp_signature_vote_provenance_by_time tr t)
               st_after /\
             @SentMessagesSigsSafe
               Validator Root Chunk MerkleProof Share FastCommitCert
               MvbaCert Sig
               (mcp_signature_vote_provenance_by_time tr t)
               sent) as Hpres.
          {
            eapply mcp_parametric_byzantine_input_handler_preserves_sigs_safe.
            {
              intros key slot root Hkey.
              eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key entry Hkey.
              eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key entry Hkey.
              eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key slot Hkey.
              eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key slot entries Hkey.
              eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              exact Henv.
            }
            {
              exact Hinput_safe.
            }
            {
              specialize (Hnet h).
              unfold mcp_parametric_node_state_sigs_safe in Hnet.
              rewrite Hstate in Hnet.
              exact Hnet.
            }
            {
              exact Hbyz_handler.
            }
          }
          destruct Hpres as [Hst_after _Hsent_safe].
          exact Hst_after.
        }
      }
    }
    {
      destruct (tn_state net0 h) as [honest_state | byz_state]
        eqn:Hstate.
      {
        cbn in Hhandler.
        destruct
          (honest_input_handler
             validators
             decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate h inp honest_state)
          as [[outputs1 st_after] sent1] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        unfold mcp_parametric_network_state_sigs_safe.
        intro v.
        autorewrite with timed_network_state.
        refine
          (mcp_update_node_state_preserves_node_state_sigs_safe
             tr t (tn_state net0) h (McpHonestState st_after) _ _ v).
        {
          intro v0.
          exact (Hnet v0).
        }
        {
          cbn.
          eapply mcp_honest_input_handler_preserves_local_votes_sigs_safe.
          {
            exact Hhonest_handler.
          }
          {
            specialize (Hnet h).
            unfold mcp_parametric_node_state_sigs_safe in Hnet.
            rewrite Hstate in Hnet.
            exact Hnet.
          }
        }
      }
      {
        cbn in Hhandler.
        destruct
          (mcp_parametric_byzantine_input_handler
             sign_proposal_root_with_key
             sign_entry_with_key sign_fallback_entry_with_key
             sign_fallback_slot_with_key sign_commit_entries_with_key
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fallback_vote
             valid_mvba_input valid_mvba_certificate
             byzantine_input_handler h inp byz_state)
          as [[outputs1 st_after] sent1] eqn:Hbyz_handler.
        inversion Hhandler; subst; clear Hhandler.
        unfold mcp_parametric_network_state_sigs_safe.
        intro v.
        autorewrite with timed_network_state.
        refine
          (mcp_update_node_state_preserves_node_state_sigs_safe
             tr t (tn_state net0) h (McpByzantineState st_after) _ _ v).
        {
          intro v0.
          exact (Hnet v0).
        }
        {
          cbn.
          assert
            (@ByzantineStateSafe
               PrivateKey Sig
               mcp_byzantine_initial_key
               (mcp_signature_vote_provenance_by_time tr t)
               st_after /\
             @SentMessagesSigsSafe
               Validator Root Chunk MerkleProof Share FastCommitCert
               MvbaCert Sig
               (mcp_signature_vote_provenance_by_time tr t)
               sent) as Hpres.
          {
            eapply mcp_parametric_byzantine_input_handler_preserves_sigs_safe.
            {
              intros key slot root Hkey.
              eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key entry Hkey.
              eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key entry Hkey.
              eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key slot Hkey.
              eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key slot entries Hkey.
              eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              exact Henv.
            }
            {
              exact Hinput_safe.
            }
            {
              specialize (Hnet h).
              unfold mcp_parametric_node_state_sigs_safe in Hnet.
              rewrite Hstate in Hnet.
              exact Hnet.
            }
            {
              exact Hbyz_handler.
            }
          }
          destruct Hpres as [Hst_after _Hsent_safe].
          exact Hst_after.
        }
      }
    }
  Qed.

  Lemma mcp_parametric_startup_step_preserves_network_state_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventStartup McpParametricTimedParamsT
        h outputs new_packets timer_commands ->
    mcp_parametric_network_state_sigs_safe tr t net ->
    mcp_parametric_network_state_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hkind Hnet.
    destruct Hstep as
      [ net0 event_time pre post p outputs0 d sent new_packets0 next_id'
        Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    destruct (tn_state net0 h) as [honest_state | byz_state] eqn:Hstate.
    {
      cbn in Hhandler.
      inversion Hhandler; subst; clear Hhandler.
      unfold mcp_parametric_network_state_sigs_safe.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_sigs_safe
           tr t (tn_state net0) h (McpHonestState honest_state) _ _ v).
      {
        intro v0.
        exact (Hnet v0).
      }
      {
        cbn.
        specialize (Hnet h).
        unfold mcp_parametric_node_state_sigs_safe in Hnet.
        rewrite Hstate in Hnet.
        exact Hnet.
      }
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_startup_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_startup_handler h byz_state)
        as [[[outputs1 st_after] sent1] timer_commands1]
        eqn:Hbyz_handler.
      inversion Hhandler; subst; clear Hhandler.
      unfold mcp_parametric_network_state_sigs_safe.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_sigs_safe
           tr t (tn_state net0) h (McpByzantineState st_after) _ _ v).
      {
        intro v0.
        exact (Hnet v0).
      }
      {
        cbn.
        assert
          (@ByzantineStateSafe
             PrivateKey Sig
             mcp_byzantine_initial_key
             (mcp_signature_vote_provenance_by_time tr t)
             st_after /\
           @SentMessagesSigsSafe
             Validator Root Chunk MerkleProof Share FastCommitCert
             MvbaCert Sig
             (mcp_signature_vote_provenance_by_time tr t)
             sent) as Hpres.
        {
          eapply mcp_parametric_byzantine_startup_handler_preserves_sigs_safe.
          {
            intros key slot root Hkey.
            eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key entry Hkey.
            eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key entry Hkey.
            eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key slot Hkey.
            eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key slot entries Hkey.
            eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            exact Henv.
          }
          {
            specialize (Hnet h).
            unfold mcp_parametric_node_state_sigs_safe in Hnet.
            rewrite Hstate in Hnet.
            exact Hnet.
          }
          {
            exact Hbyz_handler.
          }
        }
        destruct Hpres as [Hst_after _Hsent_safe].
        exact Hst_after.
      }
    }
  Qed.

  Lemma mcp_parametric_input_step_preserves_network_state_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (inp : McpInputT Sig)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventInput McpParametricTimedParamsT
        h inp outputs new_packets timer_commands ->
    mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hkind Hinput_safe Hnet.
    destruct Hstep as
      [ net0 event_time pre post p outputs0 d sent new_packets0 next_id'
        Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    {
      destruct (tn_state net0 h) as [honest_state | byz_state]
        eqn:Hstate.
      {
        cbn in Hhandler.
        destruct
          (honest_input_handler
             validators
             decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate h inp honest_state)
          as [[outputs1 st_after] sent1] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        unfold mcp_parametric_network_state_chunks_sigs_safe.
        intro v.
        autorewrite with timed_network_state.
        refine
          (mcp_update_node_state_preserves_node_state_chunks_sigs_safe
             tr t (tn_state net0) h (McpHonestState st_after) _ _ v).
        {
          intro v0.
          exact (Hnet v0).
        }
        {
          cbn.
          eapply mcp_honest_input_handler_preserves_local_chunks_sigs_safe.
          {
            exact Hhonest_handler.
          }
          {
            specialize (Hnet h).
            unfold mcp_parametric_node_state_chunks_sigs_safe in Hnet.
            rewrite Hstate in Hnet.
            exact Hnet.
          }
        }
      }
      {
        cbn in Hhandler.
        destruct
          (mcp_parametric_byzantine_input_handler
             sign_proposal_root_with_key
             sign_entry_with_key sign_fallback_entry_with_key
             sign_fallback_slot_with_key sign_commit_entries_with_key
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fallback_vote
             valid_mvba_input valid_mvba_certificate
             byzantine_input_handler h inp byz_state)
          as [[outputs1 st_after] sent1] eqn:Hbyz_handler.
        inversion Hhandler; subst; clear Hhandler.
        unfold mcp_parametric_network_state_chunks_sigs_safe.
        intro v.
        autorewrite with timed_network_state.
        refine
          (mcp_update_node_state_preserves_node_state_chunks_sigs_safe
             tr t (tn_state net0) h (McpByzantineState st_after) _ _ v).
        {
          intro v0.
          exact (Hnet v0).
        }
        {
          cbn.
          assert
            (@ByzantineStateSafe
               PrivateKey Sig
               mcp_byzantine_initial_key
               (mcp_signature_vote_provenance_by_time tr t)
               st_after /\
             @SentMessagesSigsSafe
               Validator Root Chunk MerkleProof Share FastCommitCert
               MvbaCert Sig
               (mcp_signature_vote_provenance_by_time tr t)
               sent) as Hpres.
          {
            eapply mcp_parametric_byzantine_input_handler_preserves_sigs_safe.
            {
              intros key slot root Hkey.
              eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key entry Hkey.
              eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key entry Hkey.
              eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key slot Hkey.
              eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key slot entries Hkey.
              eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              exact Henv.
            }
            {
              exact Hinput_safe.
            }
            {
              specialize (Hnet h).
              unfold mcp_parametric_node_state_chunks_sigs_safe in Hnet.
              rewrite Hstate in Hnet.
              exact Hnet.
            }
            {
              exact Hbyz_handler.
            }
          }
          destruct Hpres as [Hst_after _Hsent_safe].
          exact Hst_after.
        }
      }
    }
    {
      destruct (tn_state net0 h) as [honest_state | byz_state]
        eqn:Hstate.
      {
        cbn in Hhandler.
        destruct
          (honest_input_handler
             validators
             decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate h inp honest_state)
          as [[outputs1 st_after] sent1] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        unfold mcp_parametric_network_state_chunks_sigs_safe.
        intro v.
        autorewrite with timed_network_state.
        refine
          (mcp_update_node_state_preserves_node_state_chunks_sigs_safe
             tr t (tn_state net0) h (McpHonestState st_after) _ _ v).
        {
          intro v0.
          exact (Hnet v0).
        }
        {
          cbn.
          eapply mcp_honest_input_handler_preserves_local_chunks_sigs_safe.
          {
            exact Hhonest_handler.
          }
          {
            specialize (Hnet h).
            unfold mcp_parametric_node_state_chunks_sigs_safe in Hnet.
            rewrite Hstate in Hnet.
            exact Hnet.
          }
        }
      }
      {
        cbn in Hhandler.
        destruct
          (mcp_parametric_byzantine_input_handler
             sign_proposal_root_with_key
             sign_entry_with_key sign_fallback_entry_with_key
             sign_fallback_slot_with_key sign_commit_entries_with_key
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fallback_vote
             valid_mvba_input valid_mvba_certificate
             byzantine_input_handler h inp byz_state)
          as [[outputs1 st_after] sent1] eqn:Hbyz_handler.
        inversion Hhandler; subst; clear Hhandler.
        unfold mcp_parametric_network_state_chunks_sigs_safe.
        intro v.
        autorewrite with timed_network_state.
        refine
          (mcp_update_node_state_preserves_node_state_chunks_sigs_safe
             tr t (tn_state net0) h (McpByzantineState st_after) _ _ v).
        {
          intro v0.
          exact (Hnet v0).
        }
        {
          cbn.
          assert
            (@ByzantineStateSafe
               PrivateKey Sig
               mcp_byzantine_initial_key
               (mcp_signature_vote_provenance_by_time tr t)
               st_after /\
             @SentMessagesSigsSafe
               Validator Root Chunk MerkleProof Share FastCommitCert
               MvbaCert Sig
               (mcp_signature_vote_provenance_by_time tr t)
               sent) as Hpres.
          {
            eapply mcp_parametric_byzantine_input_handler_preserves_sigs_safe.
            {
              intros key slot root Hkey.
              eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key entry Hkey.
              eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key entry Hkey.
              eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key slot Hkey.
              eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              intros key slot entries Hkey.
              eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
              {
                exact Henv.
              }
              {
                exact Hkey.
              }
            }
            {
              exact Henv.
            }
            {
              exact Hinput_safe.
            }
            {
              specialize (Hnet h).
              unfold mcp_parametric_node_state_chunks_sigs_safe in Hnet.
              rewrite Hstate in Hnet.
              exact Hnet.
            }
            {
              exact Hbyz_handler.
            }
          }
          destruct Hpres as [Hst_after _Hsent_safe].
          exact Hst_after.
        }
      }
    }
  Qed.

  Lemma mcp_parametric_startup_step_preserves_network_state_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventStartup McpParametricTimedParamsT
        h outputs new_packets timer_commands ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hkind Hnet.
    destruct Hstep as
      [ net0 event_time pre post p outputs0 d sent new_packets0 next_id'
        Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    destruct (tn_state net0 h) as [honest_state | byz_state] eqn:Hstate.
    {
      cbn in Hhandler.
      inversion Hhandler; subst; clear Hhandler.
      unfold mcp_parametric_network_state_chunks_sigs_safe.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_chunks_sigs_safe
           tr t (tn_state net0) h (McpHonestState honest_state) _ _ v).
      {
        intro v0.
        exact (Hnet v0).
      }
      {
        cbn.
        specialize (Hnet h).
        unfold mcp_parametric_node_state_chunks_sigs_safe in Hnet.
        rewrite Hstate in Hnet.
        exact Hnet.
      }
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_startup_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_startup_handler h byz_state)
        as [[[outputs1 st_after] sent1] timer_commands1]
        eqn:Hbyz_handler.
      inversion Hhandler; subst; clear Hhandler.
      unfold mcp_parametric_network_state_chunks_sigs_safe.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_chunks_sigs_safe
           tr t (tn_state net0) h (McpByzantineState st_after) _ _ v).
      {
        intro v0.
        exact (Hnet v0).
      }
      {
        cbn.
        assert
          (@ByzantineStateSafe
             PrivateKey Sig
             mcp_byzantine_initial_key
             (mcp_signature_vote_provenance_by_time tr t)
             st_after /\
           @SentMessagesSigsSafe
             Validator Root Chunk MerkleProof Share FastCommitCert
             MvbaCert Sig
             (mcp_signature_vote_provenance_by_time tr t)
             sent) as Hpres.
        {
          eapply mcp_parametric_byzantine_startup_handler_preserves_sigs_safe.
          {
            intros key slot root Hkey.
            eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key entry Hkey.
            eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key entry Hkey.
            eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key slot Hkey.
            eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key slot entries Hkey.
            eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            exact Henv.
          }
          {
            specialize (Hnet h).
            unfold mcp_parametric_node_state_chunks_sigs_safe in Hnet.
            rewrite Hstate in Hnet.
            exact Hnet.
          }
          {
            exact Hbyz_handler.
          }
        }
        destruct Hpres as [Hst_after _Hsent_safe].
        exact Hst_after.
      }
    }
  Qed.

  Lemma mcp_slot_start_timer_step_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    slot_start_timer_step
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      me now s st = (outs, st', sent, timer_commands) ->
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold slot_start_timer_step in Hhandler.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof
         (mcp_validator_sign_proposal_root
            validator_private_key sign_proposal_root_with_key)
         me now s st (mls_pending_proposals st))
      as [remaining sent_proposals] eqn:Hpartition.
    inversion Hhandler; subst outs st' sent timer_commands; clear Hhandler.
    apply mcp_set_pending_proposals_preserves_local_votes_vote_provenance_by_time.
    exact Hlocal.
  Qed.

  Lemma mcp_slot_start_timer_step_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    slot_start_timer_step
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      me now s st = (outs, st', sent, timer_commands) ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold slot_start_timer_step in Hhandler.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof
         (mcp_validator_sign_proposal_root
            validator_private_key sign_proposal_root_with_key)
         me now s st (mls_pending_proposals st))
      as [remaining sent_proposals] eqn:Hpartition.
    inversion Hhandler; subst outs st' sent timer_commands; clear Hhandler.
    apply mcp_set_pending_proposals_preserves_local_chunks_sigs_safe.
    exact Hlocal.
  Qed.

  Lemma mcp_slot_vote_phase_step_preserves_slot_votes_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_vote_phase_step
      Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
      validators decrypt_share
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      me now s slot_state = (slot_state', sent) ->
    mcp_vote_sigs_safe_for_vote_provenance_by_time
      tr t
      (vote_message_for decrypt_share
         (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
         me s slot_state) ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hstep Hvote Hsafe.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    {
      inversion Hstep; subst; clear Hstep.
      unfold mcp_slot_votes_sigs_safe_for_vote_provenance_by_time in *.
      simpl.
      constructor.
      {
        exact Hvote.
      }
      {
        exact Hsafe.
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_slot_vote_phase_step_preserves_slot_votes_sigs_safe_from_sent
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_vote_phase_step
      Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
      validators decrypt_share
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      me now s slot_state = (slot_state', sent) ->
    (forall dst,
      In
        (dst,
         MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry
                 validator_private_key sign_entry_with_key)
              me s slot_state))
        sent ->
      mcp_vote_sigs_safe_for_vote_provenance_by_time
        tr t
        (vote_message_for decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me s slot_state)) ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hstep Hsent Hsafe.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    {
      inversion Hstep; subst; clear Hstep.
      unfold mcp_slot_votes_sigs_safe_for_vote_provenance_by_time in *.
      simpl.
      constructor.
      {
        eapply Hsent.
        unfold broadcast.
        apply in_map_iff.
        exists me.
        split.
        {
          reflexivity.
        }
        {
          apply validators_all.
        }
      }
      {
        exact Hsafe.
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_slot_vote_phase_step_preserves_slot_chunks_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_vote_phase_step
      Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
      validators decrypt_share
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      me now s slot_state = (slot_state', sent) ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hstep Hsafe.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_slot_vote_phase_step_preserves_slot_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_vote_phase_step
      Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
      validators decrypt_share
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      me now s slot_state = (slot_state', sent) ->
    mcp_vote_message_vote_provenance_by_time
      tr t
      (vote_message_for decrypt_share
         (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
         me s slot_state) ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state'.
  Proof.
    intros Hstep Hvote Hprovenance.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    {
      inversion Hstep; subst; clear Hstep.
      unfold mcp_slot_votes_vote_provenance_by_time in *.
      simpl.
      constructor.
      {
        exact Hvote.
      }
      {
        exact Hprovenance.
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hprovenance.
    }
  Qed.

  Lemma mcp_slot_vote_phase_step_preserves_slot_votes_vote_provenance_by_time_from_sent
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_vote_phase_step
      Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
      validators decrypt_share
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      me now s slot_state = (slot_state', sent) ->
    (forall dst,
      In
        (dst,
         MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s slot_state))
        sent ->
      mcp_vote_message_vote_provenance_by_time
        tr t
        (vote_message_for decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me s slot_state)) ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state'.
  Proof.
    intros Hstep Hsent Hprovenance.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    {
      inversion Hstep; subst; clear Hstep.
      unfold mcp_slot_votes_vote_provenance_by_time in *.
      simpl.
      constructor.
      {
        eapply Hsent.
        unfold broadcast.
        apply in_map_iff.
        exists me.
        split.
        {
          reflexivity.
        }
        {
          apply validators_all.
        }
      }
      {
        exact Hprovenance.
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hprovenance.
    }
  Qed.

  Lemma mcp_slot_fallback_phase_step_preserves_slot_votes_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_fallback_phase_step
      Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      me now s slot_state = (slot_state', sent) ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hstep Hsafe.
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
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me s slot_state) as [fallback_vote sent_chunks].
      inversion Hstep; subst; clear Hstep.
      unfold mcp_slot_votes_sigs_safe_for_vote_provenance_by_time in *.
      eapply mcp_record_fallback_vote_preserves_slot_votes_sigs_safe.
      exact Hsafe.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_slot_fallback_phase_step_preserves_slot_chunks_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_fallback_phase_step
      Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      me now s slot_state = (slot_state', sent) ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hstep Hsafe.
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
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me s slot_state) as [fallback_vote sent_chunks].
      inversion Hstep; subst; clear Hstep.
      eapply mcp_record_fallback_vote_preserves_slot_chunks_sigs_safe.
      exact Hsafe.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_slot_fallback_phase_step_preserves_slot_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_fallback_phase_step
      Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      me now s slot_state = (slot_state', sent) ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state'.
  Proof.
    intros Hstep Hprovenance.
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
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me s slot_state) as [fallback_vote sent_chunks].
      inversion Hstep; subst; clear Hstep.
      unfold mcp_slot_votes_vote_provenance_by_time in *.
      eapply
        mcp_record_fallback_vote_preserves_slot_votes_vote_provenance_by_time.
      exact Hprovenance.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hprovenance.
    }
  Qed.

  Lemma mcp_process_fast_metablock_preserves_slot_votes_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (s : SlotT) (mb : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    process_fast_metablock
      validators recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      me s mb slot_state = (slot_state', outs, sent) ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hprocess Hsafe.
    unfold process_fast_metablock in Hprocess.
    simpl in Hprocess.
    destruct (decidable.bool_decide (mss_fast_block_sent slot_state = false)).
    {
      destruct (decidable.bool_decide (mss_path_vote slot_state = PathVoteNone)).
      {
        inversion Hprocess; subst; clear Hprocess.
        unfold set_path_vote_fast, record_commit_vote.
        destruct (commit_vote_seen _ _);
          exact Hsafe.
      }
      {
        inversion Hprocess; subst; clear Hprocess.
        exact Hsafe.
      }
    }
    {
      inversion Hprocess; subst; clear Hprocess.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_process_fast_metablock_preserves_slot_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (s : SlotT) (mb : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    process_fast_metablock
      validators recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      me s mb slot_state = (slot_state', outs, sent) ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hprocess Hsafe.
    unfold process_fast_metablock in Hprocess.
    simpl in Hprocess.
    destruct (decidable.bool_decide (mss_fast_block_sent slot_state = false)).
    {
      destruct (decidable.bool_decide (mss_path_vote slot_state = PathVoteNone)).
      {
        inversion Hprocess; subst; clear Hprocess.
        unfold set_path_vote_fast, record_commit_vote.
        destruct (commit_vote_seen _ _);
          exact Hsafe.
      }
      {
        inversion Hprocess; subst; clear Hprocess.
        exact Hsafe.
      }
    }
    {
      inversion Hprocess; subst; clear Hprocess.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_process_fast_metablock_preserves_slot_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (s : SlotT) (mb : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    process_fast_metablock
      validators recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      me s mb slot_state = (slot_state', outs, sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (MMsgFastBlock s mb) ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hprocess Hmsg_safe Hsafe.
    unfold process_fast_metablock in Hprocess.
    assert
      (Hmerged :
        Forall
          (mcp_evidence_item_sigs_safe_for_vote_provenance_by_time tr t)
          (metablock_evidence mb ++ mss_evidence slot_state)).
    {
      apply Forall_app.
      split.
      {
        eapply mcp_fast_block_evidence_sigs_safe_from_message_sigs_safe.
        exact Hmsg_safe.
      }
      {
        exact Hsafe.
      }
    }
    simpl in Hprocess.
    destruct (decidable.bool_decide (mss_fast_block_sent slot_state = false)).
    {
      destruct (decidable.bool_decide (mss_path_vote slot_state = PathVoteNone)).
      {
        inversion Hprocess; subst; clear Hprocess.
        unfold mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time.
        unfold set_path_vote_fast, record_commit_vote.
        destruct (commit_vote_seen _ _);
          simpl;
          exact Hmerged.
      }
      {
        inversion Hprocess; subst; clear Hprocess.
        exact Hmerged.
      }
    }
    {
      inversion Hprocess; subst; clear Hprocess.
      exact Hmerged.
    }
  Qed.

  Lemma mcp_process_fast_metablock_preserves_slot_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (s : SlotT) (mb : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    process_fast_metablock
      validators recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      me s mb slot_state = (slot_state', outs, sent) ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state'.
  Proof.
    intros Hprocess Hprovenance.
    unfold process_fast_metablock in Hprocess.
    simpl in Hprocess.
    destruct (decidable.bool_decide (mss_fast_block_sent slot_state = false)).
    {
      destruct (decidable.bool_decide (mss_path_vote slot_state = PathVoteNone)).
      {
        inversion Hprocess; subst; clear Hprocess.
        unfold set_path_vote_fast, record_commit_vote.
        destruct (commit_vote_seen _ _);
          exact Hprovenance.
      }
      {
        inversion Hprocess; subst; clear Hprocess.
        exact Hprovenance.
      }
    }
    {
      inversion Hprocess; subst; clear Hprocess.
      exact Hprovenance.
    }
  Qed.

  Lemma mcp_fast_block_in_broadcast_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (dst : Validator) (s s_sent : SlotT)
      (mb mb_sent : MetaBlockT Sig) :
    In (dst, (MMsgFastBlock s_sent mb_sent : McpMessageT Sig))
      (broadcast validators (MMsgFastBlock s mb : McpMessageT Sig)) ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time tr t s mb ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time
      tr t s_sent mb_sent.
  Proof.
    intros Hin Hsafe.
    unfold broadcast in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _Hin_dst]].
    inversion Heq; subst.
    exact Hsafe.
  Qed.

  Lemma mcp_message_in_broadcast_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (dst : Validator) (msg msg_sent : McpMessageT Sig) :
    In (dst, msg_sent) (broadcast validators msg) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg_sent.
  Proof.
    intros Hin Hsafe.
    unfold broadcast in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _Hin_dst]].
    inversion Heq; subst.
    exact Hsafe.
  Qed.

  Lemma mcp_honest_commit_vote_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (s : SlotT) (entries : list EntryT) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t
      (MMsgCommitVote
         (mkCommitVoteRecord
            s me entries
            (sign_commit_entries_with_key
               (validator_private_key me) s entries))).
  Proof.
    intros Henv Hhonest.
    unfold mcp_message_sigs_safe_for_vote_provenance_by_time.
    constructor.
    constructor; simpl.
    {
      reflexivity.
    }
    {
      reflexivity.
    }
    {
      reflexivity.
    }
    {
      split.
      {
        reflexivity.
      }
      {
        eapply mcp_honest_commit_entries_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hhonest.
        }
      }
    }
  Qed.

  Lemma mcp_honest_fallback_commit_vote_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (s : SlotT) (entries : list EntryT) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t
      (MMsgFallbackCommitVote
         (mkFallbackCommitVoteRecord
            s me entries
            (sign_fallback_entry_with_key
               (validator_private_key me) (fallback_commit_marker me s))
            (sign_commit_entries_with_key
               (validator_private_key me) s entries))).
  Proof.
    intros Henv Hhonest.
    unfold mcp_message_sigs_safe_for_vote_provenance_by_time.
    constructor.
    constructor; simpl; try reflexivity.
    {
      split.
      {
        reflexivity.
      }
      {
        eapply mcp_honest_fallback_entry_signature_vote_provenance_by_time;
          eauto.
      }
    }
    {
      split.
      {
        reflexivity.
      }
      {
        eapply mcp_honest_commit_entries_signature_vote_provenance_by_time;
          eauto.
      }
    }
  Qed.

  Lemma mcp_no_fast_block_in_commit_vote_broadcast
      (dst : Validator) (s_fast : SlotT)
      (mb : MetaBlockT Sig) (vote : CommitVoteRecordT Sig) :
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig))
        (broadcast validators (MMsgCommitVote vote : McpMessageT Sig)).
  Proof.
    intro Hin.
    unfold broadcast in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _Hin_dst]].
    inversion Heq.
  Qed.

  Lemma mcp_no_fast_block_in_fallback_commit_vote_broadcast
      (dst : Validator) (s_fast : SlotT)
      (mb : MetaBlockT Sig) (vote : @FallbackCommitVoteRecord Validator Root Share Sig) :
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig))
        (broadcast validators (MMsgFallbackCommitVote vote : McpMessageT Sig)).
  Proof.
    intro Hin.
    unfold broadcast in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _Hin_dst]].
    inversion Heq.
  Qed.

  Lemma mcp_no_fast_block_in_commit_broadcast
      (dst : Validator) (s_fast s : SlotT)
      (mb mb_commit : MetaBlockT Sig) (cert : MvbaCert) :
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig))
        (broadcast validators (MMsgCommit s mb_commit cert : McpMessageT Sig)).
  Proof.
    intro Hin.
    unfold broadcast in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _Hin_dst]].
    inversion Heq.
  Qed.

  Lemma mcp_no_fast_block_in_vote_broadcast
      (dst : Validator) (s_fast : SlotT)
      (mb : MetaBlockT Sig) (vote : VoteMessageT Sig) :
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig))
        (broadcast validators (MMsgVote vote : McpMessageT Sig)).
  Proof.
    intro Hin.
    unfold broadcast in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _Hin_dst]].
    inversion Heq.
  Qed.

  Lemma mcp_no_fast_block_in_fallback_vote_broadcast
      (dst : Validator) (s_fast : SlotT)
      (mb : MetaBlockT Sig) (vote : FallbackVoteMessageT Sig) :
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig))
        (broadcast validators (MMsgFallbackVote vote : McpMessageT Sig)).
  Proof.
    intro Hin.
    unfold broadcast in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _Hin_dst]].
    inversion Heq.
  Qed.

  Lemma mcp_no_fast_block_in_fallback_commit_qc_broadcast
      (dst : Validator) (s_fast s : SlotT)
      (mb : MetaBlockT Sig) (entries : list EntryT)
      (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)) :
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig))
        (broadcast validators
           (MMsgFallbackCommitQC s entries cert : McpMessageT Sig)).
  Proof.
    intro Hin.
    unfold broadcast in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _Hin_dst]].
    inversion Heq.
  Qed.

  Lemma mcp_no_fast_block_in_dissemination_messages
      (proposal : ProposalT) (dst : Validator)
      (s_fast : SlotT) (mb : MetaBlockT Sig) :
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig))
        (dissemination_messages
           validators proposal_root proposal_chunk proposal_merkle_proof
           (mcp_validator_sign_proposal_root
              validator_private_key sign_proposal_root_with_key)
           proposal).
  Proof.
    intro Hin.
    unfold dissemination_messages in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _Hin_dst]].
    inversion Heq.
  Qed.

  Lemma mcp_dissemination_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (proposal : ProposalT)
      (dst : Validator) (msg : McpMessageT Sig) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    own_slot_proposal me proposal = true ->
    In (dst, msg)
      (dissemination_messages
         validators proposal_root proposal_chunk proposal_merkle_proof
         (mcp_validator_sign_proposal_root
            validator_private_key sign_proposal_root_with_key)
         proposal) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Henv Hhonest Hown Hin.
    unfold own_slot_proposal in Hown.
    apply bool_decide_eq_true_1 in Hown.
    destruct Hown as [Hproposer _Hmember].
    unfold dissemination_messages in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _Hin_dst]].
    inversion Heq; subst dst msg; clear Heq.
    unfold mcp_message_sigs_safe_for_vote_provenance_by_time.
    constructor.
    constructor.
    {
      constructor; simpl; try reflexivity.
      rewrite Hproposer.
      split.
      {
        reflexivity.
      }
      {
        unfold mcp_validator_sign_proposal_root.
        eapply mcp_honest_proposal_root_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hhonest.
        }
      }
    }
    all: simpl; reflexivity.
  Qed.

  Lemma mcp_partition_slot_start_proposals_no_sent_fast_block
      (me : Validator) (now : nat) (timer_slot : SlotT)
      (st : McpLocalStateT Sig)
      (pending remaining : list ProposalT)
      (sent : list (Validator * McpMessageT Sig))
      (dst : Validator) (s_fast : SlotT) (mb : MetaBlockT Sig) :
    partition_slot_start_proposals
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      me now timer_slot st pending = (remaining, sent) ->
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig)) sent.
  Proof.
    revert remaining sent.
    induction pending as [| proposal rest IH];
      intros remaining sent Hpartition Hin.
    {
      inversion Hpartition; subst; clear Hpartition.
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hpartition.
      destruct
        (partition_slot_start_proposals
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof
           (mcp_validator_sign_proposal_root
              validator_private_key sign_proposal_root_with_key)
           me now timer_slot st rest)
        as [remaining_rest sent_rest] eqn:Hrest.
      destruct
        (decidable.bool_decide
           (proposal_slot proposal = timer_slot)).
      {
        destruct
          (decidable.bool_decide
             (slot_resolved (proposal_slot proposal) st = true)).
        {
          inversion Hpartition; subst; clear Hpartition.
          eapply IH.
          {
            reflexivity.
          }
          {
            exact Hin.
          }
        }
        destruct
          (decidable.bool_decide
             (own_slot_proposal me proposal = true /\
              active_participating (proposal_slot proposal) st = true /\
              slot_start network_delta (proposal_slot proposal) <= now)).
        {
          inversion Hpartition; subst; clear Hpartition.
          apply in_app_or in Hin.
          destruct Hin as [Hin_proposal|Hin_rest].
          {
            eapply mcp_no_fast_block_in_dissemination_messages.
            exact Hin_proposal.
          }
          {
            eapply IH.
            {
              reflexivity.
            }
            {
              exact Hin_rest.
            }
          }
        }
        {
          inversion Hpartition; subst; clear Hpartition.
          eapply IH.
          {
            reflexivity.
          }
          {
            exact Hin.
          }
        }
      }
      {
        inversion Hpartition; subst; clear Hpartition.
        eapply IH.
        {
          reflexivity.
        }
        {
          exact Hin.
        }
      }
    }
  Qed.

  Lemma mcp_partition_slot_start_proposals_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (now : nat) (timer_slot : SlotT)
      (st : McpLocalStateT Sig)
      (pending remaining : list ProposalT)
      (sent : list (Validator * McpMessageT Sig)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    partition_slot_start_proposals
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      me now timer_slot st pending = (remaining, sent) ->
    forall dst msg,
      In (dst, msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Henv Hhonest.
    revert remaining sent.
    induction pending as [| proposal rest IH];
      intros remaining sent Hpartition dst msg Hin.
    {
      inversion Hpartition; subst remaining sent; clear Hpartition.
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hpartition.
      destruct
        (partition_slot_start_proposals
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof
           (mcp_validator_sign_proposal_root
              validator_private_key sign_proposal_root_with_key)
           me now timer_slot st rest)
        as [remaining_rest sent_rest] eqn:Hrest.
      destruct
        (decidable.bool_decide
           (proposal_slot proposal = timer_slot))
        eqn:Hsame_slot.
      {
        destruct
          (decidable.bool_decide
             (slot_resolved (proposal_slot proposal) st = true))
          eqn:Hresolved.
        {
          inversion Hpartition; subst remaining sent; clear Hpartition.
          eapply IH.
          {
            reflexivity.
          }
          {
            exact Hin.
          }
        }
        destruct
          (decidable.bool_decide
             (own_slot_proposal me proposal = true /\
              active_participating (proposal_slot proposal) st = true /\
              slot_start network_delta (proposal_slot proposal) <= now))
          eqn:Hdue.
        {
          apply bool_decide_eq_true_1 in Hdue.
          destruct Hdue as [Hown [_Hactive _Htime]].
          inversion Hpartition; subst remaining sent; clear Hpartition.
          apply in_app_or in Hin.
          destruct Hin as [Hin_proposal|Hin_rest].
          {
            eapply mcp_dissemination_message_sigs_safe.
            {
              exact Henv.
            }
            {
              exact Hhonest.
            }
            {
              exact Hown.
            }
            {
              exact Hin_proposal.
            }
          }
          {
            eapply IH.
            {
              reflexivity.
            }
            {
              exact Hin_rest.
            }
          }
        }
        {
          inversion Hpartition; subst remaining sent; clear Hpartition.
          eapply IH.
          {
            reflexivity.
          }
          {
            exact Hin.
          }
        }
      }
      {
        inversion Hpartition; subst remaining sent; clear Hpartition.
        eapply IH.
        {
          reflexivity.
        }
        {
          exact Hin.
        }
      }
    }
  Qed.

  Lemma mcp_no_fast_block_in_fallback_redissemination_messages
      (dst : Validator) (s_fast s : SlotT)
      (mb : MetaBlockT Sig) (proposer : Validator)
      (root : Root) (proposer_sig : Sig) :
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig))
        (fallback_redissemination_messages
           validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
           s proposer root proposer_sig).
  Proof.
    intro Hin.
    unfold fallback_redissemination_messages in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _Hin_dst]].
    inversion Heq.
  Qed.

  Lemma mcp_fallback_redissemination_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (proposer : Validator)
      (root : Root) (proposer_sig : Sig)
      (dst : Validator) (msg : McpMessageT Sig) :
    mcp_signature_vote_provenance_by_time tr t proposer_sig ->
    In (dst, msg)
      (fallback_redissemination_messages
         validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
         s proposer root proposer_sig) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Hsig Hin.
    unfold fallback_redissemination_messages in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _Hin_dst]].
    inversion Heq; subst dst msg; clear Heq.
    unfold mcp_message_sigs_safe_for_vote_provenance_by_time.
    constructor.
    constructor.
    {
      constructor; simpl; try reflexivity.
      split.
      {
        reflexivity.
      }
      {
        exact Hsig.
      }
    }
    all: simpl; reflexivity.
  Qed.

  Lemma mcp_no_fast_block_in_fallback_signed_evidence_messages_for_proposer
      (dst : Validator) (s_fast s : SlotT)
      (mb : MetaBlockT Sig) (me proposer : Validator)
      (slot_state : McpSlotStateT Sig) (evidence : Validator * EvidenceT Sig)
      (messages : list (Validator * McpMessageT Sig)) :
    fallback_signed_evidence_and_messages_for_proposer
      validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      me s slot_state proposer = (evidence, messages) ->
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig)) messages.
  Proof.
    intros Hmessages Hin.
    unfold fallback_signed_evidence_and_messages_for_proposer in Hmessages.
    destruct
      (fallback_decoded_root
         me s proposer (mss_votes slot_state) (mss_chunks slot_state))
      as [[root proposer_sig]|] eqn:Hdecoded.
    {
      inversion Hmessages; subst evidence messages; clear Hmessages.
      eapply mcp_no_fast_block_in_fallback_redissemination_messages.
      exact Hin.
    }
    {
      inversion Hmessages; subst evidence messages; clear Hmessages.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma mcp_fallback_signed_evidence_messages_for_proposer_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (me proposer : Validator)
      (slot_state : McpSlotStateT Sig) (evidence : Validator * EvidenceT Sig)
      (messages : list (Validator * McpMessageT Sig)) :
    (forall root proposer_sig,
      fallback_decoded_root
        me s proposer (mss_votes slot_state) (mss_chunks slot_state) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    fallback_signed_evidence_and_messages_for_proposer
      validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      me s slot_state proposer = (evidence, messages) ->
    forall dst msg,
      In (dst, msg) messages ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Hdecoded_safe Hmessages dst msg Hin.
    unfold fallback_signed_evidence_and_messages_for_proposer in Hmessages.
    destruct
      (fallback_decoded_root
         me s proposer (mss_votes slot_state) (mss_chunks slot_state))
      as [[root proposer_sig]|] eqn:Hdecoded.
    {
      inversion Hmessages; subst evidence messages; clear Hmessages.
      eapply mcp_fallback_redissemination_message_sigs_safe.
      {
        eapply Hdecoded_safe.
        reflexivity.
      }
      {
        exact Hin.
      }
    }
    {
      inversion Hmessages; subst evidence messages; clear Hmessages.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma mcp_fallback_evidence_messages_for_proposers_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (me : Validator)
      (slot_state : McpSlotStateT Sig) (proposers : list Validator)
      (evidence : list (Validator * EvidenceT Sig))
      (messages : list (Validator * McpMessageT Sig)) :
    (forall proposer root proposer_sig,
      In proposer proposers ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state) (mss_chunks slot_state) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    fallback_evidence_and_messages_for_proposers
      validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      me s slot_state proposers = (evidence, messages) ->
    forall dst msg,
      In (dst, msg) messages ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Hdecoded_safe.
    revert evidence messages.
    induction proposers as [| proposer proposers IH];
      intros evidence messages Hmessages dst msg Hin.
    {
      simpl in Hmessages.
      inversion Hmessages; subst messages.
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hmessages.
      destruct
        (fallback_evidence_and_messages_for_proposers
           validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           me s slot_state proposers)
        as [rest_evidence rest_messages] eqn:Hrest.
      destruct (lookup_evidence proposer (mss_evidence slot_state))
        as [old_evidence|] eqn:Hlookup.
      {
        destruct old_evidence.
        {
          inversion Hmessages; subst evidence messages; clear Hmessages.
          eapply IH.
          {
            intros proposer' root proposer_sig Hin_prop Hdecoded.
            eapply Hdecoded_safe.
            {
              simpl.
              right.
              exact Hin_prop.
            }
            {
              exact Hdecoded.
            }
          }
          {
            reflexivity.
          }
          {
            exact Hin.
          }
        }
        all:
          destruct
            (fallback_signed_evidence_and_messages_for_proposer
               validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
               fallback_decoded_root
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               me s slot_state proposer)
            as [new_evidence new_messages] eqn:Hnew;
          inversion Hmessages; subst evidence messages; clear Hmessages;
          apply in_app_or in Hin;
          destruct Hin as [Hin_new|Hin_rest].
        all:
          try solve
            [ eapply
                mcp_fallback_signed_evidence_messages_for_proposer_sigs_safe;
              [ intros root proposer_sig Hdecoded;
                eapply Hdecoded_safe;
                [ simpl; left; reflexivity | exact Hdecoded ]
              | exact Hnew
              | exact Hin_new ] ].
        all:
          eapply IH.
        all:
          try solve
            [ intros proposer' root proposer_sig Hin_prop Hdecoded;
              eapply Hdecoded_safe;
              [ simpl; right; exact Hin_prop | exact Hdecoded ] ].
        all:
          try reflexivity.
        all:
          exact Hin_rest.
      }
      {
        destruct
          (fallback_signed_evidence_and_messages_for_proposer
             validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
             fallback_decoded_root
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             me s slot_state proposer)
          as [new_evidence new_messages] eqn:Hnew.
        inversion Hmessages; subst evidence messages; clear Hmessages.
        apply in_app_or in Hin.
        destruct Hin as [Hin_new|Hin_rest].
        {
          eapply
            mcp_fallback_signed_evidence_messages_for_proposer_sigs_safe.
          {
            intros root proposer_sig Hdecoded.
            eapply Hdecoded_safe.
            {
              simpl.
              left.
              reflexivity.
            }
            {
              exact Hdecoded.
            }
          }
          {
            exact Hnew.
          }
          {
            exact Hin_new.
          }
        }
        {
          eapply IH.
          {
            intros proposer' root proposer_sig Hin_prop Hdecoded.
            eapply Hdecoded_safe.
            {
              simpl.
              right.
              exact Hin_prop.
            }
            {
              exact Hdecoded.
            }
          }
          {
            reflexivity.
          }
          {
            exact Hin_rest.
          }
        }
      }
    }
  Qed.

  Lemma mcp_fallback_signed_evidence_for_proposer_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (me proposer : Validator)
      (slot_state : McpSlotStateT Sig)
      (evidence : Validator * EvidenceT Sig)
      (messages : list (Validator * McpMessageT Sig)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    (forall root proposer_sig,
      fallback_decoded_root
        me s proposer (mss_votes slot_state) (mss_chunks slot_state) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    fallback_signed_evidence_and_messages_for_proposer
      validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      me s slot_state proposer = (evidence, messages) ->
    @EvidenceItem_R Validator Root Sig Sig
      (mcp_signature_safe_R
         (mcp_signature_vote_provenance_by_time tr t))
      evidence evidence.
  Proof.
    intros Henv Hhonest Hdecoded_safe Hevidence.
    unfold fallback_signed_evidence_and_messages_for_proposer in Hevidence.
    destruct
      (fallback_decoded_root
         me s proposer (mss_votes slot_state) (mss_chunks slot_state))
      as [[root proposer_sig]|] eqn:Hdecoded.
    {
      inversion Hevidence; subst evidence messages; clear Hevidence.
      split.
      {
        reflexivity.
      }
      {
        constructor.
        {
          split.
          {
            reflexivity.
          }
          {
            eapply mcp_honest_fallback_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hhonest.
            }
          }
        }
        {
          simpl.
          split.
          {
            reflexivity.
          }
          {
            eapply Hdecoded_safe.
            reflexivity.
          }
        }
      }
    }
    {
      inversion Hevidence; subst evidence messages; clear Hevidence.
      unfold fallback_signed_evidence_for_proposer.
      unfold fallback_entry_and_proposer_signature.
      rewrite Hdecoded.
      split.
      {
        reflexivity.
      }
      {
        constructor.
        {
          split.
          {
            reflexivity.
          }
          {
            eapply mcp_honest_fallback_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hhonest.
            }
          }
        }
        {
          exact I.
        }
      }
    }
  Qed.

  Lemma mcp_fallback_evidence_for_proposers_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (me : Validator)
      (slot_state : McpSlotStateT Sig) (proposers : list Validator)
      (evidence : list (Validator * EvidenceT Sig))
      (messages : list (Validator * McpMessageT Sig)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    (forall proposer old_evidence,
      lookup_evidence proposer (mss_evidence slot_state) =
      Some old_evidence ->
      @EvidenceItem_R Validator Root Sig Sig
        (mcp_signature_safe_R
           (mcp_signature_vote_provenance_by_time tr t))
        (proposer, old_evidence) (proposer, old_evidence)) ->
    (forall proposer root proposer_sig,
      In proposer proposers ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state) (mss_chunks slot_state) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    fallback_evidence_and_messages_for_proposers
      validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      me s slot_state proposers = (evidence, messages) ->
    Forall2
      (@EvidenceItem_R Validator Root Sig Sig
        (mcp_signature_safe_R
           (mcp_signature_vote_provenance_by_time tr t)))
      evidence evidence.
  Proof.
    intros Henv Hhonest Hstored_safe Hdecoded_safe.
    revert evidence messages.
    induction proposers as [| proposer proposers IH];
      intros evidence messages Hevidence.
    {
      simpl in Hevidence.
      inversion Hevidence; subst evidence.
      constructor.
    }
    {
      simpl in Hevidence.
      destruct
        (fallback_evidence_and_messages_for_proposers
           validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           me s slot_state proposers)
        as [rest_evidence rest_messages] eqn:Hrest.
      destruct (lookup_evidence proposer (mss_evidence slot_state))
        as [old_evidence|] eqn:Hlookup.
      {
        destruct old_evidence.
        {
          inversion Hevidence; subst evidence messages; clear Hevidence.
          constructor.
          {
            eapply Hstored_safe.
            exact Hlookup.
          }
          {
            eapply IH.
            {
              intros proposer' root proposer_sig Hin_prop Hdecoded.
              eapply Hdecoded_safe.
              {
                simpl.
                right.
                exact Hin_prop.
              }
              {
                exact Hdecoded.
              }
            }
            {
              reflexivity.
            }
          }
        }
        all:
          destruct
            (fallback_signed_evidence_and_messages_for_proposer
               validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
               fallback_decoded_root
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               me s slot_state proposer)
            as [new_evidence new_messages] eqn:Hnew;
          inversion Hevidence; subst evidence messages; clear Hevidence;
          constructor.
        all:
          try solve
            [ eapply mcp_fallback_signed_evidence_for_proposer_evidence_sigs_safe;
              [ exact Henv
              | exact Hhonest
              | intros root proposer_sig Hdecoded;
                eapply Hdecoded_safe;
                [ simpl; left; reflexivity | exact Hdecoded ]
              | exact Hnew ] ].
        all:
          eapply IH.
        all:
          try solve
            [ intros proposer' root proposer_sig Hin_prop Hdecoded;
              eapply Hdecoded_safe;
              [ simpl; right; exact Hin_prop | exact Hdecoded ] ].
        all:
          reflexivity.
      }
      {
        destruct
          (fallback_signed_evidence_and_messages_for_proposer
             validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
             fallback_decoded_root
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             me s slot_state proposer)
          as [new_evidence new_messages] eqn:Hnew.
        inversion Hevidence; subst evidence messages; clear Hevidence.
        constructor.
        {
          eapply mcp_fallback_signed_evidence_for_proposer_evidence_sigs_safe.
          {
            exact Henv.
          }
          {
            exact Hhonest.
          }
          {
            intros root proposer_sig Hdecoded.
            eapply Hdecoded_safe.
            {
              simpl.
              left.
              reflexivity.
            }
            {
              exact Hdecoded.
            }
          }
          {
            exact Hnew.
          }
        }
        {
          eapply IH.
          {
            intros proposer' root proposer_sig Hin_prop Hdecoded.
            eapply Hdecoded_safe.
            {
              simpl.
              right.
              exact Hin_prop.
            }
            {
              exact Hdecoded.
            }
          }
          {
            reflexivity.
          }
        }
      }
    }
  Qed.

  Lemma mcp_fallback_vote_messages_for_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (me : Validator)
      (slot_state : McpSlotStateT Sig)
      (fallback_vote : FallbackVoteMessageT Sig)
      (messages : list (Validator * McpMessageT Sig)) :
    (forall proposer root proposer_sig,
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state) (mss_chunks slot_state) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    fallback_vote_and_messages_for
      validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      me s slot_state = (fallback_vote, messages) ->
    forall dst msg,
      In (dst, msg) messages ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Hdecoded_safe Hfallback dst msg Hin.
    unfold fallback_vote_and_messages_for in Hfallback.
    destruct
      (fallback_evidence_and_messages_for_proposers
         validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
         fallback_decoded_root
         (mcp_validator_sign_fallback_entry
            validator_private_key sign_fallback_entry_with_key)
         me s slot_state (slot_proposers s))
      as [evidence messages0] eqn:Hevidence.
    inversion Hfallback; subst fallback_vote messages; clear Hfallback.
    eapply mcp_fallback_evidence_messages_for_proposers_sigs_safe.
    {
      exact Hdecoded_safe.
    }
    {
      exact Hevidence.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma mcp_fallback_vote_for_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT) (me : Validator)
      (slot_state : McpSlotStateT Sig)
      (fallback_vote : FallbackVoteMessageT Sig)
      (messages : list (Validator * McpMessageT Sig)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    (forall proposer old_evidence,
      lookup_evidence proposer (mss_evidence slot_state) =
      Some old_evidence ->
      @EvidenceItem_R Validator Root Sig Sig
        (mcp_signature_safe_R
           (mcp_signature_vote_provenance_by_time tr t))
        (proposer, old_evidence) (proposer, old_evidence)) ->
    (forall proposer root proposer_sig,
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state) (mss_chunks slot_state) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    fallback_vote_and_messages_for
      validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      me s slot_state = (fallback_vote, messages) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (MMsgFallbackVote fallback_vote).
  Proof.
    intros Henv Hhonest Hstored_safe Hdecoded_safe Hfallback.
    unfold fallback_vote_and_messages_for in Hfallback.
    destruct
      (fallback_evidence_and_messages_for_proposers
         validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
         fallback_decoded_root
         (mcp_validator_sign_fallback_entry
            validator_private_key sign_fallback_entry_with_key)
         me s slot_state (slot_proposers s))
      as [evidence messages0] eqn:Hevidence.
    inversion Hfallback; subst fallback_vote messages; clear Hfallback.
    unfold mcp_message_sigs_safe_for_vote_provenance_by_time.
    constructor.
    constructor.
    {
      reflexivity.
    }
    {
      reflexivity.
    }
    {
      split.
      {
        reflexivity.
      }
      {
        eapply mcp_honest_fallback_slot_signature_vote_provenance_by_time.
        {
          exact Henv.
        }
        {
          exact Hhonest.
        }
      }
    }
    {
      eapply mcp_fallback_evidence_for_proposers_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstored_safe.
      }
      {
        exact Hdecoded_safe.
      }
      {
        exact Hevidence.
      }
    }
  Qed.

  Lemma mcp_slot_fallback_phase_step_message_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (s : SlotT) (me : Validator)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    (forall proposer old_evidence,
      lookup_evidence proposer (mss_evidence slot_state) =
      Some old_evidence ->
      @EvidenceItem_R Validator Root Sig Sig
        (mcp_signature_safe_R
           (mcp_signature_vote_provenance_by_time tr t))
        (proposer, old_evidence) (proposer, old_evidence)) ->
    (forall proposer root proposer_sig,
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state) (mss_chunks slot_state) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    slot_fallback_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      me now s slot_state = (slot_state', sent) ->
    forall dst msg,
      In (dst, msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Henv Hhonest Hstored_safe Hdecoded_safe Hstep dst msg Hin.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true)).
    {
      destruct
        (fallback_vote_and_messages_for
           validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me s slot_state)
        as [fallback_vote sent_chunks] eqn:Hfallback.
      inversion Hstep; subst slot_state' sent; clear Hstep.
      apply in_app_or in Hin.
      destruct Hin as [Hin_chunks|Hin_fallback].
      {
        eapply mcp_fallback_vote_messages_for_sigs_safe.
        {
          exact Hdecoded_safe.
        }
        {
          exact Hfallback.
        }
        {
          exact Hin_chunks.
        }
      }
      {
        unfold broadcast in Hin_fallback.
        apply in_map_iff in Hin_fallback.
        destruct Hin_fallback as [dst' [Heq _Hin_dst]].
        inversion Heq; subst dst msg; clear Heq.
        eapply mcp_fallback_vote_for_message_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hhonest.
        }
        {
          exact Hstored_safe.
        }
        {
          exact Hdecoded_safe.
        }
        {
          exact Hfallback.
        }
      }
    }
    {
      inversion Hstep; subst slot_state' sent; clear Hstep.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma mcp_no_fast_block_in_fallback_evidence_messages_for_proposers
      (dst : Validator) (s_fast s : SlotT)
      (mb : MetaBlockT Sig) (me : Validator)
      (slot_state : McpSlotStateT Sig) (proposers : list Validator)
      (evidence : list (Validator * EvidenceT Sig))
      (messages : list (Validator * McpMessageT Sig)) :
    fallback_evidence_and_messages_for_proposers
      validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      me s slot_state proposers = (evidence, messages) ->
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig)) messages.
  Proof.
    revert evidence messages.
    induction proposers as [| proposer proposers IH];
      intros evidence messages Hmessages Hin.
    {
      simpl in Hmessages.
      inversion Hmessages; subst messages.
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hmessages.
      destruct
        (fallback_evidence_and_messages_for_proposers
           validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           me s slot_state proposers)
        as [rest_evidence rest_messages] eqn:Hrest.
      destruct (lookup_evidence proposer (mss_evidence slot_state))
        as [old_evidence|] eqn:Hlookup.
      {
        destruct old_evidence.
        {
          inversion Hmessages; subst evidence messages; clear Hmessages.
          eapply IH.
          {
            reflexivity.
          }
          {
            exact Hin.
          }
        }
        all:
          destruct
            (fallback_signed_evidence_and_messages_for_proposer
               validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
               fallback_decoded_root
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               me s slot_state proposer)
            as [new_evidence new_messages] eqn:Hnew;
          inversion Hmessages; subst evidence messages; clear Hmessages;
          apply in_app_or in Hin;
          destruct Hin as [Hin_new|Hin_rest].
        all:
          try solve
            [ eapply
                mcp_no_fast_block_in_fallback_signed_evidence_messages_for_proposer;
              [ exact Hnew | exact Hin_new ] ].
        all:
          eapply IH.
        all:
          try reflexivity.
        all:
          exact Hin_rest.
      }
      {
        destruct
          (fallback_signed_evidence_and_messages_for_proposer
             validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
             fallback_decoded_root
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             me s slot_state proposer)
          as [new_evidence new_messages] eqn:Hnew.
        inversion Hmessages; subst evidence messages; clear Hmessages.
        apply in_app_or in Hin.
        destruct Hin as [Hin_new|Hin_rest].
        {
          eapply
            mcp_no_fast_block_in_fallback_signed_evidence_messages_for_proposer.
          {
            exact Hnew.
          }
          {
            exact Hin_new.
          }
        }
        {
          eapply IH.
          {
            reflexivity.
          }
          {
            exact Hin_rest.
          }
        }
      }
    }
  Qed.

  Lemma mcp_no_fast_block_in_fallback_vote_messages_for
      (dst : Validator) (s_fast s : SlotT)
      (mb : MetaBlockT Sig) (me : Validator)
      (slot_state : McpSlotStateT Sig) (vote : FallbackVoteMessageT Sig)
      (messages : list (Validator * McpMessageT Sig)) :
    fallback_vote_and_messages_for
      validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      me s slot_state = (vote, messages) ->
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig)) messages.
  Proof.
    intros Hfallback Hin.
    unfold fallback_vote_and_messages_for in Hfallback.
    destruct
      (fallback_evidence_and_messages_for_proposers
         validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
         fallback_decoded_root
         (mcp_validator_sign_fallback_entry
            validator_private_key sign_fallback_entry_with_key)
         me s slot_state (slot_proposers s))
      as [evidence messages0] eqn:Hevidence.
    inversion Hfallback; subst vote messages; clear Hfallback.
    eapply mcp_no_fast_block_in_fallback_evidence_messages_for_proposers.
    {
      exact Hevidence.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma mcp_slot_vote_phase_step_no_sent_fast_block
      (dst : Validator) (s_fast s : SlotT)
      (mb : MetaBlockT Sig) (me : Validator) (now : nat)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    slot_vote_phase_step
      validators decrypt_share
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      me now s slot_state = (slot_state', sent) ->
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig)) sent.
  Proof.
    intros Hstep Hin.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    {
      inversion Hstep; subst slot_state' sent; clear Hstep.
      eapply mcp_no_fast_block_in_vote_broadcast.
      exact Hin.
    }
    {
      inversion Hstep; subst slot_state' sent; clear Hstep.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma mcp_slot_fallback_phase_step_no_sent_fast_block
      (dst : Validator) (s_fast s : SlotT)
      (mb : MetaBlockT Sig) (me : Validator) (now : nat)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    slot_fallback_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      me now s slot_state = (slot_state', sent) ->
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig)) sent.
  Proof.
    intros Hstep Hin.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true)).
    {
      destruct
        (fallback_vote_and_messages_for
           validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me s slot_state)
        as [fallback_vote sent_chunks] eqn:Hfallback.
      inversion Hstep; subst slot_state' sent; clear Hstep.
      apply in_app_or in Hin.
      destruct Hin as [Hin_chunks|Hin_fallback].
      {
        eapply mcp_no_fast_block_in_fallback_vote_messages_for.
        {
          exact Hfallback.
        }
        {
          exact Hin_chunks.
        }
      }
      {
        eapply mcp_no_fast_block_in_fallback_vote_broadcast.
        exact Hin_fallback.
      }
    }
    {
      inversion Hstep; subst slot_state' sent; clear Hstep.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma mcp_slot_start_timer_step_no_sent_fast_block
      (dst : Validator) (s_fast s : SlotT)
      (mb : MetaBlockT Sig) (me : Validator) (now : nat)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    slot_start_timer_step
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      me now s st = (outs, st', sent, timer_commands) ->
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig)) sent.
  Proof.
    intros Hstep Hin.
    unfold slot_start_timer_step in Hstep.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof
         (mcp_validator_sign_proposal_root
            validator_private_key sign_proposal_root_with_key)
         me now s st (mls_pending_proposals st))
      as [remaining sent_proposals] eqn:Hpartition.
    inversion Hstep; subst outs st' sent timer_commands; clear Hstep.
    eapply mcp_partition_slot_start_proposals_no_sent_fast_block.
    {
      exact Hpartition.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma mcp_slot_start_timer_step_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (now : nat) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    slot_start_timer_step
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      me now s st = (outs, st', sent, timer_commands) ->
    forall dst msg,
      In (dst, msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Henv Hhonest Hstep dst msg Hin.
    unfold slot_start_timer_step in Hstep.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof
         (mcp_validator_sign_proposal_root
            validator_private_key sign_proposal_root_with_key)
         me now s st (mls_pending_proposals st))
      as [remaining sent_proposals] eqn:Hpartition.
    inversion Hstep; subst outs st' sent timer_commands; clear Hstep.
    eapply mcp_partition_slot_start_proposals_message_sigs_safe.
    {
      exact Henv.
    }
    {
      exact Hhonest.
    }
    {
      exact Hpartition.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma mcp_slot_vote_phase_step_message_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    slot_vote_phase_step
      validators decrypt_share
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      me now s slot_state = (slot_state', sent) ->
    mcp_vote_sigs_safe_for_vote_provenance_by_time
      tr t
      (vote_message_for decrypt_share
         (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
         me s slot_state) ->
    forall dst msg,
      In (dst, msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Hstep Hvote dst msg Hin.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    {
      inversion Hstep; subst slot_state' sent; clear Hstep.
      unfold broadcast in Hin.
      apply in_map_iff in Hin.
      destruct Hin as [dst' [Heq _Hin_dst]].
      inversion Heq; subst dst msg; clear Heq.
      unfold mcp_message_sigs_safe_for_vote_provenance_by_time.
      constructor.
      exact Hvote.
    }
    {
      inversion Hstep; subst slot_state' sent; clear Hstep.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma mcp_slot_vote_phase_step_message_sigs_safe_from_sent
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    slot_vote_phase_step
      validators decrypt_share
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      me now s slot_state = (slot_state', sent) ->
    (forall dst,
      In
        (dst,
         MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s slot_state))
        sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr t
        (MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s slot_state))) ->
    forall dst msg,
      In (dst, msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Hstep Hsent dst msg Hin.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    {
      inversion Hstep; subst slot_state' sent; clear Hstep.
      unfold broadcast in Hin.
      apply in_map_iff in Hin.
      destruct Hin as [dst' [Heq Hin_dst]].
      inversion Heq; subst dst msg; clear Heq.
      eapply Hsent.
      unfold broadcast.
      apply in_map_iff.
      exists dst'.
      split.
      {
        reflexivity.
      }
      {
        exact Hin_dst.
      }
    }
    {
      inversion Hstep; subst slot_state' sent; clear Hstep.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma mcp_slot_phase_step_message_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    mcp_vote_sigs_safe_for_vote_provenance_by_time
      tr t
      (vote_message_for decrypt_share
         (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
         me s (get_slot_state s st)) ->
    (forall slot_state1 sent_vote proposer old_evidence,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        me now s (get_slot_state s st) = (slot_state1, sent_vote) ->
      lookup_evidence proposer (mss_evidence slot_state1) =
      Some old_evidence ->
      @EvidenceItem_R Validator Root Sig Sig
        (mcp_signature_safe_R
           (mcp_signature_vote_provenance_by_time tr t))
        (proposer, old_evidence) (proposer, old_evidence)) ->
    (forall slot_state1 sent_vote proposer root proposer_sig,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        me now s (get_slot_state s st) = (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    slot_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    forall dst msg,
      In (dst, msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Henv Hhonest Hvote_safe Hstored_safe Hdecoded_safe Hstep
      dst msg Hin.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote_step.
      destruct
        (slot_fallback_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback_step.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba_step.
      inversion Hstep; subst outs st' sent; clear Hstep.
      apply in_app_or in Hin.
      destruct Hin as [Hin_vote|Hin_fallback].
      {
        eapply mcp_slot_vote_phase_step_message_sigs_safe.
        {
          exact Hvote_step.
        }
        {
          exact Hvote_safe.
        }
        {
          exact Hin_vote.
        }
      }
      {
        eapply mcp_slot_fallback_phase_step_message_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hhonest.
        }
        {
          intros proposer old_evidence Hlookup.
          eapply Hstored_safe.
          {
            reflexivity.
          }
          {
            exact Hlookup.
          }
        }
        {
          intros proposer root proposer_sig Hin_proposer Hdecoded.
          eapply Hdecoded_safe.
          {
            reflexivity.
          }
          {
            exact Hin_proposer.
          }
          {
            exact Hdecoded.
          }
        }
        {
          exact Hfallback_step.
        }
        {
          exact Hin_fallback.
        }
      }
    }
    {
      inversion Hstep; subst outs st' sent; clear Hstep.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma mcp_slot_phase_step_message_sigs_safe_from_sent
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    (forall dst,
      In
        (dst,
         MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s (get_slot_state s st)))
        sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr t
        (MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s (get_slot_state s st)))) ->
    (forall slot_state1 sent_vote proposer old_evidence,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        me now s (get_slot_state s st) = (slot_state1, sent_vote) ->
      lookup_evidence proposer (mss_evidence slot_state1) =
      Some old_evidence ->
      @EvidenceItem_R Validator Root Sig Sig
        (mcp_signature_safe_R
           (mcp_signature_vote_provenance_by_time tr t))
        (proposer, old_evidence) (proposer, old_evidence)) ->
    (forall slot_state1 sent_vote proposer root proposer_sig,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        me now s (get_slot_state s st) = (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    slot_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    forall dst msg,
      In (dst, msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Henv Hhonest Hsent_vote Hstored_safe Hdecoded_safe Hstep
      dst msg Hin.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote_step.
      destruct
        (slot_fallback_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback_step.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba_step.
      inversion Hstep; subst outs st' sent; clear Hstep.
      apply in_app_or in Hin.
      destruct Hin as [Hin_vote|Hin_fallback].
      {
        eapply mcp_slot_vote_phase_step_message_sigs_safe_from_sent.
        {
          exact Hvote_step.
        }
        {
          intros dst0 Hin_sent_vote.
          eapply Hsent_vote.
          apply in_or_app.
          left.
          exact Hin_sent_vote.
        }
        {
          exact Hin_vote.
        }
      }
      {
        eapply mcp_slot_fallback_phase_step_message_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hhonest.
        }
        {
          intros proposer old_evidence Hlookup.
          eapply Hstored_safe.
          {
            reflexivity.
          }
          {
            exact Hlookup.
          }
        }
        {
          intros proposer root proposer_sig Hin_proposer Hdecoded.
          eapply Hdecoded_safe.
          {
            reflexivity.
          }
          {
            exact Hin_proposer.
          }
          {
            exact Hdecoded.
          }
        }
        {
          exact Hfallback_step.
        }
        {
          exact Hin_fallback.
        }
      }
    }
    {
      inversion Hstep; subst outs st' sent; clear Hstep.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma mcp_slot_phase_step_no_sent_fast_block
      (dst : Validator) (s_fast s : SlotT)
      (mb : MetaBlockT Sig) (me : Validator) (now : nat)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    slot_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig)) sent.
  Proof.
    intros Hstep Hin.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba.
      inversion Hstep; subst outs st' sent; clear Hstep.
      apply in_app_or in Hin.
      destruct Hin as [Hin_vote|Hin_fallback].
      {
        eapply mcp_slot_vote_phase_step_no_sent_fast_block.
        {
          exact Hvote.
        }
        {
          exact Hin_vote.
        }
      }
      {
        eapply mcp_slot_fallback_phase_step_no_sent_fast_block.
        {
          exact Hfallback.
        }
        {
          exact Hin_fallback.
        }
      }
    }
    {
      inversion Hstep; subst outs st' sent; clear Hstep.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma mcp_process_fast_metablock_sent_fast_block_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (s s_sent : SlotT)
      (mb mb_sent : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (dst : Validator) :
    process_fast_metablock
      validators recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      me s mb slot_state = (slot_state', outs, sent) ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time tr t s mb ->
    In (dst, (MMsgFastBlock s_sent mb_sent : McpMessageT Sig)) sent ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time
      tr t s_sent mb_sent.
  Proof.
    intros Hprocess Hsafe Hin.
    unfold process_fast_metablock in Hprocess.
    destruct (decidable.bool_decide (mss_fast_block_sent slot_state = false))
      eqn:Hfast_sent.
    {
      destruct (decidable.bool_decide (mss_path_vote slot_state = PathVoteNone))
        eqn:Hpath_vote.
      {
        pose proof (f_equal snd Hprocess) as Hsent_eq.
        simpl in Hsent_eq.
        rewrite Hfast_sent in Hsent_eq.
        simpl in Hsent_eq.
        rewrite Hpath_vote in Hsent_eq.
        simpl in Hsent_eq.
        rewrite <- Hsent_eq in Hin.
        simpl in Hin.
        apply in_app_or in Hin.
        destruct Hin as [Hin_fast|Hin_commit].
        {
          eapply mcp_fast_block_in_broadcast_sigs_safe.
          {
            exact Hin_fast.
          }
          {
            exact Hsafe.
          }
        }
        {
          exfalso.
          eapply mcp_no_fast_block_in_commit_vote_broadcast.
          exact Hin_commit.
        }
      }
      {
        pose proof (f_equal snd Hprocess) as Hsent_eq.
        simpl in Hsent_eq.
        rewrite Hfast_sent in Hsent_eq.
        simpl in Hsent_eq.
        rewrite Hpath_vote in Hsent_eq.
        simpl in Hsent_eq.
        rewrite <- Hsent_eq in Hin.
        simpl in Hin.
        eapply mcp_fast_block_in_broadcast_sigs_safe.
        {
          exact Hin.
        }
        {
          exact Hsafe.
        }
      }
    }
    {
      pose proof (f_equal snd Hprocess) as Hsent_eq.
      simpl in Hsent_eq.
      rewrite Hfast_sent in Hsent_eq.
      simpl in Hsent_eq.
      rewrite <- Hsent_eq in Hin.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma mcp_process_fast_metablock_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (s : SlotT)
      (mb : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (dst : Validator) (msg_sent : McpMessageT Sig) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    process_fast_metablock
      validators recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      me s mb slot_state = (slot_state', outs, sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (MMsgFastBlock s mb) ->
    In (dst, msg_sent) sent ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg_sent.
  Proof.
    intros Henv Hhonest Hprocess Hsafe Hin.
    unfold process_fast_metablock in Hprocess.
    destruct (decidable.bool_decide (mss_fast_block_sent slot_state = false))
      eqn:Hfast_sent.
    {
      destruct (decidable.bool_decide (mss_path_vote slot_state = PathVoteNone))
        eqn:Hpath_vote.
      {
        pose proof (f_equal snd Hprocess) as Hsent_eq.
        simpl in Hsent_eq.
        rewrite Hfast_sent in Hsent_eq.
        simpl in Hsent_eq.
        rewrite Hpath_vote in Hsent_eq.
        simpl in Hsent_eq.
        rewrite <- Hsent_eq in Hin.
        simpl in Hin.
        apply in_app_or in Hin.
        destruct Hin as [Hin_fast|Hin_commit].
        {
          eapply mcp_message_in_broadcast_sigs_safe.
          {
            exact Hin_fast.
          }
          {
            exact Hsafe.
          }
        }
        {
          eapply mcp_message_in_broadcast_sigs_safe.
          {
            exact Hin_commit.
          }
          {
            eapply mcp_honest_commit_vote_message_sigs_safe.
            {
              exact Henv.
            }
            {
              exact Hhonest.
            }
          }
        }
      }
      {
        pose proof (f_equal snd Hprocess) as Hsent_eq.
        simpl in Hsent_eq.
        rewrite Hfast_sent in Hsent_eq.
        simpl in Hsent_eq.
        rewrite Hpath_vote in Hsent_eq.
        simpl in Hsent_eq.
        rewrite <- Hsent_eq in Hin.
        simpl in Hin.
        eapply mcp_message_in_broadcast_sigs_safe.
        {
          exact Hin.
        }
        {
          exact Hsafe.
        }
      }
    }
    {
      pose proof (f_equal snd Hprocess) as Hsent_eq.
      simpl in Hsent_eq.
      rewrite Hfast_sent in Hsent_eq.
      simpl in Hsent_eq.
      rewrite <- Hsent_eq in Hin.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma mcp_slot_mvba_phase_step_preserves_slot_votes_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (s : SlotT) (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig)) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state = (slot_state', outs) ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hstep Hsafe.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)).
    {
      destruct (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [fast_mb|] eqn:Hfast.
      {
        destruct
          (decidable.bool_decide
             (valid_fast_metablock fast_mb = true /\
              valid_mvba_input fast_mb = true)).
        {
          inversion Hstep; subst; clear Hstep.
          exact Hsafe.
        }
        {
          destruct (try_fallback_metablock s (mss_fallback_votes slot_state))
            as [fallback_mb|] eqn:Hfallback.
          {
            destruct
              (decidable.bool_decide
                 (metablock_for_slot s fallback_mb = true /\
                  valid_mvba_input fallback_mb = true)).
            {
              inversion Hstep; subst; clear Hstep.
              exact Hsafe.
            }
            {
              inversion Hstep; subst; clear Hstep.
              exact Hsafe.
            }
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hsafe.
          }
        }
      }
      {
        destruct (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [fallback_mb|] eqn:Hfallback.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s fallback_mb = true /\
                valid_mvba_input fallback_mb = true)).
          {
            inversion Hstep; subst; clear Hstep.
            exact Hsafe.
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hsafe.
          }
        }
        {
          inversion Hstep; subst; clear Hstep.
          exact Hsafe.
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_slot_mvba_phase_step_preserves_slot_chunks_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (s : SlotT) (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig)) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state = (slot_state', outs) ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hstep Hsafe.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)).
    {
      destruct (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [fast_mb|] eqn:Hfast.
      {
        destruct
          (decidable.bool_decide
             (valid_fast_metablock fast_mb = true /\
              valid_mvba_input fast_mb = true)).
        {
          inversion Hstep; subst; clear Hstep.
          exact Hsafe.
        }
        {
          destruct (try_fallback_metablock s (mss_fallback_votes slot_state))
            as [fallback_mb|] eqn:Hfallback.
          {
            destruct
              (decidable.bool_decide
                 (metablock_for_slot s fallback_mb = true /\
                  valid_mvba_input fallback_mb = true)).
            {
              inversion Hstep; subst; clear Hstep.
              exact Hsafe.
            }
            {
              inversion Hstep; subst; clear Hstep.
              exact Hsafe.
            }
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hsafe.
          }
        }
      }
      {
        destruct (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [fallback_mb|] eqn:Hfallback.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s fallback_mb = true /\
                valid_mvba_input fallback_mb = true)).
          {
            inversion Hstep; subst; clear Hstep.
            exact Hsafe.
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hsafe.
          }
        }
        {
          inversion Hstep; subst; clear Hstep.
          exact Hsafe.
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_slot_vote_phase_step_preserves_slot_evidence_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    slot_vote_phase_step
      validators decrypt_share
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      me now s slot_state = (slot_state', sent) ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hstep Hsafe.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    {
      inversion Hstep; subst; clear Hstep.
      simpl.
      exact Hsafe.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_slot_fallback_phase_step_preserves_slot_evidence_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT Sig)
      (sent : list (Validator * McpMessageT Sig)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    (forall proposer root proposer_sig,
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state) (mss_chunks slot_state) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    slot_fallback_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      me now s slot_state = (slot_state', sent) ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Henv Hhonest Hdecoded_safe Hstep Hsafe.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true)).
    {
      destruct
        (fallback_vote_and_messages_for
           validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me s slot_state)
        as [fallback_vote sent_chunks] eqn:Hfallback.
      inversion Hstep; subst; clear Hstep.
      assert
        (Hfallback_message_safe :
          mcp_message_sigs_safe_for_vote_provenance_by_time
            tr t (MMsgFallbackVote fallback_vote)).
      {
        eapply mcp_fallback_vote_for_message_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hhonest.
        }
        {
          intros proposer old_evidence Hlookup.
          eapply mcp_lookup_evidence_sigs_safe_for_vote_provenance_by_time.
          {
            exact Hsafe.
          }
          {
            exact Hlookup.
          }
        }
        {
          exact Hdecoded_safe.
        }
        {
          exact Hfallback.
        }
      }
      assert
        (Hfallback_safe :
          @FallbackVoteMessage_R
            Validator Root Sig Sig
            (mcp_signature_safe_R
               (mcp_signature_vote_provenance_by_time tr t))
            fallback_vote fallback_vote).
      {
        unfold
          mcp_message_sigs_safe_for_vote_provenance_by_time
          in Hfallback_message_safe.
        inversion Hfallback_message_safe; subst.
        match goal with
        | H : @FallbackVoteMessage_R _ _ _ _ _ _ _ |- _ => exact H
        end.
      }
      change
        (mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
           tr t (record_fallback_vote fallback_vote slot_state)).
      apply mcp_record_fallback_vote_preserves_slot_evidence_sigs_safe.
      {
        exact Hfallback_safe.
      }
      {
        exact Hsafe.
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_slot_mvba_phase_step_preserves_slot_evidence_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (s : SlotT) (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig)) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state = (slot_state', outs) ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hstep Hsafe.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)).
    {
      destruct (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [fast_mb|] eqn:Hfast.
      {
        destruct
          (decidable.bool_decide
             (valid_fast_metablock fast_mb = true /\
              valid_mvba_input fast_mb = true)).
        {
          inversion Hstep; subst; clear Hstep.
          exact Hsafe.
        }
        {
          destruct (try_fallback_metablock s (mss_fallback_votes slot_state))
            as [fallback_mb|] eqn:Hfallback.
          {
            destruct
              (decidable.bool_decide
                 (metablock_for_slot s fallback_mb = true /\
                  valid_mvba_input fallback_mb = true)).
            {
              inversion Hstep; subst; clear Hstep.
              exact Hsafe.
            }
            {
              inversion Hstep; subst; clear Hstep.
              exact Hsafe.
            }
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hsafe.
          }
        }
      }
      {
        destruct (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [fallback_mb|] eqn:Hfallback.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s fallback_mb = true /\
                valid_mvba_input fallback_mb = true)).
          {
            inversion Hstep; subst; clear Hstep.
            exact Hsafe.
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hsafe.
          }
        }
        {
          inversion Hstep; subst; clear Hstep.
          exact Hsafe.
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hsafe.
    }
  Qed.

  Lemma mcp_process_fast_metablock_and_due_mvba_preserves_slot_evidence_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT) (mb : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outs, sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (MMsgFastBlock s mb) ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hprocess Hmsg_safe Hsafe.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock
         validators recover_proposals
         (mcp_validator_sign_commit_entries
            validator_private_key sign_commit_entries_with_key)
         me s mb slot_state)
      as [[slot_state_fast outs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state_fast)
      as [slot_state_mvba outs_mvba] eqn:Hmvba.
    inversion Hprocess; subst slot_state' outs sent; clear Hprocess.
    eapply mcp_slot_mvba_phase_step_preserves_slot_evidence_sigs_safe.
    {
      exact Hmvba.
    }
    {
      eapply mcp_process_fast_metablock_preserves_slot_evidence_sigs_safe.
      {
        exact Hfast.
      }
      {
        exact Hmsg_safe.
      }
      {
        exact Hsafe.
      }
    }
  Qed.

  Lemma mcp_slot_mvba_phase_step_preserves_slot_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t now : nat)
      (s : SlotT) (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig)) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state = (slot_state', outs) ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state'.
  Proof.
    intros Hstep Hprovenance.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)).
    {
      destruct (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [fast_mb|] eqn:Hfast.
      {
        destruct
          (decidable.bool_decide
             (valid_fast_metablock fast_mb = true /\
              valid_mvba_input fast_mb = true)).
        {
          inversion Hstep; subst; clear Hstep.
          exact Hprovenance.
        }
        {
          destruct (try_fallback_metablock s (mss_fallback_votes slot_state))
            as [fallback_mb|] eqn:Hfallback.
          {
            destruct
              (decidable.bool_decide
                 (metablock_for_slot s fallback_mb = true /\
                  valid_mvba_input fallback_mb = true)).
            {
              inversion Hstep; subst; clear Hstep.
              exact Hprovenance.
            }
            {
              inversion Hstep; subst; clear Hstep.
              exact Hprovenance.
            }
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hprovenance.
          }
        }
      }
      {
        destruct (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [fallback_mb|] eqn:Hfallback.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s fallback_mb = true /\
                valid_mvba_input fallback_mb = true)).
          {
            inversion Hstep; subst; clear Hstep.
            exact Hprovenance.
          }
          {
            inversion Hstep; subst; clear Hstep.
            exact Hprovenance.
          }
        }
        {
          inversion Hstep; subst; clear Hstep.
          exact Hprovenance.
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hprovenance.
    }
  Qed.

  Lemma mcp_process_fast_metablock_and_due_mvba_preserves_slot_votes_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT) (mb : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outs, sent) ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hprocess Hsafe.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock
         validators recover_proposals
         (mcp_validator_sign_commit_entries
            validator_private_key sign_commit_entries_with_key)
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    inversion Hprocess; subst; clear Hprocess.
    eapply mcp_slot_mvba_phase_step_preserves_slot_votes_sigs_safe.
    {
      exact Hmvba.
    }
    {
      eapply mcp_process_fast_metablock_preserves_slot_votes_sigs_safe.
      {
        exact Hfast.
      }
      {
        exact Hsafe.
      }
    }
  Qed.

  Lemma mcp_process_fast_metablock_and_due_mvba_preserves_slot_chunks_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT) (mb : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outs, sent) ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t slot_state ->
    mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
      tr t slot_state'.
  Proof.
    intros Hprocess Hsafe.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock
         validators recover_proposals
         (mcp_validator_sign_commit_entries
            validator_private_key sign_commit_entries_with_key)
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    inversion Hprocess; subst; clear Hprocess.
    eapply mcp_slot_mvba_phase_step_preserves_slot_chunks_sigs_safe.
    {
      exact Hmvba.
    }
    {
      eapply mcp_process_fast_metablock_preserves_slot_chunks_sigs_safe.
      {
        exact Hfast.
      }
      {
        exact Hsafe.
      }
    }
  Qed.

  Lemma
    mcp_process_fast_metablock_and_due_mvba_preserves_slot_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT) (mb : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outs, sent) ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state ->
    mcp_slot_votes_vote_provenance_by_time tr t slot_state'.
  Proof.
    intros Hprocess Hprovenance.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock
         validators recover_proposals
         (mcp_validator_sign_commit_entries
            validator_private_key sign_commit_entries_with_key)
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    inversion Hprocess; subst; clear Hprocess.
    eapply mcp_slot_mvba_phase_step_preserves_slot_votes_vote_provenance_by_time.
    {
      exact Hmvba.
    }
    {
      eapply mcp_process_fast_metablock_preserves_slot_votes_vote_provenance_by_time.
      {
        exact Hfast.
      }
      {
        exact Hprovenance.
      }
    }
  Qed.

  Lemma mcp_process_fast_metablock_and_due_mvba_sent_fast_block_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s s_sent : SlotT)
      (mb mb_sent : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (dst : Validator) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outs, sent) ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time tr t s mb ->
    In (dst, (MMsgFastBlock s_sent mb_sent : McpMessageT Sig)) sent ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time
      tr t s_sent mb_sent.
  Proof.
    intros Hprocess Hsafe Hin.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock
         validators recover_proposals
         (mcp_validator_sign_commit_entries
            validator_private_key sign_commit_entries_with_key)
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    pose proof (f_equal snd Hprocess) as Hsent_eq.
    simpl in Hsent_eq.
    rewrite <- Hsent_eq in Hin.
    eapply mcp_process_fast_metablock_sent_fast_block_sigs_safe.
    {
      exact Hfast.
    }
    {
      exact Hsafe.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma mcp_process_fast_metablock_and_due_mvba_message_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (mb : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (dst : Validator) (msg_sent : McpMessageT Sig) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outs, sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (MMsgFastBlock s mb) ->
    In (dst, msg_sent) sent ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg_sent.
  Proof.
    intros Henv Hhonest Hprocess Hsafe Hin.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock
         validators recover_proposals
         (mcp_validator_sign_commit_entries
            validator_private_key sign_commit_entries_with_key)
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    pose proof (f_equal snd Hprocess) as Hsent_eq.
    simpl in Hsent_eq.
    rewrite <- Hsent_eq in Hin.
    eapply mcp_process_fast_metablock_message_sigs_safe.
    {
      exact Henv.
    }
    {
      exact Hhonest.
    }
    {
      exact Hfast.
    }
    {
      exact Hsafe.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma mcp_honest_net_handler_sent_fast_block_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me src : Validator) (msg : McpMessageT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (dst : Validator) (s_sent : SlotT) (mb_sent : MetaBlockT Sig) :
    McpParametricAdversaryEnvironmentT ->
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    In (dst, (MMsgFastBlock s_sent mb_sent : McpMessageT Sig)) sent ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time
      tr t s_sent mb_sent.
  Proof.
    intros Hparametric Hhandler Hmessage_safe Hlocal Hin.
    pose proof
      (mcp_effective_received_message_sigs_safe
         (tr:=tr) (t:=t) (msg:=msg) src Hmessage_safe)
      as Heffective_safe.
    pose proof (effective_received_message_ordinary src msg) as Hordinary.
    unfold honest_net_handler in Hhandler.
    remember
      (erm_message (effective_received_message src msg))
      as effective_msg eqn:Heffective_msg
      in Hhandler, Heffective_safe, Hordinary.
    assert
      (Hmsg_safe :
        match effective_msg with
        | MMsgVote vote =>
            mcp_vote_sigs_safe_for_vote_provenance_by_time tr t vote
        | MMsgFastBlock s mb =>
            mcp_fast_block_sigs_safe_for_vote_provenance_by_time tr t s mb
        | _ => True
        end).
    {
      destruct effective_msg; simpl; try exact I.
      {
        unfold mcp_message_sigs_safe_for_vote_provenance_by_time in
          Heffective_safe.
        unfold mcp_vote_sigs_safe_for_vote_provenance_by_time.
        inversion Heffective_safe; subst.
        assumption.
      }
      {
        exact Heffective_safe.
      }
    }
    destruct effective_msg as
      [ chunk
      | vote
      | s mb
      | commit_vote
      | fast_commit_s fast_commit_entries fast_commit_cert
      | fallback_vote
      | fallback_commit_vote
      | fallback_commit_s fallback_commit_entries fallback_commit_cert
      | commit_s commit_mb commit_cert
      | replay_src replay_buffered ].
    {
      simpl in Hhandler.
      destruct (valid_chunk_message chunk) eqn:Hvalid_chunk.
      {
        destruct
          (decidable.bool_decide
             (chunk_seen
                chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)).
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          simpl in Hin.
          contradiction.
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          simpl in Hin.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard.
      {
        set (s := vote_message_slot vote) in *.
        set (slot_state0 := get_slot_state s st) in *.
        set
          (slot_state :=
             if vote_seen vote (mss_votes slot_state0)
             then slot_state0
             else record_vote vote slot_state0) in *.
        assert
          (Hslot_safe :
            mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state slot_state0 s.
          destruct
            (vote_seen
               vote
               (mss_votes (get_slot_state (vote_message_slot vote) st)))
            eqn:Hseen.
          {
            apply Hlocal.
          }
          {
            eapply mcp_record_vote_preserves_slot_votes_sigs_safe.
            {
              exact Hmsg_safe.
            }
            {
              apply Hlocal.
            }
          }
        }
        destruct (try_fast_metablock s (mss_votes slot_state))
          as [mb_fast|] eqn:Htry_fast.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s mb_fast = true /\
                valid_fast_metablock mb_fast = true))
            eqn:Hfast_valid.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap recover_proposals
                 (mcp_validator_sign_commit_entries
                    validator_private_key sign_commit_entries_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now s mb_fast slot_state)
              as [[slot_state_after outs_after] sent_after] eqn:Hprocess.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply
              mcp_process_fast_metablock_and_due_mvba_sent_fast_block_sigs_safe.
            {
              exact Hprocess.
            }
            {
              unfold mcp_fast_block_sigs_safe_for_vote_provenance_by_time.
              constructor.
              eapply mcp_parametric_try_fast_metablock.
              {
                exact Hparametric.
              }
              {
                exact Hslot_safe.
              }
              {
                exact Htry_fast.
              }
            }
            {
              exact Hin.
            }
          }
          {
            destruct
              (slot_phase_step
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 (mcp_validator_sign_entry
                    validator_private_key sign_entry_with_key)
                 (mcp_validator_sign_fallback_entry
                    validator_private_key sign_fallback_entry_with_key)
                 (mcp_validator_sign_fallback_slot
                    validator_private_key sign_fallback_slot_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now s (put_slot_state s slot_state st))
              as [[outs_phase st_phase] sent_phase] eqn:Hphase.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            exfalso.
            eapply mcp_slot_phase_step_no_sent_fast_block.
            {
              exact Hphase.
            }
            {
              exact Hin.
            }
          }
        }
        {
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               (mcp_validator_sign_entry
                  validator_private_key sign_entry_with_key)
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_fallback_slot
                  validator_private_key sign_fallback_slot_with_key)
               valid_fast_metablock valid_mvba_input try_fallback_metablock
               me now s (put_slot_state s slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exfalso.
          eapply mcp_slot_phase_step_no_sent_fast_block.
          {
            exact Hphase.
          }
          {
            exact Hin.
          }
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true))
        eqn:Hguard.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s mb (get_slot_state s st))
          as [[slot_state_after outs_after] sent_after] eqn:Hprocess.
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        eapply
          mcp_process_fast_metablock_and_due_mvba_sent_fast_block_sigs_safe.
        {
          exact Hprocess.
        }
        {
          exact Hmsg_safe.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (commit_vote_voter commit_vote) = true /\
            valid_commit_vote (commit_vote_voter commit_vote) commit_vote = true /\
            active_participating (commit_vote_slot commit_vote) st = true /\
            commit_vote_seen
              commit_vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot commit_vote) st)) =
            false))
        eqn:Hguard.
      {
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot commit_vote) (commit_vote_entries commit_vote)
             (mss_commit_votes
                (record_commit_vote
                   commit_vote
                   (get_slot_state (commit_vote_slot commit_vote) st))))
          as [cert|] eqn:Hcert.
        {
          destruct
            (decidable.bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot commit_vote)
                  (commit_vote_entries commit_vote) cert = true))
            eqn:Hvalid_cert.
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            exfalso.
            unfold broadcast in Hin.
            apply in_map_iff in Hin.
            destruct Hin as [dst' [Heq _Hin_dst]].
            inversion Heq.
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            simpl in Hin.
            contradiction.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          simpl in Hin.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (valid_fast_commit_certificate
              fast_commit_s fast_commit_entries fast_commit_cert = true /\
            slot_finalized fast_commit_s st = false /\
            slot_skipped fast_commit_s st = false))
        eqn:Hguard.
      {
        set
          (retained :=
             RetainedFastCommitCertificate
               fast_commit_s fast_commit_entries fast_commit_cert) in *.
        set
          (buffered := remember_finalization_certificate retained st) in *.
        destruct (active_participating fast_commit_s st) eqn:Hactive.
        {
          destruct
            (finalize_retained_certificate
               validators recover_proposals retained buffered)
            as [[final_outputs final_state] final_sent] eqn:Hfinalize.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exfalso.
          unfold finalize_retained_certificate in Hfinalize.
          inversion Hfinalize; subst final_sent; clear Hfinalize.
          unfold broadcast in Hin.
          apply in_map_iff in Hin.
          destruct Hin as [dst' [Heq _Hin_dst]].
          inversion Heq.
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          simpl in Hin.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (fallback_vote_voter fallback_vote) =
            true /\
            valid_fallback_vote
              (fallback_vote_voter fallback_vote) fallback_vote = true /\
            active_participating (fallback_vote_slot fallback_vote) st = true))
        eqn:Hguard.
      {
        set
          (slot_state :=
             record_fallback_vote
               fallback_vote
               (get_slot_state (fallback_vote_slot fallback_vote) st)).
        fold slot_state in Hhandler.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             (mcp_validator_sign_entry
                validator_private_key sign_entry_with_key)
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_fallback_slot
                validator_private_key sign_fallback_slot_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot fallback_vote)
             (put_slot_state
                (fallback_vote_slot fallback_vote)
                slot_state
                st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exfalso.
        eapply mcp_slot_phase_step_no_sent_fast_block.
        {
          exact Hphase.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators
              (fallback_commit_vote_voter fallback_commit_vote) = true /\
            valid_fallback_commit_vote
              (mcp_validator_sign_fallback_entry
                 validator_private_key sign_fallback_entry_with_key)
              (mcp_validator_sign_commit_entries
                 validator_private_key sign_commit_entries_with_key)
              (fallback_commit_vote_voter fallback_commit_vote)
              fallback_commit_vote = true /\
            active_participating
              (fallback_commit_vote_slot fallback_commit_vote) st = true))
        eqn:Hguard.
      {
        set (s := fallback_commit_vote_slot fallback_commit_vote) in *.
        set (entries := fallback_commit_vote_entries fallback_commit_vote) in *.
        set
          (slot_state :=
             record_fallback_commit_vote
               fallback_commit_vote (get_slot_state s st)) in *.
        set (st_recorded := put_slot_state s slot_state st) in *.
        destruct
          (try_fallback_commit_certificate
             validators
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             s entries (mss_fallback_commit_votes slot_state))
          as [cert |] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               s entries cert)
            eqn:Hvalid.
          {
            set
              (retained :=
                 RetainedFallbackCommitCertificate s entries cert) in *.
            set
              (buffered :=
                 remember_finalization_certificate retained st_recorded) in *.
            destruct
              (finalize_retained_certificate
                 validators recover_proposals retained buffered)
              as [[commit_outs commit_state] commit_sent] eqn:Hfinalize.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            exfalso.
            unfold finalize_retained_certificate in Hfinalize.
            inversion Hfinalize; subst commit_sent; clear Hfinalize.
            eapply mcp_no_fast_block_in_fallback_commit_qc_broadcast.
            exact Hin.
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            simpl in Hin.
            contradiction.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          simpl in Hin.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (fallback_commit_certificate_valid
              validators
              (mcp_validator_sign_fallback_entry
                 validator_private_key sign_fallback_entry_with_key)
              (mcp_validator_sign_commit_entries
                 validator_private_key sign_commit_entries_with_key)
              fallback_commit_s fallback_commit_entries
              fallback_commit_cert = true /\
            slot_finalized fallback_commit_s st = false /\
            slot_skipped fallback_commit_s st = false))
        eqn:Hguard.
      {
        set
          (retained :=
             RetainedFallbackCommitCertificate
               fallback_commit_s fallback_commit_entries
               fallback_commit_cert) in *.
        set
          (buffered := remember_finalization_certificate retained st) in *.
        destruct (active_participating fallback_commit_s st) eqn:Hactive.
        {
          destruct
            (finalize_retained_certificate
               validators recover_proposals retained buffered)
            as [[commit_outs commit_state] commit_sent] eqn:Hfinalize.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exfalso.
          unfold finalize_retained_certificate in Hfinalize.
          inversion Hfinalize; subst commit_sent; clear Hfinalize.
          eapply mcp_no_fast_block_in_fallback_commit_qc_broadcast.
          exact Hin.
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          simpl in Hin.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      inversion Hhandler; subst outs st' sent; clear Hhandler.
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hordinary.
      contradiction.
    }
  Qed.

  Lemma mcp_honest_net_handler_message_sigs_safe_from_sent_and_evidence
      (tr : list McpParametricEventT) (t now : nat)
      (me src : Validator) (msg : McpMessageT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st ->
    (forall (s : SlotT) (st_for_vote : McpLocalStateT Sig) dst,
      mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
        tr t st_for_vote ->
      In
        (dst,
         MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s (get_slot_state s st_for_vote)))
        sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr t
        (MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s (get_slot_state s st_for_vote)))) ->
    (forall (st_for_vote : McpLocalStateT Sig) s slot_state1 sent_vote
        proposer root proposer_sig,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        me now s (get_slot_state s st_for_vote) =
      (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    forall dst msg_sent,
      In (dst, msg_sent) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg_sent.
  Proof.
    intros Henv Hhonest Hhandler Hmsg_safe Hlocal_votes Hlocal_chunks
      Hlocal_evidence Hlocal_fallback_commit Hsent_vote Hdecoded_safe
      dst msg_sent Hin.
    pose proof
      (mcp_effective_received_message_sigs_safe
         (tr:=tr) (t:=t) (msg:=msg) src Hmsg_safe)
      as Heffective_safe.
    pose proof (effective_received_message_ordinary src msg) as Hordinary.
    unfold honest_net_handler in Hhandler.
    remember
      (erm_message (effective_received_message src msg))
      as effective_msg eqn:Heffective_msg
      in Hhandler, Heffective_safe, Hordinary.
    clear Hmsg_safe.
    rename Heffective_safe into Hmsg_safe.
    destruct effective_msg as
      [ chunk
      | vote
      | s mb
      | commit_vote
      | fast_commit_s fast_commit_entries fast_commit_cert
      | fallback_vote
      | fallback_commit_vote
      | fallback_commit_s fallback_commit_entries fallback_commit_cert
      | commit_s commit_mb commit_cert
      | replay_src replay_buffered ].
    {
      simpl in Hhandler.
      destruct (valid_chunk_message chunk) eqn:Hvalid_chunk.
      {
        destruct
          (decidable.bool_decide
             (chunk_seen
                chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)).
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          simpl in Hin.
          contradiction.
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          simpl in Hin.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard.
      {
        set (s := vote_message_slot vote) in *.
        set (slot_state0 := get_slot_state s st) in *.
        set
          (slot_state :=
             if vote_seen vote (mss_votes slot_state0)
             then slot_state0
             else record_vote vote slot_state0) in *.
        assert
          (Hslot_votes :
            mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state slot_state0 s.
          destruct
            (vote_seen
               vote
               (mss_votes (get_slot_state (vote_message_slot vote) st)))
            eqn:Hseen.
          {
            apply Hlocal_votes.
          }
          {
            eapply mcp_record_vote_preserves_slot_votes_sigs_safe.
            {
              unfold mcp_message_sigs_safe_for_vote_provenance_by_time
                in Hmsg_safe.
              inversion Hmsg_safe; subst.
              assumption.
            }
            {
              apply Hlocal_votes.
            }
          }
        }
        assert
          (Hphase_chunks :
            mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
              tr t (put_slot_state s slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
          {
            exact Hlocal_chunks.
          }
          {
            subst slot_state slot_state0 s.
            destruct
              (vote_seen
                 vote
                 (mss_votes (get_slot_state (vote_message_slot vote) st)))
              eqn:Hseen.
            {
              apply Hlocal_chunks.
            }
            {
              eapply mcp_record_vote_preserves_slot_chunks_sigs_safe.
              apply Hlocal_chunks.
            }
          }
        }
        assert
          (Hphase_evidence :
            mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
              tr t (put_slot_state s slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_evidence_sigs_safe.
          {
            exact Hlocal_evidence.
          }
          {
            subst slot_state slot_state0 s.
            destruct
              (vote_seen
                 vote
                 (mss_votes (get_slot_state (vote_message_slot vote) st)))
              eqn:Hseen.
            {
              apply Hlocal_evidence.
            }
            {
              eapply mcp_record_vote_preserves_slot_evidence_sigs_safe.
              apply Hlocal_evidence.
            }
          }
        }
        destruct (try_fast_metablock s (mss_votes slot_state))
          as [mb_fast|] eqn:Htry_fast.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s mb_fast = true /\
                valid_fast_metablock mb_fast = true))
            eqn:Hfast_valid.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap recover_proposals
                 (mcp_validator_sign_commit_entries
                    validator_private_key sign_commit_entries_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now s mb_fast slot_state)
              as [[slot_state_after outs_after] sent_after] eqn:Hprocess.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply
              mcp_process_fast_metablock_and_due_mvba_message_sigs_safe.
            {
              exact Henv.
            }
            {
              exact Hhonest.
            }
            {
              exact Hprocess.
            }
            {
              unfold mcp_message_sigs_safe_for_vote_provenance_by_time.
              constructor.
              eapply mcp_parametric_try_fast_metablock.
              {
                exact Henv.
              }
              {
                exact Hslot_votes.
              }
              {
                exact Htry_fast.
              }
            }
            {
              exact Hin.
            }
          }
          {
            destruct
              (slot_phase_step
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 (mcp_validator_sign_entry
                    validator_private_key sign_entry_with_key)
                 (mcp_validator_sign_fallback_entry
                    validator_private_key sign_fallback_entry_with_key)
                 (mcp_validator_sign_fallback_slot
                    validator_private_key sign_fallback_slot_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now s (put_slot_state s slot_state st))
              as [[outs_phase st_phase] sent_phase] eqn:Hphase.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_slot_phase_step_message_sigs_safe_from_sent.
            {
              exact Henv.
            }
            {
              exact Hhonest.
            }
            {
              intros dst0 Hin_vote.
              eapply Hsent_vote.
              {
                exact Hphase_chunks.
              }
              {
                exact Hin_vote.
              }
            }
            {
              intros slot_state1 sent_vote proposer old_evidence
                Hvote_step Hlookup.
              eapply mcp_lookup_evidence_sigs_safe_for_vote_provenance_by_time.
              {
                eapply mcp_slot_vote_phase_step_preserves_slot_evidence_sigs_safe.
                {
                  exact Hvote_step.
                }
                {
                  apply Hphase_evidence.
                }
              }
              {
                exact Hlookup.
              }
            }
            {
              intros slot_state1 sent_vote proposer root proposer_sig
                Hvote_step Hin_proposer Hdecoded.
              eapply Hdecoded_safe.
              {
                exact Hvote_step.
              }
              {
                exact Hin_proposer.
              }
              {
                exact Hdecoded.
              }
            }
            {
              exact Hphase.
            }
            {
              exact Hin.
            }
          }
        }
        {
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               (mcp_validator_sign_entry
                  validator_private_key sign_entry_with_key)
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_fallback_slot
                  validator_private_key sign_fallback_slot_with_key)
               valid_fast_metablock valid_mvba_input try_fallback_metablock
               me now s (put_slot_state s slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply mcp_slot_phase_step_message_sigs_safe_from_sent.
          {
            exact Henv.
          }
          {
            exact Hhonest.
          }
          {
            intros dst0 Hin_vote.
            eapply Hsent_vote.
            {
              exact Hphase_chunks.
            }
            {
              exact Hin_vote.
            }
          }
          {
            intros slot_state1 sent_vote proposer old_evidence
              Hvote_step Hlookup.
            eapply mcp_lookup_evidence_sigs_safe_for_vote_provenance_by_time.
            {
              eapply mcp_slot_vote_phase_step_preserves_slot_evidence_sigs_safe.
              {
                exact Hvote_step.
              }
              {
                apply Hphase_evidence.
              }
            }
            {
              exact Hlookup.
            }
          }
          {
            intros slot_state1 sent_vote proposer root proposer_sig
              Hvote_step Hin_proposer Hdecoded.
            eapply Hdecoded_safe.
            {
              exact Hvote_step.
            }
            {
              exact Hin_proposer.
            }
            {
              exact Hdecoded.
            }
          }
          {
            exact Hphase.
          }
          {
            exact Hin.
          }
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true))
        eqn:Hguard.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s mb (get_slot_state s st))
          as [[slot_state_after outs_after] sent_after] eqn:Hprocess.
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        eapply mcp_process_fast_metablock_and_due_mvba_message_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hhonest.
        }
        {
          exact Hprocess.
        }
        {
          exact Hmsg_safe.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (commit_vote_voter commit_vote) = true /\
            valid_commit_vote (commit_vote_voter commit_vote) commit_vote = true /\
            active_participating (commit_vote_slot commit_vote) st = true /\
            commit_vote_seen
              commit_vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot commit_vote) st)) =
            false))
        eqn:Hguard.
      {
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot commit_vote) (commit_vote_entries commit_vote)
             (mss_commit_votes
                (record_commit_vote
                   commit_vote
                   (get_slot_state (commit_vote_slot commit_vote) st))))
          as [cert|] eqn:Hcert.
        {
          destruct
            (decidable.bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot commit_vote)
                  (commit_vote_entries commit_vote) cert = true))
            eqn:Hvalid_cert.
          {
            destruct
              (emit_commit_outputs
                 recover_proposals (commit_vote_slot commit_vote)
                 (mkMetaBlock
                    (commit_vote_slot commit_vote)
                    (List.map
                       (fun entry =>
                          (entry_proposer entry, EvidenceFastQC entry []))
                       (commit_vote_entries commit_vote))
                    None)
                 (put_slot_state
                    (commit_vote_slot commit_vote)
                    (record_commit_vote
                       commit_vote
                       (get_slot_state (commit_vote_slot commit_vote) st))
                    st))
              as [outs_commit st_commit] eqn:Hemit.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            unfold broadcast in Hin.
            apply in_map_iff in Hin.
            destruct Hin as [dst' [Heq _Hin_dst]].
            inversion Heq; subst dst msg_sent; clear Heq.
            unfold mcp_message_sigs_safe_for_vote_provenance_by_time.
            constructor.
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            simpl in Hin.
            contradiction.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          simpl in Hin.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (valid_fast_commit_certificate
              fast_commit_s fast_commit_entries fast_commit_cert = true /\
            slot_finalized fast_commit_s st = false /\
            slot_skipped fast_commit_s st = false))
        eqn:Hguard.
      {
        set
          (retained :=
             RetainedFastCommitCertificate
               fast_commit_s fast_commit_entries fast_commit_cert) in *.
        set
          (buffered := remember_finalization_certificate retained st) in *.
        destruct (active_participating fast_commit_s st) eqn:Hactive.
        {
          destruct
            (finalize_retained_certificate
               validators recover_proposals retained buffered)
            as [[commit_outputs commit_state] commit_sent] eqn:Hfinalize.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          unfold finalize_retained_certificate in Hfinalize.
          inversion Hfinalize; subst commit_sent; clear Hfinalize.
          eapply mcp_message_in_broadcast_sigs_safe.
          {
            exact Hin.
          }
          {
            exact Hmsg_safe.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          simpl in Hin.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (fallback_vote_voter fallback_vote) =
            true /\
            valid_fallback_vote
              (fallback_vote_voter fallback_vote) fallback_vote = true /\
            active_participating (fallback_vote_slot fallback_vote) st = true))
        eqn:Hguard.
      {
        set (s := fallback_vote_slot fallback_vote) in *.
        set
          (slot_state :=
             record_fallback_vote fallback_vote (get_slot_state s st)) in *.
        assert
          (Hfallback_safe :
            @FallbackVoteMessage_R
              Validator Root Sig Sig
              (mcp_signature_safe_R
                 (mcp_signature_vote_provenance_by_time tr t))
              fallback_vote fallback_vote).
        {
          unfold mcp_message_sigs_safe_for_vote_provenance_by_time in Hmsg_safe.
          inversion Hmsg_safe; subst.
          match goal with
          | H : @FallbackVoteMessage_R _ _ _ _ _ _ _ |- _ => exact H
          end.
        }
        assert
          (Hphase_chunks :
            mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
              tr t (put_slot_state s slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
          {
            exact Hlocal_chunks.
          }
          {
            subst slot_state s.
            eapply mcp_record_fallback_vote_preserves_slot_chunks_sigs_safe.
            apply Hlocal_chunks.
          }
        }
        assert
          (Hphase_evidence :
            mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
              tr t (put_slot_state s slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_evidence_sigs_safe.
          {
            exact Hlocal_evidence.
          }
          {
            subst slot_state s.
            eapply mcp_record_fallback_vote_preserves_slot_evidence_sigs_safe.
            {
              exact Hfallback_safe.
            }
            {
              apply Hlocal_evidence.
            }
          }
        }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_fallback_slot
                validator_private_key sign_fallback_slot_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s (put_slot_state s slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        eapply mcp_slot_phase_step_message_sigs_safe_from_sent.
        {
          exact Henv.
        }
        {
          exact Hhonest.
        }
        {
          intros dst0 Hin_vote.
          eapply Hsent_vote.
          {
            exact Hphase_chunks.
          }
          {
            exact Hin_vote.
          }
        }
        {
          intros slot_state1 sent_vote proposer old_evidence
            Hvote_step Hlookup.
          eapply mcp_lookup_evidence_sigs_safe_for_vote_provenance_by_time.
          {
            eapply mcp_slot_vote_phase_step_preserves_slot_evidence_sigs_safe.
            {
              exact Hvote_step.
            }
            {
              apply Hphase_evidence.
            }
          }
          {
            exact Hlookup.
          }
        }
        {
          intros slot_state1 sent_vote proposer root proposer_sig
            Hvote_step Hin_proposer Hdecoded.
          eapply Hdecoded_safe.
          {
            exact Hvote_step.
          }
          {
            exact Hin_proposer.
          }
          {
            exact Hdecoded.
          }
        }
        {
          exact Hphase.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      case_bool_decide.
      {
        remember (get_slot_state (fallback_commit_vote_slot fallback_commit_vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_fallback_commit_vote fallback_commit_vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe :
            mcp_slot_fallback_commit_votes_sigs_safe tr t slot_state).
        {
          subst slot_state slot_state0.
          apply mcp_record_fallback_commit_vote_preserves_sigs_safe.
          {
            exact Hmsg_safe.
          }
          {
            apply Hlocal_fallback_commit.
          }
        }
        destruct
          (try_fallback_commit_certificate
             validators
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             (fallback_commit_vote_slot fallback_commit_vote)
             (fallback_commit_vote_entries fallback_commit_vote)
             (mss_fallback_commit_votes slot_state))
          as [cert |] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               (fallback_commit_vote_slot fallback_commit_vote)
               (fallback_commit_vote_entries fallback_commit_vote) cert)
            eqn:Hvalid.
          {
            set
              (retained :=
                 RetainedFallbackCommitCertificate
                   (fallback_commit_vote_slot fallback_commit_vote)
                   (fallback_commit_vote_entries fallback_commit_vote)
                   cert) in *.
            set
              (buffered :=
                 remember_finalization_certificate
                   retained
                   (put_slot_state
                      (fallback_commit_vote_slot fallback_commit_vote)
                      slot_state st)) in *.
            destruct
              (finalize_retained_certificate
                 validators recover_proposals retained buffered)
              as [[commit_outputs emitted] commit_sent] eqn:Hfinalize.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            unfold finalize_retained_certificate in Hfinalize.
            inversion Hfinalize; subst commit_sent; clear Hfinalize.
            eapply mcp_message_in_broadcast_sigs_safe.
            {
              exact Hin.
            }
            {
              unfold mcp_message_sigs_safe_for_vote_provenance_by_time.
              constructor.
              apply mcp_forall_forall2_self.
              eapply mcp_try_fallback_commit_certificate_sigs_safe.
              {
                exact Hslot_safe.
              }
              {
                exact Hcert.
              }
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            simpl in Hin.
            contradiction.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          simpl in Hin.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      case_bool_decide.
      {
        set
          (retained :=
             RetainedFallbackCommitCertificate
               fallback_commit_s fallback_commit_entries
               fallback_commit_cert) in *.
        set
          (buffered := remember_finalization_certificate retained st) in *.
        destruct (active_participating fallback_commit_s st) eqn:Hactive.
        {
          destruct
            (finalize_retained_certificate
               validators recover_proposals retained buffered)
            as [[commit_outputs emitted] commit_sent] eqn:Hfinalize.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          unfold finalize_retained_certificate in Hfinalize.
          inversion Hfinalize; subst commit_sent; clear Hfinalize.
          eapply mcp_message_in_broadcast_sigs_safe.
          {
            exact Hin.
          }
          {
            exact Hmsg_safe.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          simpl in Hin.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
    {
      simpl in Hhandler.
      inversion Hhandler; subst outs st' sent; clear Hhandler.
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hordinary.
      contradiction.
    }
  Qed.

  Lemma mcp_honest_deliver_step_message_sigs_safe_from_sent_and_evidence
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (p : @timed_packet McpParametricTimedParamsT)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (st_before : McpLocalStateT Sig)
      (p_sent : @timed_packet McpParametricTimedParamsT) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventDeliver McpParametricTimedParamsT
        p outputs new_packets ->
    tn_state net (tp_dst p) = McpHonestState st_before ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (tp_body p) ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time
      tr t st_before ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
      tr t st_before ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
      tr t st_before ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st_before ->
    In ev tr ->
    te_time ev <= t ->
    (forall (st_for_vote : McpLocalStateT Sig) s slot_state1 sent_vote
        proposer root proposer_sig,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        (tp_dst p) (local_clock (tp_dst p) (te_time ev)) s
        (get_slot_state s st_for_vote) =
      (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        (tp_dst p) s proposer
        (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (tp_body p_sent).
  Proof.
    intros Henv Hstep Hkind Hstate Hhonest Hmsg_safe Hlocal_votes
      Hlocal_chunks Hlocal_evidence Hlocal_fallback_commit
      Hev Hle Hdecoded_safe Hin_packet.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets delivered outputs0 d sent
        new_packets0 next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs0 d sent timer_commands
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h outputs0 d sent timer_commands
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs0 d sent
        timer_commands new_packets0 next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    simpl in Hin_packet.
    destruct
      (@tag_packets_from_in
         McpParametricTimedParamsT
         _ _ _ _ _ _ p_sent Htag Hin_packet)
      as [dst_sent [body_sent [Hin_sent [_Hsrc [_Hdst
        [Hbody_sent _Hsent_at]]]]]].
    rewrite Hbody_sent.
    replace (tn_state net0 (tp_dst p)) with
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         (McpByzantineData PrivateKey Sig) st_before)
      in Hhandler by (symmetry; exact Hstate).
    cbn in Hhandler.
    destruct
      (@honest_net_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
         (mcp_validator_sign_fallback_entry
            validator_private_key sign_fallback_entry_with_key)
         (mcp_validator_sign_fallback_slot
            validator_private_key sign_fallback_slot_with_key)
         (mcp_validator_sign_commit_entries
            validator_private_key sign_commit_entries_with_key)
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
         valid_mvba_input
         try_fast_metablock try_fast_commit_certificate try_fallback_metablock
         (local_clock (tp_dst p) event_time)
         (tp_dst p) (tp_src p) (tp_body p)
         st_before)
      as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
    inversion Hhandler; subst; clear Hhandler.
    eapply mcp_honest_net_handler_message_sigs_safe_from_sent_and_evidence.
    {
      exact Henv.
    }
    {
      exact Hhonest.
    }
    {
      exact Hhonest_handler.
    }
    {
      exact Hmsg_safe.
    }
    {
      exact Hlocal_votes.
    }
    {
      exact Hlocal_chunks.
    }
    {
      exact Hlocal_evidence.
    }
    {
      exact Hlocal_fallback_commit.
    }
    {
      intros s st_for_vote dst0 Hchunks_for_vote Hin_vote.
      destruct
        (@tag_packets_from_out McpParametricTimedParamsT
           _ _ _ _ _ _ dst0
           (MMsgVote
              (vote_message_for decrypt_share
                 (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
                 (tp_dst p) s (get_slot_state s st_for_vote)))
           Htag Hin_vote)
        as [p_vote [Hp_vote [Hsrc [Hdst [Hbody Hsent_at]]]]].
      pose proof
        (@tag_packets_from_sender McpParametricTimedParamsT
           _ _ _ _ _ _ p_vote Htag Hp_vote)
        as Hsender.
      unfold mcp_message_sigs_safe_for_vote_provenance_by_time.
      constructor.
      eapply mcp_vote_message_for_sigs_safe_from_self_packet_by_time.
      {
        exact Henv.
      }
      {
        exact Hle.
      }
      {
        exact Hev.
      }
      {
        simpl.
        exact Hp_vote.
      }
      {
        exact Hsender.
      }
      {
        exact Hsrc.
      }
      {
        exact Hbody.
      }
      {
        exact Hsent_at.
      }
      {
        exact Hhonest.
      }
      {
        apply Hchunks_for_vote.
      }
    }
    {
      intros st_for_vote s slot_state1 sent_vote proposer root proposer_sig
        Hvote_step Hin_proposer Hdecoded.
      eapply Hdecoded_safe.
      {
        exact Hvote_step.
      }
      {
        exact Hin_proposer.
      }
      {
        exact Hdecoded.
      }
    }
    {
      exact Hin_sent.
    }
  Qed.

  Lemma mcp_sent_messages_fast_block_sigs_safe_for_vote_provenance_by_time
      (tr : list McpParametricEventT) (t : nat)
      (sent : list (Validator * McpMessageT Sig))
      (dst : Validator) (s : SlotT) (mb : MetaBlockT Sig) :
    Forall2
      (@SentMessage_R
        Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
        Sig Sig
        (mcp_signature_safe_R
           (mcp_signature_vote_provenance_by_time tr t)))
      sent sent ->
    In (dst, (MMsgFastBlock s mb : McpMessageT Sig)) sent ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time tr t s mb.
  Proof.
    intros Hsent Hin.
    pose proof
      (@forall2_self_in_rel
         (Validator * McpMessageT Sig)
         (@SentMessage_R
           Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
           Sig Sig
           (mcp_signature_safe_R
              (mcp_signature_vote_provenance_by_time tr t)))
         sent (dst, (MMsgFastBlock s mb : McpMessageT Sig)) Hsent Hin)
      as Hitem.
    destruct Hitem as [_Hdst Hmsg].
    exact Hmsg.
  Qed.

  Lemma mcp_sent_messages_message_sigs_safe
      (SignatureSafe : Sig -> Prop)
      (sent : list (Validator * McpMessageT Sig))
      (dst : Validator) (msg : McpMessageT Sig) :
    @SentMessagesSigsSafe
      Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
      Sig SignatureSafe sent ->
    In (dst, msg) sent ->
    @MessageSigsSafe
      Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
      Sig SignatureSafe msg.
  Proof.
    intros Hsent Hin.
    change
      (Forall2
        (@SentMessage_R
          Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
          Sig Sig (mcp_signature_safe_R SignatureSafe))
        sent sent) in Hsent.
    pose proof
      (@forall2_self_in_rel
         (Validator * McpMessageT Sig)
         (@SentMessage_R
           Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
           Sig Sig (mcp_signature_safe_R SignatureSafe))
         sent (dst, msg) Hsent Hin)
      as Hitem.
    unfold MessageSigsSafe.
    destruct Hitem as [_Hdst Hmsg].
    exact Hmsg.
  Qed.

  Lemma mcp_tagged_sent_packets_message_sigs_safe
      (SignatureSafe : Sig -> Prop)
      (event_time next next' : nat) (src : Validator)
      (sent : list (Validator * McpMessageT Sig))
      (tagged : list (@timed_packet McpParametricTimedParamsT))
      (p_sent : @timed_packet McpParametricTimedParamsT) :
    @tag_packets_from McpParametricTimedParamsT event_time next src sent =
      (tagged, next') ->
    @SentMessagesSigsSafe
      Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
      Sig SignatureSafe sent ->
    In p_sent tagged ->
    @MessageSigsSafe
      Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
      Sig SignatureSafe (tp_body p_sent).
  Proof.
    intros Htag Hsent Hin.
    destruct
      (@tag_packets_from_in
         McpParametricTimedParamsT
         event_time next src sent tagged next' p_sent Htag Hin)
      as [dst [body [Hin_sent [_Hsrc [_Hdst [Hbody _Hsent_at]]]]]].
    rewrite Hbody.
    eapply mcp_sent_messages_message_sigs_safe.
    {
      exact Hsent.
    }
    {
      exact Hin_sent.
    }
  Qed.

  Lemma mcp_parametric_byzantine_deliver_step_sent_packet_sigs_safe
      (KeySafe : PrivateKey -> Prop)
      (SignatureSafe : Sig -> Prop)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (p p_sent : @timed_packet McpParametricTimedParamsT)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (st_before : McpByzantineData PrivateKey Sig) :
    (forall key slot root,
      KeySafe key ->
      SignatureSafe (sign_proposal_root_with_key key slot root)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_entry_with_key key entry)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_fallback_entry_with_key key entry)) ->
    (forall key slot,
      KeySafe key ->
      SignatureSafe (sign_fallback_slot_with_key key slot)) ->
    (forall key slot entries,
      KeySafe key ->
      SignatureSafe (sign_commit_entries_with_key key slot entries)) ->
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventDeliver McpParametricTimedParamsT
        p outputs new_packets ->
    tn_state net (tp_dst p) = McpByzantineState st_before ->
    @MessageSigsSafe
      Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
      Sig SignatureSafe (tp_body p) ->
    @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st_before ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    @MessageSigsSafe
      Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
      Sig SignatureSafe (tp_body p_sent).
  Proof.
    intros Hsign_root Hsign_entry Hsign_fallback_entry
      Hsign_fallback_slot Hsign_commit Henv Hstep Hkind Hstate
      Hmsg Hst Hin_packet.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets delivered outputs' d sent
        new_packets' next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs' d sent new_packets' next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs' d sent timer_commands
        new_packets' next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h outputs' d sent timer_commands
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands new_packets' next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    simpl in Hin_packet.
    rewrite Hstate in Hhandler.
    cbn in Hhandler.
    destruct
      (mcp_parametric_byzantine_net_handler
         sign_proposal_root_with_key
         sign_entry_with_key sign_fallback_entry_with_key
         sign_fallback_slot_with_key sign_commit_entries_with_key
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fallback_vote
         valid_mvba_input valid_mvba_certificate
         byzantine_net_handler
         (tp_dst p) (tp_src p) (tp_body p) st_before)
      as [[outputs0 st_after] sent0] eqn:Hbyz_handler.
    inversion Hhandler; subst; clear Hhandler.
    destruct
      (mcp_parametric_byzantine_net_handler_preserves_sigs_safe
         Hsign_root Hsign_entry Hsign_fallback_entry
         Hsign_fallback_slot Hsign_commit Henv Hmsg Hst Hbyz_handler)
      as [_Hst_after Hsent].
    eapply mcp_tagged_sent_packets_message_sigs_safe.
    {
      exact Htag.
    }
    {
      exact Hsent.
    }
    {
      exact Hin_packet.
    }
  Qed.

  Lemma mcp_parametric_byzantine_input_step_sent_packet_sigs_safe
      (KeySafe : PrivateKey -> Prop)
      (SignatureSafe : Sig -> Prop)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (inp : McpInputT Sig)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT))
      (p_sent : @timed_packet McpParametricTimedParamsT)
      (st_before : McpByzantineData PrivateKey Sig) :
    (forall key slot root,
      KeySafe key ->
      SignatureSafe (sign_proposal_root_with_key key slot root)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_entry_with_key key entry)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_fallback_entry_with_key key entry)) ->
    (forall key slot,
      KeySafe key ->
      SignatureSafe (sign_fallback_slot_with_key key slot)) ->
    (forall key slot entries,
      KeySafe key ->
      SignatureSafe (sign_commit_entries_with_key key slot entries)) ->
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventInput McpParametricTimedParamsT
        h inp outputs new_packets timer_commands ->
    tn_state net h = McpByzantineState st_before ->
    @InputSigsSafe
      Validator Payload Root MvbaCert Sig SignatureSafe inp ->
    @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st_before ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    @MessageSigsSafe
      Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
      Sig SignatureSafe (tp_body p_sent).
  Proof.
    intros Hsign_root Hsign_entry Hsign_fallback_entry
      Hsign_fallback_slot Hsign_commit Henv Hstep Hkind Hstate
      Hinp Hst Hin_packet.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets delivered outputs' d sent
        new_packets' next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs' d sent new_packets' next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands0 new_packets' next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    {
      simpl in Hin_packet.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_input_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_input_handler h inp st_before)
        as [[outputs0 st_after] sent0] eqn:Hbyz_handler.
      inversion Hhandler; subst; clear Hhandler.
      destruct
        (mcp_parametric_byzantine_input_handler_preserves_sigs_safe
           Hsign_root Hsign_entry Hsign_fallback_entry
           Hsign_fallback_slot Hsign_commit Henv Hinp Hst Hbyz_handler)
        as [_Hst_after Hsent].
      eapply mcp_tagged_sent_packets_message_sigs_safe.
      {
        exact Htag.
      }
      {
        exact Hsent.
      }
      {
        exact Hin_packet.
      }
    }
    {
      simpl in Hin_packet.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_input_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_input_handler h inp st_before)
        as [[outputs0 st_after] sent0] eqn:Hbyz_handler.
      inversion Hhandler; subst; clear Hhandler.
      destruct
        (mcp_parametric_byzantine_input_handler_preserves_sigs_safe
           Hsign_root Hsign_entry Hsign_fallback_entry
           Hsign_fallback_slot Hsign_commit Henv Hinp Hst Hbyz_handler)
        as [_Hst_after Hsent].
      eapply mcp_tagged_sent_packets_message_sigs_safe.
      {
        exact Htag.
      }
      {
        exact Hsent.
      }
      {
        exact Hin_packet.
      }
    }
  Qed.

  Lemma mcp_parametric_byzantine_startup_step_sent_packet_sigs_safe
      (KeySafe : PrivateKey -> Prop)
      (SignatureSafe : Sig -> Prop)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT))
      (p_sent : @timed_packet McpParametricTimedParamsT)
      (st_before : McpByzantineData PrivateKey Sig) :
    (forall key slot root,
      KeySafe key ->
      SignatureSafe (sign_proposal_root_with_key key slot root)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_entry_with_key key entry)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_fallback_entry_with_key key entry)) ->
    (forall key slot,
      KeySafe key ->
      SignatureSafe (sign_fallback_slot_with_key key slot)) ->
    (forall key slot entries,
      KeySafe key ->
      SignatureSafe (sign_commit_entries_with_key key slot entries)) ->
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventStartup McpParametricTimedParamsT
        h outputs new_packets timer_commands ->
    tn_state net h = McpByzantineState st_before ->
    @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st_before ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    @MessageSigsSafe
      Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
      Sig SignatureSafe (tp_body p_sent).
  Proof.
    intros Hsign_root Hsign_entry Hsign_fallback_entry
      Hsign_fallback_slot Hsign_commit Henv Hstep Hkind Hstate
      Hst Hin_packet.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets delivered outputs' d sent
        new_packets' next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp outputs' d sent new_packets' next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp outputs' d sent timer_commands0
        new_packets' next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands0 new_packets' next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    simpl in Hin_packet.
    rewrite Hstate in Hhandler.
    cbn in Hhandler.
    destruct
      (mcp_parametric_byzantine_startup_handler
         sign_proposal_root_with_key
         sign_entry_with_key sign_fallback_entry_with_key
         sign_fallback_slot_with_key sign_commit_entries_with_key
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fallback_vote
         valid_mvba_input valid_mvba_certificate
         byzantine_startup_handler h st_before)
      as [[[outputs0 st_after] sent0] timer_commands0] eqn:Hbyz_handler.
    inversion Hhandler; subst; clear Hhandler.
    destruct
      (mcp_parametric_byzantine_startup_handler_preserves_sigs_safe
         Hsign_root Hsign_entry Hsign_fallback_entry
         Hsign_fallback_slot Hsign_commit Henv Hst Hbyz_handler)
      as [_Hst_after Hsent].
    eapply mcp_tagged_sent_packets_message_sigs_safe.
    {
      exact Htag.
    }
    {
      exact Hsent.
    }
    {
      exact Hin_packet.
    }
  Qed.

  Lemma mcp_parametric_byzantine_timer_step_sent_packet_sigs_safe
      (KeySafe : PrivateKey -> Prop)
      (SignatureSafe : Sig -> Prop)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (tm : McpTimerT)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT))
      (p_sent : @timed_packet McpParametricTimedParamsT)
      (st_before : McpByzantineData PrivateKey Sig) :
    (forall key slot root,
      KeySafe key ->
      SignatureSafe (sign_proposal_root_with_key key slot root)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_entry_with_key key entry)) ->
    (forall key entry,
      KeySafe key ->
      SignatureSafe (sign_fallback_entry_with_key key entry)) ->
    (forall key slot,
      KeySafe key ->
      SignatureSafe (sign_fallback_slot_with_key key slot)) ->
    (forall key slot entries,
      KeySafe key ->
      SignatureSafe (sign_commit_entries_with_key key slot entries)) ->
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventTimer McpParametricTimedParamsT
        h tm outputs new_packets timer_commands ->
    tn_state net h = McpByzantineState st_before ->
    @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st_before ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    @MessageSigsSafe
      Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
      Sig SignatureSafe (tp_body p_sent).
  Proof.
    intros Hsign_root Hsign_entry Hsign_fallback_entry
      Hsign_fallback_slot Hsign_commit Henv Hstep Hkind Hstate
      Hst Hin_packet.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets delivered outputs' d sent
        new_packets' next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp outputs' d sent new_packets' next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp outputs' d sent timer_commands0
        new_packets' next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands0 new_packets' next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    simpl in Hin_packet.
    rewrite Hstate in Hhandler.
    cbn in Hhandler.
    destruct
      (mcp_parametric_byzantine_timer_handler
         sign_proposal_root_with_key
         sign_entry_with_key sign_fallback_entry_with_key
         sign_fallback_slot_with_key sign_commit_entries_with_key
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fallback_vote
         valid_mvba_input valid_mvba_certificate
         byzantine_timer_handler
         (st_owner scheduled) (st_timer scheduled) st_before)
      as [[[outputs0 st_after] sent0] timer_commands0] eqn:Hbyz_handler.
    inversion Hhandler; subst; clear Hhandler.
    destruct
      (mcp_parametric_byzantine_timer_handler_preserves_sigs_safe
         Hsign_root Hsign_entry Hsign_fallback_entry
         Hsign_fallback_slot Hsign_commit Henv Hst Hbyz_handler)
      as [_Hst_after Hsent].
    eapply mcp_tagged_sent_packets_message_sigs_safe.
    {
      exact Htag.
    }
    {
      exact Hsent.
    }
    {
      exact Hin_packet.
    }
  Qed.

  Lemma mcp_honest_deliver_step_sent_fast_block_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (p p_sent : @timed_packet McpParametricTimedParamsT)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (st_before : McpLocalStateT Sig)
      (s_sent : SlotT) (mb_sent : MetaBlockT Sig) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventDeliver McpParametricTimedParamsT
        p outputs new_packets ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    tn_state net (tp_dst p) = McpHonestState st_before ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t (tp_body p) ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st_before ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_body p_sent = MMsgFastBlock s_sent mb_sent ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time
      tr t s_sent mb_sent.
  Proof.
    intros Hparametric Hstep Hkind Hhonest_dst Hstate Hmsg_safe
      Hlocal Hin_packet Hbody_packet.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets delivered outputs' d sent
        new_packets' next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs' d sent new_packets' next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs' d sent timer_commands
        new_packets' next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h outputs' d sent timer_commands
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands new_packets' next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    simpl in Hin_packet.
    destruct
      (@tag_packets_from_in
         McpParametricTimedParamsT
         event_time (tn_next_id net0) (tp_dst p)
         sent new_packets next_id' p_sent Htag Hin_packet)
      as [dst_sent [body_sent [Hin_sent [_Hsrc [_Hdst
        [Hbody_sent _Hsent_at]]]]]].
    rewrite Hbody_sent in Hbody_packet.
    subst body_sent.
    change
      (@mcp_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert (McpByzantineData PrivateKey Sig)
        _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        (mcp_validator_sign_fallback_entry
           validator_private_key sign_fallback_entry_with_key)
        (mcp_validator_sign_fallback_slot
           validator_private_key sign_fallback_slot_with_key)
        (mcp_validator_sign_commit_entries
           validator_private_key sign_commit_entries_with_key)
        valid_chunk_message valid_vote_message valid_fast_metablock
        valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        (mcp_parametric_byzantine_net_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_net_handler)
        (local_clock (tp_dst p) event_time)
        (tp_dst p) (tp_src p) (tp_body p)
        (tn_state net0 (tp_dst p)) =
      (outputs, d, sent)) in Hhandler.
    replace (tn_state net0 (tp_dst p)) with
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         (McpByzantineData PrivateKey Sig) st_before)
      in Hhandler by (symmetry; exact Hstate).
    cbn in Hhandler.
    destruct
      (@honest_net_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
         (mcp_validator_sign_fallback_entry
            validator_private_key sign_fallback_entry_with_key)
         (mcp_validator_sign_fallback_slot
            validator_private_key sign_fallback_slot_with_key)
         (mcp_validator_sign_commit_entries
            validator_private_key sign_commit_entries_with_key)
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
         valid_mvba_input
         try_fast_metablock try_fast_commit_certificate try_fallback_metablock
         (local_clock (tp_dst p) event_time)
         (tp_dst p) (tp_src p) (tp_body p)
         st_before)
      as [[outputs0 st_after] sent0] eqn:Hhonest_handler.
    inversion Hhandler; subst; clear Hhandler.
    eapply mcp_honest_net_handler_sent_fast_block_sigs_safe.
    {
      exact Hparametric.
    }
    {
      exact Hhonest_handler.
    }
    {
      exact Hmsg_safe.
    }
    {
      exact Hlocal.
    }
    {
      exact Hin_sent.
    }
  Qed.

  Lemma mcp_finalization_certificate_for_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (s : SlotT)
      (certificates : list
        (@RetainedFinalizationCertificate
          Validator Root Share Sig FastCommitCert))
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert) :
    Forall (mcp_retained_certificate_sigs_safe tr t) certificates ->
    finalization_certificate_for s certificates = Some cert ->
    mcp_retained_certificate_sigs_safe tr t cert.
  Proof.
    intros Hsafe Hfind.
    induction Hsafe as [|head rest Hhead Hrest IH].
    {
      discriminate.
    }
    {
      cbn [finalization_certificate_for] in Hfind.
      case_bool_decide.
      {
        inversion Hfind; subst cert.
        exact Hhead.
      }
      {
        apply IH.
        exact Hfind.
      }
    }
  Qed.

  Lemma mcp_open_slot_preserves_retained_certificates
      (s : SlotT) (st : McpLocalStateT Sig) :
    mls_finalization_certificates (open_slot_and_skip_lower s st) =
    mls_finalization_certificates st.
  Proof.
    unfold open_slot_and_skip_lower, mark_skipped_many, add_open_slot.
    destruct (slot_opened s st);
      reflexivity.
  Qed.

  Lemma mcp_finalize_retained_certificate_sent
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    finalize_retained_certificate validators recover_proposals cert st =
      (outputs, st', sent) ->
    sent = broadcast validators (retained_finalization_message cert).
  Proof.
    unfold finalize_retained_certificate.
    destruct
      (emit_finalization_outputs
         (retained_finalization_slot cert)
         (recover_proposals
            (retained_finalization_slot cert)
            (retained_finalization_entries cert))
         st).
    intros Hfinalize.
    inversion Hfinalize.
    reflexivity.
  Qed.

  Lemma mcp_no_fast_block_in_retained_certificate_broadcast
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (dst : Validator) (s_fast : SlotT) (mb : MetaBlockT Sig) :
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig))
        (broadcast validators (retained_finalization_message cert)).
  Proof.
    intros Hin.
    unfold broadcast in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _]].
    destruct cert;
      inversion Heq.
  Qed.

  Lemma mcp_no_fast_block_in_buffered_messages_for_replay
      (me dst : Validator) (s s_fast : SlotT)
      (slot_state : McpSlotStateT Sig) (mb : MetaBlockT Sig) :
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig))
        (buffered_messages_for_replay
           (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           me s slot_state).
  Proof.
    intros Hin.
    unfold buffered_messages_for_replay in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [buffered [Heq _]].
    inversion Heq.
  Qed.

  Lemma mcp_buffered_messages_for_replay_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (s : SlotT) (st : McpLocalStateT Sig) :
    mcp_local_buffered_messages_sigs_safe tr t st ->
    forall dst msg,
      In (dst, msg)
        (buffered_messages_for_replay
           (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           me s (get_slot_state s st)) ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Hsafe dst msg Hin.
    unfold buffered_messages_for_replay in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [buffered [Heq Hin]].
    inversion Heq; subst dst msg; clear Heq.
    apply filter_In in Hin.
    destruct Hin as [Hin _].
    apply in_rev in Hin.
    specialize (Hsafe s).
    apply Forall_forall with (x:=buffered) in Hsafe.
    {
      unfold mcp_message_sigs_safe_for_vote_provenance_by_time.
      constructor.
      exact Hsafe.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma mcp_honest_input_handler_no_sent_fast_block
      (me dst : Validator) (inp : McpInputT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (s_fast : SlotT) (mb : MetaBlockT Sig) :
    honest_input_handler
      validators
      decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      me inp st = (outs, st', sent) ->
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig)) sent.
  Proof.
    intros Hhandler Hin.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | s_open | s_commit commit_mb commit_cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst outs st' sent; clear Hhandler;
        simpl in Hin; contradiction.
    }
    {
      destruct (slot_opened s_open st || slot_resolved s_open st).
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
      {
        remember (open_slot_and_skip_lower s_open st) as opened_state.
        destruct
          (finalization_certificate_for
             s_open (mls_finalization_certificates opened_state))
          as [cert|] eqn:Hcert.
        {
          destruct
            (retained_finalization_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_fast_commit_certificate cert)
            eqn:Hvalid.
          {
            destruct
              (finalize_retained_certificate
                 validators recover_proposals cert opened_state)
              as [[final_outputs final_state] final_sent]
              eqn:Hfinalize.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            rewrite
              (mcp_finalize_retained_certificate_sent Hfinalize)
              in Hin.
            eapply mcp_no_fast_block_in_retained_certificate_broadcast.
            exact Hin.
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_no_fast_block_in_buffered_messages_for_replay.
            exact Hin.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply mcp_no_fast_block_in_buffered_messages_for_replay.
          exact Hin.
        }
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input commit_mb = true /\
            valid_mvba_certificate commit_mb commit_cert = true /\
            metablock_slot commit_mb = s_commit /\
            active_participating s_commit st = true /\
            mss_mvba_invoked (get_slot_state s_commit st) = true /\
            slot_finalized s_commit st = false)).
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        eapply mcp_no_fast_block_in_fallback_commit_vote_broadcast.
        exact Hin.
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
  Qed.

  Lemma mcp_honest_input_handler_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (inp : McpInputT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp ->
    mcp_local_retained_certificates_sigs_safe tr t st ->
    mcp_local_buffered_messages_sigs_safe tr t st ->
    honest_input_handler
      validators
      decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      me inp st = (outs, st', sent) ->
    forall dst msg,
      In (dst, msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Henv Hhonest Hinput Hretained Hbuffered Hhandler dst msg Hin.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | s_open | s_commit commit_mb commit_cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst outs st' sent; clear Hhandler;
        simpl in Hin; contradiction.
    }
    {
      destruct (slot_opened s_open st || slot_resolved s_open st).
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
      {
        remember (open_slot_and_skip_lower s_open st) as opened_state.
        assert
          (Hbuffered_opened :
            mcp_local_buffered_messages_sigs_safe tr t opened_state).
        {
          rewrite Heqopened_state.
          apply
            mcp_open_slot_and_skip_lower_preserves_local_buffered_messages_sigs_safe.
          exact Hbuffered.
        }
        destruct
          (finalization_certificate_for
             s_open (mls_finalization_certificates opened_state))
          as [cert|] eqn:Hcert.
        {
          destruct
            (retained_finalization_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_fast_commit_certificate cert)
            eqn:Hvalid.
          {
            destruct
              (finalize_retained_certificate
                 validators recover_proposals cert opened_state)
              as [[final_outputs final_state] final_sent]
              eqn:Hfinalize.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            rewrite
              (mcp_finalize_retained_certificate_sent Hfinalize)
              in Hin.
            unfold broadcast in Hin.
            apply in_map_iff in Hin.
            destruct Hin as [recipient [Hmessage _]].
            inversion Hmessage; subst recipient msg.
            assert
              (Hopened :
                Forall
                  (mcp_retained_certificate_sigs_safe tr t)
                  (mls_finalization_certificates opened_state)).
            {
              unfold mcp_local_retained_certificates_sigs_safe in Hretained.
              rewrite Heqopened_state.
              rewrite mcp_open_slot_preserves_retained_certificates.
              exact Hretained.
            }
            exact
              (mcp_finalization_certificate_for_sigs_safe
                 s_open Hopened Hcert).
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_buffered_messages_for_replay_sigs_safe.
            {
              exact Hbuffered_opened.
            }
            {
              exact Hin.
            }
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply mcp_buffered_messages_for_replay_sigs_safe.
          {
            exact Hbuffered_opened.
          }
          {
            exact Hin.
          }
        }
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input commit_mb = true /\
            valid_mvba_certificate commit_mb commit_cert = true /\
            metablock_slot commit_mb = s_commit /\
            active_participating s_commit st = true /\
            mss_mvba_invoked (get_slot_state s_commit st) = true /\
            slot_finalized s_commit st = false)).
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        unfold broadcast in Hin.
        apply in_map_iff in Hin.
        destruct Hin as [dst' [Heq _Hin_dst]].
        inversion Heq; subst dst msg; clear Heq.
        eapply mcp_honest_fallback_commit_vote_message_sigs_safe; eauto.
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        simpl in Hin.
        contradiction.
      }
    }
  Qed.

  Lemma mcp_honest_startup_handler_no_sent_fast_block
      (me dst : Validator) (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT))
      (s_fast : SlotT) (mb : MetaBlockT Sig) :
    honest_startup_handler me st = (outs, st', sent, timer_commands) ->
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig)) sent.
  Proof.
    intros Hhandler Hin.
    unfold honest_startup_handler in Hhandler.
    inversion Hhandler; subst outs st' sent timer_commands; clear Hhandler.
    simpl in Hin.
    contradiction.
  Qed.

  Lemma mcp_honest_startup_handler_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    honest_startup_handler me st = (outs, st', sent, timer_commands) ->
    forall dst msg,
      In (dst, msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Hhandler dst msg Hin.
    unfold honest_startup_handler in Hhandler.
    inversion Hhandler; subst outs st' sent timer_commands; clear Hhandler.
    simpl in Hin.
    contradiction.
  Qed.

  Lemma mcp_honest_timer_handler_message_sigs_safe_from_sent
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    (forall s dst,
      In
        (dst,
         MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s (get_slot_state s st)))
        sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr t
        (MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s (get_slot_state s st)))) ->
    (forall s slot_state1 sent_vote proposer old_evidence,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        me now s (get_slot_state s st) = (slot_state1, sent_vote) ->
      lookup_evidence proposer (mss_evidence slot_state1) =
      Some old_evidence ->
      @EvidenceItem_R Validator Root Sig Sig
        (mcp_signature_safe_R
           (mcp_signature_vote_provenance_by_time tr t))
        (proposer, old_evidence) (proposer, old_evidence)) ->
    (forall s slot_state1 sent_vote proposer root proposer_sig,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        me now s (get_slot_state s st) = (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      now me tm st = (outs, st', sent, timer_commands) ->
    forall dst msg,
      In (dst, msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Henv Hhonest Hsent_vote Hstored_safe Hdecoded_safe Hhandler
      dst msg Hin.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s_start | s_vote | s_fallback | s_mvba].
    {
      eapply mcp_slot_start_timer_step_message_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        exact Hhandler.
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_vote st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_message_sigs_safe_from_sent.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        intros dst0 Hin_vote.
        eapply Hsent_vote.
        exact Hin_vote.
      }
      {
        intros slot_state1 sent_vote proposer old_evidence Hvote Hlookup.
        eapply Hstored_safe.
        {
          exact Hvote.
        }
        {
          exact Hlookup.
        }
      }
      {
        intros slot_state1 sent_vote proposer root proposer_sig
          Hvote Hin_proposer Hdecoded.
        eapply Hdecoded_safe.
        {
          exact Hvote.
        }
        {
          exact Hin_proposer.
        }
        {
          exact Hdecoded.
        }
      }
      {
        exact Hphase.
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_fallback st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_message_sigs_safe_from_sent.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        intros dst0 Hin_vote.
        eapply Hsent_vote.
        exact Hin_vote.
      }
      {
        intros slot_state1 sent_vote proposer old_evidence Hvote Hlookup.
        eapply Hstored_safe.
        {
          exact Hvote.
        }
        {
          exact Hlookup.
        }
      }
      {
        intros slot_state1 sent_vote proposer root proposer_sig
          Hvote Hin_proposer Hdecoded.
        eapply Hdecoded_safe.
        {
          exact Hvote.
        }
        {
          exact Hin_proposer.
        }
        {
          exact Hdecoded.
        }
      }
      {
        exact Hphase.
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_mvba st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_message_sigs_safe_from_sent.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        intros dst0 Hin_vote.
        eapply Hsent_vote.
        exact Hin_vote.
      }
      {
        intros slot_state1 sent_vote proposer old_evidence Hvote Hlookup.
        eapply Hstored_safe.
        {
          exact Hvote.
        }
        {
          exact Hlookup.
        }
      }
      {
        intros slot_state1 sent_vote proposer root proposer_sig
          Hvote Hin_proposer Hdecoded.
        eapply Hdecoded_safe.
        {
          exact Hvote.
        }
        {
          exact Hin_proposer.
        }
        {
          exact Hdecoded.
        }
      }
      {
        exact Hphase.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma mcp_honest_timer_handler_message_sigs_safe_from_sent_and_evidence
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    (forall s dst,
      In
        (dst,
         MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s (get_slot_state s st)))
        sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr t
        (MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s (get_slot_state s st)))) ->
    (forall s slot_state1 sent_vote proposer root proposer_sig,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        me now s (get_slot_state s st) = (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      now me tm st = (outs, st', sent, timer_commands) ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    forall dst msg,
      In (dst, msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg.
  Proof.
    intros Henv Hhonest Hsent_vote Hdecoded_safe Hhandler Hevidence_safe
      dst msg Hin.
    eapply mcp_honest_timer_handler_message_sigs_safe_from_sent.
    {
      exact Henv.
    }
    {
      exact Hhonest.
    }
    {
      exact Hsent_vote.
    }
    {
      intros s slot_state1 sent_vote proposer old_evidence Hvote Hlookup.
      eapply mcp_lookup_evidence_sigs_safe_for_vote_provenance_by_time.
      {
        eapply mcp_slot_vote_phase_step_preserves_slot_evidence_sigs_safe.
        {
          exact Hvote.
        }
        {
          apply Hevidence_safe.
        }
      }
      {
        exact Hlookup.
      }
    }
    {
      exact Hdecoded_safe.
    }
    {
      exact Hhandler.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma mcp_honest_timer_step_message_sigs_safe_from_sent_and_evidence
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (tm : McpTimerT)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT))
      (st_before : McpLocalStateT Sig)
      (p_sent : @timed_packet McpParametricTimedParamsT) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventTimer McpParametricTimedParamsT
        h tm outputs new_packets timer_commands ->
    tn_state net h = McpHonestState st_before ->
    @honest_node Validator node_is_honest h ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
      tr t st_before ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
      tr t st_before ->
    In ev tr ->
    te_time ev <= t ->
    (forall s slot_state1 sent_vote proposer root proposer_sig,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        h (local_clock h (te_time ev)) s
        (get_slot_state s st_before) =
      (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        h s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (tp_body p_sent).
  Proof.
    intros Henv Hstep Hkind Hstate Hhonest Hchunks Hevidence Hev Hle
      Hdecoded_safe Hin_packet.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets delivered outputs0 d sent
        new_packets0 next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands0 Htag
      | net0 event_time h0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs0 d sent
        timer_commands0 new_packets0 next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    simpl in Hin_packet.
    destruct
      (@tag_packets_from_in
         McpParametricTimedParamsT
         _ _ _ _ _ _ p_sent Htag Hin_packet)
      as [dst_sent [body_sent [Hin_sent [_Hsrc [_Hdst
        [Hbody_sent _Hsent_at]]]]]].
    rewrite Hbody_sent.
    replace (tn_state net0 (st_owner scheduled)) with
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         (McpByzantineData PrivateKey Sig) st_before)
      in Hhandler by (symmetry; exact Hstate).
    cbn in Hhandler.
    destruct
      (@honest_timer_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root
         (mcp_validator_sign_proposal_root
            validator_private_key sign_proposal_root_with_key)
         (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
         (mcp_validator_sign_fallback_entry
            validator_private_key sign_fallback_entry_with_key)
         (mcp_validator_sign_fallback_slot
            validator_private_key sign_fallback_slot_with_key)
         valid_fast_metablock valid_mvba_input try_fallback_metablock
         (local_clock (st_owner scheduled) event_time)
         (st_owner scheduled) (st_timer scheduled) st_before)
      as [[[outputs_h st_after] sent_h] timer_commands_h]
      eqn:Hhonest_handler.
    inversion Hhandler; subst; clear Hhandler.
    eapply mcp_honest_timer_handler_message_sigs_safe_from_sent.
    {
      exact Henv.
    }
    {
      exact Hhonest.
    }
    {
      intros s dst0 Hin_vote.
      destruct
        (@tag_packets_from_out McpParametricTimedParamsT
           _ _ _ _ _ _ dst0
           (MMsgVote
              (vote_message_for decrypt_share
                 (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
                 (st_owner scheduled) s (get_slot_state s st_before)))
           Htag Hin_vote)
        as [p_vote [Hp_vote [Hsrc [Hdst [Hbody Hsent_at]]]]].
      pose proof
        (@tag_packets_from_sender McpParametricTimedParamsT
           _ _ _ _ _ _ p_vote Htag Hp_vote)
        as Hsender.
      unfold mcp_message_sigs_safe_for_vote_provenance_by_time.
      constructor.
      eapply mcp_vote_message_for_sigs_safe_from_self_packet_by_time.
      {
        exact Henv.
      }
      {
        exact Hle.
      }
      {
        exact Hev.
      }
      {
        simpl.
        exact Hp_vote.
      }
      {
        exact Hsender.
      }
      {
        exact Hsrc.
      }
      {
        exact Hbody.
      }
      {
        exact Hsent_at.
      }
      {
        exact Hhonest.
      }
      {
        apply Hchunks.
      }
    }
    {
      intros s slot_state1 sent_vote proposer old_evidence Hvote Hlookup.
      eapply mcp_lookup_evidence_sigs_safe_for_vote_provenance_by_time.
      {
        eapply mcp_slot_vote_phase_step_preserves_slot_evidence_sigs_safe.
        {
          exact Hvote.
        }
        {
          apply Hevidence.
        }
      }
      {
        exact Hlookup.
      }
    }
    {
      intros s slot_state1 sent_vote proposer root proposer_sig
        Hvote_step Hin_proposer Hdecoded.
      eapply Hdecoded_safe.
      {
        exact Hvote_step.
      }
      {
        exact Hin_proposer.
      }
      {
        exact Hdecoded.
      }
    }
    {
      exact Hhonest_handler.
    }
    {
      exact Hin_sent.
    }
  Qed.

  Lemma mcp_honest_timer_handler_no_sent_fast_block
      (me dst : Validator) (now : nat) (tm : McpTimerT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT))
      (s_fast : SlotT) (mb : MetaBlockT Sig) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      now me tm st = (outs, st', sent, timer_commands) ->
    ~ In (dst, (MMsgFastBlock s_fast mb : McpMessageT Sig)) sent.
  Proof.
    intros Hhandler Hin.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s_start | s_vote | s_fallback | s_mvba].
    {
      eapply mcp_slot_start_timer_step_no_sent_fast_block.
      {
        exact Hhandler.
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_vote st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_no_sent_fast_block.
      {
        exact Hphase.
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_fallback st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_no_sent_fast_block.
      {
        exact Hphase.
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_mvba st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_no_sent_fast_block.
      {
        exact Hphase.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma mcp_honest_input_step_no_sent_fast_block
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (inp : McpInputT Sig)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT))
      (st_before : McpLocalStateT Sig)
      (p_sent : @timed_packet McpParametricTimedParamsT)
      (s_sent : SlotT) (mb_sent : MetaBlockT Sig) :
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventInput McpParametricTimedParamsT
        h inp outputs new_packets timer_commands ->
    tn_state net h = McpHonestState st_before ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_body p_sent = MMsgFastBlock s_sent mb_sent ->
    False.
  Proof.
    intros Hstep Hkind Hstate Hin_packet Hbody_packet.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets delivered outputs' d sent
        new_packets' next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs' d sent new_packets' next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hstarted Hhandler Htimer_commands0 Htag
      | net0 event_time h0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands0 new_packets' next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    {
      simpl in Hin_packet.
      destruct
        (@tag_packets_from_in
           McpParametricTimedParamsT
           event_time (tn_next_id net0) h
           sent new_packets next_id' p_sent Htag Hin_packet)
        as [dst_sent [body_sent [Hin_sent [_Hsrc [_Hdst
          [Hbody_sent _Hsent_at]]]]]].
      rewrite Hbody_sent in Hbody_packet.
      subst body_sent.
      replace (tn_state net0 h) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           (McpByzantineData PrivateKey Sig) st_before)
        in Hhandler by (symmetry; exact Hstate).
      cbn in Hhandler.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators
           decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate h inp st_before)
        as [[outputs0 st_after] sent0] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      eapply mcp_honest_input_handler_no_sent_fast_block.
      {
        exact Hhonest_handler.
      }
      {
        exact Hin_sent.
      }
    }
    {
      simpl in Hin_packet.
      destruct
        (@tag_packets_from_in
           McpParametricTimedParamsT
           event_time (tn_next_id net0) h
           sent new_packets next_id' p_sent Htag Hin_packet)
        as [dst_sent [body_sent [Hin_sent [_Hsrc [_Hdst
          [Hbody_sent _Hsent_at]]]]]].
      rewrite Hbody_sent in Hbody_packet.
      subst body_sent.
      replace (tn_state net0 h) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           (McpByzantineData PrivateKey Sig) st_before)
        in Hhandler by (symmetry; exact Hstate).
      cbn in Hhandler.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators
           decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate h inp st_before)
        as [[outputs0 st_after] sent0] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      eapply mcp_honest_input_handler_no_sent_fast_block.
      {
        exact Hhonest_handler.
      }
      {
        exact Hin_sent.
      }
    }
  Qed.

  Lemma mcp_honest_input_step_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (inp : McpInputT Sig)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT))
      (st_before : McpLocalStateT Sig)
      (p_sent : @timed_packet McpParametricTimedParamsT) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest h ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventInput McpParametricTimedParamsT
        h inp outputs new_packets timer_commands ->
    tn_state net h = McpHonestState st_before ->
    mcp_local_retained_certificates_sigs_safe tr t st_before ->
    mcp_local_buffered_messages_sigs_safe tr t st_before ->
    mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (tp_body p_sent).
  Proof.
    intros Henv Hhonest Hstep Hkind Hstate Hretained Hbuffered Hinput
      Hin_packet.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets delivered outputs' d sent
        new_packets' next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs' d sent new_packets' next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hstarted Hhandler Htimer_commands0 Htag
      | net0 event_time h0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands0 new_packets' next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    {
      simpl in Hin_packet.
      destruct
        (@tag_packets_from_in
           McpParametricTimedParamsT
           event_time (tn_next_id net0) h
           sent new_packets next_id' p_sent Htag Hin_packet)
        as [dst_sent [body_sent [Hin_sent [_Hsrc [_Hdst
          [Hbody_sent _Hsent_at]]]]]].
      rewrite Hbody_sent.
      replace (tn_state net0 h) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           (McpByzantineData PrivateKey Sig) st_before)
        in Hhandler by (symmetry; exact Hstate).
      cbn in Hhandler.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators
           decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate h inp st_before)
        as [[outputs0 st_after] sent0] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      eapply mcp_honest_input_handler_message_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        exact Hinput.
      }
      {
        exact Hretained.
      }
      {
        exact Hbuffered.
      }
      {
        exact Hhonest_handler.
      }
      {
        exact Hin_sent.
      }
    }
    {
      simpl in Hin_packet.
      destruct
        (@tag_packets_from_in
           McpParametricTimedParamsT
           event_time (tn_next_id net0) h
           sent new_packets next_id' p_sent Htag Hin_packet)
        as [dst_sent [body_sent [Hin_sent [_Hsrc [_Hdst
          [Hbody_sent _Hsent_at]]]]]].
      rewrite Hbody_sent.
      replace (tn_state net0 h) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           (McpByzantineData PrivateKey Sig) st_before)
        in Hhandler by (symmetry; exact Hstate).
      cbn in Hhandler.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators
           decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate h inp st_before)
        as [[outputs0 st_after] sent0] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      eapply mcp_honest_input_handler_message_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        exact Hinput.
      }
      {
        exact Hretained.
      }
      {
        exact Hbuffered.
      }
      {
        exact Hhonest_handler.
      }
      {
        exact Hin_sent.
      }
    }
  Qed.

  Lemma mcp_honest_startup_step_no_sent_fast_block
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT))
      (st_before : McpLocalStateT Sig)
      (p_sent : @timed_packet McpParametricTimedParamsT)
      (s_sent : SlotT) (mb_sent : MetaBlockT Sig) :
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventStartup McpParametricTimedParamsT
        h outputs new_packets timer_commands ->
    tn_state net h = McpHonestState st_before ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_body p_sent = MMsgFastBlock s_sent mb_sent ->
    False.
  Proof.
    intros Hstep Hkind Hstate Hin_packet Hbody_packet.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets delivered outputs' d sent
        new_packets' next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs' d sent new_packets' next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hstarted Hhandler Htimer_commands0 Htag
      | net0 event_time h0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands0 new_packets' next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    simpl in Hin_packet.
    destruct
      (@tag_packets_from_in
         McpParametricTimedParamsT
         event_time (tn_next_id net0) h
         sent new_packets next_id' p_sent Htag Hin_packet)
      as [dst_sent [body_sent [Hin_sent [_Hsrc [_Hdst
        [Hbody_sent _Hsent_at]]]]]].
    rewrite Hbody_sent in Hbody_packet.
    subst body_sent.
    replace (tn_state net0 h) with
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         (McpByzantineData PrivateKey Sig) st_before)
      in Hhandler by (symmetry; exact Hstate).
    cbn in Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    simpl in Hin_sent.
    contradiction.
  Qed.

  Lemma mcp_honest_startup_step_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT))
      (st_before : McpLocalStateT Sig)
      (p_sent : @timed_packet McpParametricTimedParamsT) :
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventStartup McpParametricTimedParamsT
        h outputs new_packets timer_commands ->
    tn_state net h = McpHonestState st_before ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (tp_body p_sent).
  Proof.
    intros Hstep Hkind Hstate Hin_packet.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets delivered outputs' d sent
        new_packets' next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs' d sent new_packets' next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hstarted Hhandler Htimer_commands0 Htag
      | net0 event_time h0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands0 new_packets' next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    simpl in Hin_packet.
    destruct
      (@tag_packets_from_in
         McpParametricTimedParamsT
         event_time (tn_next_id net0) h
         sent new_packets next_id' p_sent Htag Hin_packet)
      as [dst_sent [body_sent [Hin_sent [_Hsrc [_Hdst
        [Hbody_sent _Hsent_at]]]]]].
    rewrite Hbody_sent.
    replace (tn_state net0 h) with
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         (McpByzantineData PrivateKey Sig) st_before)
      in Hhandler by (symmetry; exact Hstate).
    cbn in Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    simpl in Hin_sent.
    contradiction.
  Qed.

  Lemma mcp_honest_timer_step_no_sent_fast_block
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (tm : McpTimerT)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT))
      (st_before : McpLocalStateT Sig)
      (p_sent : @timed_packet McpParametricTimedParamsT)
      (s_sent : SlotT) (mb_sent : MetaBlockT Sig) :
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventTimer McpParametricTimedParamsT
        h tm outputs new_packets timer_commands ->
    tn_state net h = McpHonestState st_before ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_body p_sent = MMsgFastBlock s_sent mb_sent ->
    False.
  Proof.
    intros Hstep Hkind Hstate Hin_packet Hbody_packet.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets delivered outputs' d sent
        new_packets' next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs' d sent new_packets' next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hstarted Hhandler Htimer_commands0 Htag
      | net0 event_time h0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands0 new_packets' next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    simpl in Hin_packet.
    destruct
      (@tag_packets_from_in
         McpParametricTimedParamsT
         event_time (tn_next_id net0) (st_owner scheduled)
         sent new_packets next_id' p_sent Htag Hin_packet)
      as [dst_sent [body_sent [Hin_sent [_Hsrc [_Hdst
        [Hbody_sent _Hsent_at]]]]]].
    rewrite Hbody_sent in Hbody_packet.
    subst body_sent.
    replace (tn_state net0 (st_owner scheduled)) with
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         (McpByzantineData PrivateKey Sig) st_before)
      in Hhandler by (symmetry; exact Hstate).
    cbn in Hhandler.
    destruct
      (@honest_timer_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root
         (mcp_validator_sign_proposal_root
            validator_private_key sign_proposal_root_with_key)
         (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
         (mcp_validator_sign_fallback_entry
            validator_private_key sign_fallback_entry_with_key)
         (mcp_validator_sign_fallback_slot
            validator_private_key sign_fallback_slot_with_key)
         valid_fast_metablock valid_mvba_input try_fallback_metablock
         (local_clock (st_owner scheduled) event_time)
         (st_owner scheduled) (st_timer scheduled) st_before)
      as [[[outputs0 st_after] sent0] timer_commands0] eqn:Hhonest_handler.
    inversion Hhandler; subst; clear Hhandler.
    eapply mcp_honest_timer_handler_no_sent_fast_block.
    {
      exact Hhonest_handler.
    }
    {
      exact Hin_sent.
    }
  Qed.

  Lemma mcp_honest_timer_step_slot_start_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (s_start : SlotT)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT))
      (st_before : McpLocalStateT Sig)
      (p_sent : @timed_packet McpParametricTimedParamsT) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventTimer McpParametricTimedParamsT
        h (MTimerSlotStart s_start) outputs new_packets timer_commands ->
    tn_state net h = McpHonestState st_before ->
    @honest_node Validator node_is_honest h ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (tp_body p_sent).
  Proof.
    intros Henv Hstep Hkind Hstate Hhonest Hin_packet.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets delivered outputs' d sent
        new_packets' next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs' d sent new_packets' next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hstarted Hhandler Htimer_commands0 Htag
      | net0 event_time h0 outputs' d sent timer_commands0
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands0 new_packets' next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    simpl in Hin_packet.
    destruct
      (@tag_packets_from_in
         McpParametricTimedParamsT
         event_time (tn_next_id net0) (st_owner scheduled)
         sent new_packets next_id' p_sent Htag Hin_packet)
      as [dst_sent [body_sent [Hin_sent [_Hsrc [_Hdst
        [Hbody_sent _Hsent_at]]]]]].
    rewrite Hbody_sent.
    replace (tn_state net0 (st_owner scheduled)) with
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         (McpByzantineData PrivateKey Sig) st_before)
      in Hhandler by (symmetry; exact Hstate).
    cbn in Hhandler.
    rewrite H1 in Hhandler.
    cbn in Hhandler.
    destruct
      (slot_start_timer_step
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof
         (mcp_validator_sign_proposal_root
            validator_private_key sign_proposal_root_with_key)
         (st_owner scheduled)
         (local_clock (st_owner scheduled) event_time)
         s_start st_before)
      as [[[outputs_slot st_after] sent_slot] timer_commands_slot]
      eqn:Hslot_start.
    inversion Hhandler; subst; clear Hhandler.
    eapply mcp_slot_start_timer_step_message_sigs_safe.
    {
      exact Henv.
    }
    {
      exact Hhonest.
    }
    {
      exact Hslot_start.
    }
    {
      exact Hin_sent.
    }
  Qed.

  Definition mcp_timed_step_fast_block_sigs_safe_pre
      (KeySafe : PrivateKey -> Prop)
      (tr : list McpParametricEventT) (t : nat)
      (net : McpParametricNetworkT) (ev : McpParametricEventT) : Prop :=
    let SignatureSafe := mcp_signature_vote_provenance_by_time tr t in
    match te_kind ev with
    | TimedEventDeliver p _ _ =>
        match tn_state net (tp_dst p) with
        | McpHonestState st =>
            @honest_node Validator node_is_honest (tp_dst p) /\
            mcp_message_sigs_safe_for_vote_provenance_by_time
              tr t (tp_body p) /\
            mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st
        | McpByzantineState st =>
            @MessageSigsSafe
              Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
              Sig SignatureSafe (tp_body p) /\
            @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st
        end
    | TimedEventDeliverTimers p _ _ _ =>
        match tn_state net (tp_dst p) with
        | McpHonestState st =>
            @honest_node Validator node_is_honest (tp_dst p) /\
            mcp_message_sigs_safe_for_vote_provenance_by_time
              tr t (tp_body p) /\
            mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st
        | McpByzantineState st =>
            @MessageSigsSafe
              Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
              Sig SignatureSafe (tp_body p) /\
            @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st
        end
    | TimedEventInput h inp _ _ _ =>
        match tn_state net h with
        | McpHonestState _ => True
        | McpByzantineState st =>
            @InputSigsSafe
              Validator Payload Root MvbaCert Sig SignatureSafe inp /\
            @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st
        end
    | TimedEventStartup h _ _ _ =>
        match tn_state net h with
        | McpHonestState _ => True
        | McpByzantineState st =>
            @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st
        end
    | TimedEventTimer h _ _ _ _ =>
        match tn_state net h with
        | McpHonestState _ => True
        | McpByzantineState st =>
            @ByzantineStateSafe PrivateKey Sig KeySafe SignatureSafe st
        end
    | TimedEventDrop _
    | TimedEventIdle => True
    end.

  Lemma mcp_parametric_step_no_deliver_timer_event
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (p : @timed_packet McpParametricTimedParamsT)
      (outputs : list (McpOutputT Sig))
      (packets : list (@timed_packet McpParametricTimedParamsT))
      (commands : list (timer_command McpTimerT)) :
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev = TimedEventDeliverTimers p outputs packets commands ->
    False.
  Proof.
    intros Hstep Hkind.
    destruct Hstep; simpl in Hkind; discriminate.
  Qed.

  Lemma mcp_vote_sigs_safe_from_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (vote : VoteMessageT Sig) :
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (MMsgVote vote) ->
    mcp_vote_sigs_safe_for_vote_provenance_by_time tr t vote.
  Proof.
    intros Hmsg.
    unfold mcp_message_sigs_safe_for_vote_provenance_by_time in Hmsg.
    unfold mcp_vote_sigs_safe_for_vote_provenance_by_time.
    inversion Hmsg; subst.
    assumption.
  Qed.

  Lemma mcp_chunk_sigs_safe_from_message_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (chunk : ChunkMessageT Sig) :
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (MMsgChunk chunk) ->
    mcp_chunk_sigs_safe_for_vote_provenance_by_time tr t chunk.
  Proof.
    intros Hmsg.
    unfold mcp_message_sigs_safe_for_vote_provenance_by_time in Hmsg.
    unfold mcp_chunk_sigs_safe_for_vote_provenance_by_time.
    inversion Hmsg; subst.
    assumption.
  Qed.

  Lemma mcp_timed_step_fast_block_sigs_safe_pre_from_network_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT) :
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_parametric_network_state_shape_consistent net ->
    mcp_parametric_network_state_sigs_safe tr t net ->
    mcp_parametric_network_packets_sigs_safe tr t net ->
    (forall h inp outputs new_packets timer_commands,
      te_kind ev =
        @TimedEventInput McpParametricTimedParamsT
          h inp outputs new_packets timer_commands ->
      mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp) ->
    mcp_timed_step_fast_block_sigs_safe_pre
      mcp_byzantine_initial_key tr t net ev.
  Proof.
    intros Hstep Hshape Hstate_safe Hpackets_safe Hinput_safe.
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
      unfold mcp_timed_step_fast_block_sigs_safe_pre;
      simpl.
    {
      destruct (tn_state net0 (tp_dst p)) as [honest_state | byz_state]
        eqn:Hdst_state.
      {
        split.
        {
          specialize (Hshape (tp_dst p)).
          rewrite Hdst_state in Hshape.
          exact Hshape.
        }
        split.
        {
          assert (Hin_packet : In p (tn_packets net0)).
          {
            rewrite Hpackets.
            apply in_or_app.
            right.
            simpl.
            left.
            reflexivity.
          }
          specialize (Hpackets_safe p Hin_packet).
          exact Hpackets_safe.
        }
        {
          specialize (Hstate_safe (tp_dst p)).
          unfold mcp_parametric_node_state_sigs_safe in Hstate_safe.
          rewrite Hdst_state in Hstate_safe.
          exact Hstate_safe.
        }
      }
      {
        split.
        {
          assert (Hin_packet : In p (tn_packets net0)).
          {
            rewrite Hpackets.
            apply in_or_app.
            right.
            simpl.
            left.
            reflexivity.
          }
          exact (Hpackets_safe p Hin_packet).
        }
        {
          specialize (Hstate_safe (tp_dst p)).
          unfold mcp_parametric_node_state_sigs_safe in Hstate_safe.
          rewrite Hdst_state in Hstate_safe.
          exact Hstate_safe.
        }
      }
    }
    {
      destruct (tn_state net0 h) as [honest_state | byz_state]
        eqn:Hinput_state.
      {
        exact I.
      }
      {
        split.
        {
          eapply Hinput_safe.
          reflexivity.
        }
        {
          specialize (Hstate_safe h).
          unfold mcp_parametric_node_state_sigs_safe in Hstate_safe.
          rewrite Hinput_state in Hstate_safe.
          exact Hstate_safe.
        }
      }
    }
    {
      destruct (tn_state net0 h) as [honest_state | byz_state]
        eqn:Hinput_state.
      {
        exact I.
      }
      {
        split.
        {
          eapply Hinput_safe.
          reflexivity.
        }
        {
          specialize (Hstate_safe h).
          unfold mcp_parametric_node_state_sigs_safe in Hstate_safe.
          rewrite Hinput_state in Hstate_safe.
          exact Hstate_safe.
        }
      }
    }
    {
      destruct (tn_state net0 h) as [honest_state | byz_state]
        eqn:Hstartup_state.
      {
        exact I.
      }
      {
        specialize (Hstate_safe h).
        unfold mcp_parametric_node_state_sigs_safe in Hstate_safe.
        rewrite Hstartup_state in Hstate_safe.
        exact Hstate_safe.
      }
    }
    {
      destruct (tn_state net0 (st_owner scheduled))
        as [honest_state | byz_state] eqn:Htimer_state.
      {
        exact I.
      }
      {
        specialize (Hstate_safe (st_owner scheduled)).
        unfold mcp_parametric_node_state_sigs_safe in Hstate_safe.
        rewrite Htimer_state in Hstate_safe.
        exact Hstate_safe.
      }
    }
    {
      exact I.
    }
    {
      exact I.
    }
  Qed.

  Lemma mcp_parametric_timed_step_sent_fast_block_sigs_safe
      (KeySafe : PrivateKey -> Prop)
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (p_sent : @timed_packet McpParametricTimedParamsT)
      (s_sent : SlotT) (mb_sent : MetaBlockT Sig) :
    (forall key slot root,
      KeySafe key ->
      mcp_signature_vote_provenance_by_time tr t
        (sign_proposal_root_with_key key slot root)) ->
    (forall key entry,
      KeySafe key ->
      mcp_signature_vote_provenance_by_time tr t
        (sign_entry_with_key key entry)) ->
    (forall key entry,
      KeySafe key ->
      mcp_signature_vote_provenance_by_time tr t
        (sign_fallback_entry_with_key key entry)) ->
    (forall key slot,
      KeySafe key ->
      mcp_signature_vote_provenance_by_time tr t
        (sign_fallback_slot_with_key key slot)) ->
    (forall key slot entries,
      KeySafe key ->
      mcp_signature_vote_provenance_by_time tr t
        (sign_commit_entries_with_key key slot entries)) ->
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_timed_step_fast_block_sigs_safe_pre KeySafe tr t net ev ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_body p_sent = MMsgFastBlock s_sent mb_sent ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time
      tr t s_sent mb_sent.
  Proof.
    intros Hsign_root Hsign_entry Hsign_fallback_entry
      Hsign_fallback_slot Hsign_commit Henv Hstep Hpre Hin Hbody.
    destruct ev as [event_time kind].
    destruct kind as
      [ delivered outputs new_packets
      | delivered outputs new_packets timer_commands
      | h inp outputs new_packets timer_commands
      | h outputs new_packets timer_commands
      | h tm outputs new_packets timer_commands
      | dropped
      | ];
      unfold mcp_timed_step_fast_block_sigs_safe_pre in Hpre;
      simpl in Hpre, Hin, Hbody.
    {
      destruct (tn_state net (tp_dst delivered)) as [st_honest | st_byz]
        eqn:Hstate.
      {
        destruct Hpre as [Hhonest_dst [Hmsg_safe Hlocal]].
        eapply mcp_honest_deliver_step_sent_fast_block_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hstep.
        }
        {
          reflexivity.
        }
        {
          exact Hhonest_dst.
        }
        {
          exact Hstate.
        }
        {
          exact Hmsg_safe.
        }
        {
          exact Hlocal.
        }
        {
          exact Hin.
        }
        {
          exact Hbody.
        }
      }
      {
        destruct Hpre as [Hmsg_safe Hbyz_safe].
        assert
          (@MessageSigsSafe
             Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
             Sig (mcp_signature_vote_provenance_by_time tr t)
             (tp_body p_sent)) as Hsafe.
        {
          eapply mcp_parametric_byzantine_deliver_step_sent_packet_sigs_safe.
          {
            exact Hsign_root.
          }
          {
            exact Hsign_entry.
          }
          {
            exact Hsign_fallback_entry.
          }
          {
            exact Hsign_fallback_slot.
          }
          {
            exact Hsign_commit.
          }
          {
            exact Henv.
          }
          {
            exact Hstep.
          }
          {
            reflexivity.
          }
          {
            exact Hstate.
          }
          {
            exact Hmsg_safe.
          }
          {
            exact Hbyz_safe.
          }
          {
            exact Hin.
          }
        }
        rewrite Hbody in Hsafe.
        exact Hsafe.
      }
    }
    {
      exfalso.
      eapply mcp_parametric_step_no_deliver_timer_event.
      {
        exact Hstep.
      }
      {
        reflexivity.
      }
    }
    {
      destruct (tn_state net h) as [st_honest | st_byz] eqn:Hstate.
      {
        exfalso.
        eapply mcp_honest_input_step_no_sent_fast_block.
        {
          exact Hstep.
        }
        {
          reflexivity.
        }
        {
          exact Hstate.
        }
        {
          exact Hin.
        }
        {
          exact Hbody.
        }
      }
      {
        destruct Hpre as [Hinp_safe Hbyz_safe].
        assert
          (@MessageSigsSafe
             Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
             Sig (mcp_signature_vote_provenance_by_time tr t)
             (tp_body p_sent)) as Hsafe.
        {
          eapply mcp_parametric_byzantine_input_step_sent_packet_sigs_safe.
          {
            exact Hsign_root.
          }
          {
            exact Hsign_entry.
          }
          {
            exact Hsign_fallback_entry.
          }
          {
            exact Hsign_fallback_slot.
          }
          {
            exact Hsign_commit.
          }
          {
            exact Henv.
          }
          {
            exact Hstep.
          }
          {
            reflexivity.
          }
          {
            exact Hstate.
          }
          {
            exact Hinp_safe.
          }
          {
            exact Hbyz_safe.
          }
          {
            exact Hin.
          }
        }
        rewrite Hbody in Hsafe.
        exact Hsafe.
      }
    }
    {
      destruct (tn_state net h) as [st_honest | st_byz] eqn:Hstate.
      {
        exfalso.
        eapply mcp_honest_startup_step_no_sent_fast_block.
        {
          exact Hstep.
        }
        {
          reflexivity.
        }
        {
          exact Hstate.
        }
        {
          exact Hin.
        }
        {
          exact Hbody.
        }
      }
      {
        assert
          (@MessageSigsSafe
             Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
             Sig (mcp_signature_vote_provenance_by_time tr t)
             (tp_body p_sent)) as Hsafe.
        {
          eapply mcp_parametric_byzantine_startup_step_sent_packet_sigs_safe.
          {
            exact Hsign_root.
          }
          {
            exact Hsign_entry.
          }
          {
            exact Hsign_fallback_entry.
          }
          {
            exact Hsign_fallback_slot.
          }
          {
            exact Hsign_commit.
          }
          {
            exact Henv.
          }
          {
            exact Hstep.
          }
          {
            reflexivity.
          }
          {
            exact Hstate.
          }
          {
            exact Hpre.
          }
          {
            exact Hin.
          }
        }
        rewrite Hbody in Hsafe.
        exact Hsafe.
      }
    }
    {
      destruct (tn_state net h) as [st_honest | st_byz] eqn:Hstate.
      {
        exfalso.
        eapply mcp_honest_timer_step_no_sent_fast_block.
        {
          exact Hstep.
        }
        {
          reflexivity.
        }
        {
          exact Hstate.
        }
        {
          exact Hin.
        }
        {
          exact Hbody.
        }
      }
      {
        assert
          (@MessageSigsSafe
             Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert
             Sig (mcp_signature_vote_provenance_by_time tr t)
             (tp_body p_sent)) as Hsafe.
        {
          eapply mcp_parametric_byzantine_timer_step_sent_packet_sigs_safe.
          {
            exact Hsign_root.
          }
          {
            exact Hsign_entry.
          }
          {
            exact Hsign_fallback_entry.
          }
          {
            exact Hsign_fallback_slot.
          }
          {
            exact Hsign_commit.
          }
          {
            exact Henv.
          }
          {
            exact Hstep.
          }
          {
            reflexivity.
          }
          {
            exact Hstate.
          }
          {
            exact Hpre.
          }
          {
            exact Hin.
          }
        }
        rewrite Hbody in Hsafe.
        exact Hsafe.
      }
    }
    {
      contradiction.
    }
    {
      contradiction.
    }
  Qed.

  Lemma mcp_parametric_timed_step_sent_fast_block_sigs_safe_from_byzantine_keys
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (p_sent : @timed_packet McpParametricTimedParamsT)
      (s_sent : SlotT) (mb_sent : MetaBlockT Sig) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_timed_step_fast_block_sigs_safe_pre
      (fun key =>
        In key
          (mcp_byzantine_initial_keys
             validators node_is_honest validator_private_key))
      tr t net ev ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_body p_sent = MMsgFastBlock s_sent mb_sent ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time
      tr t s_sent mb_sent.
  Proof.
    intros Henv Hstep Hpre Hin Hbody.
    eapply mcp_parametric_timed_step_sent_fast_block_sigs_safe.
    {
      intros key slot root Hkey.
      eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
      {
        exact Henv.
      }
      {
        exact Hkey.
      }
    }
    {
      intros key entry Hkey.
      eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
      {
        exact Henv.
      }
      {
        exact Hkey.
      }
    }
    {
      intros key entry Hkey.
      eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
      {
        exact Henv.
      }
      {
        exact Hkey.
      }
    }
    {
      intros key slot Hkey.
      eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
      {
        exact Henv.
      }
      {
        exact Hkey.
      }
    }
    {
      intros key slot entries Hkey.
      eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
      {
        exact Henv.
      }
      {
        exact Hkey.
      }
    }
    {
      exact Henv.
    }
    {
      exact Hstep.
    }
    {
      exact Hpre.
    }
    {
      exact Hin.
    }
    {
      exact Hbody.
    }
  Qed.

  Lemma mcp_liveness_environment_input_sigs_safe
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpParametricEventT) (net : McpParametricNetworkT)
      (ev : McpParametricEventT)
      (h : Validator) (inp : McpInputT Sig)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT)) :
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    McpParametricLivenessAuthenticityEnvironment tr ->
    In ev tr ->
    te_kind ev =
      @TimedEventInput McpParametricTimedParamsT
        h inp outputs new_packets timer_commands ->
    mcp_input_sigs_safe_for_vote_provenance_by_time
      tr (te_time ev) inp.
  Proof.
    intros _Henv Hauth Hev Hkind.
    pose proof
      (mcp_parametric_liveness_external_input_sigs_safe Hauth) as Hinputs.
    unfold mcp_trace_external_input_sigs_safe in Hinputs.
    eapply Hinputs.
    {
      exact Hev.
    }
    {
      destruct ev as [ev_time ev_kind].
      simpl in *.
      rewrite Hkind.
      simpl.
      split; reflexivity.
    }
  Qed.

  Lemma mcp_liveness_environment_input_sigs_safe_at_later_time
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpParametricEventT) (net : McpParametricNetworkT)
      (ev : McpParametricEventT)
      (h : Validator) (inp : McpInputT Sig)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT))
      (t : nat) :
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    McpParametricLivenessAuthenticityEnvironment tr ->
    In ev tr ->
    te_time ev <= t ->
    te_kind ev =
      @TimedEventInput McpParametricTimedParamsT
        h inp outputs new_packets timer_commands ->
    mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp.
  Proof.
    intros Henv Hauth Hev Hle Hkind.
    eapply mcp_input_sigs_safe_for_vote_provenance_by_time_monotone.
    {
      exact Hle.
    }
    {
      eapply mcp_liveness_environment_input_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hauth.
      }
      {
        exact Hev.
      }
      {
        exact Hkind.
      }
    }
  Qed.

  Lemma mcp_liveness_environment_fallback_decoded_sigs_safe_at_later_time
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpParametricEventT) (net : McpParametricNetworkT)
      (ev : McpParametricEventT)
      (h : Validator) (st_for_vote : McpLocalStateT Sig)
      (s : SlotT) (slot_state1 : McpSlotStateT Sig)
      (sent_vote : list (Validator * McpMessageT Sig))
      (proposer : Validator) (root : Root) (proposer_sig : Sig)
      (t : nat) :
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    McpParametricLivenessAuthenticityEnvironment tr ->
    In ev tr ->
    te_time ev <= t ->
    @slot_vote_phase_step
      Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
      validators decrypt_share
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      h (local_clock h (te_time ev)) s
      (get_slot_state s st_for_vote) =
    (slot_state1, sent_vote) ->
    In proposer (slot_proposers s) ->
    fallback_decoded_root
      h s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
    Some (root, proposer_sig) ->
    mcp_signature_vote_provenance_by_time tr t proposer_sig.
  Proof.
    intros _Henv Hauth Hev Hle Hvote_step Hin_proposer Hdecoded.
    pose proof
      (mcp_parametric_liveness_fallback_decoded_sigs_safe Hauth)
      as Hdecoded_safe.
    eapply mcp_signature_vote_provenance_by_time_monotone.
    {
      exact Hle.
    }
    {
      unfold mcp_trace_fallback_decoded_sigs_safe in Hdecoded_safe.
      eapply Hdecoded_safe.
      {
        exact Hev.
      }
      {
        exact Hvote_step.
      }
      {
        exact Hin_proposer.
      }
      {
        exact Hdecoded.
      }
    }
  Qed.

  Lemma mcp_parametric_timed_step_sent_fast_block_sigs_safe_from_network_invariants
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (p_sent : @timed_packet McpParametricTimedParamsT)
      (s_sent : SlotT) (mb_sent : MetaBlockT Sig) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_parametric_network_state_shape_consistent net ->
    mcp_parametric_network_state_sigs_safe tr t net ->
    mcp_parametric_network_packets_sigs_safe tr t net ->
    (forall h inp outputs new_packets timer_commands,
      te_kind ev =
        @TimedEventInput McpParametricTimedParamsT
          h inp outputs new_packets timer_commands ->
      mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp) ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_body p_sent = MMsgFastBlock s_sent mb_sent ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time
      tr t s_sent mb_sent.
  Proof.
    intros Henv Hstep Hshape Hstate_safe Hpackets_safe Hinput_safe
      Hin Hbody.
    eapply mcp_parametric_timed_step_sent_fast_block_sigs_safe_from_byzantine_keys.
    {
      exact Henv.
    }
    {
      exact Hstep.
    }
    {
      eapply mcp_timed_step_fast_block_sigs_safe_pre_from_network_sigs_safe.
      {
        exact Hstep.
      }
      {
        exact Hshape.
      }
      {
        exact Hstate_safe.
      }
      {
        exact Hpackets_safe.
      }
      {
        exact Hinput_safe.
      }
    }
    {
      exact Hin.
    }
    {
      exact Hbody.
    }
  Qed.

  Lemma mcp_parametric_timed_step_sent_message_sigs_safe_from_network_invariants
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (p_sent : @timed_packet McpParametricTimedParamsT) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_parametric_network_state_shape_consistent net ->
    mcp_parametric_network_state_sigs_safe tr t net ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net ->
    mcp_parametric_network_state_evidence_sigs_safe tr t net ->
    mcp_parametric_network_state_fallback_commit_sigs_safe tr t net ->
    mcp_parametric_network_state_retained_certificates_sigs_safe tr t net ->
    mcp_parametric_network_state_buffered_messages_sigs_safe tr t net ->
    mcp_parametric_network_packets_sigs_safe tr t net ->
    (forall h inp outputs new_packets timer_commands,
      te_kind ev =
        @TimedEventInput McpParametricTimedParamsT
          h inp outputs new_packets timer_commands ->
      mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp) ->
    In ev tr ->
    te_time ev <= t ->
    (forall h (st_for_vote : McpLocalStateT Sig)
        (s : SlotT) slot_state1 sent_vote proposer root proposer_sig,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        h (local_clock h (te_time ev)) s
        (get_slot_state s st_for_vote) =
      (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        h s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time
      tr t (tp_body p_sent).
  Proof.
    intros Henv Hstep Hshape Hstate_safe Hchunks_safe Hevidence_safe
      Hfallback_commit_safe Hretained_safe Hbuffered_safe Hpackets_safe Hinput_safe
      Hev Hle Hdecoded_safe Hin.
    assert
      (Hsign_root :
        forall key slot root,
          mcp_byzantine_initial_key key ->
          mcp_signature_vote_provenance_by_time tr t
            (sign_proposal_root_with_key key slot root)).
    {
      intros key slot root Hkey.
      eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
      {
        exact Henv.
      }
      {
        exact Hkey.
      }
    }
    assert
      (Hsign_entry :
        forall key entry,
          mcp_byzantine_initial_key key ->
          mcp_signature_vote_provenance_by_time tr t
            (sign_entry_with_key key entry)).
    {
      intros key entry Hkey.
      eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
      {
        exact Henv.
      }
      {
        exact Hkey.
      }
    }
    assert
      (Hsign_fallback_entry :
        forall key entry,
          mcp_byzantine_initial_key key ->
          mcp_signature_vote_provenance_by_time tr t
            (sign_fallback_entry_with_key key entry)).
    {
      intros key entry Hkey.
      eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
      {
        exact Henv.
      }
      {
        exact Hkey.
      }
    }
    assert
      (Hsign_fallback_slot :
        forall key slot,
          mcp_byzantine_initial_key key ->
          mcp_signature_vote_provenance_by_time tr t
            (sign_fallback_slot_with_key key slot)).
    {
      intros key slot Hkey.
      eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
      {
        exact Henv.
      }
      {
        exact Hkey.
      }
    }
    assert
      (Hsign_commit :
        forall key slot entries,
          mcp_byzantine_initial_key key ->
          mcp_signature_vote_provenance_by_time tr t
            (sign_commit_entries_with_key key slot entries)).
    {
      intros key slot entries Hkey.
      eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
      {
        exact Henv.
      }
      {
        exact Hkey.
      }
    }
    pose proof Hstep as Hstep_original.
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
      simpl in Hin.
    {
      assert (Hdelivered_safe :
        mcp_message_sigs_safe_for_vote_provenance_by_time
          tr t (tp_body p)).
      {
        apply Hpackets_safe.
        rewrite Hpackets.
        apply in_or_app.
        right.
        simpl.
        left.
        reflexivity.
      }
      destruct (tn_state net0 (tp_dst p)) as [st_honest | st_byz]
        eqn:Hstate.
      {
        eapply mcp_honest_deliver_step_message_sigs_safe_from_sent_and_evidence.
        {
          exact Henv.
        }
        {
          exact Hstep_original.
        }
        {
          reflexivity.
        }
        {
          exact Hstate.
        }
        {
          specialize (Hshape (tp_dst p)).
          unfold mcp_parametric_network_state_shape_consistent in Hshape.
          rewrite Hstate in Hshape.
          exact Hshape.
        }
        {
          exact Hdelivered_safe.
        }
        {
          specialize (Hstate_safe (tp_dst p)).
          unfold mcp_parametric_node_state_sigs_safe in Hstate_safe.
          rewrite Hstate in Hstate_safe.
          exact Hstate_safe.
        }
        {
          specialize (Hchunks_safe (tp_dst p)).
          unfold mcp_parametric_node_state_chunks_sigs_safe in Hchunks_safe.
          rewrite Hstate in Hchunks_safe.
          exact Hchunks_safe.
        }
        {
          specialize (Hevidence_safe (tp_dst p)).
          unfold mcp_parametric_node_state_evidence_sigs_safe in
            Hevidence_safe.
          rewrite Hstate in Hevidence_safe.
          exact Hevidence_safe.
        }
        {
          specialize (Hfallback_commit_safe (tp_dst p)).
          unfold mcp_parametric_node_state_fallback_commit_sigs_safe in
            Hfallback_commit_safe.
          rewrite Hstate in Hfallback_commit_safe.
          exact Hfallback_commit_safe.
        }
        {
          exact Hev.
        }
        {
          exact Hle.
        }
        {
          intros st_for_vote s slot_state1 sent_vote proposer root
            proposer_sig Hvote_step Hin_proposer Hdecoded.
          eapply Hdecoded_safe.
          {
            exact Hvote_step.
          }
          {
            exact Hin_proposer.
          }
          {
            exact Hdecoded.
          }
        }
        {
          exact Hin.
        }
      }
      {
        eapply mcp_parametric_byzantine_deliver_step_sent_packet_sigs_safe.
        {
          exact Hsign_root.
        }
        {
          exact Hsign_entry.
        }
        {
          exact Hsign_fallback_entry.
        }
        {
          exact Hsign_fallback_slot.
        }
        {
          exact Hsign_commit.
        }
        {
          exact Henv.
        }
        {
          exact Hstep_original.
        }
        {
          reflexivity.
        }
        {
          exact Hstate.
        }
        {
          exact Hdelivered_safe.
        }
        {
          specialize (Hstate_safe (tp_dst p)).
          unfold mcp_parametric_node_state_sigs_safe in Hstate_safe.
          rewrite Hstate in Hstate_safe.
          exact Hstate_safe.
        }
        {
          exact Hin.
        }
      }
    }
    {
      destruct (tn_state net0 h) as [st_honest | st_byz] eqn:Hstate.
      {
        eapply mcp_honest_input_step_message_sigs_safe.
        {
          exact Henv.
        }
        {
          specialize (Hshape h).
          unfold mcp_parametric_network_state_shape_consistent in Hshape.
          rewrite Hstate in Hshape.
          exact Hshape.
        }
        {
          exact Hstep_original.
        }
        {
          reflexivity.
        }
        {
          exact Hstate.
        }
        {
          specialize (Hretained_safe h).
          unfold mcp_parametric_node_state_retained_certificates_sigs_safe in
            Hretained_safe.
          rewrite Hstate in Hretained_safe.
          exact Hretained_safe.
        }
        {
          specialize (Hbuffered_safe h).
          unfold mcp_parametric_node_state_buffered_messages_sigs_safe in
            Hbuffered_safe.
          rewrite Hstate in Hbuffered_safe.
          exact Hbuffered_safe.
        }
        {
          eapply Hinput_safe.
          reflexivity.
        }
        {
          exact Hin.
        }
      }
      {
        eapply mcp_parametric_byzantine_input_step_sent_packet_sigs_safe.
        {
          exact Hsign_root.
        }
        {
          exact Hsign_entry.
        }
        {
          exact Hsign_fallback_entry.
        }
        {
          exact Hsign_fallback_slot.
        }
        {
          exact Hsign_commit.
        }
        {
          exact Henv.
        }
        {
          exact Hstep_original.
        }
        {
          reflexivity.
        }
        {
          exact Hstate.
        }
        {
          eapply Hinput_safe.
          reflexivity.
        }
        {
          specialize (Hstate_safe h).
          unfold mcp_parametric_node_state_sigs_safe in Hstate_safe.
          rewrite Hstate in Hstate_safe.
          exact Hstate_safe.
        }
        {
          exact Hin.
        }
      }
    }
    {
      destruct (tn_state net0 h) as [st_honest | st_byz] eqn:Hstate.
      {
        eapply mcp_honest_input_step_message_sigs_safe.
        {
          exact Henv.
        }
        {
          specialize (Hshape h).
          unfold mcp_parametric_network_state_shape_consistent in Hshape.
          rewrite Hstate in Hshape.
          exact Hshape.
        }
        {
          exact Hstep_original.
        }
        {
          reflexivity.
        }
        {
          exact Hstate.
        }
        {
          specialize (Hretained_safe h).
          unfold mcp_parametric_node_state_retained_certificates_sigs_safe in
            Hretained_safe.
          rewrite Hstate in Hretained_safe.
          exact Hretained_safe.
        }
        {
          specialize (Hbuffered_safe h).
          unfold mcp_parametric_node_state_buffered_messages_sigs_safe in
            Hbuffered_safe.
          rewrite Hstate in Hbuffered_safe.
          exact Hbuffered_safe.
        }
        {
          eapply Hinput_safe.
          reflexivity.
        }
        {
          exact Hin.
        }
      }
      {
        eapply mcp_parametric_byzantine_input_step_sent_packet_sigs_safe.
        {
          exact Hsign_root.
        }
        {
          exact Hsign_entry.
        }
        {
          exact Hsign_fallback_entry.
        }
        {
          exact Hsign_fallback_slot.
        }
        {
          exact Hsign_commit.
        }
        {
          exact Henv.
        }
        {
          exact Hstep_original.
        }
        {
          reflexivity.
        }
        {
          exact Hstate.
        }
        {
          eapply Hinput_safe.
          reflexivity.
        }
        {
          specialize (Hstate_safe h).
          unfold mcp_parametric_node_state_sigs_safe in Hstate_safe.
          rewrite Hstate in Hstate_safe.
          exact Hstate_safe.
        }
        {
          exact Hin.
        }
      }
    }
    {
      destruct (tn_state net0 h) as [st_honest | st_byz] eqn:Hstate.
      {
        eapply mcp_honest_startup_step_message_sigs_safe.
        {
          exact Hstep_original.
        }
        {
          reflexivity.
        }
        {
          exact Hstate.
        }
        {
          exact Hin.
        }
      }
      {
        eapply mcp_parametric_byzantine_startup_step_sent_packet_sigs_safe.
        {
          exact Hsign_root.
        }
        {
          exact Hsign_entry.
        }
        {
          exact Hsign_fallback_entry.
        }
        {
          exact Hsign_fallback_slot.
        }
        {
          exact Hsign_commit.
        }
        {
          exact Henv.
        }
        {
          exact Hstep_original.
        }
        {
          reflexivity.
        }
        {
          exact Hstate.
        }
        {
          specialize (Hstate_safe h).
          unfold mcp_parametric_node_state_sigs_safe in Hstate_safe.
          rewrite Hstate in Hstate_safe.
          exact Hstate_safe.
        }
        {
          exact Hin.
        }
      }
    }
    {
      destruct (tn_state net0 (st_owner scheduled)) as [st_honest | st_byz]
        eqn:Hstate.
      {
        eapply mcp_honest_timer_step_message_sigs_safe_from_sent_and_evidence.
        {
          exact Henv.
        }
        {
          exact Hstep_original.
        }
        {
          reflexivity.
        }
        {
          exact Hstate.
        }
        {
          specialize (Hshape (st_owner scheduled)).
          unfold mcp_parametric_network_state_shape_consistent in Hshape.
          rewrite Hstate in Hshape.
          exact Hshape.
        }
        {
          specialize (Hchunks_safe (st_owner scheduled)).
          unfold mcp_parametric_node_state_chunks_sigs_safe in Hchunks_safe.
          rewrite Hstate in Hchunks_safe.
          exact Hchunks_safe.
        }
        {
          specialize (Hevidence_safe (st_owner scheduled)).
          unfold mcp_parametric_node_state_evidence_sigs_safe in
            Hevidence_safe.
          rewrite Hstate in Hevidence_safe.
          exact Hevidence_safe.
        }
        {
          exact Hev.
        }
        {
          exact Hle.
        }
        {
          intros s slot_state1 sent_vote proposer root proposer_sig
            Hvote_step Hin_proposer Hdecoded.
          eapply Hdecoded_safe.
          {
            exact Hvote_step.
          }
          {
            exact Hin_proposer.
          }
          {
            exact Hdecoded.
          }
        }
        {
          exact Hin.
        }
      }
      {
        eapply mcp_parametric_byzantine_timer_step_sent_packet_sigs_safe.
        {
          exact Hsign_root.
        }
        {
          exact Hsign_entry.
        }
        {
          exact Hsign_fallback_entry.
        }
        {
          exact Hsign_fallback_slot.
        }
        {
          exact Hsign_commit.
        }
        {
          exact Henv.
        }
        {
          exact Hstep_original.
        }
        {
          reflexivity.
        }
        {
          exact Hstate.
        }
        {
          specialize (Hstate_safe (st_owner scheduled)).
          unfold mcp_parametric_node_state_sigs_safe in Hstate_safe.
          rewrite Hstate in Hstate_safe.
          exact Hstate_safe.
        }
        {
          exact Hin.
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

  Lemma mcp_parametric_timed_step_sent_fast_block_sigs_safe_from_liveness_environment
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpParametricEventT)
      (final_net net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (p_sent : @timed_packet McpParametricTimedParamsT)
      (s_sent : SlotT) (mb_sent : MetaBlockT Sig) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_parametric_network_state_shape_consistent net ->
    mcp_parametric_network_state_sigs_safe tr (te_time ev) net ->
    mcp_parametric_network_packets_sigs_safe tr (te_time ev) net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr final_net ->
    McpParametricLivenessAuthenticityEnvironment tr ->
    In ev tr ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_body p_sent = MMsgFastBlock s_sent mb_sent ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time
      tr (te_time ev) s_sent mb_sent.
  Proof.
    intros Hparametric Hstep Hshape Hstate_safe Hpackets_safe Hlive
      Hauth Hev Hin Hbody.
    eapply mcp_parametric_timed_step_sent_fast_block_sigs_safe_from_network_invariants.
    {
      exact Hparametric.
    }
    {
      exact Hstep.
    }
    {
      exact Hshape.
    }
    {
      exact Hstate_safe.
    }
    {
      exact Hpackets_safe.
    }
    {
      intros h inp outputs new_packets timer_commands Hkind.
      eapply mcp_liveness_environment_input_sigs_safe.
      {
        exact Hlive.
      }
      {
        exact Hauth.
      }
      {
        exact Hev.
      }
      {
        exact Hkind.
      }
    }
    {
      exact Hin.
    }
    {
      exact Hbody.
    }
  Qed.

  Lemma mcp_parametric_timed_step_sent_fast_block_honest_vote_causality_from_network_invariants
      (tr : list McpParametricEventT)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (p_sent : @timed_packet McpParametricTimedParamsT)
      (s_sent : SlotT) (mb_sent : MetaBlockT Sig)
      (proposer : Validator) (entry : EntryT)
      (votes : list (@SignedEntry Validator Root Sig))
      (signed : @SignedEntry Validator Root Sig) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_parametric_network_state_shape_consistent net ->
    mcp_parametric_network_state_sigs_safe tr (te_time ev) net ->
    mcp_parametric_network_packets_sigs_safe tr (te_time ev) net ->
    (forall h inp outputs new_packets timer_commands,
      te_kind ev =
        @TimedEventInput McpParametricTimedParamsT
          h inp outputs new_packets timer_commands ->
      mcp_input_sigs_safe_for_vote_provenance_by_time
        tr (te_time ev) inp) ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_body p_sent = MMsgFastBlock s_sent mb_sent ->
    mcp_fast_metablock_has_fast_qc
      validators s_sent mb_sent proposer entry votes ->
    In signed votes ->
    @honest_node Validator node_is_honest
      (signed_entry_voter signed) ->
    mcp_signed_entry_sent_by_signer_by_time
      tr (te_time ev) s_sent signed.
  Proof.
    intros Henv Hstep Hshape Hstate_safe Hpackets_safe Hinput_safe
      Hin Hbody Hqc Hsigned_in Hhonest_signed.
    assert
      (mcp_fast_block_sigs_safe_for_vote_provenance_by_time
         tr (te_time ev) s_sent mb_sent) as Hsafe.
    {
      eapply mcp_parametric_timed_step_sent_fast_block_sigs_safe_from_network_invariants.
      {
        exact Henv.
      }
      {
        exact Hstep.
      }
      {
        exact Hshape.
      }
      {
        exact Hstate_safe.
      }
      {
        exact Hpackets_safe.
      }
      {
        exact Hinput_safe.
      }
      {
        exact Hin.
      }
      {
        exact Hbody.
      }
    }
    unfold mcp_fast_block_sigs_safe_for_vote_provenance_by_time in Hsafe.
    destruct Hqc as [_Hslot [_Hproposer [Hqc_in [_Hentry_proposer Hfast_qc]]]].
    destruct Hfast_qc as [Hentry_slot [_Hin_proposer
      [_Hquorum [_Hnodup Hvoters]]]].
    specialize (Hvoters signed Hsigned_in).
    destruct Hvoters as [Hsigned_entry _Hsigned_voter_in].
    pose proof
      (@message_fast_block_fast_qc_signature_safe
         Validator Root Chunk MerkleProof Share FastCommitCert MvbaCert Sig
         (mcp_signature_vote_provenance_by_time tr (te_time ev))
         s_sent mb_sent proposer entry votes signed
         Hsafe Hqc_in Hsigned_in)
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

  Lemma mcp_slot_phase_step_preserves_local_votes_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_phase_step
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      MvbaCert _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    mcp_vote_sigs_safe_for_vote_provenance_by_time
      tr t
      (vote_message_for decrypt_share
         (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
         me s (get_slot_state s st)) ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hstep Hvote Hlocal.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (@slot_vote_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
           validators decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote_step.
      destruct
        (@slot_fallback_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback_step.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba_step.
      inversion Hstep; subst; clear Hstep.
      eapply mcp_put_slot_state_preserves_local_votes_sigs_safe.
      {
        exact Hlocal.
      }
      {
        eapply mcp_slot_mvba_phase_step_preserves_slot_votes_sigs_safe.
        {
          exact Hmvba_step.
        }
        {
          eapply mcp_slot_fallback_phase_step_preserves_slot_votes_sigs_safe.
          {
            exact Hfallback_step.
          }
          {
            eapply mcp_slot_vote_phase_step_preserves_slot_votes_sigs_safe.
            {
              exact Hvote_step.
            }
            {
              exact Hvote.
            }
            {
              apply Hlocal.
            }
          }
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hlocal.
    }
  Qed.

  Lemma mcp_slot_phase_step_preserves_local_votes_sigs_safe_from_sent
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_phase_step
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      MvbaCert _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    (forall dst,
      In
        (dst,
         MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry
                 validator_private_key sign_entry_with_key)
              me s (get_slot_state s st)))
        sent ->
      mcp_vote_sigs_safe_for_vote_provenance_by_time
        tr t
        (vote_message_for decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me s (get_slot_state s st))) ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hstep Hsent Hlocal.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (@slot_vote_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
           validators decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote_step.
      destruct
        (@slot_fallback_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback_step.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba_step.
      inversion Hstep; subst; clear Hstep.
      eapply mcp_put_slot_state_preserves_local_votes_sigs_safe.
      {
        exact Hlocal.
      }
      {
        eapply mcp_slot_mvba_phase_step_preserves_slot_votes_sigs_safe.
        {
          exact Hmvba_step.
        }
        {
          eapply mcp_slot_fallback_phase_step_preserves_slot_votes_sigs_safe.
          {
            exact Hfallback_step.
          }
          {
            eapply
              mcp_slot_vote_phase_step_preserves_slot_votes_sigs_safe_from_sent.
            {
              exact Hvote_step.
            }
            {
              intros dst Hin_sent_vote.
              eapply Hsent.
              apply in_or_app.
              left.
              exact Hin_sent_vote.
            }
            {
              apply Hlocal.
            }
          }
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hlocal.
    }
  Qed.

  Lemma mcp_slot_phase_step_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_phase_step
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      MvbaCert _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hstep Hlocal.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (@slot_vote_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
           validators decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote_step.
      destruct
        (@slot_fallback_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback_step.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba_step.
      inversion Hstep; subst; clear Hstep.
      eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
      {
        exact Hlocal.
      }
      {
        eapply mcp_slot_mvba_phase_step_preserves_slot_chunks_sigs_safe.
        {
          exact Hmvba_step.
        }
        {
          eapply mcp_slot_fallback_phase_step_preserves_slot_chunks_sigs_safe.
          {
            exact Hfallback_step.
          }
          {
            eapply mcp_slot_vote_phase_step_preserves_slot_chunks_sigs_safe.
            {
              exact Hvote_step.
            }
            {
              apply Hlocal.
            }
          }
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hlocal.
    }
  Qed.

  Lemma mcp_slot_phase_step_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    @slot_phase_step
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      MvbaCert _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    (forall slot_state1 sent_vote proposer root proposer_sig,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        me now s (get_slot_state s st) = (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Henv Hhonest Hstep Hdecoded_safe Hlocal.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (@slot_vote_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
           validators decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote_step.
      destruct
        (@slot_fallback_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback_step.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba_step.
      inversion Hstep; subst; clear Hstep.
      eapply mcp_put_slot_state_preserves_local_evidence_sigs_safe.
      {
        exact Hlocal.
      }
      {
        eapply mcp_slot_mvba_phase_step_preserves_slot_evidence_sigs_safe.
        {
          exact Hmvba_step.
        }
        {
          eapply
            mcp_slot_fallback_phase_step_preserves_slot_evidence_sigs_safe.
          {
            exact Henv.
          }
          {
            exact Hhonest.
          }
          {
            intros proposer root proposer_sig Hin_proposer Hdecoded.
            eapply Hdecoded_safe.
            {
              reflexivity.
            }
            {
              exact Hin_proposer.
            }
            {
              exact Hdecoded.
            }
          }
          {
            exact Hfallback_step.
          }
          {
            eapply mcp_slot_vote_phase_step_preserves_slot_evidence_sigs_safe.
            {
              exact Hvote_step.
            }
            {
              apply Hlocal.
            }
          }
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hlocal.
    }
  Qed.

  Lemma mcp_slot_start_timer_step_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (now : nat) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    slot_start_timer_step
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      me now s st = (outs, st', sent, timer_commands) ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hstep Hlocal.
    unfold slot_start_timer_step in Hstep.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof
         (mcp_validator_sign_proposal_root
            validator_private_key sign_proposal_root_with_key)
         me now s st (mls_pending_proposals st))
      as [remaining sent_proposals] eqn:Hpartition.
    inversion Hstep; subst outs st' sent timer_commands; clear Hstep.
    apply mcp_set_pending_proposals_preserves_local_evidence_sigs_safe.
    exact Hlocal.
  Qed.

  Lemma mcp_honest_input_handler_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (inp : McpInputT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    honest_input_handler
      validators
      decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      me inp st = (outs, st', sent) ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | s_open | s_commit commit_mb commit_cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst outs st' sent; clear Hhandler.
      {
        apply mcp_add_pending_proposal_preserves_local_evidence_sigs_safe.
        exact Hlocal.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct (slot_opened s_open st || slot_resolved s_open st).
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
      {
        remember (open_slot_and_skip_lower s_open st) as opened_state.
        destruct
          (finalization_certificate_for
             s_open (mls_finalization_certificates opened_state))
          as [cert|] eqn:Hcert.
        {
          destruct
            (retained_finalization_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_fast_commit_certificate cert)
            eqn:Hvalid.
          {
            destruct
              (finalize_retained_certificate
                 validators recover_proposals cert opened_state)
              as [[final_outputs final_state] final_sent]
              eqn:Hfinalize.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply
              mcp_finalize_retained_certificate_preserves_local_evidence_sigs_safe.
            {
              exact Hfinalize.
            }
            {
              subst opened_state.
              apply
                mcp_open_slot_and_skip_lower_preserves_local_evidence_sigs_safe.
              exact Hlocal.
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            subst opened_state.
            apply
              mcp_open_slot_and_skip_lower_preserves_local_evidence_sigs_safe.
            exact Hlocal.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          subst opened_state.
          apply
            mcp_open_slot_and_skip_lower_preserves_local_evidence_sigs_safe.
          exact Hlocal.
        }
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input commit_mb = true /\
            valid_mvba_certificate commit_mb commit_cert = true /\
            metablock_slot commit_mb = s_commit /\
            active_participating s_commit st = true /\
            mss_mvba_invoked (get_slot_state s_commit st) = true /\
            slot_finalized s_commit st = false)).
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
  Qed.

  Lemma
      mcp_finalize_retained_certificate_preserves_local_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    finalize_retained_certificate validators recover_proposals cert st =
      (outs, st', sent) ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st'.
  Proof.
    intros Hfinalize Hlocal.
    unfold finalize_retained_certificate, emit_finalization_outputs
      in Hfinalize.
    inversion Hfinalize; subst outs st' sent; clear Hfinalize.
    eapply mcp_update_slot_state_preserves_local_fallback_commit_sigs_safe.
    {
      intros target.
      unfold mcp_local_fallback_commit_votes_sigs_safe in Hlocal.
      unfold get_slot_state.
      simpl.
      apply Hlocal.
    }
    {
      apply mcp_mark_slot_finalized_preserves_slot_fallback_commit_sigs_safe.
    }
  Qed.

  Lemma mcp_honest_input_handler_preserves_local_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (inp : McpInputT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    honest_input_handler
      validators
      decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      me inp st = (outs, st', sent) ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | s_open | s_commit commit_mb commit_cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst outs st' sent; clear Hhandler.
      {
        intros target.
        unfold mcp_local_fallback_commit_votes_sigs_safe in Hlocal.
        rewrite mcp_liveness_add_pending_proposal_get_slot_state.
        apply Hlocal.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct (slot_opened s_open st || slot_resolved s_open st).
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
      {
        remember (open_slot_and_skip_lower s_open st) as opened_state.
        assert
          (Hopened :
            mcp_local_fallback_commit_votes_sigs_safe tr t opened_state).
        {
          subst opened_state.
          intros target.
          unfold mcp_local_fallback_commit_votes_sigs_safe in Hlocal.
          rewrite mcp_liveness_open_slot_and_skip_lower_get_slot_state.
          apply Hlocal.
        }
        destruct
          (finalization_certificate_for
             s_open (mls_finalization_certificates opened_state))
          as [cert|] eqn:Hcert.
        {
          destruct
            (retained_finalization_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_fast_commit_certificate cert)
            eqn:Hvalid.
          {
            destruct
              (finalize_retained_certificate
                 validators recover_proposals cert opened_state)
              as [[final_outputs final_state] final_sent]
              eqn:Hfinalize.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply
              mcp_finalize_retained_certificate_preserves_local_fallback_commit_sigs_safe.
            {
              exact Hfinalize.
            }
            {
              exact Hopened.
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            exact Hopened.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hopened.
        }
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input commit_mb = true /\
            valid_mvba_certificate commit_mb commit_cert = true /\
            metablock_slot commit_mb = s_commit /\
            active_participating s_commit st = true /\
            mss_mvba_invoked (get_slot_state s_commit st) = true /\
            slot_finalized s_commit st = false));
        inversion Hhandler; subst outs st' sent; exact Hlocal.
    }
  Qed.

  Lemma mcp_honest_startup_handler_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    honest_startup_handler me st = (outs, st', sent, timer_commands) ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold honest_startup_handler in Hhandler.
    inversion Hhandler; subst outs st' sent timer_commands; clear Hhandler.
    exact Hlocal.
  Qed.

  Lemma mcp_honest_timer_handler_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    (forall s slot_state1 sent_vote proposer root proposer_sig,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        me now s (get_slot_state s st) = (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      now me tm st = (outs, st', sent, timer_commands) ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Henv Hhonest Hdecoded_safe Hhandler Hlocal.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s_start | s_vote | s_fallback | s_mvba].
    {
      eapply mcp_slot_start_timer_step_preserves_local_evidence_sigs_safe.
      {
        exact Hhandler.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_vote st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_preserves_local_evidence_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        exact Hphase.
      }
      {
        intros slot_state1 sent_vote proposer root proposer_sig
          Hvote Hin_proposer Hdecoded.
        eapply Hdecoded_safe.
        {
          exact Hvote.
        }
        {
          exact Hin_proposer.
        }
        {
          exact Hdecoded.
        }
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_fallback st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_preserves_local_evidence_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        exact Hphase.
      }
      {
        intros slot_state1 sent_vote proposer root proposer_sig
          Hvote Hin_proposer Hdecoded.
        eapply Hdecoded_safe.
        {
          exact Hvote.
        }
        {
          exact Hin_proposer.
        }
        {
          exact Hdecoded.
        }
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_mvba st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_preserves_local_evidence_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hhonest.
      }
      {
        exact Hphase.
      }
      {
        intros slot_state1 sent_vote proposer root proposer_sig
          Hvote Hin_proposer Hdecoded.
        eapply Hdecoded_safe.
        {
          exact Hvote.
        }
        {
          exact Hin_proposer.
        }
        {
          exact Hdecoded.
        }
      }
      {
        exact Hlocal.
      }
    }
  Qed.

  Lemma mcp_parametric_input_handler_preserves_node_state_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (inp : McpInputT Sig)
      (st d : @McpNodeState
                Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                (McpByzantineData PrivateKey Sig))
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    McpParametricAdversaryEnvironmentT ->
    @input_handlers McpParametricTimedParamsT me inp st =
      (outs, d, sent) ->
    mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp ->
    mcp_parametric_node_state_evidence_sigs_safe tr t st ->
    mcp_parametric_node_state_evidence_sigs_safe tr t d.
  Proof.
    intros Henv Hhandler Hinput_safe Hstate_safe.
    destruct st as [honest_state | byz_state].
    {
      cbn in Hhandler.
      destruct
        (honest_input_handler
           validators
           decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
           me inp honest_state)
        as [[outs_h st_after] sent_h] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      cbn.
      eapply mcp_honest_input_handler_preserves_local_evidence_sigs_safe.
      {
        exact Hhonest_handler.
      }
      {
        exact Hstate_safe.
      }
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_input_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_input_handler me inp byz_state)
        as [[outs_b st_after] sent_b] eqn:Hbyz_handler.
      inversion Hhandler; subst; clear Hhandler.
      cbn.
      assert
        (@ByzantineStateSafe
           PrivateKey Sig
           mcp_byzantine_initial_key
           (mcp_signature_vote_provenance_by_time tr t)
           st_after /\
         @SentMessagesSigsSafe
           Validator Root Chunk MerkleProof Share FastCommitCert
           MvbaCert Sig
           (mcp_signature_vote_provenance_by_time tr t)
           sent) as Hpres.
      {
        eapply mcp_parametric_byzantine_input_handler_preserves_sigs_safe.
        {
          intros key slot root Hkey.
          eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key entry Hkey.
          eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key entry Hkey.
          eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key slot Hkey.
          eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key slot entries Hkey.
          eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          exact Henv.
        }
        {
          exact Hinput_safe.
        }
        {
          exact Hstate_safe.
        }
        {
          exact Hbyz_handler.
        }
      }
      destruct Hpres as [Hst_after _Hsent_safe].
      exact Hst_after.
    }
  Qed.

  Lemma mcp_parametric_startup_handler_preserves_node_state_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator)
      (st d : @McpNodeState
                Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                (McpByzantineData PrivateKey Sig))
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @startup_handler McpParametricTimedParamsT me st =
      (outs, d, sent, timer_commands) ->
    mcp_parametric_node_state_evidence_sigs_safe tr t st ->
    mcp_parametric_node_state_evidence_sigs_safe tr t d.
  Proof.
    intros Henv Hhandler Hstate_safe.
    destruct st as [honest_state | byz_state].
    {
      cbn in Hhandler.
      inversion Hhandler; subst; clear Hhandler.
      cbn.
      exact Hstate_safe.
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_startup_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_startup_handler me byz_state)
        as [[[outs_b st_after] sent_b] timer_commands_b]
        eqn:Hbyz_handler.
      inversion Hhandler; subst; clear Hhandler.
      cbn.
      assert
        (@ByzantineStateSafe
           PrivateKey Sig
           mcp_byzantine_initial_key
           (mcp_signature_vote_provenance_by_time tr t)
           st_after /\
         @SentMessagesSigsSafe
           Validator Root Chunk MerkleProof Share FastCommitCert
           MvbaCert Sig
           (mcp_signature_vote_provenance_by_time tr t)
           sent) as Hpres.
      {
        eapply mcp_parametric_byzantine_startup_handler_preserves_sigs_safe.
        {
          intros key slot root Hkey.
          eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key entry Hkey.
          eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key entry Hkey.
          eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key slot Hkey.
          eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key slot entries Hkey.
          eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          exact Henv.
        }
        {
          exact Hstate_safe.
        }
        {
          exact Hbyz_handler.
        }
      }
      destruct Hpres as [Hst_after _Hsent_safe].
      exact Hst_after.
    }
  Qed.

  Lemma mcp_parametric_input_step_preserves_network_state_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (inp : McpInputT Sig)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventInput McpParametricTimedParamsT
        h inp outputs new_packets timer_commands ->
    mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp ->
    mcp_parametric_network_state_evidence_sigs_safe tr t net ->
    mcp_parametric_network_state_evidence_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hkind Hinput_safe Hnet.
    destruct Hstep as
      [ net0 event_time pre post p outputs0 d sent new_packets0 next_id'
        Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    {
      unfold mcp_parametric_network_state_evidence_sigs_safe.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_evidence_sigs_safe
           tr t (tn_state net0) h d _ _ v).
      {
        intro v0.
        exact (Hnet v0).
      }
      {
        eapply mcp_parametric_input_handler_preserves_node_state_evidence_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hhandler.
        }
        {
          exact Hinput_safe.
        }
        {
          exact (Hnet h).
        }
      }
    }
    {
      unfold mcp_parametric_network_state_evidence_sigs_safe.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_evidence_sigs_safe
           tr t (tn_state net0) h d _ _ v).
      {
        intro v0.
        exact (Hnet v0).
      }
      {
        eapply mcp_parametric_input_handler_preserves_node_state_evidence_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hhandler.
        }
        {
          exact Hinput_safe.
        }
        {
          exact (Hnet h).
        }
      }
    }
  Qed.

  Lemma mcp_parametric_startup_step_preserves_network_state_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventStartup McpParametricTimedParamsT
        h outputs new_packets timer_commands ->
    mcp_parametric_network_state_evidence_sigs_safe tr t net ->
    mcp_parametric_network_state_evidence_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hkind Hnet.
    destruct Hstep as
      [ net0 event_time pre post p outputs0 d sent new_packets0 next_id'
        Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    unfold mcp_parametric_network_state_evidence_sigs_safe.
    intro v.
    autorewrite with timed_network_state.
    refine
      (mcp_update_node_state_preserves_node_state_evidence_sigs_safe
         tr t (tn_state net0) h d _ _ v).
    {
      intro v0.
      exact (Hnet v0).
    }
    {
      eapply mcp_parametric_startup_handler_preserves_node_state_evidence_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hhandler.
      }
      {
        exact (Hnet h).
      }
    }
  Qed.

  Lemma mcp_honest_net_handler_preserves_local_votes_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me src : Validator) (msg : McpMessageT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    (forall (s : SlotT) (st_for_vote : McpLocalStateT Sig) dst,
      mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
        tr t st_for_vote ->
      In
        (dst,
         MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s (get_slot_state s st_for_vote)))
        sent ->
      mcp_vote_sigs_safe_for_vote_provenance_by_time
        tr t
        (vote_message_for decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me s (get_slot_state s st_for_vote))) ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hmsg_safe Hsent_vote Hlocal_chunks Hlocal.
    pose proof
      (mcp_effective_received_message_sigs_safe
         (tr:=tr) (t:=t) (msg:=msg) src Hmsg_safe)
      as Heffective_safe.
    pose proof (effective_received_message_ordinary src msg) as Hordinary.
    unfold honest_net_handler in Hhandler.
    remember
      (erm_message (effective_received_message src msg))
      as effective_msg eqn:Heffective_msg
      in Hhandler, Heffective_safe, Hordinary.
    destruct effective_msg as
      [ chunk
      | vote
      | s_fast mb_fast
      | commit_vote
      | fast_commit_s fast_commit_entries fast_commit_cert
      | fallback_vote
      | fallback_commit_vote
      | fallback_commit_s fallback_commit_entries fallback_commit_cert
      | commit_s commit_mb commit_cert
      | replay_src replay_msg ].
    {
      simpl in Hhandler.
      destruct (valid_chunk_message chunk) eqn:Hvalid_chunk.
      {
        destruct
          (decidable.bool_decide
             (chunk_seen
                chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)).
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply mcp_put_slot_state_preserves_local_votes_sigs_safe.
          {
            exact Hlocal.
          }
          eapply mcp_record_chunk_preserves_slot_votes_sigs_safe.
          apply Hlocal.
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hlocal.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard.
      {
        set (s := vote_message_slot vote) in *.
        set (slot_state0 := get_slot_state s st) in *.
        set
          (slot_state :=
             if vote_seen vote (mss_votes slot_state0)
             then slot_state0
             else record_vote vote slot_state0) in *.
        assert
          (Hslot_safe :
            mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state slot_state0 s.
          destruct
            (vote_seen
               vote
               (mss_votes (get_slot_state (vote_message_slot vote) st)))
            eqn:Hseen.
          {
            apply Hlocal.
          }
          {
            eapply mcp_record_vote_preserves_slot_votes_sigs_safe.
            {
              eapply mcp_vote_sigs_safe_from_message_sigs_safe.
              exact Heffective_safe.
            }
            {
              apply Hlocal.
            }
          }
        }
        assert
          (Hslot_chunks_safe :
            mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state slot_state0 s.
          destruct
            (vote_seen
               vote
               (mss_votes (get_slot_state (vote_message_slot vote) st)))
            eqn:Hseen.
          {
            apply Hlocal_chunks.
          }
          {
            eapply mcp_record_vote_preserves_slot_chunks_sigs_safe.
            apply Hlocal_chunks.
          }
        }
        assert
          (Hput_chunks :
            mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
              tr t (put_slot_state s slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
          {
            exact Hlocal_chunks.
          }
          {
            exact Hslot_chunks_safe.
          }
        }
        destruct (try_fast_metablock s (mss_votes slot_state))
          as [mb|] eqn:Htry_fast.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s mb = true /\
                valid_fast_metablock mb = true))
            eqn:Hfast_valid.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap recover_proposals
                 (mcp_validator_sign_commit_entries
                    validator_private_key sign_commit_entries_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now s mb slot_state)
              as [[slot_state_after outs_after] sent_after] eqn:Hprocess.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_put_slot_state_preserves_local_votes_sigs_safe.
            {
              exact Hlocal.
            }
            {
              eapply
                mcp_process_fast_metablock_and_due_mvba_preserves_slot_votes_sigs_safe.
              {
                exact Hprocess.
              }
              {
                exact Hslot_safe.
              }
            }
          }
          {
            destruct
              (slot_phase_step
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 (mcp_validator_sign_entry
                    validator_private_key sign_entry_with_key)
                 (mcp_validator_sign_fallback_entry
                    validator_private_key sign_fallback_entry_with_key)
                 (mcp_validator_sign_fallback_slot
                    validator_private_key sign_fallback_slot_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now s (put_slot_state s slot_state st))
              as [[outs_phase st_phase] sent_phase] eqn:Hphase.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_slot_phase_step_preserves_local_votes_sigs_safe_from_sent.
            {
              exact Hphase.
            }
            {
              intros dst Hin_sent.
              eapply Hsent_vote.
              {
                exact Hput_chunks.
              }
              {
                exact Hin_sent.
              }
            }
            {
              eapply mcp_put_slot_state_preserves_local_votes_sigs_safe.
              {
                exact Hlocal.
              }
              {
                exact Hslot_safe.
              }
            }
          }
        }
        {
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               (mcp_validator_sign_entry
                  validator_private_key sign_entry_with_key)
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_fallback_slot
                  validator_private_key sign_fallback_slot_with_key)
               valid_fast_metablock valid_mvba_input try_fallback_metablock
               me now s (put_slot_state s slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply mcp_slot_phase_step_preserves_local_votes_sigs_safe_from_sent.
          {
            exact Hphase.
          }
          {
            intros dst Hin_sent.
            eapply Hsent_vote.
            {
              exact Hput_chunks.
            }
            {
              exact Hin_sent.
            }
          }
          {
            eapply mcp_put_slot_state_preserves_local_votes_sigs_safe.
            {
              exact Hlocal.
            }
            {
              exact Hslot_safe.
            }
          }
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_votes_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (valid_fast_metablock mb_fast = true /\
            metablock_slot mb_fast = s_fast /\
            active_participating s_fast st = true))
        eqn:Hguard.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s_fast mb_fast (get_slot_state s_fast st))
          as [[slot_state_after outs_after] sent_after] eqn:Hprocess.
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        eapply mcp_put_slot_state_preserves_local_votes_sigs_safe.
        {
          exact Hlocal.
        }
        {
          eapply
            mcp_process_fast_metablock_and_due_mvba_preserves_slot_votes_sigs_safe.
          {
            exact Hprocess.
          }
          {
            apply Hlocal.
          }
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_votes_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (commit_vote_voter commit_vote) = true /\
            valid_commit_vote (commit_vote_voter commit_vote) commit_vote = true /\
            active_participating (commit_vote_slot commit_vote) st = true /\
            commit_vote_seen
              commit_vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot commit_vote) st)) =
            false))
        eqn:Hguard.
      {
        set (s := commit_vote_slot commit_vote) in *.
        set
          (slot_state :=
             record_commit_vote commit_vote (get_slot_state s st)) in *.
        assert
          (Hslot_safe :
            mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state s.
          eapply mcp_record_commit_vote_preserves_slot_votes_sigs_safe.
          apply Hlocal.
        }
        assert
          (Hput_safe :
            mcp_local_votes_sigs_safe_for_vote_provenance_by_time
              tr t (put_slot_state s slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_votes_sigs_safe.
          {
            exact Hlocal.
          }
          {
            exact Hslot_safe.
          }
        }
        destruct
          (try_fast_commit_certificate
             s (commit_vote_entries commit_vote)
             (mss_commit_votes slot_state))
          as [cert|] eqn:Hcert.
        {
          destruct
            (decidable.bool_decide
               (valid_fast_commit_certificate
                  s (commit_vote_entries commit_vote) cert = true))
            eqn:Hvalid_cert.
          {
            destruct
              (emit_commit_outputs
                 recover_proposals s
                 (mkMetaBlock
                    s
                    (List.map
                       (fun entry =>
                          (entry_proposer entry, EvidenceFastQC entry []))
                       (commit_vote_entries commit_vote))
                    None)
                 (put_slot_state s slot_state st))
              as [outs_commit st_commit] eqn:Hemit.
            assert
              (Hcommit_local :
                mcp_local_votes_sigs_safe_for_vote_provenance_by_time
                  tr t st_commit).
            {
              eapply mcp_emit_commit_outputs_preserves_local_votes_sigs_safe.
              {
                exact Hemit.
              }
              {
                exact Hput_safe.
              }
            }
            inversion Hemit; subst outs_commit st_commit; clear Hemit.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_update_slot_state_preserves_local_votes_sigs_safe.
            {
              exact Hcommit_local.
            }
            {
              intros Hslot.
              eapply mcp_mark_slot_finalized_preserves_slot_votes_sigs_safe.
              exact Hslot.
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            exact Hput_safe.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hput_safe.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_votes_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (valid_fast_commit_certificate
              fast_commit_s fast_commit_entries fast_commit_cert = true /\
            slot_finalized fast_commit_s st = false /\
            slot_skipped fast_commit_s st = false))
        eqn:Hguard.
      {
        set
          (retained :=
             @RetainedFastCommitCertificate
               Validator Root Share Sig FastCommitCert
               fast_commit_s fast_commit_entries fast_commit_cert).
        set
          (retained_state :=
             remember_finalization_certificate retained st).
        assert
          (Hretained_local :
            mcp_local_votes_sigs_safe_for_vote_provenance_by_time
              tr t retained_state).
        {
          subst retained_state.
          intros target.
          unfold mcp_local_votes_sigs_safe_for_vote_provenance_by_time
            in Hlocal.
          unfold remember_finalization_certificate, get_slot_state.
          simpl.
          apply Hlocal.
        }
        destruct
          (active_participating fast_commit_s st) eqn:Hactive.
        {
          destruct
            (@finalize_retained_certificate
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators recover_proposals retained retained_state)
            as [[final_outputs final_state] final_sent]
            eqn:Hfinalize.
          fold retained in Hhandler.
          fold retained_state in Hhandler.
          rewrite Hfinalize in Hhandler.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply
            mcp_finalize_retained_certificate_preserves_local_votes_sigs_safe.
          {
            exact Hfinalize.
          }
          {
            exact Hretained_local.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hretained_local.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (fallback_vote_voter fallback_vote) =
            true /\
            valid_fallback_vote
              (fallback_vote_voter fallback_vote) fallback_vote = true /\
            active_participating (fallback_vote_slot fallback_vote) st = true))
        eqn:Hguard.
      {
        set (s := fallback_vote_slot fallback_vote) in *.
        set
          (slot_state :=
             record_fallback_vote fallback_vote (get_slot_state s st)) in *.
        assert
          (Hslot_safe :
            mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state s.
          eapply mcp_record_fallback_vote_preserves_slot_votes_sigs_safe.
          apply Hlocal.
        }
        assert
          (Hslot_chunks_safe :
            mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state s.
          eapply mcp_record_fallback_vote_preserves_slot_chunks_sigs_safe.
          apply Hlocal_chunks.
        }
        assert
          (Hput_chunks :
            mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
              tr t (put_slot_state s slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
          {
            exact Hlocal_chunks.
          }
          {
            exact Hslot_chunks_safe.
          }
        }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_fallback_slot
                validator_private_key sign_fallback_slot_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s (put_slot_state s slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        eapply mcp_slot_phase_step_preserves_local_votes_sigs_safe_from_sent.
        {
          exact Hphase.
        }
        {
          intros dst Hin_sent.
          eapply Hsent_vote.
          {
            exact Hput_chunks.
          }
          {
            exact Hin_sent.
          }
        }
        {
          eapply mcp_put_slot_state_preserves_local_votes_sigs_safe.
          {
            exact Hlocal.
          }
          {
            exact Hslot_safe.
          }
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_votes_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      case_bool_decide.
      {
        remember (get_slot_state (fallback_commit_vote_slot fallback_commit_vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_fallback_commit_vote fallback_commit_vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hrecorded :
            mcp_local_votes_sigs_safe_for_vote_provenance_by_time
              tr t
              (put_slot_state
                 (fallback_commit_vote_slot fallback_commit_vote)
                 slot_state st)).
        {
          apply mcp_put_slot_state_preserves_local_votes_sigs_safe.
          {
            exact Hlocal.
          }
          {
            subst slot_state slot_state0.
            apply mcp_record_fallback_commit_vote_preserves_slot_votes_sigs_safe.
            apply Hlocal.
          }
        }
        destruct
          (try_fallback_commit_certificate
             validators
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             (fallback_commit_vote_slot fallback_commit_vote)
             (fallback_commit_vote_entries fallback_commit_vote)
             (mss_fallback_commit_votes slot_state))
          as [cert |] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               (fallback_commit_vote_slot fallback_commit_vote)
               (fallback_commit_vote_entries fallback_commit_vote) cert)
            eqn:Hvalid.
          {
            destruct
              (emit_commit_outputs
                 recover_proposals
                 (fallback_commit_vote_slot fallback_commit_vote)
                 (mkMetaBlock
                    (fallback_commit_vote_slot fallback_commit_vote)
                    (List.map
                       (fun entry =>
                          (entry_proposer entry, EvidenceFallbackQC entry []))
                       (fallback_commit_vote_entries fallback_commit_vote))
                    (Some []))
                 (put_slot_state
                    (fallback_commit_vote_slot fallback_commit_vote)
                    slot_state st))
              as [commit_outputs emitted] eqn:Hemit.
            assert
              (Hcommit_local :
                mcp_local_votes_sigs_safe_for_vote_provenance_by_time
                  tr t emitted).
            {
              eapply mcp_emit_commit_outputs_preserves_local_votes_sigs_safe.
              {
                exact Hemit.
              }
              {
                exact Hrecorded.
              }
            }
            inversion Hemit; subst commit_outputs emitted; clear Hemit.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_update_slot_state_preserves_local_votes_sigs_safe.
            {
              exact Hcommit_local.
            }
            {
              apply mcp_mark_slot_finalized_preserves_slot_votes_sigs_safe.
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            exact Hrecorded.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hrecorded.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_votes_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      case_bool_decide.
      {
        set
          (retained :=
             @RetainedFallbackCommitCertificate
               Validator Root Share Sig FastCommitCert
               fallback_commit_s fallback_commit_entries
               fallback_commit_cert).
        set
          (retained_state :=
             remember_finalization_certificate retained st).
        assert
          (Hretained_local :
            mcp_local_votes_sigs_safe_for_vote_provenance_by_time
              tr t retained_state).
        {
          subst retained_state.
          intros target.
          unfold mcp_local_votes_sigs_safe_for_vote_provenance_by_time
            in Hlocal.
          unfold remember_finalization_certificate, get_slot_state.
          simpl.
          apply Hlocal.
        }
        destruct
          (active_participating fallback_commit_s st) eqn:Hactive.
        {
          destruct
            (@finalize_retained_certificate
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators recover_proposals retained retained_state)
            as [[final_outputs final_state] final_sent]
            eqn:Hfinalize.
          fold retained in Hhandler.
          fold retained_state in Hhandler.
          rewrite Hfinalize in Hhandler.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply
            mcp_finalize_retained_certificate_preserves_local_votes_sigs_safe.
          {
            exact Hfinalize.
          }
          {
            exact Hretained_local.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hretained_local.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      inversion Hhandler; subst outs st' sent; clear Hhandler.
      exact Hlocal.
    }
    {
      simpl in Hordinary.
      contradiction.
    }
  Qed.

  Lemma
    mcp_process_fast_metablock_and_due_mvba_preserves_slot_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT) (mb : MetaBlockT Sig)
      (slot_state slot_state' : McpSlotStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outs, sent) ->
    mcp_slot_fallback_commit_votes_sigs_safe tr t slot_state ->
    mcp_slot_fallback_commit_votes_sigs_safe tr t slot_state'.
  Proof.
    intros Hprocess Hsafe.
    unfold mcp_slot_fallback_commit_votes_sigs_safe in *.
    rewrite
      (mcp_liveness_process_fast_metablock_due_preserves_fallback_commit_votes
         validators phase_gap recover_proposals
         (mcp_validator_sign_commit_entries
            validator_private_key sign_commit_entries_with_key)
         valid_fast_metablock valid_mvba_input try_fallback_metablock
         me now s mb slot_state Hprocess).
    exact Hsafe.
  Qed.

  Lemma mcp_slot_phase_step_preserves_local_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_phase_step
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      MvbaCert _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st'.
  Proof.
    intros Hstep Hlocal.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (@slot_vote_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
           validators decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote_step.
      destruct
        (@slot_fallback_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback_step.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba_step.
      inversion Hstep; subst; clear Hstep.
      apply mcp_put_slot_state_preserves_local_fallback_commit_sigs_safe.
      {
        exact Hlocal.
      }
      {
        unfold mcp_slot_fallback_commit_votes_sigs_safe in *.
        rewrite
          (mcp_liveness_slot_mvba_phase_preserves_fallback_commit_votes
             phase_gap valid_fast_metablock valid_mvba_input
             try_fallback_metablock now s slot_state2 Hmvba_step).
        rewrite
          (mcp_liveness_slot_fallback_phase_preserves_fallback_commit_votes
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             fallback_decoded_root
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_fallback_slot
                validator_private_key sign_fallback_slot_with_key)
             me now s slot_state1 Hfallback_step).
        rewrite
          (mcp_liveness_slot_vote_phase_preserves_fallback_commit_votes
             validators decrypt_share
             (mcp_validator_sign_entry
                validator_private_key sign_entry_with_key)
             me now s (get_slot_state s st) Hvote_step).
        apply Hlocal.
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hlocal.
    }
  Qed.

  Lemma mcp_honest_timer_handler_preserves_local_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      now me tm st = (outs, st', sent, timer_commands) ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s_start | s_vote | s_fallback | s_mvba].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_slot_start_proposals
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof
           (mcp_validator_sign_proposal_root
              validator_private_key sign_proposal_root_with_key)
           me now s_start st (mls_pending_proposals st)).
      inversion Hhandler; subst outs st' sent timer_commands; clear Hhandler.
      intros target.
      unfold mcp_local_fallback_commit_votes_sigs_safe in Hlocal.
      unfold set_pending_proposals, get_slot_state.
      simpl.
      apply Hlocal.
    }
    all:
      destruct
        (slot_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now _ st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase;
      inversion Hhandler; subst outs st' sent timer_commands; clear Hhandler;
      eapply mcp_slot_phase_step_preserves_local_fallback_commit_sigs_safe;
      eauto.
  Qed.

  Lemma mcp_honest_net_handler_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me src : Validator) (msg : McpMessageT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hmsg_safe Hlocal.
    pose proof
      (mcp_effective_received_message_sigs_safe
         (tr:=tr) (t:=t) (msg:=msg) src Hmsg_safe)
      as Heffective_safe.
    pose proof (effective_received_message_ordinary src msg) as Hordinary.
    unfold honest_net_handler in Hhandler.
    remember
      (erm_message (effective_received_message src msg))
      as effective_msg eqn:Heffective_msg
      in Hhandler, Heffective_safe, Hordinary.
    destruct effective_msg as
      [ chunk
      | vote
      | s_fast mb_fast
      | commit_vote
      | fast_commit_s fast_commit_entries fast_commit_cert
      | fallback_vote
      | fallback_commit_vote
      | fallback_commit_s fallback_commit_entries fallback_commit_cert
      | commit_s commit_mb commit_cert
      | replay_src replay_msg ].
    {
      simpl in Hhandler.
      destruct (valid_chunk_message chunk) eqn:Hvalid_chunk.
      {
        destruct
          (decidable.bool_decide
             (chunk_seen
                chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)).
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply mcp_record_chunk_preserves_local_chunks_sigs_safe.
          {
            eapply mcp_chunk_sigs_safe_from_message_sigs_safe.
            exact Heffective_safe.
          }
          exact Hlocal.
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hlocal.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard.
      {
        set (s := vote_message_slot vote) in *.
        set (slot_state0 := get_slot_state s st) in *.
        set
          (slot_state :=
             if vote_seen vote (mss_votes slot_state0)
             then slot_state0
             else record_vote vote slot_state0) in *.
        assert
          (Hslot_safe :
            mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state slot_state0 s.
          destruct
            (vote_seen
               vote
               (mss_votes (get_slot_state (vote_message_slot vote) st)))
            eqn:Hseen.
          {
            apply Hlocal.
          }
          {
            eapply mcp_record_vote_preserves_slot_chunks_sigs_safe.
            apply Hlocal.
          }
        }
        destruct (try_fast_metablock s (mss_votes slot_state))
          as [mb|] eqn:Htry_fast.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s mb = true /\
                valid_fast_metablock mb = true))
            eqn:Hfast_valid.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap recover_proposals
                 (mcp_validator_sign_commit_entries
                    validator_private_key sign_commit_entries_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now s mb slot_state)
              as [[slot_state_after outs_after] sent_after] eqn:Hprocess.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
            {
              exact Hlocal.
            }
            {
              eapply
                mcp_process_fast_metablock_and_due_mvba_preserves_slot_chunks_sigs_safe.
              {
                exact Hprocess.
              }
              {
                exact Hslot_safe.
              }
            }
          }
          {
            destruct
              (slot_phase_step
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 (mcp_validator_sign_entry
                    validator_private_key sign_entry_with_key)
                 (mcp_validator_sign_fallback_entry
                    validator_private_key sign_fallback_entry_with_key)
                 (mcp_validator_sign_fallback_slot
                    validator_private_key sign_fallback_slot_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now s (put_slot_state s slot_state st))
              as [[outs_phase st_phase] sent_phase] eqn:Hphase.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_slot_phase_step_preserves_local_chunks_sigs_safe.
            {
              exact Hphase.
            }
            {
              eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
              {
                exact Hlocal.
              }
              {
                exact Hslot_safe.
              }
            }
          }
        }
        {
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               (mcp_validator_sign_entry
                  validator_private_key sign_entry_with_key)
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_fallback_slot
                  validator_private_key sign_fallback_slot_with_key)
               valid_fast_metablock valid_mvba_input try_fallback_metablock
               me now s (put_slot_state s slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply mcp_slot_phase_step_preserves_local_chunks_sigs_safe.
          {
            exact Hphase.
          }
          {
            eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
            {
              exact Hlocal.
            }
            {
              exact Hslot_safe.
            }
          }
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_chunks_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (valid_fast_metablock mb_fast = true /\
            metablock_slot mb_fast = s_fast /\
            active_participating s_fast st = true))
        eqn:Hguard.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s_fast mb_fast (get_slot_state s_fast st))
          as [[slot_state_after outs_after] sent_after] eqn:Hprocess.
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
        {
          exact Hlocal.
        }
        {
          eapply
            mcp_process_fast_metablock_and_due_mvba_preserves_slot_chunks_sigs_safe.
          {
            exact Hprocess.
          }
          {
            apply Hlocal.
          }
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_chunks_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (commit_vote_voter commit_vote) = true /\
            valid_commit_vote (commit_vote_voter commit_vote) commit_vote = true /\
            active_participating (commit_vote_slot commit_vote) st = true /\
            commit_vote_seen
              commit_vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot commit_vote) st)) =
            false))
        eqn:Hguard.
      {
        set (s := commit_vote_slot commit_vote) in *.
        set
          (slot_state :=
             record_commit_vote commit_vote (get_slot_state s st)) in *.
        assert
          (Hslot_safe :
            mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state s.
          eapply mcp_record_commit_vote_preserves_slot_chunks_sigs_safe.
          apply Hlocal.
        }
        assert
          (Hput_safe :
            mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
              tr t (put_slot_state s slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
          {
            exact Hlocal.
          }
          {
            exact Hslot_safe.
          }
        }
        destruct
          (try_fast_commit_certificate
             s (commit_vote_entries commit_vote)
             (mss_commit_votes slot_state))
          as [cert|] eqn:Hcert.
        {
          destruct
            (decidable.bool_decide
               (valid_fast_commit_certificate
                  s (commit_vote_entries commit_vote) cert = true))
            eqn:Hvalid_cert.
          {
            destruct
              (emit_commit_outputs
                 recover_proposals s
                 (mkMetaBlock
                    s
                    (List.map
                       (fun entry =>
                          (entry_proposer entry, EvidenceFastQC entry []))
                       (commit_vote_entries commit_vote))
                    None)
                 (put_slot_state s slot_state st))
              as [outs_commit st_commit] eqn:Hemit.
            assert
              (Hcommit_local :
                mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
                  tr t st_commit).
            {
              eapply mcp_emit_commit_outputs_preserves_local_chunks_sigs_safe.
              {
                exact Hemit.
              }
              {
                exact Hput_safe.
              }
            }
            inversion Hemit; subst outs_commit st_commit; clear Hemit.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_update_slot_state_preserves_local_chunks_sigs_safe.
            {
              exact Hcommit_local.
            }
            {
              intros Hslot.
              eapply mcp_mark_slot_finalized_preserves_slot_chunks_sigs_safe.
              exact Hslot.
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            exact Hput_safe.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hput_safe.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_chunks_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (valid_fast_commit_certificate
              fast_commit_s fast_commit_entries fast_commit_cert = true /\
            slot_finalized fast_commit_s st = false /\
            slot_skipped fast_commit_s st = false))
        eqn:Hguard.
      {
        set
          (retained :=
             @RetainedFastCommitCertificate
               Validator Root Share Sig FastCommitCert
               fast_commit_s fast_commit_entries fast_commit_cert).
        set
          (retained_state :=
             remember_finalization_certificate retained st).
        assert
          (Hretained_local :
            mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
              tr t retained_state).
        {
          subst retained_state.
          intros target.
          unfold mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
            in Hlocal.
          unfold remember_finalization_certificate, get_slot_state.
          simpl.
          apply Hlocal.
        }
        destruct
          (active_participating fast_commit_s st) eqn:Hactive.
        {
          destruct
            (@finalize_retained_certificate
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators recover_proposals retained retained_state)
            as [[final_outputs final_state] final_sent]
            eqn:Hfinalize.
          fold retained in Hhandler.
          fold retained_state in Hhandler.
          rewrite Hfinalize in Hhandler.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply
            mcp_finalize_retained_certificate_preserves_local_chunks_sigs_safe.
          {
            exact Hfinalize.
          }
          {
            exact Hretained_local.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hretained_local.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (fallback_vote_voter fallback_vote) =
            true /\
            valid_fallback_vote
              (fallback_vote_voter fallback_vote) fallback_vote = true /\
            active_participating (fallback_vote_slot fallback_vote) st = true))
        eqn:Hguard.
      {
        set (s := fallback_vote_slot fallback_vote) in *.
        set
          (slot_state :=
             record_fallback_vote fallback_vote (get_slot_state s st)) in *.
        assert
          (Hslot_safe :
            mcp_slot_chunks_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state s.
          eapply mcp_record_fallback_vote_preserves_slot_chunks_sigs_safe.
          apply Hlocal.
        }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_fallback_slot
                validator_private_key sign_fallback_slot_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s (put_slot_state s slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        eapply mcp_slot_phase_step_preserves_local_chunks_sigs_safe.
        {
          exact Hphase.
        }
        {
          eapply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
          {
            exact Hlocal.
          }
          {
            exact Hslot_safe.
          }
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_chunks_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      case_bool_decide.
      {
        remember (get_slot_state (fallback_commit_vote_slot fallback_commit_vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_fallback_commit_vote fallback_commit_vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hrecorded :
            mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
              tr t
              (put_slot_state
                 (fallback_commit_vote_slot fallback_commit_vote)
                 slot_state st)).
        {
          apply mcp_put_slot_state_preserves_local_chunks_sigs_safe.
          {
            exact Hlocal.
          }
          {
            subst slot_state slot_state0.
            apply mcp_record_fallback_commit_vote_preserves_slot_chunks_sigs_safe.
            apply Hlocal.
          }
        }
        destruct
          (try_fallback_commit_certificate
             validators
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             (fallback_commit_vote_slot fallback_commit_vote)
             (fallback_commit_vote_entries fallback_commit_vote)
             (mss_fallback_commit_votes slot_state))
          as [cert |] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               (fallback_commit_vote_slot fallback_commit_vote)
               (fallback_commit_vote_entries fallback_commit_vote) cert)
            eqn:Hvalid.
          {
            destruct
              (emit_commit_outputs
                 recover_proposals
                 (fallback_commit_vote_slot fallback_commit_vote)
                 (mkMetaBlock
                    (fallback_commit_vote_slot fallback_commit_vote)
                    (List.map
                       (fun entry =>
                          (entry_proposer entry, EvidenceFallbackQC entry []))
                       (fallback_commit_vote_entries fallback_commit_vote))
                    (Some []))
                 (put_slot_state
                    (fallback_commit_vote_slot fallback_commit_vote)
                    slot_state st))
              as [commit_outputs emitted] eqn:Hemit.
            assert
              (Hcommit_local :
                mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
                  tr t emitted).
            {
              eapply mcp_emit_commit_outputs_preserves_local_chunks_sigs_safe;
                eauto.
            }
            inversion Hemit; subst commit_outputs emitted; clear Hemit.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_update_slot_state_preserves_local_chunks_sigs_safe.
            {
              exact Hcommit_local.
            }
            {
              apply mcp_mark_slot_finalized_preserves_slot_chunks_sigs_safe.
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            exact Hrecorded.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hrecorded.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_chunks_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      case_bool_decide.
      {
        set
          (retained :=
             @RetainedFallbackCommitCertificate
               Validator Root Share Sig FastCommitCert
               fallback_commit_s fallback_commit_entries
               fallback_commit_cert).
        set
          (retained_state :=
             remember_finalization_certificate retained st).
        assert
          (Hretained_local :
            mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
              tr t retained_state).
        {
          subst retained_state.
          intros target.
          unfold mcp_local_chunks_sigs_safe_for_vote_provenance_by_time
            in Hlocal.
          unfold remember_finalization_certificate, get_slot_state.
          simpl.
          apply Hlocal.
        }
        destruct
          (active_participating fallback_commit_s st) eqn:Hactive.
        {
          destruct
            (@finalize_retained_certificate
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators recover_proposals retained retained_state)
            as [[final_outputs final_state] final_sent]
            eqn:Hfinalize.
          fold retained in Hhandler.
          fold retained_state in Hhandler.
          rewrite Hfinalize in Hhandler.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply
            mcp_finalize_retained_certificate_preserves_local_chunks_sigs_safe.
          {
            exact Hfinalize.
          }
          {
            exact Hretained_local.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hretained_local.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      inversion Hhandler; subst outs st' sent; clear Hhandler.
      exact Hlocal.
    }
    {
      simpl in Hordinary.
      contradiction.
    }
  Qed.

  Lemma mcp_honest_net_handler_preserves_local_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me src : Validator) (msg : McpMessageT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st ->
    mcp_local_fallback_commit_votes_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hmsg_safe Hlocal.
    pose proof
      (mcp_effective_received_message_sigs_safe
         (tr:=tr) (t:=t) (msg:=msg) src Hmsg_safe)
      as Heffective_safe.
    pose proof (effective_received_message_ordinary src msg) as Hordinary.
    unfold honest_net_handler in Hhandler.
    remember
      (erm_message (effective_received_message src msg))
      as effective_msg eqn:Heffective_msg
      in Hhandler, Heffective_safe, Hordinary.
    destruct effective_msg as
      [ chunk
      | vote
      | s_fast mb_fast
      | commit_vote
      | fast_commit_s fast_commit_entries fast_commit_cert
      | fallback_vote
      | fallback_commit_vote
      | fallback_commit_s fallback_commit_entries fallback_commit_cert
      | commit_s commit_mb commit_cert
      | replay_src replay_msg ].
    {
      simpl in Hhandler.
      destruct (valid_chunk_message chunk) eqn:Hvalid_chunk.
      {
        destruct
          (decidable.bool_decide
             (chunk_seen
                chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)).
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply mcp_put_slot_state_preserves_local_fallback_commit_sigs_safe.
          {
            exact Hlocal.
          }
          apply mcp_record_chunk_preserves_slot_fallback_commit_sigs_safe.
          apply Hlocal.
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hlocal.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard.
      {
        set (s := vote_message_slot vote) in *.
        set (slot_state0 := get_slot_state s st) in *.
        set
          (slot_state :=
             if vote_seen vote (mss_votes slot_state0)
             then slot_state0
             else record_vote vote slot_state0) in *.
        assert
          (Hslot_safe :
            mcp_slot_fallback_commit_votes_sigs_safe
              tr t slot_state).
        {
          subst slot_state slot_state0 s.
          destruct
            (vote_seen
               vote
               (mss_votes (get_slot_state (vote_message_slot vote) st)))
            eqn:Hseen.
          {
            apply Hlocal.
          }
          {
            eapply mcp_record_vote_preserves_slot_fallback_commit_sigs_safe.
            apply Hlocal.
          }
        }
        destruct (try_fast_metablock s (mss_votes slot_state))
          as [mb|] eqn:Htry_fast.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s mb = true /\
                valid_fast_metablock mb = true))
            eqn:Hfast_valid.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap recover_proposals
                 (mcp_validator_sign_commit_entries
                    validator_private_key sign_commit_entries_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now s mb slot_state)
              as [[slot_state_after outs_after] sent_after] eqn:Hprocess.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_put_slot_state_preserves_local_fallback_commit_sigs_safe.
            {
              exact Hlocal.
            }
            {
              eapply
                mcp_process_fast_metablock_and_due_mvba_preserves_slot_fallback_commit_sigs_safe.
              {
                exact Hprocess.
              }
              {
                exact Hslot_safe.
              }
            }
          }
          {
            destruct
              (slot_phase_step
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 (mcp_validator_sign_entry
                    validator_private_key sign_entry_with_key)
                 (mcp_validator_sign_fallback_entry
                    validator_private_key sign_fallback_entry_with_key)
                 (mcp_validator_sign_fallback_slot
                    validator_private_key sign_fallback_slot_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now s (put_slot_state s slot_state st))
              as [[outs_phase st_phase] sent_phase] eqn:Hphase.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_slot_phase_step_preserves_local_fallback_commit_sigs_safe.
            {
              exact Hphase.
            }
            {
              eapply mcp_put_slot_state_preserves_local_fallback_commit_sigs_safe.
              {
                exact Hlocal.
              }
              {
                exact Hslot_safe.
              }
            }
          }
        }
        {
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               (mcp_validator_sign_entry
                  validator_private_key sign_entry_with_key)
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_fallback_slot
                  validator_private_key sign_fallback_slot_with_key)
               valid_fast_metablock valid_mvba_input try_fallback_metablock
               me now s (put_slot_state s slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply mcp_slot_phase_step_preserves_local_fallback_commit_sigs_safe.
          {
            exact Hphase.
          }
          {
            eapply mcp_put_slot_state_preserves_local_fallback_commit_sigs_safe.
            {
              exact Hlocal.
            }
            {
              exact Hslot_safe.
            }
          }
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply
          mcp_buffer_message_for_slot_preserves_local_fallback_commit_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (valid_fast_metablock mb_fast = true /\
            metablock_slot mb_fast = s_fast /\
            active_participating s_fast st = true))
        eqn:Hguard.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s_fast mb_fast (get_slot_state s_fast st))
          as [[slot_state_after outs_after] sent_after] eqn:Hprocess.
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        eapply mcp_put_slot_state_preserves_local_fallback_commit_sigs_safe.
        {
          exact Hlocal.
        }
        {
          eapply
            mcp_process_fast_metablock_and_due_mvba_preserves_slot_fallback_commit_sigs_safe.
          {
            exact Hprocess.
          }
          {
            apply Hlocal.
          }
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply
          mcp_buffer_message_for_slot_preserves_local_fallback_commit_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (commit_vote_voter commit_vote) = true /\
            valid_commit_vote (commit_vote_voter commit_vote) commit_vote = true /\
            active_participating (commit_vote_slot commit_vote) st = true /\
            commit_vote_seen
              commit_vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot commit_vote) st)) =
            false))
        eqn:Hguard.
      {
        set (s := commit_vote_slot commit_vote) in *.
        set
          (slot_state :=
             record_commit_vote commit_vote (get_slot_state s st)) in *.
        assert
          (Hslot_safe :
            mcp_slot_fallback_commit_votes_sigs_safe
              tr t slot_state).
        {
          subst slot_state s.
          eapply mcp_record_commit_vote_preserves_slot_fallback_commit_sigs_safe.
          apply Hlocal.
        }
        assert
          (Hput_safe :
            mcp_local_fallback_commit_votes_sigs_safe
              tr t (put_slot_state s slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_fallback_commit_sigs_safe.
          {
            exact Hlocal.
          }
          {
            exact Hslot_safe.
          }
        }
        destruct
          (try_fast_commit_certificate
             s (commit_vote_entries commit_vote)
             (mss_commit_votes slot_state))
          as [cert|] eqn:Hcert.
        {
          destruct
            (decidable.bool_decide
               (valid_fast_commit_certificate
                  s (commit_vote_entries commit_vote) cert = true))
            eqn:Hvalid_cert.
          {
            destruct
              (emit_commit_outputs
                 recover_proposals s
                 (mkMetaBlock
                    s
                    (List.map
                       (fun entry =>
                          (entry_proposer entry, EvidenceFastQC entry []))
                       (commit_vote_entries commit_vote))
                    None)
                 (put_slot_state s slot_state st))
              as [outs_commit st_commit] eqn:Hemit.
            assert
              (Hcommit_local :
                mcp_local_fallback_commit_votes_sigs_safe
                  tr t st_commit).
            {
              eapply mcp_emit_commit_outputs_preserves_local_fallback_commit_sigs_safe.
              {
                exact Hemit.
              }
              {
                exact Hput_safe.
              }
            }
            inversion Hemit; subst outs_commit st_commit; clear Hemit.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_update_slot_state_preserves_local_fallback_commit_sigs_safe.
            {
              exact Hcommit_local.
            }
            {
              intros Hslot.
              eapply mcp_mark_slot_finalized_preserves_slot_fallback_commit_sigs_safe.
              exact Hslot.
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            exact Hput_safe.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hput_safe.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply
          mcp_buffer_message_for_slot_preserves_local_fallback_commit_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (valid_fast_commit_certificate
              fast_commit_s fast_commit_entries fast_commit_cert = true /\
            slot_finalized fast_commit_s st = false /\
            slot_skipped fast_commit_s st = false))
        eqn:Hguard.
      {
        set
          (retained :=
             @RetainedFastCommitCertificate
               Validator Root Share Sig FastCommitCert
               fast_commit_s fast_commit_entries fast_commit_cert).
        set
          (retained_state :=
             remember_finalization_certificate retained st).
        assert
          (Hretained_local :
            mcp_local_fallback_commit_votes_sigs_safe
              tr t retained_state).
        {
          subst retained_state.
          intros target.
          unfold mcp_local_fallback_commit_votes_sigs_safe in Hlocal.
          unfold remember_finalization_certificate, get_slot_state.
          simpl.
          apply Hlocal.
        }
        destruct
          (active_participating fast_commit_s st) eqn:Hactive.
        {
          destruct
            (@finalize_retained_certificate
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators recover_proposals retained retained_state)
            as [[final_outputs final_state] final_sent]
            eqn:Hfinalize.
          fold retained in Hhandler.
          fold retained_state in Hhandler.
          rewrite Hfinalize in Hhandler.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply
            mcp_finalize_retained_certificate_preserves_local_fallback_commit_sigs_safe.
          {
            exact Hfinalize.
          }
          {
            exact Hretained_local.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hretained_local.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (fallback_vote_voter fallback_vote) =
            true /\
            valid_fallback_vote
              (fallback_vote_voter fallback_vote) fallback_vote = true /\
            active_participating (fallback_vote_slot fallback_vote) st = true))
        eqn:Hguard.
      {
        set (s := fallback_vote_slot fallback_vote) in *.
        set
          (slot_state :=
             record_fallback_vote fallback_vote (get_slot_state s st)) in *.
        assert
          (Hslot_safe :
            mcp_slot_fallback_commit_votes_sigs_safe
              tr t slot_state).
        {
          subst slot_state s.
          eapply
            mcp_record_fallback_vote_preserves_slot_fallback_commit_sigs_safe.
          apply Hlocal.
        }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_fallback_slot
                validator_private_key sign_fallback_slot_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s (put_slot_state s slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        eapply mcp_slot_phase_step_preserves_local_fallback_commit_sigs_safe.
        {
          exact Hphase.
        }
        {
          eapply mcp_put_slot_state_preserves_local_fallback_commit_sigs_safe.
          {
            exact Hlocal.
          }
          {
            exact Hslot_safe.
          }
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply
          mcp_buffer_message_for_slot_preserves_local_fallback_commit_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      case_bool_decide.
      {
        remember (get_slot_state (fallback_commit_vote_slot fallback_commit_vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_fallback_commit_vote fallback_commit_vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hrecorded :
            mcp_local_fallback_commit_votes_sigs_safe
              tr t
              (put_slot_state
                 (fallback_commit_vote_slot fallback_commit_vote)
                 slot_state st)).
        {
          apply mcp_put_slot_state_preserves_local_fallback_commit_sigs_safe.
          {
            exact Hlocal.
          }
          {
            subst slot_state slot_state0.
            apply mcp_record_fallback_commit_vote_preserves_sigs_safe.
            {
              exact Heffective_safe.
            }
            {
              apply Hlocal.
            }
          }
        }
        destruct
          (try_fallback_commit_certificate
             validators
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             (fallback_commit_vote_slot fallback_commit_vote)
             (fallback_commit_vote_entries fallback_commit_vote)
             (mss_fallback_commit_votes slot_state))
          as [cert |] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               (fallback_commit_vote_slot fallback_commit_vote)
               (fallback_commit_vote_entries fallback_commit_vote) cert)
            eqn:Hvalid.
          {
            destruct
              (emit_commit_outputs
                 recover_proposals
                 (fallback_commit_vote_slot fallback_commit_vote)
                 (mkMetaBlock
                    (fallback_commit_vote_slot fallback_commit_vote)
                    (List.map
                       (fun entry =>
                          (entry_proposer entry, EvidenceFallbackQC entry []))
                       (fallback_commit_vote_entries fallback_commit_vote))
                    (Some []))
                 (put_slot_state
                    (fallback_commit_vote_slot fallback_commit_vote)
                    slot_state st))
              as [commit_outputs emitted] eqn:Hemit.
            assert
              (Hcommit_local :
                mcp_local_fallback_commit_votes_sigs_safe
                  tr t emitted).
            {
              eapply mcp_emit_commit_outputs_preserves_local_fallback_commit_sigs_safe;
                eauto.
            }
            inversion Hemit; subst commit_outputs emitted; clear Hemit.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_update_slot_state_preserves_local_fallback_commit_sigs_safe.
            {
              exact Hcommit_local.
            }
            {
              apply mcp_mark_slot_finalized_preserves_slot_fallback_commit_sigs_safe.
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            exact Hrecorded.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hrecorded.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply
          mcp_buffer_message_for_slot_preserves_local_fallback_commit_sigs_safe.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      case_bool_decide.
      {
        set
          (retained :=
             @RetainedFallbackCommitCertificate
               Validator Root Share Sig FastCommitCert
               fallback_commit_s fallback_commit_entries
               fallback_commit_cert).
        set
          (retained_state :=
             remember_finalization_certificate retained st).
        assert
          (Hretained_local :
            mcp_local_fallback_commit_votes_sigs_safe
              tr t retained_state).
        {
          subst retained_state.
          intros target.
          unfold mcp_local_fallback_commit_votes_sigs_safe in Hlocal.
          unfold remember_finalization_certificate, get_slot_state.
          simpl.
          apply Hlocal.
        }
        destruct
          (active_participating fallback_commit_s st) eqn:Hactive.
        {
          destruct
            (@finalize_retained_certificate
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators recover_proposals retained retained_state)
            as [[final_outputs final_state] final_sent]
            eqn:Hfinalize.
          fold retained in Hhandler.
          fold retained_state in Hhandler.
          rewrite Hfinalize in Hhandler.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply
            mcp_finalize_retained_certificate_preserves_local_fallback_commit_sigs_safe.
          {
            exact Hfinalize.
          }
          {
            exact Hretained_local.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hretained_local.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
    {
      simpl in Hhandler.
      inversion Hhandler; subst outs st' sent; clear Hhandler.
      exact Hlocal.
    }
    {
      simpl in Hordinary.
      contradiction.
    }
  Qed.


  Lemma mcp_honest_net_handler_preserves_local_evidence_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me src : Validator) (msg : McpMessageT Sig)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    McpParametricAdversaryEnvironmentT ->
    @honest_node Validator node_is_honest me ->
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st ->
    (forall (st_for_vote : McpLocalStateT Sig) s slot_state1 sent_vote
        proposer root proposer_sig,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        me now s (get_slot_state s st_for_vote) =
      (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    mcp_local_evidence_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Henv Hhonest Hhandler Hmsg_safe Hlocal_votes Hlocal_evidence
      Hdecoded_safe.
    pose proof
      (mcp_effective_received_message_sigs_safe
         (tr:=tr) (t:=t) (msg:=msg) src Hmsg_safe)
      as Heffective_safe.
    pose proof (effective_received_message_ordinary src msg) as Hordinary.
    unfold honest_net_handler in Hhandler.
    remember
      (erm_message (effective_received_message src msg))
      as effective_msg eqn:Heffective_msg
      in Hhandler, Heffective_safe, Hordinary.
    destruct effective_msg as
      [ chunk
      | vote
      | s_fast mb_fast
      | commit_vote
      | fast_commit_s fast_commit_entries fast_commit_cert
      | fallback_vote
      | fallback_commit_vote
      | fallback_commit_s fallback_commit_entries fallback_commit_cert
      | commit_s commit_mb commit_cert
      | replay_src replay_msg ].
    {
      simpl in Hhandler.
      destruct (valid_chunk_message chunk) eqn:Hvalid_chunk.
      {
        destruct
          (decidable.bool_decide
             (chunk_seen
                chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)).
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply mcp_put_slot_state_preserves_local_evidence_sigs_safe.
          {
            exact Hlocal_evidence.
          }
          eapply mcp_record_chunk_preserves_slot_evidence_sigs_safe.
          apply Hlocal_evidence.
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hlocal_evidence.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal_evidence.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard.
      {
        set (s := vote_message_slot vote) in *.
        set (slot_state0 := get_slot_state s st) in *.
        set
          (slot_state :=
             if vote_seen vote (mss_votes slot_state0)
             then slot_state0
             else record_vote vote slot_state0) in *.
        assert
          (Hslot_votes :
            mcp_slot_votes_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state slot_state0 s.
          destruct
            (vote_seen
               vote
               (mss_votes (get_slot_state (vote_message_slot vote) st)))
            eqn:Hseen.
          {
            apply Hlocal_votes.
          }
          {
            eapply mcp_record_vote_preserves_slot_votes_sigs_safe.
            {
              eapply mcp_vote_sigs_safe_from_message_sigs_safe.
              exact Heffective_safe.
            }
            {
              apply Hlocal_votes.
            }
          }
        }
        assert
          (Hslot_evidence :
            mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state slot_state0 s.
          destruct
            (vote_seen
               vote
               (mss_votes (get_slot_state (vote_message_slot vote) st)))
            eqn:Hseen.
          {
            apply Hlocal_evidence.
          }
          {
            eapply mcp_record_vote_preserves_slot_evidence_sigs_safe.
            apply Hlocal_evidence.
          }
        }
        assert
          (Hphase_evidence :
            mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
              tr t (put_slot_state s slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_evidence_sigs_safe.
          {
            exact Hlocal_evidence.
          }
          {
            exact Hslot_evidence.
          }
        }
        destruct (try_fast_metablock s (mss_votes slot_state))
          as [mb|] eqn:Htry_fast.
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s mb = true /\
                valid_fast_metablock mb = true))
            eqn:Hfast_valid.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap recover_proposals
                 (mcp_validator_sign_commit_entries
                    validator_private_key sign_commit_entries_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now s mb slot_state)
              as [[slot_state_after outs_after] sent_after] eqn:Hprocess.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_put_slot_state_preserves_local_evidence_sigs_safe.
            {
              exact Hlocal_evidence.
            }
            {
              eapply
                mcp_process_fast_metablock_and_due_mvba_preserves_slot_evidence_sigs_safe.
              {
                exact Hprocess.
              }
              {
                unfold mcp_message_sigs_safe_for_vote_provenance_by_time.
                constructor.
                eapply mcp_parametric_try_fast_metablock.
                {
                  exact Henv.
                }
                {
                  exact Hslot_votes.
                }
                {
                  exact Htry_fast.
                }
              }
              {
                exact Hslot_evidence.
              }
            }
          }
          {
            destruct
              (slot_phase_step
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 (mcp_validator_sign_entry
                    validator_private_key sign_entry_with_key)
                 (mcp_validator_sign_fallback_entry
                    validator_private_key sign_fallback_entry_with_key)
                 (mcp_validator_sign_fallback_slot
                    validator_private_key sign_fallback_slot_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now s (put_slot_state s slot_state st))
              as [[outs_phase st_phase] sent_phase] eqn:Hphase.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_slot_phase_step_preserves_local_evidence_sigs_safe.
            {
              exact Henv.
            }
            {
              exact Hhonest.
            }
            {
              exact Hphase.
            }
            {
              intros slot_state1 sent_vote proposer root proposer_sig
                Hvote Hin_proposer Hdecoded.
              eapply Hdecoded_safe.
              {
                exact Hvote.
              }
              {
                exact Hin_proposer.
              }
              {
                exact Hdecoded.
              }
            }
            {
              exact Hphase_evidence.
            }
          }
        }
        {
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               (mcp_validator_sign_entry
                  validator_private_key sign_entry_with_key)
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_fallback_slot
                  validator_private_key sign_fallback_slot_with_key)
               valid_fast_metablock valid_mvba_input try_fallback_metablock
               me now s (put_slot_state s slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply mcp_slot_phase_step_preserves_local_evidence_sigs_safe.
          {
            exact Henv.
          }
          {
            exact Hhonest.
          }
          {
            exact Hphase.
          }
          {
            intros slot_state1 sent_vote proposer root proposer_sig
              Hvote Hin_proposer Hdecoded.
            eapply Hdecoded_safe.
            {
              exact Hvote.
            }
            {
              exact Hin_proposer.
            }
            {
              exact Hdecoded.
            }
          }
          {
            exact Hphase_evidence.
          }
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_evidence_sigs_safe.
        exact Hlocal_evidence.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (valid_fast_metablock mb_fast = true /\
            metablock_slot mb_fast = s_fast /\
            active_participating s_fast st = true))
        eqn:Hguard.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s_fast mb_fast (get_slot_state s_fast st))
          as [[slot_state_after outs_after] sent_after] eqn:Hprocess.
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        eapply mcp_put_slot_state_preserves_local_evidence_sigs_safe.
        {
          exact Hlocal_evidence.
        }
        {
          eapply
            mcp_process_fast_metablock_and_due_mvba_preserves_slot_evidence_sigs_safe.
          {
            exact Hprocess.
          }
          {
            exact Heffective_safe.
          }
          {
            apply Hlocal_evidence.
          }
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_evidence_sigs_safe.
        exact Hlocal_evidence.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (commit_vote_voter commit_vote) = true /\
            valid_commit_vote (commit_vote_voter commit_vote) commit_vote = true /\
            active_participating (commit_vote_slot commit_vote) st = true /\
            commit_vote_seen
              commit_vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot commit_vote) st)) =
            false))
        eqn:Hguard.
      {
        set (s := commit_vote_slot commit_vote) in *.
        set
          (slot_state :=
             record_commit_vote commit_vote (get_slot_state s st)) in *.
        assert
          (Hslot_evidence :
            mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state s.
          eapply mcp_record_commit_vote_preserves_slot_evidence_sigs_safe.
          apply Hlocal_evidence.
        }
        assert
          (Hput_evidence :
            mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
              tr t (put_slot_state s slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_evidence_sigs_safe.
          {
            exact Hlocal_evidence.
          }
          {
            exact Hslot_evidence.
          }
        }
        destruct
          (try_fast_commit_certificate
             s (commit_vote_entries commit_vote)
             (mss_commit_votes slot_state))
          as [cert|] eqn:Hcert.
        {
          destruct
            (decidable.bool_decide
               (valid_fast_commit_certificate
                  s (commit_vote_entries commit_vote) cert = true))
            eqn:Hvalid_cert.
          {
            destruct
              (emit_commit_outputs
                 recover_proposals s
                 (mkMetaBlock
                    s
                    (List.map
                       (fun entry =>
                          (entry_proposer entry, EvidenceFastQC entry []))
                       (commit_vote_entries commit_vote))
                    None)
                 (put_slot_state s slot_state st))
              as [outs_commit st_commit] eqn:Hemit.
            assert
              (Hcommit_local :
                mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
                  tr t st_commit).
            {
              eapply mcp_emit_commit_outputs_preserves_local_evidence_sigs_safe.
              {
                exact Hemit.
              }
              {
                exact Hput_evidence.
              }
            }
            inversion Hemit; subst outs_commit st_commit; clear Hemit.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_update_slot_state_preserves_local_evidence_sigs_safe.
            {
              exact Hcommit_local.
            }
            {
              intros Hslot.
              eapply mcp_mark_slot_finalized_preserves_slot_evidence_sigs_safe.
              exact Hslot.
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            exact Hput_evidence.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hput_evidence.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_evidence_sigs_safe.
        exact Hlocal_evidence.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (valid_fast_commit_certificate
              fast_commit_s fast_commit_entries fast_commit_cert = true /\
            slot_finalized fast_commit_s st = false /\
            slot_skipped fast_commit_s st = false))
        eqn:Hguard.
      {
        set
          (retained :=
             @RetainedFastCommitCertificate
               Validator Root Share Sig FastCommitCert
               fast_commit_s fast_commit_entries fast_commit_cert).
        set
          (retained_state :=
             remember_finalization_certificate retained st).
        assert
          (Hretained_local :
            mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
              tr t retained_state).
        {
          subst retained_state.
          intros target.
          unfold mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
            in Hlocal_evidence.
          unfold remember_finalization_certificate, get_slot_state.
          simpl.
          apply Hlocal_evidence.
        }
        destruct
          (active_participating fast_commit_s st) eqn:Hactive.
        {
          destruct
            (@finalize_retained_certificate
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators recover_proposals retained retained_state)
            as [[final_outputs final_state] final_sent]
            eqn:Hfinalize.
          fold retained in Hhandler.
          fold retained_state in Hhandler.
          rewrite Hfinalize in Hhandler.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply
            mcp_finalize_retained_certificate_preserves_local_evidence_sigs_safe.
          {
            exact Hfinalize.
          }
          {
            exact Hretained_local.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hretained_local.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal_evidence.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (decidable.bool_decide
           (validator_member validators (fallback_vote_voter fallback_vote) =
            true /\
            valid_fallback_vote
              (fallback_vote_voter fallback_vote) fallback_vote = true /\
            active_participating (fallback_vote_slot fallback_vote) st = true))
        eqn:Hguard.
      {
        assert
          (Hfallback_safe :
            @FallbackVoteMessage_R
              Validator Root Sig Sig
              (mcp_signature_safe_R
                 (mcp_signature_vote_provenance_by_time tr t))
              fallback_vote fallback_vote).
        {
          unfold mcp_message_sigs_safe_for_vote_provenance_by_time in
            Heffective_safe.
          inversion Heffective_safe; subst.
          match goal with
          | H : @FallbackVoteMessage_R _ _ _ _ _ _ _ |- _ => exact H
          end.
        }
        set (s := fallback_vote_slot fallback_vote) in *.
        set
          (slot_state :=
             record_fallback_vote fallback_vote (get_slot_state s st)) in *.
        assert
          (Hslot_evidence :
            mcp_slot_evidence_sigs_safe_for_vote_provenance_by_time
              tr t slot_state).
        {
          subst slot_state s.
          eapply mcp_record_fallback_vote_preserves_slot_evidence_sigs_safe.
          {
            exact Hfallback_safe.
          }
          {
            apply Hlocal_evidence.
          }
        }
        assert
          (Hphase_evidence :
            mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
              tr t (put_slot_state s slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_evidence_sigs_safe.
          {
            exact Hlocal_evidence.
          }
          {
            exact Hslot_evidence.
          }
        }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_fallback_slot
                validator_private_key sign_fallback_slot_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s (put_slot_state s slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        eapply mcp_slot_phase_step_preserves_local_evidence_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hhonest.
        }
        {
          exact Hphase.
        }
        {
          intros slot_state1 sent_vote proposer root proposer_sig
            Hvote Hin_proposer Hdecoded.
          eapply Hdecoded_safe.
          {
            exact Hvote.
          }
          {
            exact Hin_proposer.
          }
          {
            exact Hdecoded.
          }
        }
        {
          exact Hphase_evidence.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_evidence_sigs_safe.
        exact Hlocal_evidence.
      }
    }
    {
      simpl in Hhandler.
      case_bool_decide.
      {
        remember (get_slot_state (fallback_commit_vote_slot fallback_commit_vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_fallback_commit_vote fallback_commit_vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hrecorded :
            mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
              tr t
              (put_slot_state
                 (fallback_commit_vote_slot fallback_commit_vote)
                 slot_state st)).
        {
          apply mcp_put_slot_state_preserves_local_evidence_sigs_safe.
          {
            exact Hlocal_evidence.
          }
          {
            subst slot_state slot_state0.
            apply
              mcp_record_fallback_commit_vote_preserves_slot_evidence_sigs_safe.
            apply Hlocal_evidence.
          }
        }
        destruct
          (try_fallback_commit_certificate
             validators
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             (fallback_commit_vote_slot fallback_commit_vote)
             (fallback_commit_vote_entries fallback_commit_vote)
             (mss_fallback_commit_votes slot_state))
          as [cert |] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               (fallback_commit_vote_slot fallback_commit_vote)
               (fallback_commit_vote_entries fallback_commit_vote) cert)
            eqn:Hvalid.
          {
            destruct
              (emit_commit_outputs
                 recover_proposals
                 (fallback_commit_vote_slot fallback_commit_vote)
                 (mkMetaBlock
                    (fallback_commit_vote_slot fallback_commit_vote)
                    (List.map
                       (fun entry =>
                          (entry_proposer entry, EvidenceFallbackQC entry []))
                       (fallback_commit_vote_entries fallback_commit_vote))
                    (Some []))
                 (put_slot_state
                    (fallback_commit_vote_slot fallback_commit_vote)
                    slot_state st))
              as [commit_outputs emitted] eqn:Hemit.
            assert
              (Hcommit_local :
                mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
                  tr t emitted).
            {
              eapply mcp_emit_commit_outputs_preserves_local_evidence_sigs_safe;
                eauto.
            }
            inversion Hemit; subst commit_outputs emitted; clear Hemit.
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            eapply mcp_update_slot_state_preserves_local_evidence_sigs_safe.
            {
              exact Hcommit_local.
            }
            {
              apply mcp_mark_slot_finalized_preserves_slot_evidence_sigs_safe.
            }
          }
          {
            inversion Hhandler; subst outs st' sent; clear Hhandler.
            exact Hrecorded.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hrecorded.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        apply mcp_buffer_message_for_slot_preserves_local_evidence_sigs_safe.
        exact Hlocal_evidence.
      }
    }
    {
      simpl in Hhandler.
      case_bool_decide.
      {
        set
          (retained :=
             @RetainedFallbackCommitCertificate
               Validator Root Share Sig FastCommitCert
               fallback_commit_s fallback_commit_entries
               fallback_commit_cert).
        set
          (retained_state :=
             remember_finalization_certificate retained st).
        assert
          (Hretained_local :
            mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
              tr t retained_state).
        {
          subst retained_state.
          intros target.
          unfold mcp_local_evidence_sigs_safe_for_vote_provenance_by_time
            in Hlocal_evidence.
          unfold remember_finalization_certificate, get_slot_state.
          simpl.
          apply Hlocal_evidence.
        }
        destruct
          (active_participating fallback_commit_s st) eqn:Hactive.
        {
          destruct
            (@finalize_retained_certificate
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators recover_proposals retained retained_state)
            as [[final_outputs final_state] final_sent]
            eqn:Hfinalize.
          fold retained in Hhandler.
          fold retained_state in Hhandler.
          rewrite Hfinalize in Hhandler.
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          eapply
            mcp_finalize_retained_certificate_preserves_local_evidence_sigs_safe.
          {
            exact Hfinalize.
          }
          {
            exact Hretained_local.
          }
        }
        {
          inversion Hhandler; subst outs st' sent; clear Hhandler.
          exact Hretained_local.
        }
      }
      {
        inversion Hhandler; subst outs st' sent; clear Hhandler.
        exact Hlocal_evidence.
      }
    }
    {
      simpl in Hhandler.
      inversion Hhandler; subst outs st' sent; clear Hhandler.
      exact Hlocal_evidence.
    }
    {
      simpl in Hordinary.
      contradiction.
    }
  Qed.

  Lemma mcp_finalize_retained_certificate_preserves_retained_certificates
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    finalize_retained_certificate
      validators recover_proposals cert st = (outputs, st', sent) ->
    mls_finalization_certificates st' =
      mls_finalization_certificates st.
  Proof.
    unfold finalize_retained_certificate, emit_finalization_outputs,
      update_slot_state, put_slot_state.
    intros Hfinalize.
    inversion Hfinalize; subst.
    reflexivity.
  Qed.

  Lemma mcp_slot_phase_step_preserves_retained_certificates
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    slot_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    mls_finalization_certificates st' =
      mls_finalization_certificates st.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st).
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share
           (mcp_validator_sign_entry
              validator_private_key sign_entry_with_key)
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outputs_mvba].
      intros Hstep.
      inversion Hstep; subst.
      reflexivity.
    }
    {
      intros Hstep.
      inversion Hstep; subst.
      reflexivity.
    }
  Qed.

  Lemma mcp_honest_input_handler_preserves_retained_certificates
      (me : Validator) (inp : McpInputT Sig)
      (st st' : McpLocalStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    honest_input_handler
      validators decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    mls_finalization_certificates st' =
      mls_finalization_certificates st.
  Proof.
    destruct inp as [proposal | opened | decision_slot mb cert];
      cbn [honest_input_handler].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)).
      {
        intros Hhandler.
        inversion Hhandler; subst.
        unfold add_pending_proposal, set_pending_proposals.
        destruct
          (pending_proposal_seen proposal (mls_pending_proposals st));
          reflexivity.
      }
      {
        intros Hhandler.
        inversion Hhandler; subst.
        reflexivity.
      }
    }
    {
      destruct (slot_opened opened st || slot_resolved opened st).
      {
        intros Hhandler.
        inversion Hhandler; subst.
        reflexivity.
      }
      remember (open_slot_and_skip_lower opened st) as opened_state.
      destruct
        (finalization_certificate_for
           opened (mls_finalization_certificates opened_state))
        as [retained |] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             valid_fast_commit_certificate retained).
        {
          destruct
            (finalize_retained_certificate
               validators recover_proposals retained opened_state)
            as [[finalization_outputs finalization_state]
                finalization_sent] eqn:Hfinalize.
          intros Hhandler.
          inversion Hhandler; subst.
          rewrite
            (mcp_finalize_retained_certificate_preserves_retained_certificates
               Hfinalize).
          apply mcp_open_slot_preserves_retained_certificates.
        }
        {
          intros Hhandler.
          inversion Hhandler; subst.
          apply mcp_open_slot_preserves_retained_certificates.
        }
      }
      {
        intros Hhandler.
        inversion Hhandler; subst.
        apply mcp_open_slot_preserves_retained_certificates.
      }
    }
    {
      case_bool_decide;
        intros Hhandler;
        inversion Hhandler; subst;
        reflexivity.
    }
  Qed.

  Lemma mcp_honest_startup_handler_preserves_retained_certificates
      (me : Validator)
      (st st' : McpLocalStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    honest_startup_handler me st =
      (outputs, st', sent, timer_commands) ->
    mls_finalization_certificates st' =
      mls_finalization_certificates st.
  Proof.
    unfold honest_startup_handler.
    intros Hhandler.
    inversion Hhandler; subst.
    reflexivity.
  Qed.

  Lemma mcp_honest_timer_handler_preserves_retained_certificates
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      (mcp_validator_sign_entry
         validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      now me tm st = (outputs, st', sent, timer_commands) ->
    mls_finalization_certificates st' =
      mls_finalization_certificates st.
  Proof.
    unfold honest_timer_handler, slot_phase_timer_step.
    destruct tm as [s | s | s | s].
    {
      unfold slot_start_timer_step.
      destruct
        (partition_slot_start_proposals
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof
           (mcp_validator_sign_proposal_root
              validator_private_key sign_proposal_root_with_key)
           me now s st (mls_pending_proposals st))
        as [remaining sent_proposals].
      intros Hhandler.
      inversion Hhandler; subst.
      reflexivity.
    }
    all:
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry
              validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s st)
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      intros Hhandler;
      inversion Hhandler; subst;
      eapply mcp_slot_phase_step_preserves_retained_certificates;
      exact Hphase.
  Qed.

  Lemma mcp_retained_certificate_sigs_safe_from_broadcast
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (sent : list (Validator * McpMessageT Sig)) :
    (forall dst msg,
      In (dst, msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg) ->
    sent = broadcast validators (retained_finalization_message cert) ->
    mcp_retained_certificate_sigs_safe tr t cert.
  Proof.
    intros Hsent ->.
    unfold mcp_retained_certificate_sigs_safe.
    eapply Hsent with (dst := me).
    unfold broadcast.
    apply in_map_iff.
    exists me.
    split.
    {
      reflexivity.
    }
    {
      apply validators_all.
    }
  Qed.

  Lemma mcp_honest_net_handler_preserves_local_retained_certificates_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me src : Validator) (msg : McpMessageT Sig)
      (st st' : McpLocalStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t sent_msg) ->
    mcp_local_retained_certificates_sigs_safe tr t st ->
    mcp_local_retained_certificates_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hmsg Hsent Hretained.
    pose proof
      (mcp_effective_received_message_sigs_safe
         (tr:=tr) (t:=t) (msg:=msg) src Hmsg)
      as Heffective_safe.
    pose proof (effective_received_message_ordinary src msg) as Hordinary.
    unfold mcp_local_retained_certificates_sigs_safe in Hretained |- *.
    unfold honest_net_handler in Hhandler.
    remember
      (erm_message (effective_received_message src msg))
      as effective_msg eqn:Heffective_msg
      in Hhandler, Heffective_safe, Hordinary.
    destruct effective_msg as
      [chunk | vote | s mb | vote | s entries cert | vote | vote
      | s entries cert | s mb cert | replay_src replay_msg].
    all: simpl in Hhandler.
    {
      destruct (valid_chunk_message chunk).
      {
        case_bool_decide;
          inversion Hhandler; subst outputs st' sent; exact Hretained.
      }
      {
        inversion Hhandler; subst outputs st' sent.
        exact Hretained.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (vote_message_slot vote) st)
          as slot_state0.
        remember
          (if vote_seen vote (mss_votes slot_state0)
           then slot_state0
           else record_vote vote slot_state0)
          as slot_state.
        destruct
          (try_fast_metablock
             (vote_message_slot vote) (mss_votes slot_state))
          as [fast_mb |] eqn:Hfast.
        {
          case_bool_decide.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap recover_proposals
                 (mcp_validator_sign_commit_entries
                    validator_private_key sign_commit_entries_with_key)
                 valid_fast_metablock valid_mvba_input
                 try_fallback_metablock
                 me now (vote_message_slot vote) fast_mb slot_state)
              as [[slot_state' phase_outputs] phase_sent].
            inversion Hhandler; subst outputs st' sent.
            exact Hretained.
          }
          {
            destruct
              (slot_phase_step
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 (mcp_validator_sign_entry
                    validator_private_key sign_entry_with_key)
                 (mcp_validator_sign_fallback_entry
                    validator_private_key sign_fallback_entry_with_key)
                 (mcp_validator_sign_fallback_slot
                    validator_private_key sign_fallback_slot_with_key)
                 valid_fast_metablock valid_mvba_input
                 try_fallback_metablock
                 me now (vote_message_slot vote)
                 (put_slot_state
                    (vote_message_slot vote) slot_state st))
              as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
            inversion Hhandler; subst outputs st' sent.
            rewrite
              (mcp_slot_phase_step_preserves_retained_certificates
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st)
                 Hphase).
            exact Hretained.
          }
        }
        {
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               (mcp_validator_sign_entry
                  validator_private_key sign_entry_with_key)
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_fallback_slot
                  validator_private_key sign_fallback_slot_with_key)
               valid_fast_metablock valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst outputs st' sent.
          rewrite
            (mcp_slot_phase_step_preserves_retained_certificates
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               Hphase).
          exact Hretained.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent.
        exact Hretained.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s mb (get_slot_state s st))
          as [[slot_state' phase_outputs] phase_sent].
        inversion Hhandler; subst outputs st' sent.
        exact Hretained.
      }
      {
        inversion Hhandler; subst outputs st' sent.
        exact Hretained.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (commit_vote_slot vote) st)
          as slot_state0.
        remember (record_commit_vote vote slot_state0) as slot_state.
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state))
          as [fast_cert |] eqn:Hcert.
        {
          case_bool_decide.
          {
            remember
              (@RetainedFastCommitCertificate
                 Validator Root Share Sig FastCommitCert
                 (commit_vote_slot vote) (commit_vote_entries vote) fast_cert)
              as retained.
            destruct
              (finalize_retained_certificate
                 validators recover_proposals retained
                 (remember_finalization_certificate retained
                    (put_slot_state (commit_vote_slot vote) slot_state st)))
              as [[final_outputs final_state] final_sent] eqn:Hfinalize.
            inversion Hhandler; subst outputs st' sent.
            rewrite
              (mcp_finalize_retained_certificate_preserves_retained_certificates
                 Hfinalize).
            constructor.
            {
              eapply
                (@mcp_retained_certificate_sigs_safe_from_broadcast
                   tr t me retained final_sent).
              {
                exact Hsent.
              }
              {
                eapply mcp_finalize_retained_certificate_sent.
                exact Hfinalize.
              }
            }
            {
              exact Hretained.
            }
          }
          {
            inversion Hhandler; subst outputs st' sent.
            exact Hretained.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent.
          exact Hretained.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent.
        exact Hretained.
      }
    }
    {
      case_bool_decide.
      {
        remember
          (@RetainedFastCommitCertificate
             Validator Root Share Sig FastCommitCert s entries cert)
          as retained.
        remember
          (remember_finalization_certificate retained st)
          as retained_state.
        destruct (active_participating s st).
        {
          destruct
            (finalize_retained_certificate
               validators recover_proposals retained retained_state)
            as [[final_outputs final_state] final_sent] eqn:Hfinalize.
          inversion Hhandler; subst outputs st' sent.
          rewrite
            (mcp_finalize_retained_certificate_preserves_retained_certificates
               Hfinalize).
          subst retained_state retained.
          constructor.
          {
            exact Heffective_safe.
          }
          {
            exact Hretained.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent.
          subst retained_state retained.
          constructor.
          {
            exact Heffective_safe.
          }
          {
            exact Hretained.
          }
        }
      }
      {
        inversion Hhandler; subst outputs st' sent.
        exact Hretained.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (fallback_vote_slot vote) st)
          as slot_state0.
        remember
          (record_fallback_vote vote slot_state0)
          as slot_state.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             (mcp_validator_sign_entry
                validator_private_key sign_entry_with_key)
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_fallback_slot
                validator_private_key sign_fallback_slot_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst outputs st' sent.
        rewrite
          (mcp_slot_phase_step_preserves_retained_certificates
             me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st)
             Hphase).
        exact Hretained.
      }
      {
        inversion Hhandler; subst outputs st' sent.
        exact Hretained.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (fallback_commit_vote_slot vote) st)
          as slot_state0.
        remember (record_fallback_commit_vote vote slot_state0) as slot_state.
        destruct
          (try_fallback_commit_certificate
             validators
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state))
          as [fallback_cert |] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert).
          {
            remember
              (@RetainedFallbackCommitCertificate
                 Validator Root Share Sig FastCommitCert
                 (fallback_commit_vote_slot vote)
                 (fallback_commit_vote_entries vote) fallback_cert)
              as retained.
            destruct
              (finalize_retained_certificate
                 validators recover_proposals retained
                 (remember_finalization_certificate retained
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[final_outputs final_state] final_sent] eqn:Hfinalize.
            inversion Hhandler; subst outputs st' sent.
            rewrite
              (mcp_finalize_retained_certificate_preserves_retained_certificates
                 Hfinalize).
            constructor.
            {
              eapply
                (@mcp_retained_certificate_sigs_safe_from_broadcast
                   tr t me retained final_sent).
              {
                exact Hsent.
              }
              {
                eapply mcp_finalize_retained_certificate_sent.
                exact Hfinalize.
              }
            }
            {
              exact Hretained.
            }
          }
          {
            inversion Hhandler; subst outputs st' sent.
            exact Hretained.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent.
          exact Hretained.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent.
        exact Hretained.
      }
    }
    {
      case_bool_decide.
      {
        remember
          (@RetainedFallbackCommitCertificate
             Validator Root Share Sig FastCommitCert s entries cert)
          as retained.
        remember
          (remember_finalization_certificate retained st)
          as retained_state.
        destruct (active_participating s st).
        {
          destruct
            (finalize_retained_certificate
               validators recover_proposals retained retained_state)
            as [[final_outputs final_state] final_sent] eqn:Hfinalize.
          inversion Hhandler; subst outputs st' sent.
          rewrite
            (mcp_finalize_retained_certificate_preserves_retained_certificates
               Hfinalize).
          subst retained_state retained.
          constructor.
          {
            exact Heffective_safe.
          }
          {
            exact Hretained.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent.
          subst retained_state retained.
          constructor.
          {
            exact Heffective_safe.
          }
          {
            exact Hretained.
          }
        }
      }
      {
        inversion Hhandler; subst outputs st' sent.
        exact Hretained.
      }
    }
    {
      inversion Hhandler; subst outputs st' sent.
      exact Hretained.
    }
    {
      simpl in Hordinary.
      contradiction.
    }
  Qed.

  Lemma mcp_honest_net_handler_preserves_local_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me src : Validator) (msg : McpMessageT Sig)
      (st st' : McpLocalStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    mcp_local_buffered_messages_sigs_safe tr t st ->
    mcp_local_buffered_messages_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hmsg Hlocal.
    pose proof
      (mcp_effective_received_message_sigs_safe
         (tr:=tr) (t:=t) (msg:=msg) src Hmsg)
      as Heffective_safe.
    pose proof (effective_received_message_ordinary src msg) as Hordinary.
    unfold honest_net_handler in Hhandler.
    remember
      (erm_message (effective_received_message src msg))
      as effective_msg eqn:Heffective_msg
      in Hhandler, Heffective_safe, Hordinary.
    destruct effective_msg as
      [chunk | vote | s mb | vote | s entries cert | vote | vote
      | s entries cert | s mb cert | replay_src replay_msg].
    all: simpl in Hhandler.
    {
      destruct (valid_chunk_message chunk).
      {
        case_bool_decide.
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          eapply mcp_put_slot_state_preserves_local_buffered_messages_sigs_safe.
          {
            exact Hlocal.
          }
          {
            apply mcp_record_chunk_preserves_slot_buffered_messages_sigs_safe.
            exact (Hlocal
              (chunk_header_slot (chunk_message_header chunk))).
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hlocal.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (vote_message_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember
          (if vote_seen vote (mss_votes slot_state0)
           then slot_state0
           else record_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe :
            mcp_slot_buffered_messages_sigs_safe tr t slot_state).
        {
          subst slot_state.
          destruct (vote_seen vote (mss_votes slot_state0)).
          {
            subst slot_state0.
            exact (Hlocal (vote_message_slot vote)).
          }
          {
            apply mcp_record_vote_preserves_slot_buffered_messages_sigs_safe.
            subst slot_state0.
            exact (Hlocal (vote_message_slot vote)).
          }
        }
        destruct
          (try_fast_metablock
             (vote_message_slot vote) (mss_votes slot_state))
          as [fast_mb|] eqn:Hfast.
        {
          case_bool_decide.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap recover_proposals
                 (mcp_validator_sign_commit_entries
                    validator_private_key sign_commit_entries_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now (vote_message_slot vote) fast_mb slot_state)
              as [[slot_state' phase_outputs] phase_sent] eqn:Hprocess.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply
              mcp_put_slot_state_preserves_local_buffered_messages_sigs_safe.
            {
              exact Hlocal.
            }
            eapply
              mcp_process_fast_metablock_and_due_mvba_preserves_buffered_messages_sigs_safe.
            {
              exact Hprocess.
            }
            exact Hslot_safe.
          }
          {
            destruct
              (slot_phase_step
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 (mcp_validator_sign_entry
                    validator_private_key sign_entry_with_key)
                 (mcp_validator_sign_fallback_entry
                    validator_private_key sign_fallback_entry_with_key)
                 (mcp_validator_sign_fallback_slot
                    validator_private_key sign_fallback_slot_with_key)
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st))
              as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply
              mcp_slot_phase_step_preserves_local_buffered_messages_sigs_safe.
            {
              exact Hphase.
            }
            eapply
              mcp_put_slot_state_preserves_local_buffered_messages_sigs_safe.
            {
              exact Hlocal.
            }
            exact Hslot_safe.
          }
        }
        {
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               (mcp_validator_sign_entry
                  validator_private_key sign_entry_with_key)
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_fallback_slot
                  validator_private_key sign_fallback_slot_with_key)
               valid_fast_metablock valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          eapply
            mcp_slot_phase_step_preserves_local_buffered_messages_sigs_safe.
          {
            exact Hphase.
          }
          eapply mcp_put_slot_state_preserves_local_buffered_messages_sigs_safe.
          {
            exact Hlocal.
          }
          exact Hslot_safe.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply
          mcp_buffer_message_for_slot_preserves_local_buffered_messages_sigs_safe.
        {
          apply mcp_buffered_message_sigs_safe_from_payload.
          exact Heffective_safe.
        }
        {
          exact Hlocal.
        }
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now s mb (get_slot_state s st))
          as [[slot_state' phase_outputs] phase_sent] eqn:Hprocess.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply mcp_put_slot_state_preserves_local_buffered_messages_sigs_safe.
        {
          exact Hlocal.
        }
        eapply
          mcp_process_fast_metablock_and_due_mvba_preserves_buffered_messages_sigs_safe.
        {
          exact Hprocess.
        }
        exact (Hlocal s).
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply
          mcp_buffer_message_for_slot_preserves_local_buffered_messages_sigs_safe.
        {
          apply mcp_buffered_message_sigs_safe_from_payload.
          exact Heffective_safe.
        }
        {
          exact Hlocal.
        }
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (commit_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_commit_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe :
            mcp_slot_buffered_messages_sigs_safe tr t slot_state).
        {
          subst slot_state slot_state0.
          apply mcp_record_commit_vote_preserves_slot_buffered_messages_sigs_safe.
          exact (Hlocal (commit_vote_slot vote)).
        }
        assert
          (Hlocal_safe :
            mcp_local_buffered_messages_sigs_safe tr t
              (put_slot_state (commit_vote_slot vote) slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_buffered_messages_sigs_safe.
          {
            exact Hlocal.
          }
          {
            exact Hslot_safe.
          }
        }
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state))
          as [fast_cert|] eqn:Hcert.
        {
          case_bool_decide.
          {
            remember
              (@RetainedFastCommitCertificate
                 Validator Root Share Sig FastCommitCert
                 (commit_vote_slot vote) (commit_vote_entries vote) fast_cert)
              as retained.
            destruct
              (finalize_retained_certificate
                 validators recover_proposals retained
                 (remember_finalization_certificate retained
                    (put_slot_state (commit_vote_slot vote) slot_state st)))
              as [[final_outputs final_state] final_sent] eqn:Hfinalize.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply
              mcp_finalize_retained_certificate_preserves_local_buffered_messages_sigs_safe.
            {
              exact Hfinalize.
            }
            apply
              mcp_remember_finalization_certificate_preserves_local_buffered_messages_sigs_safe.
            exact Hlocal_safe.
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            exact Hlocal_safe.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hlocal_safe.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply
          mcp_buffer_message_for_slot_preserves_local_buffered_messages_sigs_safe.
        {
          apply mcp_buffered_message_sigs_safe_from_payload.
          exact Heffective_safe.
        }
        {
          exact Hlocal.
        }
      }
    }
    {
      case_bool_decide.
      {
        remember
          (@RetainedFastCommitCertificate
             Validator Root Share Sig FastCommitCert s entries cert)
          as retained.
        remember
          (remember_finalization_certificate retained st)
          as retained_state eqn:Hretained_state.
        assert
          (Hretained_safe :
            mcp_local_buffered_messages_sigs_safe tr t retained_state).
        {
          subst retained_state.
          apply
            mcp_remember_finalization_certificate_preserves_local_buffered_messages_sigs_safe.
          exact Hlocal.
        }
        destruct (active_participating s st).
        {
          destruct
            (finalize_retained_certificate
               validators recover_proposals retained retained_state)
            as [[final_outputs final_state] final_sent] eqn:Hfinalize.
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          eapply
            mcp_finalize_retained_certificate_preserves_local_buffered_messages_sigs_safe.
          {
            exact Hfinalize.
          }
          exact Hretained_safe.
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hretained_safe.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (fallback_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember
          (record_fallback_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe :
            mcp_slot_buffered_messages_sigs_safe tr t slot_state).
        {
          subst slot_state slot_state0.
          apply
            mcp_record_fallback_vote_preserves_slot_buffered_messages_sigs_safe.
          exact (Hlocal (fallback_vote_slot vote)).
        }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             (mcp_validator_sign_entry
                validator_private_key sign_entry_with_key)
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_fallback_slot
                validator_private_key sign_fallback_slot_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply mcp_slot_phase_step_preserves_local_buffered_messages_sigs_safe.
        {
          exact Hphase.
        }
        eapply mcp_put_slot_state_preserves_local_buffered_messages_sigs_safe.
        {
          exact Hlocal.
        }
        exact Hslot_safe.
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply
          mcp_buffer_message_for_slot_preserves_local_buffered_messages_sigs_safe.
        {
          apply mcp_buffered_message_sigs_safe_from_payload.
          exact Heffective_safe.
        }
        {
          exact Hlocal.
        }
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (fallback_commit_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_fallback_commit_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe :
            mcp_slot_buffered_messages_sigs_safe tr t slot_state).
        {
          subst slot_state slot_state0.
          apply
            mcp_record_fallback_commit_vote_preserves_slot_buffered_messages_sigs_safe.
          exact (Hlocal (fallback_commit_vote_slot vote)).
        }
        assert
          (Hlocal_safe :
            mcp_local_buffered_messages_sigs_safe tr t
              (put_slot_state (fallback_commit_vote_slot vote) slot_state st)).
        {
          eapply mcp_put_slot_state_preserves_local_buffered_messages_sigs_safe.
          {
            exact Hlocal.
          }
          {
            exact Hslot_safe.
          }
        }
        destruct
          (try_fallback_commit_certificate
             validators
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_commit_entries
                validator_private_key sign_commit_entries_with_key)
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state))
          as [fallback_cert|] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert).
          {
            remember
              (@RetainedFallbackCommitCertificate
                 Validator Root Share Sig FastCommitCert
                 (fallback_commit_vote_slot vote)
                 (fallback_commit_vote_entries vote) fallback_cert)
              as retained.
            destruct
              (finalize_retained_certificate
                 validators recover_proposals retained
                 (remember_finalization_certificate retained
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[final_outputs final_state] final_sent] eqn:Hfinalize.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply
              mcp_finalize_retained_certificate_preserves_local_buffered_messages_sigs_safe.
            {
              exact Hfinalize.
            }
            apply
              mcp_remember_finalization_certificate_preserves_local_buffered_messages_sigs_safe.
            exact Hlocal_safe.
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            exact Hlocal_safe.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hlocal_safe.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply
          mcp_buffer_message_for_slot_preserves_local_buffered_messages_sigs_safe.
        {
          apply mcp_buffered_message_sigs_safe_from_payload.
          exact Heffective_safe.
        }
        {
          exact Hlocal.
        }
      }
    }
    {
      case_bool_decide.
      {
        remember
          (@RetainedFallbackCommitCertificate
             Validator Root Share Sig FastCommitCert s entries cert)
          as retained.
        remember
          (remember_finalization_certificate retained st)
          as retained_state eqn:Hretained_state.
        assert
          (Hretained_safe :
            mcp_local_buffered_messages_sigs_safe tr t retained_state).
        {
          subst retained_state.
          apply
            mcp_remember_finalization_certificate_preserves_local_buffered_messages_sigs_safe.
          exact Hlocal.
        }
        destruct (active_participating s st).
        {
          destruct
            (finalize_retained_certificate
               validators recover_proposals retained retained_state)
            as [[final_outputs final_state] final_sent] eqn:Hfinalize.
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          eapply
            mcp_finalize_retained_certificate_preserves_local_buffered_messages_sigs_safe.
          {
            exact Hfinalize.
          }
          exact Hretained_safe.
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hretained_safe.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
    {
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      exact Hlocal.
    }
    {
      simpl in Hordinary.
      contradiction.
    }
  Qed.

  Lemma mcp_honest_input_handler_preserves_local_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (inp : McpInputT Sig)
      (st st' : McpLocalStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    honest_input_handler
      validators decrypt_share recover_proposals
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_commit_entries
         validator_private_key sign_commit_entries_with_key)
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    mcp_local_buffered_messages_sigs_safe tr t st ->
    mcp_local_buffered_messages_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | s | s mb cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)).
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        unfold add_pending_proposal, set_pending_proposals.
        destruct
          (pending_proposal_seen proposal (mls_pending_proposals st));
          exact Hlocal.
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hlocal.
      }
    }
    {
      destruct (slot_opened s st || slot_resolved s st).
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hlocal.
      }
      {
        remember (open_slot_and_skip_lower s st)
          as opened_state eqn:Hopened_state.
        assert
          (Hopened_safe :
            mcp_local_buffered_messages_sigs_safe tr t opened_state).
        {
          subst opened_state.
          apply
            mcp_open_slot_and_skip_lower_preserves_local_buffered_messages_sigs_safe.
          exact Hlocal.
        }
        destruct
          (finalization_certificate_for
             s (mls_finalization_certificates opened_state))
          as [retained|] eqn:Hretained.
        {
          destruct
            (retained_finalization_certificate_valid
               validators
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_fast_commit_certificate retained).
          {
            destruct
              (finalize_retained_certificate
                 validators recover_proposals retained opened_state)
              as [[final_outputs final_state] final_sent] eqn:Hfinalize.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply
              mcp_finalize_retained_certificate_preserves_local_buffered_messages_sigs_safe.
            {
              exact Hfinalize.
            }
            exact Hopened_safe.
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            exact Hopened_safe.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hopened_safe.
        }
      }
    }
    {
      case_bool_decide;
        inversion Hhandler; subst outputs st' sent; clear Hhandler;
        exact Hlocal.
    }
  Qed.

  Lemma mcp_honest_startup_handler_preserves_local_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (st st' : McpLocalStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    honest_startup_handler me st = (outputs, st', sent, timer_commands) ->
    mcp_local_buffered_messages_sigs_safe tr t st ->
    mcp_local_buffered_messages_sigs_safe tr t st'.
  Proof.
    unfold honest_startup_handler.
    intros Hhandler Hlocal.
    inversion Hhandler; subst outputs st' sent timer_commands.
    exact Hlocal.
  Qed.

  Lemma mcp_honest_timer_handler_preserves_local_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT Sig)
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      now me tm st = (outputs, st', sent, timer_commands) ->
    mcp_local_buffered_messages_sigs_safe tr t st ->
    mcp_local_buffered_messages_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s | s | s | s].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_slot_start_proposals
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof
           (mcp_validator_sign_proposal_root
              validator_private_key sign_proposal_root_with_key)
           me now s st (mls_pending_proposals st))
        as [remaining sent_proposals].
      inversion Hhandler; subst outputs st' sent timer_commands; clear Hhandler.
      unfold set_pending_proposals.
      exact Hlocal.
    }
    all:
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry
              validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s st)
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst outputs st' sent timer_commands; clear Hhandler;
      eapply mcp_slot_phase_step_preserves_local_buffered_messages_sigs_safe;
      [ exact Hphase | exact Hlocal ].
  Qed.

  Lemma mcp_parametric_deliver_step_preserves_network_state_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (p : @timed_packet McpParametricTimedParamsT)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT)) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventDeliver McpParametricTimedParamsT
        p outputs new_packets ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t (tp_body p) ->
    In ev tr ->
    te_time ev <= t ->
    mcp_parametric_network_state_shape_consistent net ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net ->
    mcp_parametric_network_state_sigs_safe tr t net ->
    mcp_parametric_network_state_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hkind Hmsg_safe Hev Hle Hshape Hchunks Hnet.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs0 d sent
        new_packets0 next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs0 d sent timer_commands
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h outputs0 d sent timer_commands
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    destruct (tn_state net0 (tp_dst p))
      as [honest_state | byz_state] eqn:Hstate.
    {
      cbn in Hhandler.
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           (mcp_validator_sign_commit_entries
              validator_private_key sign_commit_entries_with_key)
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input
           try_fast_metablock try_fast_commit_certificate try_fallback_metablock
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p)
           honest_state)
        as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      unfold mcp_parametric_network_state_sigs_safe.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_sigs_safe
           tr t (tn_state net0) (tp_dst p)
           (McpHonestState st_after) _ _ v).
      {
        intro v0.
        exact (Hnet v0).
      }
      {
        cbn.
        eapply mcp_honest_net_handler_preserves_local_votes_sigs_safe.
        {
          exact Hhonest_handler.
        }
        {
          exact Hmsg_safe.
        }
        {
          intros s st_for_vote dst Hchunks_for_vote Hin_sent.
          destruct
            (@tag_packets_from_out McpParametricTimedParamsT
               event_time (tn_next_id net0) (tp_dst p)
               sent new_packets next_id'
               dst
               (MMsgVote
                  (vote_message_for decrypt_share
                     (mcp_validator_sign_entry
                        validator_private_key sign_entry_with_key)
                     (tp_dst p) s (get_slot_state s st_for_vote)))
               Htag Hin_sent)
            as [p_sent [Hp_sent [Hsrc [Hdst [Hbody Hsent_at]]]]].
          pose proof
            (@tag_packets_from_sender McpParametricTimedParamsT
               event_time (tn_next_id net0) (tp_dst p)
               sent new_packets next_id' p_sent Htag Hp_sent)
            as Hsender.
          eapply mcp_vote_message_for_sigs_safe_from_self_packet_by_time.
          {
            exact Henv.
          }
          {
            exact Hle.
          }
          {
            exact Hev.
          }
          {
            simpl.
            exact Hp_sent.
          }
          {
            exact Hsender.
          }
          {
            exact Hsrc.
          }
          {
            exact Hbody.
          }
          {
            exact Hsent_at.
          }
          {
            specialize (Hshape (tp_dst p)).
            unfold mcp_parametric_network_state_shape_consistent in Hshape.
            rewrite Hstate in Hshape.
            exact Hshape.
          }
          {
            apply Hchunks_for_vote.
          }
        }
        {
          specialize (Hchunks (tp_dst p)).
          unfold mcp_parametric_node_state_chunks_sigs_safe in Hchunks.
          rewrite Hstate in Hchunks.
          exact Hchunks.
        }
        {
          specialize (Hnet (tp_dst p)).
          unfold mcp_parametric_node_state_sigs_safe in Hnet.
          rewrite Hstate in Hnet.
          exact Hnet.
        }
      }
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_net_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_net_handler
           (tp_dst p) (tp_src p) (tp_body p)
           byz_state)
        as [[outputs_b st_after] sent_b] eqn:Hbyz_handler.
      inversion Hhandler; subst; clear Hhandler.
      unfold mcp_parametric_network_state_sigs_safe.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_sigs_safe
           tr t (tn_state net0) (tp_dst p)
           (McpByzantineState st_after) _ _ v).
      {
        intro v0.
        exact (Hnet v0).
      }
      {
        cbn.
        assert
          (@ByzantineStateSafe
             PrivateKey Sig
             mcp_byzantine_initial_key
             (mcp_signature_vote_provenance_by_time tr t)
             st_after /\
           @SentMessagesSigsSafe
             Validator Root Chunk MerkleProof Share FastCommitCert
             MvbaCert Sig
             (mcp_signature_vote_provenance_by_time tr t)
             sent) as Hpres.
        {
          eapply mcp_parametric_byzantine_net_handler_preserves_sigs_safe.
          {
            intros key slot root Hkey.
            eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key entry Hkey.
            eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key entry Hkey.
            eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key slot Hkey.
            eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key slot entries Hkey.
            eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            exact Henv.
          }
          {
            exact Hmsg_safe.
          }
          {
            specialize (Hnet (tp_dst p)).
            unfold mcp_parametric_node_state_sigs_safe in Hnet.
            rewrite Hstate in Hnet.
            exact Hnet.
          }
          {
            exact Hbyz_handler.
          }
        }
        destruct Hpres as [Hst_after _Hsent_safe].
        exact Hst_after.
      }
    }
  Qed.

  Lemma mcp_parametric_deliver_step_preserves_network_state_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (p : @timed_packet McpParametricTimedParamsT)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT)) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventDeliver McpParametricTimedParamsT
        p outputs new_packets ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t (tp_body p) ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hkind Hmsg_safe Hnet.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs0 d sent
        new_packets0 next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs0 d sent timer_commands
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h outputs0 d sent timer_commands
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    destruct (tn_state net0 (tp_dst p))
      as [honest_state | byz_state] eqn:Hstate.
    {
      cbn in Hhandler.
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           (mcp_validator_sign_commit_entries
              validator_private_key sign_commit_entries_with_key)
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input
           try_fast_metablock try_fast_commit_certificate try_fallback_metablock
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p)
           honest_state)
        as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      unfold mcp_parametric_network_state_chunks_sigs_safe.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_chunks_sigs_safe
           tr t (tn_state net0) (tp_dst p)
           (McpHonestState st_after) _ _ v).
      {
        intro v0.
        exact (Hnet v0).
      }
      {
        cbn.
        eapply mcp_honest_net_handler_preserves_local_chunks_sigs_safe.
        {
          exact Hhonest_handler.
        }
        {
          exact Hmsg_safe.
        }
        {
          specialize (Hnet (tp_dst p)).
          unfold mcp_parametric_node_state_chunks_sigs_safe in Hnet.
          rewrite Hstate in Hnet.
          exact Hnet.
        }
      }
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_net_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_net_handler
           (tp_dst p) (tp_src p) (tp_body p)
           byz_state)
        as [[outputs_b st_after] sent_b] eqn:Hbyz_handler.
      inversion Hhandler; subst; clear Hhandler.
      unfold mcp_parametric_network_state_chunks_sigs_safe.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_chunks_sigs_safe
           tr t (tn_state net0) (tp_dst p)
           (McpByzantineState st_after) _ _ v).
      {
        intro v0.
        exact (Hnet v0).
      }
      {
        cbn.
        assert
          (@ByzantineStateSafe
             PrivateKey Sig
             mcp_byzantine_initial_key
             (mcp_signature_vote_provenance_by_time tr t)
             st_after /\
           @SentMessagesSigsSafe
             Validator Root Chunk MerkleProof Share FastCommitCert
             MvbaCert Sig
             (mcp_signature_vote_provenance_by_time tr t)
             sent) as Hpres.
        {
          eapply mcp_parametric_byzantine_net_handler_preserves_sigs_safe.
          {
            intros key slot root Hkey.
            eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key entry Hkey.
            eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key entry Hkey.
            eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key slot Hkey.
            eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key slot entries Hkey.
            eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            exact Henv.
          }
          {
            exact Hmsg_safe.
          }
          {
            specialize (Hnet (tp_dst p)).
            unfold mcp_parametric_node_state_chunks_sigs_safe in Hnet.
            rewrite Hstate in Hnet.
            exact Hnet.
          }
          {
            exact Hbyz_handler.
          }
        }
        destruct Hpres as [Hst_after _Hsent_safe].
        exact Hst_after.
      }
    }
  Qed.

  Lemma mcp_parametric_deliver_step_preserves_network_state_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (p : @timed_packet McpParametricTimedParamsT)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT)) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventDeliver McpParametricTimedParamsT
        p outputs new_packets ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t (tp_body p) ->
    mcp_parametric_network_state_shape_consistent net ->
    (forall (st_for_vote : McpLocalStateT Sig) s slot_state1 sent_vote
        proposer root proposer_sig,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        (tp_dst p) (local_clock (tp_dst p) (te_time ev)) s
        (get_slot_state s st_for_vote) =
      (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        (tp_dst p) s proposer
        (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    mcp_parametric_network_state_sigs_safe tr t net ->
    mcp_parametric_network_state_evidence_sigs_safe tr t net ->
    mcp_parametric_network_state_evidence_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hkind Hmsg_safe Hshape Hdecoded_safe
      Hstate_safe Hevidence_safe.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs0 d sent
        new_packets0 next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs0 d sent timer_commands
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h outputs0 d sent timer_commands
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    destruct (tn_state net0 (tp_dst p))
      as [honest_state | byz_state] eqn:Hstate.
    {
      cbn in Hhandler.
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           (mcp_validator_sign_commit_entries
              validator_private_key sign_commit_entries_with_key)
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input
           try_fast_metablock try_fast_commit_certificate try_fallback_metablock
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p)
           honest_state)
        as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      unfold mcp_parametric_network_state_evidence_sigs_safe.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_evidence_sigs_safe
           tr t (tn_state net0) (tp_dst p)
           (McpHonestState st_after) _ _ v).
      {
        intro v0.
        exact (Hevidence_safe v0).
      }
      {
        cbn.
        eapply mcp_honest_net_handler_preserves_local_evidence_sigs_safe.
        {
          exact Henv.
        }
        {
          specialize (Hshape (tp_dst p)).
          unfold mcp_parametric_network_state_shape_consistent in Hshape.
          rewrite Hstate in Hshape.
          exact Hshape.
        }
        {
          exact Hhonest_handler.
        }
        {
          exact Hmsg_safe.
        }
        {
          specialize (Hstate_safe (tp_dst p)).
          unfold mcp_parametric_node_state_sigs_safe in Hstate_safe.
          rewrite Hstate in Hstate_safe.
          exact Hstate_safe.
        }
        {
          specialize (Hevidence_safe (tp_dst p)).
          unfold mcp_parametric_node_state_evidence_sigs_safe in
            Hevidence_safe.
          rewrite Hstate in Hevidence_safe.
          exact Hevidence_safe.
        }
        {
          intros st_for_vote s slot_state1 sent_vote proposer root
            proposer_sig Hvote Hin_proposer Hdecoded.
          eapply Hdecoded_safe.
          {
            exact Hvote.
          }
          {
            exact Hin_proposer.
          }
          {
            exact Hdecoded.
          }
        }
      }
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_net_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_net_handler
           (tp_dst p) (tp_src p) (tp_body p)
           byz_state)
        as [[outputs_b st_after] sent_b] eqn:Hbyz_handler.
      inversion Hhandler; subst; clear Hhandler.
      unfold mcp_parametric_network_state_evidence_sigs_safe.
      intro v.
      autorewrite with timed_network_state.
      refine
        (mcp_update_node_state_preserves_node_state_evidence_sigs_safe
           tr t (tn_state net0) (tp_dst p)
           (McpByzantineState st_after) _ _ v).
      {
        intro v0.
        exact (Hevidence_safe v0).
      }
      {
        cbn.
        assert
          (@ByzantineStateSafe
             PrivateKey Sig
             mcp_byzantine_initial_key
             (mcp_signature_vote_provenance_by_time tr t)
             st_after /\
           @SentMessagesSigsSafe
             Validator Root Chunk MerkleProof Share FastCommitCert
             MvbaCert Sig
             (mcp_signature_vote_provenance_by_time tr t)
             sent) as Hpres.
        {
          eapply mcp_parametric_byzantine_net_handler_preserves_sigs_safe.
          {
            intros key slot root Hkey.
            eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key entry Hkey.
            eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key entry Hkey.
            eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key slot Hkey.
            eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key slot entries Hkey.
            eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            exact Henv.
          }
          {
            exact Hmsg_safe.
          }
          {
            specialize (Hevidence_safe (tp_dst p)).
            unfold mcp_parametric_node_state_evidence_sigs_safe in
              Hevidence_safe.
            rewrite Hstate in Hevidence_safe.
            exact Hevidence_safe.
          }
          {
            exact Hbyz_handler.
          }
        }
        destruct Hpres as [Hst_after _Hsent_safe].
        exact Hst_after.
      }
    }
  Qed.

  Lemma mcp_slot_start_timer_step_preserves_local_votes_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    slot_start_timer_step
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      me now s st = (outs, st', sent, timer_commands) ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold slot_start_timer_step in Hhandler.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof
         (mcp_validator_sign_proposal_root
            validator_private_key sign_proposal_root_with_key)
         me now s st (mls_pending_proposals st))
      as [remaining sent_proposals] eqn:Hpartition.
    inversion Hhandler; subst outs st' sent timer_commands; clear Hhandler.
    intros target.
    unfold mcp_local_votes_sigs_safe_for_vote_provenance_by_time in Hlocal.
    unfold get_slot_state, set_pending_proposals.
    simpl.
    apply Hlocal.
  Qed.

  Lemma mcp_slot_phase_step_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_phase_step
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      MvbaCert _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    mcp_vote_message_vote_provenance_by_time
      tr t
      (vote_message_for decrypt_share
         (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
         me s (get_slot_state s st)) ->
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time tr t st'.
  Proof.
    intros Hstep Hvote Hlocal.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (@slot_vote_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
           validators decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote_step.
      destruct
        (@slot_fallback_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback_step.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba_step.
      inversion Hstep; subst; clear Hstep.
      eapply mcp_put_slot_state_preserves_local_votes_vote_provenance_by_time.
      {
        exact Hlocal.
      }
      {
        eapply mcp_slot_mvba_phase_step_preserves_slot_votes_vote_provenance_by_time.
        {
          exact Hmvba_step.
        }
        {
          eapply mcp_slot_fallback_phase_step_preserves_slot_votes_vote_provenance_by_time.
          {
            exact Hfallback_step.
          }
          {
            eapply mcp_slot_vote_phase_step_preserves_slot_votes_vote_provenance_by_time.
            {
              exact Hvote_step.
            }
            {
              exact Hvote.
            }
            {
              apply Hlocal.
            }
          }
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hlocal.
    }
  Qed.

  Lemma mcp_slot_phase_step_preserves_local_votes_vote_provenance_by_time_from_sent
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    @slot_phase_step
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      MvbaCert _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    (forall dst,
      In
        (dst,
         MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s (get_slot_state s st)))
        sent ->
      mcp_vote_message_vote_provenance_by_time
        tr t
        (vote_message_for decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me s (get_slot_state s st))) ->
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time tr t st'.
  Proof.
    intros Hstep Hsent Hlocal.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (@slot_vote_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
           validators decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote_step.
      destruct
        (@slot_fallback_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback_step.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba] eqn:Hmvba_step.
      inversion Hstep; subst; clear Hstep.
      eapply mcp_put_slot_state_preserves_local_votes_vote_provenance_by_time.
      {
        exact Hlocal.
      }
      {
        eapply mcp_slot_mvba_phase_step_preserves_slot_votes_vote_provenance_by_time.
        {
          exact Hmvba_step.
        }
        {
          eapply mcp_slot_fallback_phase_step_preserves_slot_votes_vote_provenance_by_time.
          {
            exact Hfallback_step.
          }
          {
            eapply
              mcp_slot_vote_phase_step_preserves_slot_votes_vote_provenance_by_time_from_sent.
            {
              exact Hvote_step.
            }
            {
              intros dst Hin_sent_vote.
              eapply Hsent.
              apply in_or_app.
              left.
              exact Hin_sent_vote.
            }
            {
              apply Hlocal.
            }
          }
        }
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hlocal.
    }
  Qed.

  Lemma mcp_honest_timer_handler_preserves_local_votes_vote_provenance_by_time
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    (forall (s : SlotT) dst,
      In
        (dst,
         MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
              me s (get_slot_state s st)))
        sent ->
      mcp_vote_message_vote_provenance_by_time
        tr t
        (vote_message_for decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me s (get_slot_state s st))) ->
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      now me tm st = (outs, st', sent, timer_commands) ->
    mcp_local_votes_vote_provenance_by_time tr t st ->
    mcp_local_votes_vote_provenance_by_time tr t st'.
  Proof.
    intros Hsent_vote Hhandler Hlocal.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s_start | s_vote | s_fallback | s_mvba].
    {
      eapply mcp_slot_start_timer_step_preserves_local_votes_vote_provenance_by_time.
      {
        exact Hhandler.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_vote st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_preserves_local_votes_vote_provenance_by_time_from_sent.
      {
        exact Hphase.
      }
      {
        intros dst Hin_sent.
        eapply Hsent_vote.
        exact Hin_sent.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_fallback st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_preserves_local_votes_vote_provenance_by_time_from_sent.
      {
        exact Hphase.
      }
      {
        intros dst Hin_sent.
        eapply Hsent_vote.
        exact Hin_sent.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_mvba st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_preserves_local_votes_vote_provenance_by_time_from_sent.
      {
        exact Hphase.
      }
      {
        intros dst Hin_sent.
        eapply Hsent_vote.
        exact Hin_sent.
      }
      {
        exact Hlocal.
      }
    }
  Qed.

  Lemma mcp_honest_timer_handler_preserves_local_votes_sigs_safe_from_sent
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    (forall s dst,
      In
        (dst,
         MMsgVote
           (vote_message_for decrypt_share
              (mcp_validator_sign_entry
                 validator_private_key sign_entry_with_key)
              me s (get_slot_state s st)))
        sent ->
      mcp_vote_sigs_safe_for_vote_provenance_by_time
        tr t
        (vote_message_for decrypt_share
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           me s (get_slot_state s st))) ->
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      now me tm st = (outs, st', sent, timer_commands) ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_votes_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hsent Hhandler Hlocal.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s_start | s_vote | s_fallback | s_mvba].
    {
      eapply mcp_slot_start_timer_step_preserves_local_votes_sigs_safe.
      {
        exact Hhandler.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_vote st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_preserves_local_votes_sigs_safe_from_sent.
      {
        exact Hphase.
      }
      {
        intros dst Hin.
        eapply Hsent.
        exact Hin.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_fallback st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_preserves_local_votes_sigs_safe_from_sent.
      {
        exact Hphase.
      }
      {
        intros dst Hin.
        eapply Hsent.
        exact Hin.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_mvba st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_preserves_local_votes_sigs_safe_from_sent.
      {
        exact Hphase.
      }
      {
        intros dst Hin.
        eapply Hsent.
        exact Hin.
      }
      {
        exact Hlocal.
      }
    }
  Qed.

  Lemma mcp_honest_timer_handler_preserves_local_chunks_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT Sig)
      (outs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      (mcp_validator_sign_proposal_root
         validator_private_key sign_proposal_root_with_key)
      (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
      (mcp_validator_sign_fallback_entry
         validator_private_key sign_fallback_entry_with_key)
      (mcp_validator_sign_fallback_slot
         validator_private_key sign_fallback_slot_with_key)
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      now me tm st = (outs, st', sent, timer_commands) ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st ->
    mcp_local_chunks_sigs_safe_for_vote_provenance_by_time tr t st'.
  Proof.
    intros Hhandler Hlocal.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s_start | s_vote | s_fallback | s_mvba].
    {
      eapply mcp_slot_start_timer_step_preserves_local_chunks_sigs_safe.
      {
        exact Hhandler.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_vote st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_preserves_local_chunks_sigs_safe.
      {
        exact Hphase.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_fallback st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_preserves_local_chunks_sigs_safe.
      {
        exact Hphase.
      }
      {
        exact Hlocal.
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s_mvba st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase.
      inversion Hhandler; subst outs st' sent timer_commands;
        clear Hhandler.
      eapply mcp_slot_phase_step_preserves_local_chunks_sigs_safe.
      {
        exact Hphase.
      }
      {
        exact Hlocal.
      }
    }
  Qed.

  Lemma mcp_parametric_timer_handler_preserves_node_state_chunks_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (tm : McpTimerT)
      (st d : @McpNodeState
                Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                (McpByzantineData PrivateKey Sig))
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @handle_timer McpParametricTimedParamsT
      now me tm st = (outputs, d, sent, timer_commands) ->
    mcp_parametric_node_state_chunks_sigs_safe tr t st ->
    mcp_parametric_node_state_chunks_sigs_safe tr t d.
  Proof.
    intros Henv Hhandler Hstate_safe.
    destruct st as [honest_state | byz_state].
    {
      cbn in Hhandler.
      destruct
        (@honest_timer_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_proposal_root
              validator_private_key sign_proposal_root_with_key)
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me tm honest_state)
        as [[[outputs_h st_after] sent_h] timer_commands_h]
        eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      cbn.
      eapply mcp_honest_timer_handler_preserves_local_chunks_sigs_safe.
      {
        exact Hhonest_handler.
      }
      {
        exact Hstate_safe.
      }
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_timer_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_timer_handler me tm byz_state)
        as [[[outputs_b st_after] sent_b] timer_commands_b]
        eqn:Hbyz_handler.
      inversion Hhandler; subst; clear Hhandler.
      cbn.
      assert
        (@ByzantineStateSafe
           PrivateKey Sig
           mcp_byzantine_initial_key
           (mcp_signature_vote_provenance_by_time tr t)
           st_after /\
         @SentMessagesSigsSafe
           Validator Root Chunk MerkleProof Share FastCommitCert
           MvbaCert Sig
           (mcp_signature_vote_provenance_by_time tr t)
           sent) as Hpres.
      {
        eapply mcp_parametric_byzantine_timer_handler_preserves_sigs_safe.
        {
          intros key slot root Hkey.
          eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key entry Hkey.
          eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key entry Hkey.
          eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key slot Hkey.
          eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key slot entries Hkey.
          eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          exact Henv.
        }
        {
          exact Hstate_safe.
        }
        {
          exact Hbyz_handler.
        }
      }
      destruct Hpres as [Hst_after _Hsent_safe].
      exact Hst_after.
    }
  Qed.

  Lemma mcp_parametric_timer_handler_preserves_node_state_evidence_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (tm : McpTimerT)
      (st d : @McpNodeState
                Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                (McpByzantineData PrivateKey Sig))
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    (match st with
     | McpHonestState _ => @honest_node Validator node_is_honest me
     | McpByzantineState _ => True
     end) ->
    (forall honest_state s slot_state1 sent_vote proposer root proposer_sig,
      st = McpHonestState honest_state ->
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        me now s (get_slot_state s honest_state) = (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        me s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    @handle_timer McpParametricTimedParamsT
      now me tm st = (outputs, d, sent, timer_commands) ->
    mcp_parametric_node_state_evidence_sigs_safe tr t st ->
    mcp_parametric_node_state_evidence_sigs_safe tr t d.
  Proof.
    intros Henv Hhonest_case Hdecoded_safe Hhandler Hstate_safe.
    destruct st as [honest_state | byz_state].
    {
      cbn in Hhandler.
      destruct
        (@honest_timer_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_proposal_root
              validator_private_key sign_proposal_root_with_key)
           (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me tm honest_state)
        as [[[outputs_h st_after] sent_h] timer_commands_h]
        eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      cbn.
      eapply mcp_honest_timer_handler_preserves_local_evidence_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hhonest_case.
      }
      {
        intros s slot_state1 sent_vote proposer root proposer_sig
          Hvote Hin_proposer Hdecoded.
        eapply Hdecoded_safe.
        {
          reflexivity.
        }
        {
          exact Hvote.
        }
        {
          exact Hin_proposer.
        }
        {
          exact Hdecoded.
        }
      }
      {
        exact Hhonest_handler.
      }
      {
        exact Hstate_safe.
      }
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_timer_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_timer_handler me tm byz_state)
        as [[[outputs_b st_after] sent_b] timer_commands_b]
        eqn:Hbyz_handler.
      inversion Hhandler; subst; clear Hhandler.
      cbn.
      assert
        (@ByzantineStateSafe
           PrivateKey Sig
           mcp_byzantine_initial_key
           (mcp_signature_vote_provenance_by_time tr t)
           st_after /\
         @SentMessagesSigsSafe
           Validator Root Chunk MerkleProof Share FastCommitCert
           MvbaCert Sig
           (mcp_signature_vote_provenance_by_time tr t)
           sent) as Hpres.
      {
        eapply mcp_parametric_byzantine_timer_handler_preserves_sigs_safe.
        {
          intros key slot root Hkey.
          eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key entry Hkey.
          eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key entry Hkey.
          eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key slot Hkey.
          eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          intros key slot entries Hkey.
          eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
          {
            exact Henv.
          }
          {
            exact Hkey.
          }
        }
        {
          exact Henv.
        }
        {
          exact Hstate_safe.
        }
        {
          exact Hbyz_handler.
        }
      }
      destruct Hpres as [Hst_after _Hsent_safe].
      exact Hst_after.
    }
  Qed.

  Lemma mcp_parametric_timer_step_preserves_network_state_sigs_safe_from_event
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (tm : McpTimerT)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventTimer McpParametricTimedParamsT
        h tm outputs new_packets timer_commands ->
    In ev tr ->
    te_time ev <= t ->
    mcp_parametric_network_state_shape_consistent net ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net ->
    mcp_parametric_network_state_sigs_safe tr t net ->
    mcp_parametric_network_state_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hkind Hev Hle Hshape Hchunks Hnet.
    destruct Hstep as
      [ net0 event_time pre post p outputs0 d sent new_packets0 next_id'
        Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    unfold mcp_parametric_network_state_sigs_safe.
    intro v.
    autorewrite with timed_network_state.
    refine
      (mcp_update_node_state_preserves_node_state_sigs_safe
         tr t (tn_state net0) (st_owner scheduled) d _ _ v).
    {
      intro v0.
      exact (Hnet v0).
    }
    {
      destruct (tn_state net0 (st_owner scheduled))
        as [honest_state | byz_state] eqn:Hstate.
      {
        cbn in Hhandler.
        destruct
          (@honest_timer_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators network_delta phase_gap
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             (mcp_validator_sign_proposal_root
                validator_private_key sign_proposal_root_with_key)
             (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
             (mcp_validator_sign_fallback_entry
                validator_private_key sign_fallback_entry_with_key)
             (mcp_validator_sign_fallback_slot
                validator_private_key sign_fallback_slot_with_key)
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) honest_state)
          as [[[outputs_h st_after] sent_h] timer_commands_h]
          eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        cbn.
        eapply
          mcp_honest_timer_handler_preserves_local_votes_sigs_safe_from_sent.
        {
          intros s dst Hin_sent.
          destruct
            (@tag_packets_from_out McpParametricTimedParamsT
               event_time (tn_next_id net0) (st_owner scheduled)
               sent new_packets next_id'
               dst
               (MMsgVote
                  (vote_message_for decrypt_share
                     (mcp_validator_sign_entry
                        validator_private_key sign_entry_with_key)
                     (st_owner scheduled) s
                     (get_slot_state s honest_state)))
               Htag Hin_sent)
            as [p_sent [Hp_sent [Hsrc [Hdst [Hbody Hsent_at]]]]].
          pose proof
            (@tag_packets_from_sender McpParametricTimedParamsT
               event_time (tn_next_id net0) (st_owner scheduled)
               sent new_packets next_id' p_sent Htag Hp_sent)
            as Hsender.
          eapply mcp_vote_message_for_sigs_safe_from_self_packet_by_time.
          {
            exact Henv.
          }
          {
            exact Hle.
          }
          {
            exact Hev.
          }
          {
            simpl.
            exact Hp_sent.
          }
          {
            exact Hsender.
          }
          {
            exact Hsrc.
          }
          {
            exact Hbody.
          }
          {
            exact Hsent_at.
          }
          {
            specialize (Hshape (st_owner scheduled)).
            unfold mcp_parametric_network_state_shape_consistent in Hshape.
            rewrite Hstate in Hshape.
            exact Hshape.
          }
          {
            specialize (Hchunks (st_owner scheduled)).
            unfold mcp_parametric_node_state_chunks_sigs_safe in Hchunks.
            rewrite Hstate in Hchunks.
            apply Hchunks.
          }
        }
        {
          exact Hhonest_handler.
        }
        {
          specialize (Hnet (st_owner scheduled)).
          unfold mcp_parametric_node_state_sigs_safe in Hnet.
          rewrite Hstate in Hnet.
          exact Hnet.
        }
      }
      {
        cbn in Hhandler.
        destruct
          (mcp_parametric_byzantine_timer_handler
             sign_proposal_root_with_key
             sign_entry_with_key sign_fallback_entry_with_key
             sign_fallback_slot_with_key sign_commit_entries_with_key
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fallback_vote
             valid_mvba_input valid_mvba_certificate
             byzantine_timer_handler
             (st_owner scheduled) (st_timer scheduled) byz_state)
          as [[[outputs_b st_after] sent_b] timer_commands_b]
          eqn:Hbyz_handler.
        inversion Hhandler; subst; clear Hhandler.
        cbn.
        assert
          (@ByzantineStateSafe
             PrivateKey Sig
             mcp_byzantine_initial_key
             (mcp_signature_vote_provenance_by_time tr t)
             st_after /\
           @SentMessagesSigsSafe
             Validator Root Chunk MerkleProof Share FastCommitCert
             MvbaCert Sig
             (mcp_signature_vote_provenance_by_time tr t)
             sent) as Hpres.
        {
          eapply mcp_parametric_byzantine_timer_handler_preserves_sigs_safe.
          {
            intros key slot root Hkey.
            eapply mcp_byzantine_proposal_root_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key entry Hkey.
            eapply mcp_byzantine_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key entry Hkey.
            eapply mcp_byzantine_fallback_entry_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key slot Hkey.
            eapply mcp_byzantine_fallback_slot_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            intros key slot entries Hkey.
            eapply mcp_byzantine_commit_entries_signature_vote_provenance_by_time.
            {
              exact Henv.
            }
            {
              exact Hkey.
            }
          }
          {
            exact Henv.
          }
          {
            specialize (Hnet (st_owner scheduled)).
            unfold mcp_parametric_node_state_sigs_safe in Hnet.
            rewrite Hstate in Hnet.
            exact Hnet.
          }
          {
            exact Hbyz_handler.
          }
        }
        destruct Hpres as [Hst_after _Hsent_safe].
        exact Hst_after.
      }
    }
  Qed.

  Lemma mcp_parametric_timer_step_preserves_network_state_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (tm : McpTimerT)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventTimer McpParametricTimedParamsT
        h tm outputs new_packets timer_commands ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hkind Hnet.
    destruct Hstep as
      [ net0 event_time pre post p outputs0 d sent new_packets0 next_id'
        Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    unfold mcp_parametric_network_state_chunks_sigs_safe.
    intro v.
    autorewrite with timed_network_state.
    refine
      (mcp_update_node_state_preserves_node_state_chunks_sigs_safe
         tr t (tn_state net0) (st_owner scheduled) d _ _ v).
    {
      intro v0.
      exact (Hnet v0).
    }
    {
      eapply mcp_parametric_timer_handler_preserves_node_state_chunks_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hhandler.
      }
      {
        exact (Hnet (st_owner scheduled)).
      }
    }
  Qed.

  Lemma mcp_parametric_timer_step_preserves_network_state_evidence_sigs_safe_from_event
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT)
      (h : Validator) (tm : McpTimerT)
      (outputs : list (McpOutputT Sig))
      (new_packets : list (@timed_packet McpParametricTimedParamsT))
      (timer_commands : list (timer_command McpTimerT)) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    te_kind ev =
      @TimedEventTimer McpParametricTimedParamsT
        h tm outputs new_packets timer_commands ->
    mcp_parametric_network_state_shape_consistent net ->
    (forall honest_state s slot_state1 sent_vote proposer root proposer_sig,
      tn_state net h = McpHonestState honest_state ->
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        h (local_clock h (te_time ev)) s (get_slot_state s honest_state) =
      (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        h s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    mcp_parametric_network_state_evidence_sigs_safe tr t net ->
    mcp_parametric_network_state_evidence_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hkind Hshape Hdecoded_safe Hnet.
    destruct Hstep as
      [ net0 event_time pre post p outputs0 d sent new_packets0 next_id'
        Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h0 inp0 outputs0 d sent new_packets0 next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs0 d sent timer_commands0
        new_packets0 next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; try discriminate;
      inversion Hkind; subst; clear Hkind;
      autorewrite with timed_network_state.
    unfold mcp_parametric_network_state_evidence_sigs_safe.
    intro v.
    autorewrite with timed_network_state.
    refine
      (mcp_update_node_state_preserves_node_state_evidence_sigs_safe
         tr t (tn_state net0) (st_owner scheduled) d _ _ v).
    {
      intro v0.
      exact (Hnet v0).
    }
    {
      eapply mcp_parametric_timer_handler_preserves_node_state_evidence_sigs_safe
        with (tr := tr) (t := t)
          (now := local_clock (st_owner scheduled) event_time)
          (me := st_owner scheduled) (tm := st_timer scheduled)
          (st := tn_state net0 (st_owner scheduled)) (d := d)
          (outputs := outputs) (sent := sent)
          (timer_commands := timer_commands).
      {
        exact Henv.
      }
      {
        destruct (tn_state net0 (st_owner scheduled))
          as [honest_state | byz_state] eqn:Hstate.
        {
          specialize (Hshape (st_owner scheduled)).
          unfold mcp_parametric_network_state_shape_consistent in Hshape.
          rewrite Hstate in Hshape.
          exact Hshape.
        }
        {
          exact I.
        }
      }
      {
        intros honest_state s slot_state1 sent_vote proposer root
          proposer_sig Hstate Hvote Hin_proposer Hdecoded.
        eapply Hdecoded_safe.
        {
          exact Hstate.
        }
        {
          exact Hvote.
        }
        {
          exact Hin_proposer.
        }
        {
          exact Hdecoded.
        }
      }
      {
        exact Hhandler.
      }
      {
        exact (Hnet (st_owner scheduled)).
      }
    }
  Qed.

  Lemma mcp_parametric_timed_step_preserves_network_state_evidence_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_parametric_network_packets_sigs_safe tr t net ->
    (match te_kind ev with
     | TimedEventInput _ inp _ _ _ =>
         mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp
     | _ => True
     end) ->
    mcp_parametric_network_state_shape_consistent net ->
    (forall h (st_for_vote : McpLocalStateT Sig)
        (s : SlotT) slot_state1 sent_vote proposer root proposer_sig,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share
        (mcp_validator_sign_entry validator_private_key sign_entry_with_key)
        h (local_clock h (te_time ev)) s
        (get_slot_state s st_for_vote) =
      (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        h s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr t proposer_sig) ->
    mcp_parametric_network_state_sigs_safe tr t net ->
    mcp_parametric_network_state_evidence_sigs_safe tr t net ->
    mcp_parametric_network_state_evidence_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hpackets_safe Hinput_safe Hshape Hdecoded_safe
      Hstate_safe Hevidence_safe.
    pose proof Hstep as Hstep_for_event.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent new_packets
        next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands new_packets
        next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands new_packets next_id'
        Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hinput_safe.
    {
      eapply mcp_parametric_deliver_step_preserves_network_state_evidence_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        eapply Hpackets_safe.
        rewrite Hpackets.
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      {
        exact Hshape.
      }
      {
        intros st_for_vote s slot_state1 sent_vote proposer root
          proposer_sig Hvote Hin_proposer Hdecoded.
        eapply Hdecoded_safe.
        {
          exact Hvote.
        }
        {
          exact Hin_proposer.
        }
        {
          exact Hdecoded.
        }
      }
      {
        exact Hstate_safe.
      }
      {
        exact Hevidence_safe.
      }
    }
    {
      eapply mcp_parametric_input_step_preserves_network_state_evidence_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        exact Hinput_safe.
      }
      {
        exact Hevidence_safe.
      }
    }
    {
      eapply mcp_parametric_input_step_preserves_network_state_evidence_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        exact Hinput_safe.
      }
      {
        exact Hevidence_safe.
      }
    }
    {
      eapply mcp_parametric_startup_step_preserves_network_state_evidence_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        exact Hevidence_safe.
      }
    }
    {
      eapply mcp_parametric_timer_step_preserves_network_state_evidence_sigs_safe_from_event.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        exact Hshape.
      }
      {
        intros honest_state s slot_state1 sent_vote proposer root
          proposer_sig Hstate Hvote Hin_proposer Hdecoded.
        eapply Hdecoded_safe.
        {
          exact Hvote.
        }
        {
          exact Hin_proposer.
        }
        {
          exact Hdecoded.
        }
      }
      {
        exact Hevidence_safe.
      }
    }
    {
      unfold mcp_parametric_network_state_evidence_sigs_safe in *.
      intro v.
      autorewrite with timed_network_state.
      exact (Hevidence_safe v).
    }
    {
      unfold mcp_parametric_network_state_evidence_sigs_safe in *.
      intro v.
      autorewrite with timed_network_state.
      exact (Hevidence_safe v).
    }
  Qed.

  Lemma mcp_parametric_timed_step_preserves_network_state_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_parametric_network_packets_sigs_safe tr t net ->
    (match te_kind ev with
     | TimedEventInput _ inp _ _ _ =>
         mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp
     | _ => True
     end) ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hpackets_safe Hinput_safe Hnet_safe.
    pose proof Hstep as Hstep_for_event.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent new_packets
        next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands new_packets
        next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands new_packets next_id'
        Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hinput_safe.
    {
      eapply mcp_parametric_deliver_step_preserves_network_state_chunks_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        eapply Hpackets_safe.
        rewrite Hpackets.
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      {
        exact Hnet_safe.
      }
    }
    {
      eapply mcp_parametric_input_step_preserves_network_state_chunks_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        exact Hinput_safe.
      }
      {
        exact Hnet_safe.
      }
    }
    {
      eapply mcp_parametric_input_step_preserves_network_state_chunks_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        exact Hinput_safe.
      }
      {
        exact Hnet_safe.
      }
    }
    {
      eapply mcp_parametric_startup_step_preserves_network_state_chunks_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        exact Hnet_safe.
      }
    }
    {
      eapply mcp_parametric_timer_step_preserves_network_state_chunks_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        exact Hnet_safe.
      }
    }
    {
      unfold mcp_parametric_network_state_chunks_sigs_safe in *.
      intro v.
      autorewrite with timed_network_state.
      exact (Hnet_safe v).
    }
    {
      unfold mcp_parametric_network_state_chunks_sigs_safe in *.
      intro v.
      autorewrite with timed_network_state.
      exact (Hnet_safe v).
    }
  Qed.

  Lemma mcp_parametric_timed_step_preserves_network_state_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_parametric_network_packets_sigs_safe tr t net ->
    (match te_kind ev with
     | TimedEventInput _ inp _ _ _ =>
         mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp
     | _ => True
     end) ->
    In ev tr ->
    te_time ev <= t ->
    mcp_parametric_network_state_shape_consistent net ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net ->
    mcp_parametric_network_state_sigs_safe tr t net ->
    mcp_parametric_network_state_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hpackets_safe Hinput_safe Hev Hle Hshape
      Hchunks_safe Hnet_safe.
    pose proof Hstep as Hstep_for_event.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent new_packets
        next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands new_packets
        next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands new_packets next_id'
        Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hinput_safe.
    {
      eapply mcp_parametric_deliver_step_preserves_network_state_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        eapply Hpackets_safe.
        rewrite Hpackets.
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      {
        exact Hev.
      }
      {
        exact Hle.
      }
      {
        exact Hshape.
      }
      {
        exact Hchunks_safe.
      }
      {
        exact Hnet_safe.
      }
    }
    {
      eapply mcp_parametric_input_step_preserves_network_state_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        exact Hinput_safe.
      }
      {
        exact Hnet_safe.
      }
    }
    {
      eapply mcp_parametric_input_step_preserves_network_state_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        exact Hinput_safe.
      }
      {
        exact Hnet_safe.
      }
    }
    {
      eapply mcp_parametric_startup_step_preserves_network_state_sigs_safe.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        exact Hnet_safe.
      }
    }
    {
      eapply mcp_parametric_timer_step_preserves_network_state_sigs_safe_from_event.
      {
        exact Henv.
      }
      {
        exact Hstep_for_event.
      }
      {
        reflexivity.
      }
      {
        exact Hev.
      }
      {
        exact Hle.
      }
      {
        exact Hshape.
      }
      {
        exact Hchunks_safe.
      }
      {
        exact Hnet_safe.
      }
    }
    {
      unfold mcp_parametric_network_state_sigs_safe in *.
      intro v.
      autorewrite with timed_network_state.
      exact (Hnet_safe v).
    }
    {
      unfold mcp_parametric_network_state_sigs_safe in *.
      intro v.
      autorewrite with timed_network_state.
      exact (Hnet_safe v).
    }
  Qed.

  Lemma mcp_parametric_timed_step_preserves_network_state_fallback_commit_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_parametric_network_packets_sigs_safe tr t net ->
    (match te_kind ev with
     | TimedEventInput _ inp _ _ _ =>
         mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp
     | _ => True
     end) ->
    In ev tr ->
    te_time ev <= t ->
    mcp_parametric_network_state_shape_consistent net ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net ->
    mcp_parametric_network_state_sigs_safe tr t net ->
    mcp_parametric_network_state_fallback_commit_sigs_safe tr t net ->
    mcp_parametric_network_state_fallback_commit_sigs_safe tr t net'.
  Proof.
    intros Henv Hstep Hpackets_safe Hinput_safe Hev Hle Hshape Hchunks_safe
      Hstate_safe Hfallback_safe.
    assert
      (Hshape_after :
        mcp_parametric_network_state_shape_consistent net').
    {
      eapply mcp_parametric_timed_step_preserves_network_state_shape_consistent;
        eauto.
    }
    assert
      (Hstate_after :
        mcp_parametric_network_state_sigs_safe tr t net').
    {
      eapply mcp_parametric_timed_step_preserves_network_state_sigs_safe;
        eauto.
    }
    unfold mcp_parametric_network_state_fallback_commit_sigs_safe.
    intro v.
    destruct (node_is_honest v) eqn:Hhonest.
    {
      assert
        (Hhonest_state :
          exists st, tn_state net v = McpHonestState st).
      {
        destruct (tn_state net v) as [st | byz_state] eqn:Hstate.
        {
          exists st.
          reflexivity.
        }
        {
          specialize (Hshape v).
          unfold mcp_parametric_network_state_shape_consistent in Hshape.
          rewrite Hstate in Hshape.
          rewrite Hhonest in Hshape.
          discriminate.
        }
      }
      destruct Hhonest_state as [st Hstate].
      pose proof (Hfallback_safe v) as Hlocal.
      unfold mcp_parametric_node_state_fallback_commit_sigs_safe in Hlocal.
      rewrite Hstate in Hlocal.
      destruct Hstep as
        [ net0 event_time pre post delivered outputs d sent new_packets
          next_id' Htime Hpackets Hstarted Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hstarted Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands new_packets
          next_id' Htime Hstarted Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands new_packets next_id'
          Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
        | net0 event_time pre post dropped Htime Hpackets
        | net0 event_time Htime ];
        simpl in Hinput_safe;
        autorewrite with timed_network_state.
      {
        destruct (decide (v = tp_dst delivered)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (honest_net_handler
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               (mcp_validator_sign_entry
                  validator_private_key sign_entry_with_key)
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_fallback_slot
                  validator_private_key sign_fallback_slot_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               (local_clock (tp_dst delivered) event_time)
               (tp_dst delivered) (tp_src delivered) (tp_body delivered) st)
            as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          cbn.
          eapply mcp_honest_net_handler_preserves_local_fallback_commit_sigs_safe.
          {
            exact Hhonest_handler.
          }
          {
            assert
              (Hmsg_safe :
                mcp_message_sigs_safe_for_vote_provenance_by_time
                  tr t (tp_body delivered)).
            {
              eapply Hpackets_safe.
              rewrite Hpackets.
              apply in_app_iff.
              right.
              simpl.
              left.
              reflexivity.
            }
            exact Hmsg_safe.
          }
          {
            exact Hlocal.
          }
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          rewrite Hstate.
          exact Hlocal.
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
            (honest_input_handler
               validators
               decrypt_share recover_proposals
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate h inp st)
            as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          cbn.
          eapply mcp_honest_input_handler_preserves_local_fallback_commit_sigs_safe;
            eauto.
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          rewrite Hstate.
          exact Hlocal.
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
            (honest_input_handler
               validators
               decrypt_share recover_proposals
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_commit_entries
                  validator_private_key sign_commit_entries_with_key)
               valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate h inp st)
            as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          cbn.
          eapply mcp_honest_input_handler_preserves_local_fallback_commit_sigs_safe;
            eauto.
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          rewrite Hstate.
          exact Hlocal.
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
          cbn.
          exact Hlocal.
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          rewrite Hstate.
          exact Hlocal.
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
            (honest_timer_handler
               validators network_delta phase_gap
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               (mcp_validator_sign_proposal_root
                  validator_private_key sign_proposal_root_with_key)
               (mcp_validator_sign_entry
                  validator_private_key sign_entry_with_key)
               (mcp_validator_sign_fallback_entry
                  validator_private_key sign_fallback_entry_with_key)
               (mcp_validator_sign_fallback_slot
                  validator_private_key sign_fallback_slot_with_key)
               valid_fast_metablock valid_mvba_input try_fallback_metablock
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) st)
            as [[[outputs_h st_after] sent_h] timer_commands_h]
            eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          cbn.
          eapply mcp_honest_timer_handler_preserves_local_fallback_commit_sigs_safe;
            eauto.
        }
        {
          rewrite update_node_state_neq by exact Hneq.
          rewrite Hstate.
          exact Hlocal.
        }
      }
      all: rewrite Hstate; exact Hlocal.
    }
    {
      specialize (Hshape_after v).
      specialize (Hstate_after v).
      unfold mcp_parametric_network_state_shape_consistent in Hshape_after.
      unfold mcp_parametric_network_state_sigs_safe in Hstate_after.
      unfold mcp_parametric_node_state_sigs_safe in Hstate_after.
      unfold mcp_parametric_node_state_fallback_commit_sigs_safe.
      destruct (tn_state net' v) as [honest_state | byz_state] eqn:Hafter.
      {
        unfold honest_node in Hshape_after.
        rewrite Hhonest in Hshape_after.
        discriminate.
      }
      {
        exact Hstate_after.
      }
    }
  Qed.

  Lemma mcp_parametric_timed_step_star_preserves_network_state_sigs_safe
      (tr_full : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT)
      (tr : list McpParametricEventT) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step_star McpParametricTimedParamsT net net' tr ->
    mcp_parametric_network_state_sigs_safe tr_full t net ->
    mcp_parametric_network_state_shape_consistent net ->
    mcp_parametric_network_state_chunks_sigs_safe tr_full t net ->
    mcp_parametric_network_packets_sigs_safe tr_full t net ->
    (forall ev,
      In ev tr ->
      match te_kind ev with
      | TimedEventInput _ inp _ _ _ =>
          mcp_input_sigs_safe_for_vote_provenance_by_time tr_full t inp
      | _ => True
      end) ->
    (forall ev p,
      In ev tr ->
      In p (@event_sent_packets McpParametricTimedParamsT ev) ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr_full t (tp_body p)) ->
    (forall ev, In ev tr -> In ev tr_full) ->
    (forall ev, In ev tr -> te_time ev <= t) ->
    mcp_parametric_network_state_sigs_safe tr_full t net'.
  Proof.
    intros Henv Hstar.
    induction Hstar as [net0 | net1 net2 net3 ev tr_tail Hstep _ IH].
    {
      intros Hstate _Hshape _Hchunks _Hpackets _Hinput _Hsent _Hin_full
        _Htime.
      exact Hstate.
    }
    {
      intros Hstate Hshape Hchunks Hpackets Hinput Hsent Hin_full Htime.
      assert
        (Hstate_after :
          mcp_parametric_network_state_sigs_safe tr_full t net2).
      {
        eapply mcp_parametric_timed_step_preserves_network_state_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hstep.
        }
        {
          exact Hpackets.
        }
        {
          eapply Hinput.
          simpl.
          left.
          reflexivity.
        }
        {
          eapply Hin_full.
          simpl.
          left.
          reflexivity.
        }
        {
          eapply Htime.
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hshape.
        }
        {
          exact Hchunks.
        }
        {
          exact Hstate.
        }
      }
      assert
        (Hshape_after :
          mcp_parametric_network_state_shape_consistent net2).
      {
        eapply mcp_parametric_timed_step_preserves_network_state_shape_consistent.
        {
          exact Hstep.
        }
        {
          exact Hshape.
        }
      }
      assert
        (Hchunks_after :
          mcp_parametric_network_state_chunks_sigs_safe tr_full t net2).
      {
        eapply mcp_parametric_timed_step_preserves_network_state_chunks_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hstep.
        }
        {
          exact Hpackets.
        }
        {
          eapply Hinput.
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hchunks.
        }
      }
      assert
        (Hpackets_after :
          mcp_parametric_network_packets_sigs_safe tr_full t net2).
      {
        eapply mcp_parametric_timed_step_preserves_network_packets_sigs_safe.
        {
          exact Hstep.
        }
        {
          exact Hpackets.
        }
        {
          intros p Hp.
          eapply Hsent.
          {
            simpl.
            left.
            reflexivity.
          }
          {
            exact Hp.
          }
        }
      }
      eapply IH.
      {
        exact Hstate_after.
      }
      {
        exact Hshape_after.
      }
      {
        exact Hchunks_after.
      }
      {
        exact Hpackets_after.
      }
      {
        intros ev0 Hev0.
        eapply Hinput.
        simpl.
        right.
        exact Hev0.
      }
      {
        intros ev0 p Hp_ev0 Hp_sent.
        eapply Hsent.
        {
          simpl.
          right.
          exact Hp_ev0.
        }
        {
          exact Hp_sent.
        }
      }
      {
        intros ev0 Hev0.
        eapply Hin_full.
        simpl.
        right.
        exact Hev0.
      }
      {
        intros ev0 Hev0.
        eapply Htime.
        simpl.
        right.
        exact Hev0.
      }
    }
  Qed.

  Lemma mcp_parametric_initialized_network_state_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net : McpParametricNetworkT) :
    McpParametricAdversaryEnvironmentT ->
    @initialized_timed_execution McpParametricTimedParamsT tr net ->
    (forall ev,
      In ev tr ->
      match te_kind ev with
      | TimedEventInput _ inp _ _ _ =>
          mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp
      | _ => True
      end) ->
    (forall ev p,
      In ev tr ->
      In p (@event_sent_packets McpParametricTimedParamsT ev) ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr t (tp_body p)) ->
    (forall ev, In ev tr -> te_time ev <= t) ->
    mcp_parametric_network_state_sigs_safe tr t net.
  Proof.
    intros Henv Hexec Hinput Hsent Htime.
    unfold initialized_timed_execution in Hexec.
    eapply mcp_parametric_timed_step_star_preserves_network_state_sigs_safe.
    {
      exact Henv.
    }
    {
      exact Hexec.
    }
    {
      apply mcp_parametric_initial_network_state_sigs_safe.
      exact Henv.
    }
    {
      apply mcp_parametric_initial_network_state_shape_consistent.
    }
    {
      apply mcp_parametric_initial_network_state_chunks_sigs_safe.
      exact Henv.
    }
    {
      apply mcp_parametric_initial_network_packets_sigs_safe.
    }
    {
      exact Hinput.
    }
    {
      exact Hsent.
    }
    {
      intros ev Hev.
      exact Hev.
    }
    {
      exact Htime.
    }
  Qed.

  Lemma mcp_parametric_timed_step_star_preserves_network_state_chunks_sigs_safe
      (tr_full : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT)
      (tr : list McpParametricEventT) :
    McpParametricAdversaryEnvironmentT ->
    @timed_step_star McpParametricTimedParamsT net net' tr ->
    mcp_parametric_network_state_chunks_sigs_safe tr_full t net ->
    mcp_parametric_network_packets_sigs_safe tr_full t net ->
    (forall ev,
      In ev tr ->
      match te_kind ev with
      | TimedEventInput _ inp _ _ _ =>
          mcp_input_sigs_safe_for_vote_provenance_by_time tr_full t inp
      | _ => True
      end) ->
    (forall ev p,
      In ev tr ->
      In p (@event_sent_packets McpParametricTimedParamsT ev) ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr_full t (tp_body p)) ->
    mcp_parametric_network_state_chunks_sigs_safe tr_full t net'.
  Proof.
    intros Henv Hstar.
    induction Hstar as [net0 | net1 net2 net3 ev tr_tail Hstep _ IH].
    {
      intros Hstate _Hpackets _Hinput _Hsent.
      exact Hstate.
    }
    {
      intros Hstate Hpackets Hinput Hsent.
      assert
        (Hstate_after :
          mcp_parametric_network_state_chunks_sigs_safe tr_full t net2).
      {
        eapply mcp_parametric_timed_step_preserves_network_state_chunks_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hstep.
        }
        {
          exact Hpackets.
        }
        {
          eapply Hinput.
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hstate.
        }
      }
      assert
        (Hpackets_after :
          mcp_parametric_network_packets_sigs_safe tr_full t net2).
      {
        eapply mcp_parametric_timed_step_preserves_network_packets_sigs_safe.
        {
          exact Hstep.
        }
        {
          exact Hpackets.
        }
        {
          intros p Hp.
          eapply Hsent.
          {
            simpl.
            left.
            reflexivity.
          }
          {
            exact Hp.
          }
        }
      }
      eapply IH.
      {
        exact Hstate_after.
      }
      {
        exact Hpackets_after.
      }
      {
        intros ev0 Hev0.
        eapply Hinput.
        simpl.
        right.
        exact Hev0.
      }
      {
        intros ev0 p Hp_ev0 Hp_sent.
        eapply Hsent.
        {
          simpl.
          right.
          exact Hp_ev0.
        }
        {
          exact Hp_sent.
        }
      }
    }
  Qed.

  Lemma mcp_parametric_initialized_network_state_chunks_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net : McpParametricNetworkT) :
    McpParametricAdversaryEnvironmentT ->
    @initialized_timed_execution McpParametricTimedParamsT tr net ->
    (forall ev,
      In ev tr ->
      match te_kind ev with
      | TimedEventInput _ inp _ _ _ =>
          mcp_input_sigs_safe_for_vote_provenance_by_time tr t inp
      | _ => True
      end) ->
    (forall ev p,
      In ev tr ->
      In p (@event_sent_packets McpParametricTimedParamsT ev) ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr t (tp_body p)) ->
    mcp_parametric_network_state_chunks_sigs_safe tr t net.
  Proof.
    intros Henv Hexec Hinput Hsent.
    unfold initialized_timed_execution in Hexec.
    eapply mcp_parametric_timed_step_star_preserves_network_state_chunks_sigs_safe.
    {
      exact Henv.
    }
    {
      exact Hexec.
    }
    {
      apply mcp_parametric_initial_network_state_chunks_sigs_safe.
      exact Henv.
    }
    {
      apply mcp_parametric_initial_network_packets_sigs_safe.
    }
    {
      exact Hinput.
    }
    {
      exact Hsent.
    }
  Qed.

  Lemma mcp_update_node_state_preserves_node_retained_certificates_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (state :
        Validator ->
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (updated : Validator)
      (new_state :
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig)) :
    (forall v,
      mcp_parametric_node_state_retained_certificates_sigs_safe
        tr t (state v)) ->
    mcp_parametric_node_state_retained_certificates_sigs_safe
      tr t new_state ->
    forall v,
      mcp_parametric_node_state_retained_certificates_sigs_safe
        tr t
        (@update_node_state McpParametricTimedParamsT
           state updated new_state v).
  Proof.
    intros Hstate Hnew v.
    destruct (decide (v = updated)) as [-> | Hneq].
    {
      rewrite update_node_state_eq.
      exact Hnew.
    }
    {
      rewrite update_node_state_neq by exact Hneq.
      apply Hstate.
    }
  Qed.

  Lemma mcp_parametric_net_handler_preserves_node_retained_certificates_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me src : Validator) (msg : McpMessageT Sig)
      (st st' :
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    @net_handlers McpParametricTimedParamsT
      now me src msg st = (outputs, st', sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr t sent_msg) ->
    mcp_parametric_node_state_retained_certificates_sigs_safe tr t st ->
    mcp_parametric_node_state_retained_certificates_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hmsg Hsent Hretained.
    destruct st as [honest_state | byzantine_state].
    {
      cbn in Hhandler.
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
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
           valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src msg honest_state)
        as [[honest_outputs honest_state'] honest_sent]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      cbn in Hretained |- *.
      eapply
        mcp_honest_net_handler_preserves_local_retained_certificates_sigs_safe.
      {
        exact Hhonest.
      }
      {
        exact Hmsg.
      }
      {
        exact Hsent.
      }
      {
        exact Hretained.
      }
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_net_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_net_handler me src msg byzantine_state)
        as [[byzantine_outputs byzantine_state'] byzantine_sent].
      inversion Hhandler; subst outputs st' sent.
      exact I.
    }
  Qed.

  Lemma mcp_parametric_input_handler_preserves_node_retained_certificates_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (inp : McpInputT Sig)
      (st st' :
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    @input_handlers McpParametricTimedParamsT
      me inp st = (outputs, st', sent) ->
    mcp_parametric_node_state_retained_certificates_sigs_safe tr t st ->
    mcp_parametric_node_state_retained_certificates_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hretained.
    destruct st as [honest_state | byzantine_state].
    {
      cbn in Hhandler.
      destruct
        (honest_input_handler
           validators decrypt_share recover_proposals
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_commit_entries
              validator_private_key sign_commit_entries_with_key)
           valid_fast_commit_certificate
           valid_mvba_input valid_mvba_certificate
           me inp honest_state)
        as [[honest_outputs honest_state'] honest_sent]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      cbn in Hretained |- *.
      unfold mcp_local_retained_certificates_sigs_safe in *.
      rewrite
        (mcp_honest_input_handler_preserves_retained_certificates
           me inp honest_state Hhonest).
      exact Hretained.
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_input_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_input_handler me inp byzantine_state)
        as [[byzantine_outputs byzantine_state'] byzantine_sent].
      inversion Hhandler; subst outputs st' sent.
      exact I.
    }
  Qed.

  Lemma
      mcp_parametric_startup_handler_preserves_node_retained_certificates_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator)
      (st st' :
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    @startup_handler McpParametricTimedParamsT
      me st = (outputs, st', sent, timer_commands) ->
    mcp_parametric_node_state_retained_certificates_sigs_safe tr t st ->
    mcp_parametric_node_state_retained_certificates_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hretained.
    destruct st as [honest_state | byzantine_state].
    {
      cbn in Hhandler.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      exact Hretained.
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_startup_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_startup_handler me byzantine_state)
        as [[[byzantine_outputs byzantine_state'] byzantine_sent]
            byzantine_timers].
      inversion Hhandler; subst outputs st' sent timer_commands.
      exact I.
    }
  Qed.

  Lemma mcp_parametric_timer_handler_preserves_node_retained_certificates_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (tm : McpTimerT)
      (st st' :
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    @handle_timer McpParametricTimedParamsT
      now me tm st = (outputs, st', sent, timer_commands) ->
    mcp_parametric_node_state_retained_certificates_sigs_safe tr t st ->
    mcp_parametric_node_state_retained_certificates_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hretained.
    destruct st as [honest_state | byzantine_state].
    {
      cbn in Hhandler.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_proposal_root
              validator_private_key sign_proposal_root_with_key)
           (mcp_validator_sign_entry
              validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me tm honest_state)
        as [[[honest_outputs honest_state'] honest_sent] honest_timers]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      cbn in Hretained |- *.
      unfold mcp_local_retained_certificates_sigs_safe in *.
      rewrite
        (mcp_honest_timer_handler_preserves_retained_certificates
           now me tm honest_state Hhonest).
      exact Hretained.
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_timer_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_timer_handler me tm byzantine_state)
        as [[[byzantine_outputs byzantine_state'] byzantine_sent]
            byzantine_timers].
      inversion Hhandler; subst outputs st' sent timer_commands.
      exact I.
    }
  Qed.

  Lemma
      mcp_parametric_timed_step_preserves_network_retained_certificates_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT) :
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_parametric_network_state_retained_certificates_sigs_safe tr t net ->
    mcp_parametric_network_packets_sigs_safe tr t net ->
    (forall p,
      In p (@event_sent_packets McpParametricTimedParamsT ev) ->
      mcp_message_sigs_safe_for_vote_provenance_by_time tr t (tp_body p)) ->
    mcp_parametric_network_state_retained_certificates_sigs_safe tr t net'.
  Proof.
    intros Hstep Hretained Hpackets Hsent.
    unfold mcp_parametric_network_state_retained_certificates_sigs_safe
      in Hretained |- *.
    destruct Hstep as
      [ net0 event_time pre post packet outputs new_state sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs new_state sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs new_state sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs new_state sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs new_state sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post packet Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      eapply
        mcp_update_node_state_preserves_node_retained_certificates_sigs_safe.
      {
        exact Hretained.
      }
      eapply
        mcp_parametric_net_handler_preserves_node_retained_certificates_sigs_safe.
      {
        exact Hhandler.
      }
      {
        eapply Hpackets.
        rewrite Hqueue.
        apply in_or_app.
        right.
        simpl.
        left.
        reflexivity.
      }
      {
        intros dst msg Hin.
        destruct
          (@tag_packets_from_out McpParametricTimedParamsT
             event_time (tn_next_id net0) (tp_dst packet)
             sent new_packets next_id' dst msg Htag Hin)
          as [sent_packet
            [Hsent_packet [_Hsrc [_Hdst [Hbody _Hsent_at]]]]].
        pose proof (Hsent sent_packet) as Hsent_safe.
        destruct timer_commands;
          simpl in Hsent_safe;
          specialize (Hsent_safe Hsent_packet);
          rewrite Hbody in Hsent_safe;
          exact Hsent_safe.
      }
      {
        exact (Hretained (tp_dst packet)).
      }
    }
    {
      eapply
        mcp_update_node_state_preserves_node_retained_certificates_sigs_safe.
      {
        exact Hretained.
      }
      eapply
        mcp_parametric_input_handler_preserves_node_retained_certificates_sigs_safe.
      {
        exact Hhandler.
      }
      {
        exact (Hretained node).
      }
    }
    {
      eapply
        mcp_update_node_state_preserves_node_retained_certificates_sigs_safe.
      {
        exact Hretained.
      }
      eapply
        mcp_parametric_input_handler_preserves_node_retained_certificates_sigs_safe.
      {
        exact Hhandler.
      }
      {
        exact (Hretained node).
      }
    }
    {
      eapply
        mcp_update_node_state_preserves_node_retained_certificates_sigs_safe.
      {
        exact Hretained.
      }
      eapply
        mcp_parametric_startup_handler_preserves_node_retained_certificates_sigs_safe.
      {
        exact Hhandler.
      }
      {
        exact (Hretained node).
      }
    }
    {
      eapply
        mcp_update_node_state_preserves_node_retained_certificates_sigs_safe.
      {
        exact Hretained.
      }
      eapply
        mcp_parametric_timer_handler_preserves_node_retained_certificates_sigs_safe.
      {
        exact Hhandler.
      }
      {
        exact (Hretained (st_owner scheduled)).
      }
    }
    all: exact Hretained.
  Qed.

  Lemma mcp_parametric_initial_network_state_retained_certificates_sigs_safe
      (tr : list McpParametricEventT) (t : nat) :
    mcp_parametric_network_state_retained_certificates_sigs_safe
      tr t (@timed_init_network McpParametricTimedParamsT).
  Proof.
    unfold mcp_parametric_network_state_retained_certificates_sigs_safe.
    intros v.
    change
      (mcp_parametric_node_state_retained_certificates_sigs_safe
         tr t
         (initial_node_state
            node_is_honest
            (mcp_parametric_byzantine_init
               validators node_is_honest validator_private_key
               byzantine_init)
            v)).
    unfold initial_node_state.
    destruct (node_is_honest v).
    {
      unfold
        mcp_parametric_node_state_retained_certificates_sigs_safe,
        mcp_local_retained_certificates_sigs_safe,
        initial_mcp_local_state.
      constructor.
    }
    {
      exact I.
    }
  Qed.

  Lemma mcp_update_node_state_preserves_node_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (state :
        Validator ->
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (updated : Validator)
      (new_state :
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig)) :
    (forall v,
      mcp_parametric_node_state_buffered_messages_sigs_safe
        tr t (state v)) ->
    mcp_parametric_node_state_buffered_messages_sigs_safe
      tr t new_state ->
    forall v,
      mcp_parametric_node_state_buffered_messages_sigs_safe
        tr t
        (@update_node_state McpParametricTimedParamsT
           state updated new_state v).
  Proof.
    intros Hstate Hnew v.
    destruct (decide (v = updated)) as [-> | Hneq].
    {
      rewrite update_node_state_eq.
      exact Hnew.
    }
    {
      rewrite update_node_state_neq by exact Hneq.
      apply Hstate.
    }
  Qed.

  Lemma mcp_parametric_net_handler_preserves_node_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me src : Validator) (msg : McpMessageT Sig)
      (st st' :
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    @net_handlers McpParametricTimedParamsT
      now me src msg st = (outputs, st', sent) ->
    mcp_message_sigs_safe_for_vote_provenance_by_time tr t msg ->
    mcp_parametric_node_state_buffered_messages_sigs_safe tr t st ->
    mcp_parametric_node_state_buffered_messages_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hmsg Hbuffered.
    destruct st as [honest_state | byzantine_state].
    {
      cbn in Hhandler.
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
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
           valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src msg honest_state)
        as [[honest_outputs honest_state'] honest_sent]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      cbn in Hbuffered |- *.
      eapply
        mcp_honest_net_handler_preserves_local_buffered_messages_sigs_safe.
      {
        exact Hhonest.
      }
      {
        exact Hmsg.
      }
      {
        exact Hbuffered.
      }
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_net_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_net_handler me src msg byzantine_state)
        as [[byzantine_outputs byzantine_state'] byzantine_sent].
      inversion Hhandler; subst outputs st' sent.
      exact I.
    }
  Qed.

  Lemma
      mcp_parametric_input_handler_preserves_node_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator) (inp : McpInputT Sig)
      (st st' :
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig)) :
    @input_handlers McpParametricTimedParamsT
      me inp st = (outputs, st', sent) ->
    mcp_parametric_node_state_buffered_messages_sigs_safe tr t st ->
    mcp_parametric_node_state_buffered_messages_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hbuffered.
    destruct st as [honest_state | byzantine_state].
    {
      cbn in Hhandler.
      destruct
        (honest_input_handler
           validators decrypt_share recover_proposals
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_commit_entries
              validator_private_key sign_commit_entries_with_key)
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me inp honest_state)
        as [[honest_outputs honest_state'] honest_sent]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      cbn in Hbuffered |- *.
      eapply
        mcp_honest_input_handler_preserves_local_buffered_messages_sigs_safe.
      {
        exact Hhonest.
      }
      {
        exact Hbuffered.
      }
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_input_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_input_handler me inp byzantine_state)
        as [[byzantine_outputs byzantine_state'] byzantine_sent].
      inversion Hhandler; subst outputs st' sent.
      exact I.
    }
  Qed.

  Lemma
      mcp_parametric_startup_handler_preserves_node_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (me : Validator)
      (st st' :
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    @startup_handler McpParametricTimedParamsT
      me st = (outputs, st', sent, timer_commands) ->
    mcp_parametric_node_state_buffered_messages_sigs_safe tr t st ->
    mcp_parametric_node_state_buffered_messages_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hbuffered.
    destruct st as [honest_state | byzantine_state].
    {
      cbn in Hhandler.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      exact Hbuffered.
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_startup_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_startup_handler me byzantine_state)
        as [[[byzantine_outputs byzantine_state'] byzantine_sent]
            byzantine_timers].
      inversion Hhandler; subst outputs st' sent timer_commands.
      exact I.
    }
  Qed.

  Lemma
      mcp_parametric_timer_handler_preserves_node_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t now : nat)
      (me : Validator) (tm : McpTimerT)
      (st st' :
        @McpNodeState
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
          (McpByzantineData PrivateKey Sig))
      (outputs : list (McpOutputT Sig))
      (sent : list (Validator * McpMessageT Sig))
      (timer_commands : list (timer_command McpTimerT)) :
    @handle_timer McpParametricTimedParamsT
      now me tm st = (outputs, st', sent, timer_commands) ->
    mcp_parametric_node_state_buffered_messages_sigs_safe tr t st ->
    mcp_parametric_node_state_buffered_messages_sigs_safe tr t st'.
  Proof.
    intros Hhandler Hbuffered.
    destruct st as [honest_state | byzantine_state].
    {
      cbn in Hhandler.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           (mcp_validator_sign_proposal_root
              validator_private_key sign_proposal_root_with_key)
           (mcp_validator_sign_entry
              validator_private_key sign_entry_with_key)
           (mcp_validator_sign_fallback_entry
              validator_private_key sign_fallback_entry_with_key)
           (mcp_validator_sign_fallback_slot
              validator_private_key sign_fallback_slot_with_key)
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me tm honest_state)
        as [[[honest_outputs honest_state'] honest_sent] honest_timers]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      cbn in Hbuffered |- *.
      eapply
        mcp_honest_timer_handler_preserves_local_buffered_messages_sigs_safe.
      {
        exact Hhonest.
      }
      {
        exact Hbuffered.
      }
    }
    {
      cbn in Hhandler.
      destruct
        (mcp_parametric_byzantine_timer_handler
           sign_proposal_root_with_key
           sign_entry_with_key sign_fallback_entry_with_key
           sign_fallback_slot_with_key sign_commit_entries_with_key
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           byzantine_timer_handler me tm byzantine_state)
        as [[[byzantine_outputs byzantine_state'] byzantine_sent]
            byzantine_timers].
      inversion Hhandler; subst outputs st' sent timer_commands.
      exact I.
    }
  Qed.

  Lemma
      mcp_parametric_timed_step_preserves_network_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat)
      (net net' : McpParametricNetworkT) (ev : McpParametricEventT) :
    @timed_step McpParametricTimedParamsT net net' ev ->
    mcp_parametric_network_state_buffered_messages_sigs_safe tr t net ->
    mcp_parametric_network_packets_sigs_safe tr t net ->
    mcp_parametric_network_state_buffered_messages_sigs_safe tr t net'.
  Proof.
    intros Hstep Hbuffered Hpackets.
    unfold mcp_parametric_network_state_buffered_messages_sigs_safe
      in Hbuffered |- *.
    destruct Hstep as
      [ net0 event_time pre post packet outputs new_state sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs new_state sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs new_state sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs new_state sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs new_state sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post packet Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      eapply mcp_update_node_state_preserves_node_buffered_messages_sigs_safe.
      {
        exact Hbuffered.
      }
      eapply
        mcp_parametric_net_handler_preserves_node_buffered_messages_sigs_safe.
      {
        exact Hhandler.
      }
      {
        eapply Hpackets.
        rewrite Hqueue.
        apply in_or_app.
        right.
        simpl.
        left.
        reflexivity.
      }
      {
        exact (Hbuffered (tp_dst packet)).
      }
    }
    {
      eapply mcp_update_node_state_preserves_node_buffered_messages_sigs_safe.
      {
        exact Hbuffered.
      }
      eapply
        mcp_parametric_input_handler_preserves_node_buffered_messages_sigs_safe.
      {
        exact Hhandler.
      }
      {
        exact (Hbuffered node).
      }
    }
    {
      eapply mcp_update_node_state_preserves_node_buffered_messages_sigs_safe.
      {
        exact Hbuffered.
      }
      eapply
        mcp_parametric_input_handler_preserves_node_buffered_messages_sigs_safe.
      {
        exact Hhandler.
      }
      {
        exact (Hbuffered node).
      }
    }
    {
      eapply mcp_update_node_state_preserves_node_buffered_messages_sigs_safe.
      {
        exact Hbuffered.
      }
      eapply
        mcp_parametric_startup_handler_preserves_node_buffered_messages_sigs_safe.
      {
        exact Hhandler.
      }
      {
        exact (Hbuffered node).
      }
    }
    {
      eapply mcp_update_node_state_preserves_node_buffered_messages_sigs_safe.
      {
        exact Hbuffered.
      }
      eapply
        mcp_parametric_timer_handler_preserves_node_buffered_messages_sigs_safe.
      {
        exact Hhandler.
      }
      {
        exact (Hbuffered (st_owner scheduled)).
      }
    }
    all: exact Hbuffered.
  Qed.

  Lemma mcp_parametric_initial_network_state_buffered_messages_sigs_safe
      (tr : list McpParametricEventT) (t : nat) :
    mcp_parametric_network_state_buffered_messages_sigs_safe
      tr t (@timed_init_network McpParametricTimedParamsT).
  Proof.
    unfold mcp_parametric_network_state_buffered_messages_sigs_safe.
    intros v.
    change
      (mcp_parametric_node_state_buffered_messages_sigs_safe
         tr t
         (initial_node_state
            node_is_honest
            (mcp_parametric_byzantine_init
               validators node_is_honest validator_private_key
               byzantine_init)
            v)).
    unfold initial_node_state.
    destruct (node_is_honest v).
    {
      unfold
        mcp_parametric_node_state_buffered_messages_sigs_safe,
        mcp_local_buffered_messages_sigs_safe,
        mcp_slot_buffered_messages_sigs_safe,
        initial_mcp_local_state,
        get_slot_state,
        initial_slot_state.
      intros s.
      constructor.
    }
    {
      exact I.
    }
  Qed.

  Lemma mcp_parametric_timed_step_star_sig_invariants_from_liveness_environment
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr_full : list McpParametricEventT)
      (final_net net net' : McpParametricNetworkT)
      (tr : list McpParametricEventT)
      (t : nat) :
    McpParametricAdversaryEnvironmentT ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr_full final_net ->
    McpParametricLivenessAuthenticityEnvironment tr_full ->
    @timed_step_star McpParametricTimedParamsT net net' tr ->
    mcp_parametric_network_state_shape_consistent net ->
    mcp_parametric_network_state_chunks_sigs_safe tr_full t net ->
    mcp_parametric_network_state_evidence_sigs_safe tr_full t net ->
    mcp_parametric_network_state_fallback_commit_sigs_safe tr_full t net ->
    mcp_parametric_network_state_retained_certificates_sigs_safe tr_full t net ->
    mcp_parametric_network_state_buffered_messages_sigs_safe tr_full t net ->
    mcp_parametric_network_state_sigs_safe tr_full t net ->
    mcp_parametric_network_packets_sigs_safe tr_full t net ->
    (forall ev, In ev tr -> In ev tr_full) ->
    (forall ev, In ev tr -> te_time ev <= t) ->
    mcp_parametric_network_state_shape_consistent net' /\
    mcp_parametric_network_state_chunks_sigs_safe tr_full t net' /\
    mcp_parametric_network_state_evidence_sigs_safe tr_full t net' /\
    mcp_parametric_network_state_fallback_commit_sigs_safe tr_full t net' /\
    mcp_parametric_network_state_retained_certificates_sigs_safe tr_full t net' /\
    mcp_parametric_network_state_buffered_messages_sigs_safe tr_full t net' /\
    mcp_parametric_network_state_sigs_safe tr_full t net' /\
    mcp_parametric_network_packets_sigs_safe tr_full t net' /\
    (forall ev p,
      In ev tr ->
      In p (@event_sent_packets McpParametricTimedParamsT ev) ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr_full t (tp_body p)).
  Proof.
    intros Henv Hlive Hauth Hstar.
    induction Hstar as [net0 | net1 net2 net3 ev tr_tail Hstep _ IH].
    {
      intros Hshape Hchunks Hevidence Hfallback Hretained Hbuffered Hstate
        Hpackets _Hin_full _Htime.
      repeat split; try assumption.
      intros ev p Hin _Hp.
      contradiction.
    }
    {
      intros Hshape Hchunks Hevidence Hfallback Hretained Hbuffered Hstate
        Hpackets Hin_full Htime.
      assert
        (Hinput_current :
          match te_kind ev with
          | TimedEventInput _ inp _ _ _ =>
              mcp_input_sigs_safe_for_vote_provenance_by_time tr_full t inp
          | _ => True
          end).
      {
        destruct (te_kind ev) as
          [ delivered outputs new_packets
          | delivered outputs new_packets timer_commands
          | h inp outputs new_packets timer_commands
          | h outputs new_packets timer_commands
          | h tm outputs new_packets timer_commands
          | dropped
          | ] eqn:Hkind;
          simpl; try exact I.
        all:
          eapply mcp_liveness_environment_input_sigs_safe_at_later_time;
          try exact Hlive;
          try exact Hauth;
          try exact Hkind.
        all:
          try
            (eapply Hin_full;
             simpl; left; reflexivity).
        all:
          eapply Htime;
          simpl; left; reflexivity.
      }
      assert
        (Hdecoded_current :
          forall h (st_for_vote : McpLocalStateT Sig)
            (s : SlotT) slot_state1 sent_vote proposer root proposer_sig,
            @slot_vote_phase_step
              Validator Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _
              validators decrypt_share
              (mcp_validator_sign_entry
                 validator_private_key sign_entry_with_key)
              h (local_clock h (te_time ev)) s
              (get_slot_state s st_for_vote) =
            (slot_state1, sent_vote) ->
            In proposer (slot_proposers s) ->
            fallback_decoded_root
              h s proposer (mss_votes slot_state1)
              (mss_chunks slot_state1) =
            Some (root, proposer_sig) ->
            mcp_signature_vote_provenance_by_time
              tr_full t proposer_sig).
      {
        intros h st_for_vote s slot_state1 sent_vote proposer root
          proposer_sig Hvote_step Hin_proposer Hdecoded.
        eapply
          mcp_liveness_environment_fallback_decoded_sigs_safe_at_later_time.
        {
          exact Hlive.
        }
        {
          exact Hauth.
        }
        {
          eapply Hin_full.
          simpl.
          left.
          reflexivity.
        }
        {
          eapply Htime.
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hvote_step.
        }
        {
          exact Hin_proposer.
        }
        {
          exact Hdecoded.
        }
      }
      assert
        (Hsent_current :
          forall p,
            In p (@event_sent_packets McpParametricTimedParamsT ev) ->
            mcp_message_sigs_safe_for_vote_provenance_by_time
              tr_full t (tp_body p)).
      {
        intros p Hp.
        eapply
          mcp_parametric_timed_step_sent_message_sigs_safe_from_network_invariants.
        {
          exact Henv.
        }
        {
          exact Hstep.
        }
        {
          exact Hshape.
        }
        {
          exact Hstate.
        }
        {
          exact Hchunks.
        }
        {
          exact Hevidence.
        }
        {
          exact Hfallback.
        }
        {
          exact Hretained.
        }
        {
          exact Hbuffered.
        }
        {
          exact Hpackets.
        }
        {
          intros h inp outputs new_packets timer_commands Hkind.
          rewrite Hkind in Hinput_current.
          exact Hinput_current.
        }
        {
          eapply Hin_full.
          simpl.
          left.
          reflexivity.
        }
        {
          eapply Htime.
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hdecoded_current.
        }
        {
          exact Hp.
        }
      }
      assert
        (Hshape_after :
          mcp_parametric_network_state_shape_consistent net2).
      {
        eapply mcp_parametric_timed_step_preserves_network_state_shape_consistent.
        {
          exact Hstep.
        }
        {
          exact Hshape.
        }
      }
      assert
        (Hchunks_after :
          mcp_parametric_network_state_chunks_sigs_safe tr_full t net2).
      {
        eapply mcp_parametric_timed_step_preserves_network_state_chunks_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hstep.
        }
        {
          exact Hpackets.
        }
        {
          exact Hinput_current.
        }
        {
          exact Hchunks.
        }
      }
      assert
        (Hevidence_after :
          mcp_parametric_network_state_evidence_sigs_safe tr_full t net2).
      {
        eapply mcp_parametric_timed_step_preserves_network_state_evidence_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hstep.
        }
        {
          exact Hpackets.
        }
        {
          exact Hinput_current.
        }
        {
          exact Hshape.
        }
        {
          exact Hdecoded_current.
        }
        {
          exact Hstate.
        }
        {
          exact Hevidence.
        }
      }
      assert
        (Hfallback_after :
          mcp_parametric_network_state_fallback_commit_sigs_safe
            tr_full t net2).
      {
        eapply
          mcp_parametric_timed_step_preserves_network_state_fallback_commit_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hstep.
        }
        {
          exact Hpackets.
        }
        {
          exact Hinput_current.
        }
        {
          eapply Hin_full.
          simpl.
          left.
          reflexivity.
        }
        {
          eapply Htime.
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hshape.
        }
        {
          exact Hchunks.
        }
        {
          exact Hstate.
        }
        {
          exact Hfallback.
        }
      }
      assert
        (Hretained_after :
          mcp_parametric_network_state_retained_certificates_sigs_safe
            tr_full t net2).
      {
        eapply
          mcp_parametric_timed_step_preserves_network_retained_certificates_sigs_safe.
        {
          exact Hstep.
        }
        {
          exact Hretained.
        }
        {
          exact Hpackets.
        }
        {
          exact Hsent_current.
        }
      }
      assert
        (Hbuffered_after :
          mcp_parametric_network_state_buffered_messages_sigs_safe
            tr_full t net2).
      {
        eapply
          mcp_parametric_timed_step_preserves_network_buffered_messages_sigs_safe.
        {
          exact Hstep.
        }
        {
          exact Hbuffered.
        }
        {
          exact Hpackets.
        }
      }
      assert
        (Hstate_after :
          mcp_parametric_network_state_sigs_safe tr_full t net2).
      {
        eapply mcp_parametric_timed_step_preserves_network_state_sigs_safe.
        {
          exact Henv.
        }
        {
          exact Hstep.
        }
        {
          exact Hpackets.
        }
        {
          exact Hinput_current.
        }
        {
          eapply Hin_full.
          simpl.
          left.
          reflexivity.
        }
        {
          eapply Htime.
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hshape.
        }
        {
          exact Hchunks.
        }
        {
          exact Hstate.
        }
      }
      assert
        (Hpackets_after :
          mcp_parametric_network_packets_sigs_safe tr_full t net2).
      {
        eapply mcp_parametric_timed_step_preserves_network_packets_sigs_safe.
        {
          exact Hstep.
        }
        {
          exact Hpackets.
        }
        {
          exact Hsent_current.
        }
      }
      destruct
        (IH Hshape_after Hchunks_after Hevidence_after Hfallback_after
           Hretained_after Hbuffered_after Hstate_after Hpackets_after)
        as [Hshape_final [Hchunks_final [Hevidence_final
          [Hfallback_final
            [Hretained_final
              [Hbuffered_final
                [Hstate_final [Hpackets_final Hsent_tail]]]]]]]].
      {
        intros ev0 Hev0.
        eapply Hin_full.
        simpl.
        right.
        exact Hev0.
      }
      {
        intros ev0 Hev0.
        eapply Htime.
        simpl.
        right.
        exact Hev0.
      }
      repeat split; try assumption.
      intros ev0 p Hev0 Hp.
      simpl in Hev0.
      destruct Hev0 as [Heq | Hev0].
      {
        subst ev0.
        eapply Hsent_current.
        exact Hp.
      }
      {
        eapply Hsent_tail.
        {
          exact Hev0.
        }
        {
          exact Hp.
        }
      }
    }
  Qed.

  Lemma mcp_parametric_prefix_network_sig_invariants_from_liveness_environment
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpParametricEventT) (final_net : McpParametricNetworkT)
      (ev : McpParametricEventT) :
    McpParametricAdversaryEnvironmentT ->
    @initialized_timed_execution McpParametricTimedParamsT tr final_net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr final_net ->
    McpParametricLivenessAuthenticityEnvironment tr ->
    In ev tr ->
    (forall ev0 p,
      In ev0 tr ->
      te_time ev0 <= te_time ev ->
      In p (@event_sent_packets McpParametricTimedParamsT ev0) ->
      mcp_message_sigs_safe_for_vote_provenance_by_time
        tr (te_time ev) (tp_body p)) ->
    exists pre post net_before net_after,
      tr = pre ++ ev :: post /\
      @timed_step_star McpParametricTimedParamsT
        (@timed_init_network McpParametricTimedParamsT) net_before pre /\
      @timed_step McpParametricTimedParamsT net_before net_after ev /\
      @timed_step_star McpParametricTimedParamsT
        net_after final_net post /\
      mcp_parametric_network_state_shape_consistent net_before /\
      mcp_parametric_network_state_chunks_sigs_safe
        tr (te_time ev) net_before /\
      mcp_parametric_network_state_sigs_safe
        tr (te_time ev) net_before /\
      mcp_parametric_network_packets_sigs_safe
        tr (te_time ev) net_before.
  Proof.
    intros Hparametric Hexec Hlive Hauth Hev Hsent.
    pose proof
      (@timed_step_star_event_step
         McpParametricTimedParamsT
         (@timed_init_network McpParametricTimedParamsT)
         final_net tr ev Hexec Hev)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    subst tr.
    assert
      (Hprefix_time :
        forall ev0,
          In ev0 pre ->
          te_time ev0 <= te_time ev).
    {
      intros ev0 Hev0.
      pose proof
        (@event_time_in_timed_step_star_bounds
           McpParametricTimedParamsT
           (@timed_init_network McpParametricTimedParamsT)
           net_before pre ev0 Hprefix Hev0) as [_ Hupper].
      destruct (timed_step_time Hstep) as [Hstep_time _].
      lia.
    }
    assert
      (Hprefix_input :
        forall ev0,
          In ev0 pre ->
          match te_kind ev0 with
          | TimedEventInput _ inp _ _ _ =>
              mcp_input_sigs_safe_for_vote_provenance_by_time
                (pre ++ ev :: post) (te_time ev) inp
          | _ => True
          end).
    {
      intros ev0 Hev0.
      destruct (te_kind ev0) as
        [ delivered outputs new_packets
        | delivered outputs new_packets timer_commands
        | h inp outputs new_packets timer_commands
        | h outputs new_packets timer_commands
        | h tm outputs new_packets timer_commands
        | dropped
        | ] eqn:Hkind;
        simpl; try exact I.
      eapply mcp_liveness_environment_input_sigs_safe_at_later_time.
      {
        exact Hlive.
      }
      {
        exact Hauth.
      }
      {
        apply in_or_app.
        left.
        exact Hev0.
      }
      {
        exact (Hprefix_time ev0 Hev0).
      }
      {
        exact Hkind.
      }
    }
    assert
      (Hprefix_sent :
        forall ev0 p,
          In ev0 pre ->
          In p (@event_sent_packets McpParametricTimedParamsT ev0) ->
          mcp_message_sigs_safe_for_vote_provenance_by_time
            (pre ++ ev :: post) (te_time ev) (tp_body p)).
    {
      intros ev0 p Hev0 Hp.
      eapply Hsent.
      {
        apply in_or_app.
        left.
        exact Hev0.
      }
      {
        exact (Hprefix_time ev0 Hev0).
      }
      {
        exact Hp.
      }
    }
    exists pre, post, net_before, net_after.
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
      exact Hstep.
    }
    split.
    {
      exact Hsuffix.
    }
    split.
    {
      eapply mcp_parametric_timed_step_star_preserves_network_state_shape_consistent.
      {
        exact Hprefix.
      }
      {
        apply mcp_parametric_initial_network_state_shape_consistent.
      }
    }
    split.
    {
      eapply mcp_parametric_timed_step_star_preserves_network_state_chunks_sigs_safe.
      {
        exact Hparametric.
      }
      {
        exact Hprefix.
      }
      {
        apply mcp_parametric_initial_network_state_chunks_sigs_safe.
        exact Hparametric.
      }
      {
        apply mcp_parametric_initial_network_packets_sigs_safe.
      }
      {
        exact Hprefix_input.
      }
      {
        exact Hprefix_sent.
      }
    }
    split.
    {
      eapply mcp_parametric_timed_step_star_preserves_network_state_sigs_safe.
      {
        exact Hparametric.
      }
      {
        exact Hprefix.
      }
      {
        apply mcp_parametric_initial_network_state_sigs_safe.
        exact Hparametric.
      }
      {
        apply mcp_parametric_initial_network_state_shape_consistent.
      }
      {
        apply mcp_parametric_initial_network_state_chunks_sigs_safe.
        exact Hparametric.
      }
      {
        apply mcp_parametric_initial_network_packets_sigs_safe.
      }
      {
        exact Hprefix_input.
      }
      {
        exact Hprefix_sent.
      }
      {
        intros ev0 Hev0.
        apply in_or_app.
        left.
        exact Hev0.
      }
      {
        exact Hprefix_time.
      }
    }
    {
      eapply mcp_parametric_timed_step_star_preserves_network_packets_sigs_safe.
      {
        exact Hprefix.
      }
      {
        apply mcp_parametric_initial_network_packets_sigs_safe.
      }
      {
        exact Hprefix_sent.
      }
    }
  Qed.

  Lemma mcp_parametric_prefix_network_sig_invariants_from_liveness_environment_derived
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpParametricEventT) (final_net : McpParametricNetworkT)
      (ev : McpParametricEventT) :
    McpParametricAdversaryEnvironmentT ->
    @initialized_timed_execution McpParametricTimedParamsT tr final_net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr final_net ->
    McpParametricLivenessAuthenticityEnvironment tr ->
    In ev tr ->
    exists pre post net_before net_after,
      tr = pre ++ ev :: post /\
      @timed_step_star McpParametricTimedParamsT
        (@timed_init_network McpParametricTimedParamsT) net_before pre /\
      @timed_step McpParametricTimedParamsT net_before net_after ev /\
      @timed_step_star McpParametricTimedParamsT
        net_after final_net post /\
      mcp_parametric_network_state_shape_consistent net_before /\
      mcp_parametric_network_state_chunks_sigs_safe
        tr (te_time ev) net_before /\
      mcp_parametric_network_state_sigs_safe
        tr (te_time ev) net_before /\
      mcp_parametric_network_packets_sigs_safe
        tr (te_time ev) net_before.
  Proof.
    intros Hparametric Hexec Hlive Hauth Hev.
    pose proof
      (@timed_step_star_event_step
         McpParametricTimedParamsT
         (@timed_init_network McpParametricTimedParamsT)
         final_net tr ev Hexec Hev)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    subst tr.
    assert
      (Hprefix_time :
        forall ev0,
          In ev0 pre ->
          te_time ev0 <= te_time ev).
    {
      intros ev0 Hev0.
      pose proof
        (@event_time_in_timed_step_star_bounds
           McpParametricTimedParamsT
           (@timed_init_network McpParametricTimedParamsT)
           net_before pre ev0 Hprefix Hev0) as [_ Hupper].
      destruct (timed_step_time Hstep) as [Hstep_time _].
      lia.
    }
    destruct
      (mcp_parametric_timed_step_star_sig_invariants_from_liveness_environment
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr_full:=pre ++ ev :: post)
         (final_net:=final_net)
         (net:=@timed_init_network McpParametricTimedParamsT)
         (net':=net_before)
         (tr:=pre)
         (t:=te_time ev)
         Hparametric Hlive Hauth Hprefix)
      as [Hshape [Hchunks [_Hevidence
        [_Hfallback [_Hretained
          [_Hbuffered [Hstate [Hpackets _Hsent]]]]]]]].
    {
      apply mcp_parametric_initial_network_state_shape_consistent.
    }
    {
      apply mcp_parametric_initial_network_state_chunks_sigs_safe.
      exact Hparametric.
    }
    {
      apply mcp_parametric_initial_network_state_evidence_sigs_safe.
      exact Hparametric.
    }
    {
      apply mcp_parametric_initial_network_state_fallback_commit_sigs_safe.
      exact Hparametric.
    }
    {
      apply mcp_parametric_initial_network_state_retained_certificates_sigs_safe.
    }
    {
      apply mcp_parametric_initial_network_state_buffered_messages_sigs_safe.
    }
    {
      apply mcp_parametric_initial_network_state_sigs_safe.
      exact Hparametric.
    }
    {
      apply mcp_parametric_initial_network_packets_sigs_safe.
    }
    {
      intros ev0 Hev0.
      apply in_or_app.
      left.
      exact Hev0.
    }
    {
      exact Hprefix_time.
    }
    exists pre, post, net_before, net_after.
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
      exact Hstep.
    }
    split.
    {
      exact Hsuffix.
    }
    split.
    {
      exact Hshape.
    }
    split.
    {
      exact Hchunks.
    }
    split.
    {
      exact Hstate.
    }
    {
      exact Hpackets.
    }
  Qed.

  Lemma mcp_parametric_sent_fast_block_sigs_safe_from_liveness_prefix
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpParametricEventT) (net : McpParametricNetworkT)
      (ev : McpParametricEventT)
      (p_sent : @timed_packet McpParametricTimedParamsT)
      (s_sent : SlotT) (mb_sent : MetaBlockT Sig) :
    McpParametricAdversaryEnvironmentT ->
    @initialized_timed_execution McpParametricTimedParamsT tr net ->
    McpLivenessEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    McpParametricLivenessAuthenticityEnvironment tr ->
    In ev tr ->
    In p_sent (@event_sent_packets McpParametricTimedParamsT ev) ->
    tp_body p_sent = MMsgFastBlock s_sent mb_sent ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time
      tr (te_time ev) s_sent mb_sent.
  Proof.
    intros Hparametric Hexec Hlive Hauth Hev Hp_sent Hbody.
    destruct
      (mcp_parametric_prefix_network_sig_invariants_from_liveness_environment_derived
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (active_slot_bound:=active_slot_bound)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (tr:=tr) (final_net:=net)
         ev Hparametric Hexec Hlive Hauth Hev)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep [_Hsuffix
          [Hshape [Hchunks [Hstate Hpackets]]]]]]]]]]].
    subst tr.
    eapply mcp_parametric_timed_step_sent_fast_block_sigs_safe_from_liveness_environment.
    {
      exact Hparametric.
    }
    {
      exact Hstep.
    }
    {
      exact Hshape.
    }
    {
      exact Hstate.
    }
    {
      exact Hpackets.
    }
    {
      exact Hlive.
    }
    {
      exact Hauth.
    }
    {
      apply in_or_app.
      right.
      simpl.
      left.
      reflexivity.
    }
    {
      exact Hp_sent.
    }
    {
      exact Hbody.
    }
  Qed.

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

  Lemma mcp_try_fast_metablock_sigs_safe_from_earlier_votes
      (tr : list McpParametricEventT) (t_votes t_emit : nat)
      (s : SlotT) (votes : list (VoteMessageT Sig))
      (mb : MetaBlockT Sig) :
    McpParametricAdversaryEnvironmentT ->
    t_votes <= t_emit ->
    Forall
      (mcp_vote_sigs_safe_for_vote_provenance_by_time tr t_votes)
      votes ->
    try_fast_metablock s votes = Some mb ->
    mcp_fast_block_sigs_safe_for_vote_provenance_by_time tr t_emit s mb.
  Proof.
    intros Henv Hle Hvotes Htry.
    eapply mcp_try_fast_metablock_sigs_safe_from_votes.
    {
      exact Henv.
    }
    {
      eapply mcp_vote_list_sigs_safe_for_vote_provenance_by_time_monotone.
      {
        exact Hle.
      }
      {
        exact Hvotes.
      }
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
    unfold mcp_parametric_safety_statement.
    apply mcp_safety_statement_holds.
  Qed.

  Theorem mcp_parametric_liveness_statement_holds :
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
    intros Hparametric.
    unfold mcp_parametric_liveness_statement, mcp_liveness_statement.
    intros GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net Hexec Henv Hauth.
    eapply
      (mcp_liveness_property_from_fast_block_causality
         (mcp_liveness_valid_fast_metablock_merge_usable Henv)).
    {
      exact Hexec.
    }
    {
      exact Henv.
    }
    {
    eapply mcp_fast_block_honest_vote_causality_from_sent_fast_block_sigs_safe.
    intros ev p s mb Hev Hp Hbody.
    eapply mcp_parametric_sent_fast_block_sigs_safe_from_liveness_prefix.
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
      exact Hauth.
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
    }
  Qed.

  (**
    Closed public correctness theorem for the key-parametric MCP model.
    A Dune-built query file containing

    [Print Assumptions mcp_parametric_safety_statement_holds.]
    [Print Assumptions mcp_parametric_liveness_statement_holds.]
    [Print Assumptions mcp_parametric_correctness_statement_holds.]

    reports [Closed under the global context] for all three theorem adapters.
    The liveness theorem still has the explicit public premise
    [McpParametricAdversaryEnvironment] because that premise is part of the
    statement being proved, not an unclosed axiom of the Coq proof term.
  *)
  Theorem mcp_parametric_correctness_statement_holds :
    @mcp_parametric_correctness_statement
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
    split.
    {
      apply mcp_parametric_safety_statement_holds.
    }
    {
      apply mcp_parametric_liveness_statement_holds.
    }
  Qed.

  Lemma mcp_parametric_liveness_authenticity_from_module_environment
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpParametricEventT) (net : McpParametricNetworkT) :
    McpLivenessModuleEnvironment
      slot_at GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    McpParametricLivenessAuthenticityEnvironment tr.
  Proof.
    intros Hmodule.
    constructor.
    {
      exact (mcp_liveness_module_external_input_sigs_safe Hmodule).
    }
    {
      exact (mcp_liveness_module_fallback_decoded_sigs_safe Hmodule).
    }
  Qed.

  (**
    Property-level ACS replay bridge for the key-parametric model.  This is the
    same replay/module/conductor composition as
    [mcp_properties_from_executable_acs_replay_embedding], but the liveness
    proof is discharged through [mcp_parametric_liveness_statement_holds], so
    the theorem does not expose the monomorphic
    [mcp_fast_block_honest_vote_causality] premise.
  *)
  Theorem mcp_parametric_properties_from_executable_acs_replay_embedding
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      (target : list McpParametricEventT)
      (net : McpParametricNetworkT) :
    McpParametricAdversaryEnvironmentT ->
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpParametricTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf node_is_honest local_clock
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched node_is_honest network_delta
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_parametric_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_parametric_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_parametric_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots
      (acs_parametric_timed_open_replay_trace entries) target ->
    @initialized_timed_execution McpParametricTimedParamsT target net ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots target.
  Proof.
    intros Hparametric Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hprefix_resolution
      Hsafety_embedding Hliveness_embedding
      Hexec Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_environments_from_executable_acs_replay_embedding
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag)
         (mvba_latency:=mvba_latency)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         (net:=net)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hnodup Hwatched Hunique
         Hprefix_agreement Hprefix_resolution
         Hsafety_embedding Hliveness_embedding
         Hmodule_safety Hmodule_liveness)
      as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      pose proof (mcp_parametric_liveness_statement_holds Hparametric)
        as Hparametric_liveness.
      unfold mcp_liveness_statement in Hparametric_liveness.
      eapply Hparametric_liveness.
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        eapply mcp_parametric_liveness_authenticity_from_module_environment.
        exact Hmodule_liveness.
      }
    }
  Qed.

  (**
    Property-level ACS replay bridge for the key-parametric model with
    replay-local prefix resolution.  This is the no-lower-open counterpart of
    [mcp_parametric_properties_from_executable_acs_replay_embedding]: the
    Conductor replay slice is connected to the full target trace through the
    same embedding records, but callers provide the replay-local
    [acs_timed_open_replay_no_lower_open_before_watched] condition instead of
    raw paper-level prefix resolution.
  *)
  Theorem mcp_parametric_properties_from_executable_acs_replay_embedding_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      (target : list McpParametricEventT)
      (net : McpParametricNetworkT) :
    McpParametricAdversaryEnvironmentT ->
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpParametricTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf node_is_honest local_clock
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched node_is_honest network_delta
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_parametric_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_parametric_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots
      (acs_parametric_timed_open_replay_trace entries) target ->
    @initialized_timed_execution McpParametricTimedParamsT target net ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots target.
  Proof.
    intros Hparametric Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hno_lower
      Hsafety_embedding Hliveness_embedding
      Hexec Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_environments_from_executable_acs_replay_embedding_no_lower_open_before
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag)
         (mvba_latency:=mvba_latency)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         (net:=net)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hnodup Hwatched Hunique
         Hprefix_agreement Hno_lower
         Hsafety_embedding Hliveness_embedding
         Hmodule_safety Hmodule_liveness)
      as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      pose proof (mcp_parametric_liveness_statement_holds Hparametric)
        as Hparametric_liveness.
      unfold mcp_liveness_statement in Hparametric_liveness.
      eapply Hparametric_liveness.
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        eapply mcp_parametric_liveness_authenticity_from_module_environment.
        exact Hmodule_liveness.
      }
    }
  Qed.

  (**
    Property-level ACS replay bridge for the key-parametric model with
    target-side completion-or-skip prefix evidence.  This is the parametric
    counterpart of
    [mcp_properties_from_executable_acs_replay_embedding_lower_resolved_at_open]:
    the replay trace supplies ACS-sourced opening evidence, while lower-slot
    prefix resolution is checked on the full target trace.
  *)
  Theorem mcp_parametric_properties_from_executable_acs_replay_embedding_lower_resolved_at_open
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      (target : list McpParametricEventT)
      (net : McpParametricNetworkT) :
    McpParametricAdversaryEnvironmentT ->
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpParametricTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf node_is_honest local_clock
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched node_is_honest network_delta
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_parametric_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_parametric_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots
      (acs_parametric_timed_open_replay_trace entries) target ->
    mcp_paper_orchestrator_lower_resolved_at_open
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    @initialized_timed_execution McpParametricTimedParamsT target net ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots target.
  Proof.
    intros Hparametric Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding Hlower_resolved
      Hexec Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_environments_from_executable_acs_replay_embedding_lower_resolved_at_open
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag)
         (mvba_latency:=mvba_latency)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         (net:=net)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hprefix_agreement
         Hsafety_embedding Hliveness_embedding Hlower_resolved
         Hmodule_safety Hmodule_liveness)
      as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      pose proof (mcp_parametric_liveness_statement_holds Hparametric)
        as Hparametric_liveness.
      unfold mcp_liveness_statement in Hparametric_liveness.
      eapply Hparametric_liveness.
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        eapply mcp_parametric_liveness_authenticity_from_module_environment.
        exact Hmodule_liveness.
      }
    }
  Qed.

  (**
    Property-level ACS replay bridge for the key-parametric model with
    invariant-shaped target-side prefix evidence.  This is the parametric
    counterpart of
    [mcp_properties_from_executable_acs_replay_embedding_open_input_lower_resolved].
  *)
  Theorem mcp_parametric_properties_from_executable_acs_replay_embedding_open_input_lower_resolved
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      (target : list McpParametricEventT)
      (net : McpParametricNetworkT) :
    McpParametricAdversaryEnvironmentT ->
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpParametricTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf node_is_honest local_clock
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched node_is_honest network_delta
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_parametric_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_parametric_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots
      (acs_parametric_timed_open_replay_trace entries) target ->
    mcp_paper_orchestrator_open_input_lower_resolved
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    @initialized_timed_execution McpParametricTimedParamsT target net ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots target.
  Proof.
    intros Hparametric Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding Hopen_input_resolved
      Hexec Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_environments_from_executable_acs_replay_embedding_open_input_lower_resolved
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag)
         (mvba_latency:=mvba_latency)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         (net:=net)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hprefix_agreement
         Hsafety_embedding Hliveness_embedding Hopen_input_resolved
         Hmodule_safety Hmodule_liveness)
      as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      pose proof (mcp_parametric_liveness_statement_holds Hparametric)
        as Hparametric_liveness.
      unfold mcp_liveness_statement in Hparametric_liveness.
      eapply Hparametric_liveness.
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        eapply mcp_parametric_liveness_authenticity_from_module_environment.
        exact Hmodule_liveness.
      }
    }
  Qed.

  (**
    Property-level ACS replay bridge for the key-parametric model with the
    concrete prior-open completion obligation.
  *)
  Theorem mcp_parametric_properties_from_executable_acs_replay_embedding_prior_lower_open_completed
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      (target : list McpParametricEventT)
      (net : McpParametricNetworkT) :
    McpParametricAdversaryEnvironmentT ->
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpParametricTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf node_is_honest local_clock
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched node_is_honest network_delta
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_parametric_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_parametric_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots
      (acs_parametric_timed_open_replay_trace entries) target ->
    mcp_paper_orchestrator_prior_lower_open_completed
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    @initialized_timed_execution McpParametricTimedParamsT target net ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots target.
  Proof.
    intros Hparametric Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding Hprior_open_completed
      Hexec Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_environments_from_executable_acs_replay_embedding_prior_lower_open_completed
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag)
         (mvba_latency:=mvba_latency)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         (net:=net)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hprefix_agreement
         Hsafety_embedding Hliveness_embedding Hprior_open_completed
         Hmodule_safety Hmodule_liveness)
      as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      pose proof (mcp_parametric_liveness_statement_holds Hparametric)
        as Hparametric_liveness.
      unfold mcp_liveness_statement in Hparametric_liveness.
      eapply Hparametric_liveness.
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        eapply mcp_parametric_liveness_authenticity_from_module_environment.
        exact Hmodule_liveness.
      }
    }
  Qed.

  (**
    Property-level ACS replay bridge for the key-parametric model, using the
    own-deadline completion obligation for lower opened slots.
  *)
  Theorem mcp_parametric_properties_from_executable_acs_replay_embedding_prior_lower_open_completed_at_own_deadline
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      (target : list McpParametricEventT)
      (net : McpParametricNetworkT) :
    McpParametricAdversaryEnvironmentT ->
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpParametricTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf node_is_honest local_clock
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched node_is_honest network_delta
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_parametric_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_parametric_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots
      (acs_parametric_timed_open_replay_trace entries) target ->
    slot_schedule_deadlines_monotone slot_at ->
    mcp_paper_orchestrator_prior_lower_open_completed_at_own_deadline
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    @initialized_timed_execution McpParametricTimedParamsT target net ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots target.
  Proof.
    intros Hparametric Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding
      Hdeadline_monotone Hprior_open_completed_at_own_deadline
      Hexec Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_environments_from_executable_acs_replay_embedding_prior_lower_open_completed_at_own_deadline
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag)
         (mvba_latency:=mvba_latency)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         (net:=net)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hprefix_agreement
         Hsafety_embedding Hliveness_embedding
         Hdeadline_monotone Hprior_open_completed_at_own_deadline
         Hmodule_safety Hmodule_liveness)
      as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      pose proof (mcp_parametric_liveness_statement_holds Hparametric)
        as Hparametric_liveness.
      unfold mcp_liveness_statement in Hparametric_liveness.
      eapply Hparametric_liveness.
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        eapply mcp_parametric_liveness_authenticity_from_module_environment.
        exact Hmodule_liveness.
      }
    }
  Qed.

  (**
    Pure ACS replay bridge for the key-parametric model.  Unlike the embedding
    theorem above, the target trace is exactly the replayed open-slot inputs.
    Those replay events send no packets, so FastBlock honest-vote causality is
    discharged by the monomorphic replay theorem and this property bridge does
    not need the parametric adversary premise.
  *)
  Theorem mcp_parametric_properties_from_executable_acs_replay
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      (net : McpParametricNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpParametricTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf node_is_honest local_clock
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched node_is_honest network_delta
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_parametric_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_parametric_timed_open_replay_trace entries) ->
    @initialized_timed_execution McpParametricTimedParamsT
      (acs_parametric_timed_open_replay_trace entries) net ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_parametric_timed_open_replay_trace entries) net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at (acs_parametric_timed_open_replay_trace entries) /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots (acs_parametric_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hprefix_resolution
      Hexec Hmodule_safety Hmodule_liveness.
    eapply
	      (@mcp_properties_from_executable_acs_replay
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert (McpByzantineData PrivateKey Sig)
         _ _ _ _ _ _ _ _ _
         validators validators_all validators_nodup node_is_honest
         network_delta phase_gap clock_epsilon
         slot_at proposal_root proposal_chunk proposal_merkle_proof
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
	         (mcp_liveness_module_valid_fast_metablock_merge_usable
	            Hmodule_liveness)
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
         local_clock
         cfg GST ell conductor_open_lag timer_lag mvba_latency queue_capacity
         watched_slots startup_time inputs entries net);
    eauto.
  Qed.

  (**
    Pure ACS replay bridge for the key-parametric model with replay-local
    prefix resolution.  This is the no-lower-open counterpart of
    [mcp_parametric_properties_from_executable_acs_replay].
  *)
  Theorem mcp_parametric_properties_from_executable_acs_replay_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      (net : McpParametricNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpParametricTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf node_is_honest local_clock
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched node_is_honest network_delta
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_parametric_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    @initialized_timed_execution McpParametricTimedParamsT
      (acs_parametric_timed_open_replay_trace entries) net ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_parametric_timed_open_replay_trace entries) net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at (acs_parametric_timed_open_replay_trace entries) /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots (acs_parametric_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hno_lower
      Hexec Hmodule_safety Hmodule_liveness.
    eapply
	      (@mcp_properties_from_executable_acs_replay_no_lower_open_before
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert (McpByzantineData PrivateKey Sig)
         _ _ _ _ _ _ _ _ _
         validators validators_all validators_nodup node_is_honest
         network_delta phase_gap clock_epsilon
         slot_at proposal_root proposal_chunk proposal_merkle_proof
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
	         (mcp_liveness_module_valid_fast_metablock_merge_usable
	            Hmodule_liveness)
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
         local_clock
         cfg GST ell conductor_open_lag timer_lag mvba_latency queue_capacity
         watched_slots startup_time inputs entries net);
      eauto.
  Qed.

  (**
    Pure ACS replay bridge with the timed execution premise discharged from
    local replay-step realizability.  This is the key-parametric counterpart of
    [mcp_properties_from_realizable_executable_acs_replay]: callers prove that
    each replayed open-slot input matches the honest Chorus handler from the
    current local state, rather than separately proving
    [initialized_timed_execution] for the whole replay trace.
  *)
  Theorem mcp_parametric_properties_from_realizable_executable_acs_replay
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      (net : McpParametricNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpParametricTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf node_is_honest local_clock
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched node_is_honest network_delta
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_parametric_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_parametric_timed_open_replay_trace entries) ->
    acs_timed_open_replay_realizable_execution
      (@timed_init_network McpParametricTimedParamsT) net entries ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_parametric_timed_open_replay_trace entries) net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at (acs_parametric_timed_open_replay_trace entries) /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots (acs_parametric_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hprefix_resolution
      Hreplay_exec Hmodule_safety Hmodule_liveness.
    eapply
      (@mcp_properties_from_realizable_executable_acs_replay
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert (McpByzantineData PrivateKey Sig)
         _ _ _ _ _ _ _ _ _
         validators validators_all validators_nodup node_is_honest
         network_delta phase_gap clock_epsilon
         slot_at proposal_root proposal_chunk proposal_merkle_proof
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
         (mcp_liveness_module_valid_fast_metablock_merge_usable
            Hmodule_liveness)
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
         local_clock
         cfg GST ell conductor_open_lag timer_lag mvba_latency queue_capacity
         watched_slots startup_time inputs entries net);
    eauto.
  Qed.

  (**
    Realizable pure ACS replay bridge for the key-parametric model with
    replay-local prefix resolution.  This is the strongest parametric pure
    replay form: initialized timed execution is derived from replay-step
    realizability, and finite prefix resolution is derived through the
    no-lower-open replay condition.
  *)
  Theorem mcp_parametric_properties_from_realizable_executable_acs_replay_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      (net : McpParametricNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpParametricTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf node_is_honest local_clock
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched node_is_honest network_delta
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_parametric_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    acs_timed_open_replay_realizable_execution
      (@timed_init_network McpParametricTimedParamsT) net entries ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_parametric_timed_open_replay_trace entries) net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at (acs_parametric_timed_open_replay_trace entries) /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots (acs_parametric_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hno_lower
      Hreplay_exec Hmodule_safety Hmodule_liveness.
    eapply
      (@mcp_properties_from_realizable_executable_acs_replay_no_lower_open_before
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert (McpByzantineData PrivateKey Sig)
         _ _ _ _ _ _ _ _ _
         validators validators_all validators_nodup node_is_honest
         network_delta phase_gap clock_epsilon
         slot_at proposal_root proposal_chunk proposal_merkle_proof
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
         (mcp_liveness_module_valid_fast_metablock_merge_usable
            Hmodule_liveness)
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
         local_clock
         cfg GST ell conductor_open_lag timer_lag mvba_latency queue_capacity
         watched_slots startup_time inputs entries net);
      eauto.
  Qed.

  (**
    Realizable pure ACS replay bridge for the key-parametric model with an
    operational replay-order premise.  This is the parametric counterpart of
    [mcp_properties_from_realizable_executable_acs_replay_watched_prefix_ordered].
  *)
  Theorem mcp_parametric_properties_from_realizable_executable_acs_replay_watched_prefix_ordered
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      (net : McpParametricNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpParametricTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf node_is_honest local_clock
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched node_is_honest network_delta
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_parametric_timed_open_replay_trace entries) ->
    acs_timed_open_replay_watched_prefix_ordered watched_slots entries ->
    acs_timed_open_replay_realizable_execution
      (@timed_init_network McpParametricTimedParamsT) net entries ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_parametric_timed_open_replay_trace entries) net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at (acs_parametric_timed_open_replay_trace entries) /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots (acs_parametric_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hordered
      Hreplay_exec Hmodule_safety Hmodule_liveness.
    eapply
      mcp_parametric_properties_from_realizable_executable_acs_replay_no_lower_open_before;
      eauto.
    eapply acs_timed_open_replay_no_lower_from_watched_prefix_ordered.
    exact Hordered.
  Qed.

  (**
    Concrete Cadence/ACS composition environment for a finite target trace.

    This record is the public composed boundary for the currently modeled
    Cadence stack.  It replaces the old Chorus-facing
    [McpConductorSafetyInterface] and [McpConductorLivenessInterface] fields
    with concrete ACS/median Conductor executions plus a timed-open replay
    bridge into the target Chorus trace.

    The fields that remain are deliberately not Conductor progress facts:
    they are the key-parametric Byzantine model, the DA/MVBA/verifier module
    contracts, the timed-network/timer assumptions already factored into
    [McpLivenessModuleEnvironment], and the wrapper evidence that relates the
    finite ACS replay slice to the full target trace.
  *)
  Record McpParametricCadenceAcsReplayEnvironment
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      (target : list McpParametricEventT)
      (net : McpParametricNetworkT) : Prop := {
    (**
      Byzantine handlers are key-parametric and initially receive only
      Byzantine validators' configured private keys.
    *)
    cadence_parametric_adversary :
      McpParametricAdversaryEnvironmentT;
    (**
      The ACS Conductor configuration uses the same slot schedule, network
      delay, and clock-skew cushion as the Chorus protocol instance.
    *)
    cadence_acs_config_matches :
      @acs_mcp_config_matches
        Validator network_delta clock_epsilon slot_at cfg;
    (**
      Honest local clocks stay within the configured skew bound.
    *)
    cadence_bounded_clock_skew :
      @bounded_clock_skew McpParametricTimedParamsT
        (honest_node node_is_honest) clock_epsilon;
    (**
      Each honest validator's concrete ACS/median Conductor trace satisfies
      the ACS safety environment needed by the local Conductor proof.
    *)
    cadence_acs_safety_environment :
      forall v,
        honest_node node_is_honest v ->
        AcsConductorSafetyEnvironment
          cfg (honest_node node_is_honest)
          (acs_conductor_execution cfg (startup_time v) (inputs v));
    (**
      The watched slots in the finite liveness observation are canonical slots
      from the public schedule.
    *)
    cadence_watched_slots_scheduled :
      forall s,
        In s watched_slots ->
        mcp_slot_in_schedule slot_at s;
    (**
      For every eligible watched slot, the local ACS traces contain the trigger
      evidence that makes the concrete Conductor schedule that slot.
    *)
    cadence_watched_slot_triggers :
      forall s v,
        In s watched_slots ->
        mcp_liveness_slot_eligible network_delta GST ell s ->
        honest_node node_is_honest v ->
        acs_watched_slot_schedule_trigger
          cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s;
    (**
      Every replayed timed open is sourced from an honest local ACS
      schedule-open output and fires no earlier than its local deadline.
    *)
    cadence_timed_open_replay_wf :
      acs_timed_open_replay_wf node_is_honest local_clock
        (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
        entries;
    (**
      The replay slice contains timely opens for every eligible watched slot
      that the ACS Conductor scheduled.
    *)
    cadence_timed_open_replay_covers_watched :
      acs_timed_open_replay_covers_watched node_is_honest
        network_delta GST ell conductor_open_lag watched_slots
        (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
        entries;
    (**
      The replay slice has the prefix-agreement property needed for safety:
      it does not justify an honest open or completion of a slot number while
      another honest validator treats that number as skipped.
    *)
    cadence_replay_prefix_agreement :
      mcp_paper_orchestrator_prefix_agreement
        (node_is_honest:=node_is_honest)
        (acs_parametric_timed_open_replay_trace entries);
    (**
      Safety observations in the full target trace are already represented in
      the replay slice, so the replay-side Conductor safety proof transfers to
      the target trace.
    *)
    cadence_safety_trace_embedding :
      McpConductorSafetyTraceEmbedding
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        (acs_parametric_timed_open_replay_trace entries) target;
    (**
      Liveness-relevant watched opens and active-slot accounting transfer from
      the replay slice to the full target trace.
    *)
    cadence_liveness_trace_embedding :
      McpConductorLivenessTraceEmbedding
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        GST ell conductor_open_lag mvba_latency (length watched_slots)
        watched_slots
        (acs_parametric_timed_open_replay_trace entries) target;
    (**
      Slot deadlines are monotone in slot number.  This transports completion
      of lower opened slots at their own deadlines to the later watched-slot
      observation deadline.
    *)
    cadence_slot_deadlines_monotone :
      slot_schedule_deadlines_monotone slot_at;
    (**
      If an honest validator opened a lower slot before opening an eligible
      watched slot, that lower slot completed by its own observation deadline.
      Lower slots that were not previously opened are handled by the executable
      open handler's implicit skip rule.
    *)
    cadence_prior_lower_open_completed_at_own_deadline :
      mcp_paper_orchestrator_prior_lower_open_completed_at_own_deadline
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        GST ell conductor_open_lag mvba_latency watched_slots target;
    (**
      The target trace is an initialized timed execution of the key-parametric
      Chorus handlers.
    *)
    cadence_initialized_timed_execution :
      @initialized_timed_execution McpParametricTimedParamsT target net;
    (**
      Non-Conductor safety contracts for the slot schedule, certificates, and
      DA recovery.
    *)
    cadence_safety_module_environment :
      McpSafetyModuleEnvironmentT;
    (**
      Non-Conductor liveness contracts: timers, retained post-GST delivery,
      DA/MVBA/verifier behavior, bounded queues, and signature-safe external
      module inputs.
    *)
    cadence_liveness_module_environment :
      McpLivenessModuleEnvironment
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        slot_at
        GST ell conductor_open_lag timer_lag mvba_latency
        (length watched_slots) queue_capacity watched_slots target net
  }.

  (**
    Composed finite Cadence theorem for the key-parametric model.

    The conclusion is the ordinary Chorus safety and finite-observation
    liveness property on the full target trace, but the assumptions no longer
    mention the old Conductor safety/liveness interface records.  Those fields
    are derived internally from the concrete ACS/median Conductor traces and
    the timed-open replay/full-trace bridge in
    [McpParametricCadenceAcsReplayEnvironment].
  *)
  Theorem mcp_parametric_cadence_properties_from_acs_replay
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list (@AcsTimedOpenReplayEntry Validator Payload))
      (target : list McpParametricEventT)
      (net : McpParametricNetworkT) :
    McpParametricCadenceAcsReplayEnvironment
      cfg GST ell conductor_open_lag timer_lag mvba_latency queue_capacity
      watched_slots startup_time inputs entries target net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency watched_slots target.
  Proof.
    intros Hcadence.
    destruct Hcadence as
      [Hparametric Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
       Hwf Hcovers Hprefix_agreement Hsafety_embedding
       Hliveness_embedding Hdeadline_monotone
       Hprior_open_completed_at_own_deadline
       Hexec Hmodule_safety Hmodule_liveness].
    eapply
      mcp_parametric_properties_from_executable_acs_replay_embedding_prior_lower_open_completed_at_own_deadline;
      eauto.
  Qed.
End McpParametricPublicSafetyProofs.
