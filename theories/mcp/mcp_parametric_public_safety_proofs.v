(**
  Public MCP theorem adapters for the key-parametric adversary model.

  [mcp_public_safety_proofs.v] proves safety for the executable MCP model once
  the signature and Byzantine-handler hooks have already been instantiated.
  [mcp_parametric_theorem_statements.v] gives the public instantiation we want:
  honest signing uses validators' configured private keys, and Byzantine code is
  supplied by polymorphic handlers that initially receive only Byzantine keys.

  The safety theorem connects those two layers.  The executable composed
  liveness theorem, including recovery from actual chunk traffic,
  is [cadence_public_liveness_target_holds] in
  [mcp_cadence_public_liveness_proofs].
*)

From Stdlib Require Import Lia List.
From stdpp Require Import base decidable.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_public_safety_proofs.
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
    @VoteMessage Validator Root Chunk MerkleProof Sig0.
  Let ChunkMessageT (Sig0 : Type) : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig0.
  Let CommitVoteRecordT (Sig0 : Type) : Type :=
    @CommitVoteRecord Validator Root Share Sig0.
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
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT -> list (ChunkMessageT Sig) ->
    list (Validator * Share) -> option (ProposalVector Validator Payload).
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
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

  Theorem mcp_parametric_safety_statement_holds :
    @mcp_parametric_safety_statement
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert PrivateKey
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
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

End McpParametricPublicSafetyProofs.
