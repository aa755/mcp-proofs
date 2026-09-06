(**
  Key-parametric public MCP/Cadence theorem statements.

  [mcp_theorem_statements.v] states MCP safety and liveness for an already
  instantiated timed network whose Byzantine handlers are monomorphic in the
  concrete signature type.  That is convenient for local handler proofs, but
  it is not the adversary model we ultimately want: Byzantine code should be
  parametric in private keys and signatures, and should initially receive only
  Byzantine validators' configured keys.

  This file gives the corresponding public statement surface.  It does not
  duplicate the protocol.  Instead, it instantiates the existing MCP timed
  model with:

  - honest signing functions that call the abstract signing hooks on
    [validator_private_key v];
  - a Byzantine state of type [McpByzantineData PrivateKey Sig];
  - Byzantine initial state containing only keys of validators classified as
    Byzantine by [node_is_honest];
  - Byzantine handlers obtained by instantiating polymorphic handlers at the
    concrete [PrivateKey] and [Sig] types.

  The [McpParametricAdversaryEnvironment] field includes the ParamCoq-style
  relational theorem from [mcp_parametricity.v].  The public proof file uses
  that theorem, together with the stated signature-domain-separation
  assumptions, to derive the signature-provenance facts needed for
  FastQC/FastBlock reasoning instead of assuming trace-level non-forgery.
*)

From Stdlib Require Import List.
From stdpp Require Import base.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpParametricTheoremStatements.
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

  Definition mcp_validator_sign_proposal_root
      (v : Validator) (s : SlotT) (root : Root) : Sig :=
    sign_proposal_root_with_key (validator_private_key v) s root.

  Definition mcp_validator_sign_entry
      (v : Validator) (entry : EntryT) : Sig :=
    sign_entry_with_key (validator_private_key v) entry.

  Definition mcp_validator_sign_fallback_entry
      (v : Validator) (entry : EntryT) : Sig :=
    sign_fallback_entry_with_key (validator_private_key v) entry.

  Definition mcp_validator_sign_fallback_slot
      (v : Validator) (s : SlotT) : Sig :=
    sign_fallback_slot_with_key (validator_private_key v) s.

  Definition mcp_validator_sign_commit_entries
      (v : Validator) (s : SlotT) (entries : list EntryT) : Sig :=
    sign_commit_entries_with_key (validator_private_key v) s entries.

  Definition mcp_byzantine_initial_keys : list PrivateKey :=
    List.map validator_private_key
      (List.filter (fun v => negb (node_is_honest v)) validators).

  Definition mcp_parametric_byzantine_init
      (v : Validator) : McpByzantineData PrivateKey Sig :=
    @byzantine_init PrivateKey Sig mcp_byzantine_initial_keys v.

  Definition mcp_parametric_byzantine_net_handler
      (me src : Validator) (msg : McpMessageT Sig)
      (st : McpByzantineData PrivateKey Sig)
      : list (McpOutputT Sig) * McpByzantineData PrivateKey Sig *
        list (Validator * McpMessageT Sig) :=
    @byzantine_net_handler PrivateKey Sig
      sign_proposal_root_with_key
      sign_entry_with_key sign_fallback_entry_with_key
      sign_fallback_slot_with_key sign_commit_entries_with_key
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      me src msg st.

  Definition mcp_parametric_byzantine_input_handler
      (me : Validator) (inp : McpInputT Sig)
      (st : McpByzantineData PrivateKey Sig)
      : list (McpOutputT Sig) * McpByzantineData PrivateKey Sig *
        list (Validator * McpMessageT Sig) :=
    @byzantine_input_handler PrivateKey Sig
      sign_proposal_root_with_key
      sign_entry_with_key sign_fallback_entry_with_key
      sign_fallback_slot_with_key sign_commit_entries_with_key
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      me inp st.

  Definition mcp_parametric_byzantine_startup_handler
      (me : Validator) (st : McpByzantineData PrivateKey Sig)
      : list (McpOutputT Sig) * McpByzantineData PrivateKey Sig *
        list (Validator * McpMessageT Sig) *
        list (timer_command McpTimerT) :=
    @byzantine_startup_handler PrivateKey Sig
      sign_proposal_root_with_key
      sign_entry_with_key sign_fallback_entry_with_key
      sign_fallback_slot_with_key sign_commit_entries_with_key
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      me st.

  Definition mcp_parametric_byzantine_timer_handler
      (me : Validator) (tm : McpTimerT)
      (st : McpByzantineData PrivateKey Sig)
      : list (McpOutputT Sig) * McpByzantineData PrivateKey Sig *
        list (Validator * McpMessageT Sig) *
        list (timer_command McpTimerT) :=
    @byzantine_timer_handler PrivateKey Sig
      sign_proposal_root_with_key
      sign_entry_with_key sign_fallback_entry_with_key
      sign_fallback_slot_with_key sign_commit_entries_with_key
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      me tm st.

  Definition mcp_parametric_byzantine_handler_rel_parametricity : Prop :=
    @McpByzantineHandlerRelParametricity
      Validator Payload Root Chunk MerkleProof Share
      FastCommitCert MvbaCert
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler.

  Definition mcp_signature_safe_R
      (SignatureSafe : Sig -> Prop) (sigA sigB : Sig) : Prop :=
    sigA = sigB /\ SignatureSafe sigB.

  Definition mcp_try_fast_metablock_signature_preserving : Prop :=
    forall (SignatureSafe : Sig -> Prop) s votes mb,
      Forall
        (fun vote =>
          @VoteMessage_R
            Validator Root Chunk MerkleProof
            Sig Sig (mcp_signature_safe_R SignatureSafe) vote vote)
        votes ->
      try_fast_metablock s votes = Some mb ->
      @MetaBlock_R
        Validator Root Sig Sig
        (mcp_signature_safe_R SignatureSafe) mb mb.

  Record McpParametricAdversaryEnvironment : Prop := {
    (**
      The Byzantine handler package satisfies the relational abstraction
      theorem expected from ParamCoq.  This is the assumption that Byzantine
      code cannot inspect or manufacture abstract private keys and signatures
      except by using keys present in its state or signatures present in its
      inputs/state.
    *)
    mcp_parametric_byzantine_handlers :
      mcp_parametric_byzantine_handler_rel_parametricity;
    (**
      Honest fast-path aggregation cannot invent signatures.  If every
      signature in the local vote list is related by an arbitrary safety
      predicate, then every signature in a meta-block returned by
      [try_fast_metablock] is related by the same predicate.  This is the
      local aggregation analogue of Byzantine-handler parametricity.
    *)
    mcp_parametric_try_fast_metablock :
      mcp_try_fast_metablock_signature_preserving
    ;
    (**
      Honest first-round vote signatures bind to the validator and entry that
      produced them.  This is the usual unforgeability/no-misbinding property
      for the entry-signing domain: if a raw signature made by validator
      [signer]'s configured key can be interpreted as an honest signed entry,
      then that interpretation has the same voter and entry.

      This field is not a progress assumption.  It does not say that any vote
      was sent; it only rules out degenerate signature schemes where one raw
      signature can be reused as a different honest validator's first-round
      vote.
    *)
    mcp_parametric_honest_entry_signature_binding :
      forall signer entry (signed : @SignedEntry Validator Root Sig),
        @honest_node Validator node_is_honest signer ->
        @honest_node Validator node_is_honest
          (signed_entry_voter signed) ->
        signed_entry_signature signed =
          sign_entry_with_key (validator_private_key signer) entry ->
        signed_entry_voter signed = signer /\
        signed_entry_entry signed = entry
    ;
    (**
      Domain separation for non-vote signatures produced by honest
      validators.  Byzantine code may later receive these raw signatures in
      proposal chunks, fallback evidence, or commit votes and replay them in a
      different message field.  The proof therefore needs the cryptographic
      fact that those raw signatures cannot be accepted as honest first-round
      signed entries.

      The actual first-round entry-signing domain is handled by
      [mcp_parametric_honest_entry_signature_binding] above: a valid
      interpretation of an honest entry signature is forced to have the same
      signer and entry, so the trace proof can point back to the honest vote
      packet that created it.
    *)
    mcp_parametric_honest_proposal_root_not_honest_vote :
      forall signer s root (signed : @SignedEntry Validator Root Sig),
        @honest_node Validator node_is_honest signer ->
        @honest_node Validator node_is_honest
          (signed_entry_voter signed) ->
        signed_entry_signature signed =
          sign_proposal_root_with_key (validator_private_key signer) s root ->
        False;
    mcp_parametric_honest_fallback_entry_not_honest_vote :
      forall signer entry (signed : @SignedEntry Validator Root Sig),
        @honest_node Validator node_is_honest signer ->
        @honest_node Validator node_is_honest
          (signed_entry_voter signed) ->
        signed_entry_signature signed =
          sign_fallback_entry_with_key
            (validator_private_key signer) entry ->
        False;
    mcp_parametric_honest_fallback_slot_not_honest_vote :
      forall signer s (signed : @SignedEntry Validator Root Sig),
        @honest_node Validator node_is_honest signer ->
        @honest_node Validator node_is_honest
          (signed_entry_voter signed) ->
        signed_entry_signature signed =
          sign_fallback_slot_with_key (validator_private_key signer) s ->
        False;
    mcp_parametric_honest_commit_entries_not_honest_vote :
      forall signer s entries (signed : @SignedEntry Validator Root Sig),
        @honest_node Validator node_is_honest signer ->
        @honest_node Validator node_is_honest
          (signed_entry_voter signed) ->
        signed_entry_signature signed =
          sign_commit_entries_with_key
            (validator_private_key signer) s entries ->
        False
    ;
    (**
      Domain separation for signatures produced by private keys initially
      available to Byzantine code.  Byzantine validators may sign and
      equivocate with their own keys, but those signatures must not be accepted
      as first-round vote signatures whose voter is honest.  Otherwise the
      model admits degenerate signature types such as [unit], where a
      Byzantine-owned signing oracle can fabricate an "honest" signed entry by
      collision.

      The five fields cover every signing oracle passed to Byzantine handlers.
      This is a cryptographic verifier assumption, not a protocol-progress
      assumption: it does not require any vote, FastBlock, or certificate to
      exist.
    *)
    mcp_parametric_byzantine_proposal_root_not_honest_vote :
      forall key s root (signed : @SignedEntry Validator Root Sig),
        In key mcp_byzantine_initial_keys ->
        @honest_node Validator node_is_honest
          (signed_entry_voter signed) ->
        signed_entry_signature signed =
          sign_proposal_root_with_key key s root ->
        False;
    mcp_parametric_byzantine_entry_not_honest_vote :
      forall key entry (signed : @SignedEntry Validator Root Sig),
        In key mcp_byzantine_initial_keys ->
        @honest_node Validator node_is_honest
          (signed_entry_voter signed) ->
        signed_entry_signature signed = sign_entry_with_key key entry ->
        False;
    mcp_parametric_byzantine_fallback_entry_not_honest_vote :
      forall key entry (signed : @SignedEntry Validator Root Sig),
        In key mcp_byzantine_initial_keys ->
        @honest_node Validator node_is_honest
          (signed_entry_voter signed) ->
        signed_entry_signature signed =
          sign_fallback_entry_with_key key entry ->
        False;
    mcp_parametric_byzantine_fallback_slot_not_honest_vote :
      forall key s (signed : @SignedEntry Validator Root Sig),
        In key mcp_byzantine_initial_keys ->
        @honest_node Validator node_is_honest
          (signed_entry_voter signed) ->
        signed_entry_signature signed =
          sign_fallback_slot_with_key key s ->
        False;
    mcp_parametric_byzantine_commit_entries_not_honest_vote :
      forall key s entries (signed : @SignedEntry Validator Root Sig),
        In key mcp_byzantine_initial_keys ->
        @honest_node Validator node_is_honest
          (signed_entry_voter signed) ->
        signed_entry_signature signed =
          sign_commit_entries_with_key key s entries ->
        False
  }.

  Let McpParametricTimedParamsT : TimedParams :=
    McpTimedParams
      (validators:=validators)
      validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      mcp_validator_sign_proposal_root
      mcp_validator_sign_entry
      mcp_validator_sign_fallback_entry
      mcp_validator_sign_fallback_slot
      mcp_validator_sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      mcp_parametric_byzantine_init
      mcp_parametric_byzantine_net_handler
      mcp_parametric_byzantine_input_handler
      mcp_parametric_byzantine_startup_handler
      mcp_parametric_byzantine_timer_handler
      local_clock.

  (**
    Safety for the key-parametric instantiation.  Unlike liveness below, this
    statement does not require [McpParametricAdversaryEnvironment]: the safety
    proof depends only on the public certificate/recovery contracts in
    [McpSafetyEnvironment], not on signature provenance for Byzantine-sent
    FastBlocks.
  *)
  Definition mcp_parametric_safety_statement : Prop :=
    @mcp_safety_statement
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert (McpByzantineData PrivateKey Sig)
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      mcp_validator_sign_proposal_root
      mcp_validator_sign_entry
      mcp_validator_sign_fallback_entry
      mcp_validator_sign_fallback_slot
      mcp_validator_sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      mcp_parametric_byzantine_init
      mcp_parametric_byzantine_net_handler
      mcp_parametric_byzantine_input_handler
      mcp_parametric_byzantine_startup_handler
      mcp_parametric_byzantine_timer_handler
      local_clock.

  (**
    Signature provenance needed only by the standalone parametric authenticity
    adapter.  External module inputs and signatures returned by the abstract
    fallback decoder are outside the Byzantine-handler parametricity theorem,
    so their provenance must be supplied by those module boundaries.
  *)
  Record McpParametricLivenessAuthenticityEnvironment
      (tr : list (@timed_event McpParametricTimedParamsT)) : Prop := {
    mcp_parametric_liveness_external_input_sigs_safe :
      mcp_trace_external_input_sigs_safe
        (node_is_honest:=node_is_honest) tr;
    mcp_parametric_liveness_fallback_decoded_sigs_safe :
      mcp_trace_fallback_decoded_sigs_safe tr
  }.

  (**
    Standalone key-parametric liveness.

    The two signature-provenance premises belong to this authenticity adapter,
    not to [McpLivenessEnvironment]: the protocol liveness proof does not use
    them.  They are needed only to derive FastBlock causality for arbitrary
    external module inputs and arbitrary values returned by the fallback
    decoder.
  *)
  Definition mcp_parametric_liveness_statement : Prop :=
    McpParametricAdversaryEnvironment ->
    forall
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list (@timed_event McpParametricTimedParamsT))
      (net : @timed_network McpParametricTimedParamsT),
      @initialized_timed_execution McpParametricTimedParamsT tr net ->
      @McpLivenessEnvironment
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert (McpByzantineData PrivateKey Sig)
        _ _ _ _ _ _ _ _
        validators validators_all validators_nodup node_is_honest
        network_delta phase_gap clock_epsilon slot_at
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        mcp_validator_sign_proposal_root
        mcp_validator_sign_entry
        mcp_validator_sign_fallback_entry
        mcp_validator_sign_fallback_slot
        mcp_validator_sign_commit_entries
        valid_chunk_message valid_vote_message valid_fast_metablock
        valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input valid_mvba_certificate
        try_fast_metablock try_fast_commit_certificate
        try_fallback_metablock
        mcp_parametric_byzantine_init
        mcp_parametric_byzantine_net_handler
        mcp_parametric_byzantine_input_handler
        mcp_parametric_byzantine_startup_handler
        mcp_parametric_byzantine_timer_handler
        local_clock
        GST ell conductor_open_lag timer_lag mvba_latency
        active_slot_bound queue_capacity watched_slots tr net ->
      McpParametricLivenessAuthenticityEnvironment tr ->
      mcp_liveness_property
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        GST ell conductor_open_lag mvba_latency watched_slots tr.

  Definition mcp_parametric_correctness_statement : Prop :=
    mcp_parametric_safety_statement /\
    mcp_parametric_liveness_statement.
End McpParametricTheoremStatements.
