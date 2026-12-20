(**
  * Cadence With Executable Fallback Decoding And Local MVBA Callbacks

  This instantiates the existing composed proof with [fallback_decode] and
  unit-valued MVBA callback tokens. Decoder provenance, decoder signature
  authenticity, re-encoded chunk validity, and the MVBA verifier/validity
  adapter are proved here, not assumed. Network and clock bounds and the
  certified-finalization/log conclusions are unchanged.

  ** Unreviewed, conditional results

  Erasure coding, Merkle commitments, signatures and MVBA remain abstract.
  The embedded ACS runs, but agreement on its output set is assumed. Local
  snapshots can disagree. Liveness also assumes ACS progress and an MVBA
  contract that can demand repeat callbacks. See [CadenceSafetyPrimitiveEnvironment]
  and [CadenceLivenessPrimitiveEnvironment] before interpreting the theorems.
  Most names in these HTML files are hyperlinks to their definitions.
*)
From Stdlib Require Import List.
From stdpp Require Import base decidable.
Require Import monad.proofs.consensus.mcp.mcp_fallback_decode.
Require Import monad.proofs.consensus.mcp.mcp_recovery.
Require Import monad.proofs.consensus.mcp.mcp_cadence_public_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_concrete_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_cadence_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_periodic_config.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_liveness_proofs.
Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.
Set Implicit Arguments.
Set Default Goal Selector "!".

Section CadenceDecodedModel.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           PrivateKey Ciphertext DecryptionKey Plaintext : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.
  Context `{!EqDecision PrivateKey}.

  Let MvbaCert := unit.

  Let SlotT : Type := @Slot Validator.
  Let ProposalT : Type := @Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let SignedEntryT : Type := @SignedEntry Validator Root Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Share Sig.
  Let FastCommitCertT : Type := list CommitVoteRecordT.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT.
  Let CadenceLocalStateT : Type :=
    @CadenceLocalState
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT.
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert.
  Let CadenceOutputT : Type :=
    @CadenceOutput Validator Payload Root Sig.
  Let CadenceByzantineDataT : Type :=
    @CadenceByzantineData PrivateKey Sig.
  Let SigningPayloadT : Type := @McpSigningPayload Validator Root.

  Variable validators : list Validator.
  Hypothesis validators_all : forall v : Validator, In v validators.
  Hypothesis validators_nodup : List.NoDup validators.
  Variable node_is_honest : Validator -> bool.

  Variable network_delta phase_gap clock_epsilon : nat.
  Variable proposal_root : ProposalT -> Root.
  Variable proposal_chunk : ProposalT -> Validator -> Chunk.
  Variable proposal_merkle_proof : ProposalT -> Validator -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.

  Variable validator_private_key : Validator -> PrivateKey.
  Variable registered_signer : PrivateKey -> Validator.
  Variable sign : PrivateKey -> SigningPayloadT -> Sig.

  Let cadence_validator_sign_proposal_root
      (v : Validator) (s : SlotT) (root : Root) : Sig :=
    @sign_proposal_root_with Validator Root PrivateKey Sig
      sign (validator_private_key v) s root.

  Let cadence_validator_sign_entry
      (v : Validator) (entry : EntryT) : Sig :=
    @sign_entry_with Validator Root PrivateKey Sig
      sign (validator_private_key v) entry.

  Let cadence_validator_sign_fallback_entry
      (v : Validator) (entry : EntryT) : Sig :=
    @sign_fallback_entry_with Validator Root PrivateKey Sig
      sign (validator_private_key v) entry.

  Let cadence_validator_sign_fallback_slot
      (v : Validator) (s : SlotT) : Sig :=
    @sign_fallback_slot_with Validator Root PrivateKey Sig
      sign (validator_private_key v) s.

  Let cadence_validator_sign_commit_entries
      (v : Validator) (s : SlotT) (entries : list EntryT) : Sig :=
    @sign_commit_entries_with Validator Root PrivateKey Sig
      sign (validator_private_key v) s entries.

  Variable valid_chunk_message : ChunkMessageT -> bool.
  Variable valid_vote_message : Validator -> VoteMessageT -> bool.

  Variable decode : list (Validator * Chunk) -> option Ciphertext.
  Variable encode : Ciphertext -> Validator -> Chunk.
  Variable commit_codeword : list (Validator * Chunk) -> Root.
  Variable make_merkle_proof : Ciphertext -> Validator -> MerkleProof.
  Variable default_ciphertext : Ciphertext.

  Variable reconstruct_key :
    SlotT -> list (Validator * Share) -> option DecryptionKey.
  Variable ciphertext_context : Ciphertext -> option (SlotT * Validator).
  Variable decrypt : DecryptionKey -> Ciphertext -> option Plaintext.
  Variable parse_proposal : Plaintext -> option (ProposalT * Sig).
  Variable valid_payload_signature : ProposalT -> Sig -> bool.

  (** Concrete recovery uses only the handler's actual local material. The
      registered share comparison is the same ideal verifier used for commit
      votes. No root-to-plaintext function is a parameter of this instance. *)
  Let recover_proposals :=
    try_recover validators valid_chunk_message
      (fun s v share => bool_decide (share = decrypt_share v s))
      decode encode commit_codeword reconstruct_key ciphertext_context decrypt
      parse_proposal valid_payload_signature.

  Let fast_certificate_shares (cert : FastCommitCertT) :=
    map (fun vote => (commit_vote_voter vote, commit_vote_share vote)) cert.

  Let fallback_reencoded_chunk
      (_s : SlotT) (_proposer : Validator) (root : Root) (dst : Validator)
      (chunks : list ChunkMessageT) : Chunk :=
    fallback_encode_chunk validators valid_chunk_message decode encode
      default_ciphertext root dst chunks.

  Let fallback_reencoded_merkle_proof
      (_s : SlotT) (_proposer : Validator) (root : Root) (dst : Validator)
      (chunks : list ChunkMessageT) : MerkleProof :=
    fallback_encode_proof validators valid_chunk_message decode make_merkle_proof
      default_ciphertext root dst chunks.

  (** A signature-bearing header is found in the actual chunk cache, never
      synthesized from a decoded root or from another proposer's header. *)
  Let fallback_decoded_root :=
    fallback_decode validators
      (fun v entry signature =>
        bool_decide (signature = cadence_validator_sign_entry v entry))
      valid_chunk_message decode encode commit_codeword.

  Let cadence_valid_commit_vote :
      Validator -> CommitVoteRecordT -> bool :=
    concrete_valid_share_commit_vote
      decrypt_share cadence_validator_sign_commit_entries.

  Let cadence_valid_fast_commit_certificate :
      SlotT -> list EntryT -> FastCommitCertT -> bool :=
    transferable_fast_commit_certificate_valid
      validators decrypt_share cadence_validator_sign_commit_entries.

  Let cadence_try_fast_commit_certificate :
      SlotT -> list EntryT -> list CommitVoteRecordT ->
      option FastCommitCertT :=
    try_transferable_fast_commit_certificate
      validators decrypt_share cadence_validator_sign_commit_entries.

  Let cadence_valid_fast_metablock : MetaBlockT -> bool :=
    concrete_valid_fast_metablock validators cadence_validator_sign_entry.

  Let cadence_valid_mvba_input : MetaBlockT -> bool :=
    concrete_valid_mvba_input
      validators
      cadence_validator_sign_proposal_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot.


  (** MVBA returns through a trusted local callback. The unit token has no
      authentication meaning and conveys no transferable decision certificate.
      Chorus still checks external validity of the received value itself. *)
  Let valid_mvba_certificate (mb : MetaBlockT) (_ : unit) : bool :=
    cadence_valid_mvba_input mb.

  Let cadence_valid_fallback_vote :
      Validator -> FallbackVoteMessageT -> bool :=
    concrete_valid_fallback_vote
      validators
      cadence_validator_sign_proposal_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot.

  Let cadence_try_fast_metablock :
      SlotT -> list VoteMessageT -> option MetaBlockT :=
    try_concrete_fast_metablock validators cadence_validator_sign_entry.

  Let cadence_try_fallback_metablock :
      SlotT -> list FallbackVoteMessageT -> option MetaBlockT :=
    fun s votes =>
      Some
        (fallback_metablock_from_votes
           validators
           cadence_validator_sign_proposal_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           s votes).

  Variable window_size readiness_threshold slot_period : nat.
  Variable slot_proposers_at : nat -> list Validator.

  Let conductor_config : @AcsConductorConfig Validator :=
    periodic_conductor_config
      window_size readiness_threshold network_delta clock_epsilon
      slot_period slot_proposers_at.
  Variable acs_decision_delay : LocalTime.
  Variable byzantine_handlers :
    @CadenceByzantineHandlers
      Validator Payload Root Chunk MerkleProof Share MvbaCert.
  Variable local_clock : Validator -> GlobalTime -> LocalTime.

  Let cadence_public_byzantine_initial_keys : list PrivateKey :=
    List.map validator_private_key
      (List.filter (fun v => negb (node_is_honest v)) validators).

  Let cadence_public_byzantine_init
      (v : Validator) : CadenceByzantineDataT :=
    @cadence_parametric_init
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig
      cadence_public_byzantine_initial_keys v.

  Let cadence_public_byzantine_net_handler :=
    @cadence_parametric_net_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Let cadence_public_byzantine_input_handler :=
    @cadence_parametric_input_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Let cadence_public_byzantine_startup_handler :=
    @cadence_parametric_startup_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Let cadence_public_byzantine_timer_handler :=
    @cadence_parametric_timer_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Let CadencePublicTimedParamsT : TimedParams :=
    CadenceTimedParams
      (validators:=validators)
      validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      valid_mvba_certificate
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_public_byzantine_init
      cadence_public_byzantine_net_handler
      cadence_public_byzantine_input_handler
      cadence_public_byzantine_startup_handler
      cadence_public_byzantine_timer_handler local_clock.

  Let CadencePublicEventT : Type :=
    @timed_event CadencePublicTimedParamsT.
  Let CadencePublicPacketT : Type :=
    @timed_packet CadencePublicTimedParamsT.
  Let CadencePublicNetworkT : Type :=
    @timed_network CadencePublicTimedParamsT.


  (** Rejected evidence is validated before either the sender cache or the
      pre-participation buffer is changed. Thus a forged attachment on a
      copied envelope cannot consume the sender's later valid fallback vote.
      Bookkeeping may materialize an absent default slot in the association
      list, but every observable slot state is unchanged. *)
  Lemma cadence_invalid_fallback_preserves_receive_state
      (now : LocalTime) (me src : Validator)
      (vote : FallbackVoteMessageT) (st : McpLocalStateT) :
    cadence_valid_fallback_vote (fallback_vote_voter vote) vote = false ->
    let '(outputs, st', sent) := @honest_protocol_message_handler
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT unit
      _ _ _ _ _ _ validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock now me src (MMsgFallbackVote vote) st in
    outputs = [] /\ sent = [] /\
    forall s, get_slot_state s st' = get_slot_state s st.
  Proof.
    intro Hbad.
    unfold honest_protocol_message_handler.
    rewrite bool_decide_false.
    2: { intros [_ [Hvalid _]]. congruence. }
    rewrite bool_decide_false.
    2: { intros [_ [Hvalid _]]. congruence. }
    split; [reflexivity|]. split; [reflexivity|]. intro s.
    unfold buffer_message_for_slot.
    destruct (decide (s = fallback_vote_slot vote)) as [->|Hneq].
    { rewrite mcp_liveness_get_put_slot_state_eq.
      destruct (get_slot_state (fallback_vote_slot vote) st). reflexivity. }
    { apply mcp_liveness_get_put_slot_state_neq. exact Hneq. }
  Qed.

  (** Specification-only key of a slot. Handlers cannot call this function:
      the executable recovery code obtains keys only from [reconstruct_key]. *)
  Variable slot_key : SlotT -> DecryptionKey.

  (** Laws of the Merkle commitment, erasure code, and threshold-key primitive.
      None asserts availability of packets, a successful protocol action, or
      any property of the Chorus/Cadence construction. *)
  Record CadenceRecoveryPrimitiveLaws : Prop := {
    (** An accepted leaf with a committed codeword root is that codeword's
        symbol at the claimed registered index. *)
    decoded_verified_leaf_binding :
      forall chunk ciphertext,
        valid_chunk_message chunk = true ->
        commit_codeword (map (fun v => (v, encode ciphertext v)) validators) =
          chunk_header_root (chunk_message_header chunk) ->
        chunk_message_chunk chunk =
          encode ciphertext (chunk_message_recipient chunk);
    (** Sufficient distinct authentic indexed symbols reconstruct their
        ciphertext. Malformed encodings need not decode. *)
    decoded_erasure_correct :
      forall ciphertext symbols,
        List.NoDup (map fst symbols) ->
        mcp_fallback_qc_size validators <= length symbols ->
        Forall (fun pair : Validator * Chunk =>
          In (fst pair) validators /\
          snd pair = encode ciphertext (fst pair)) symbols ->
        decode symbols = Some ciphertext;
    (** Sufficient distinct verified slot-key shares reconstruct the same
        slot key, regardless of which registered share subset was supplied. *)
    decoded_key_reconstruction_correct :
      forall s shares,
        List.NoDup (map fst shares) ->
        mcp_quorum_size validators <= length shares ->
        Forall (fun pair : Validator * Share =>
          In (fst pair) validators /\
          bool_decide (snd pair = decrypt_share (fst pair) s) = true) shares ->
        reconstruct_key s shares = Some (slot_key s)
  }.

  Hypothesis recovery_primitives : CadenceRecoveryPrimitiveLaws.

  (** The completeness contract of the generic composed proof is a theorem
      for the chosen recovery implementation, not an additional public
      liveness assumption. The caller must already possess the input bytes. *)
  Lemma cadence_decoded_recovery_complete :
    forall s entries chunks shares,
      List.NoDup (slot_proposers s) ->
      map entry_proposer entries = slot_proposers s ->
      Forall (fun entry => entry_slot entry = s) entries ->
      forallb valid_chunk_message chunks = true ->
      entries_chunk_quorums_reached validators entries chunks = true ->
      List.NoDup (map fst shares) ->
      Forall (fun item => snd item = decrypt_share (fst item) s) shares ->
      mcp_quorum_size validators <= length shares ->
      exists vector, recover_proposals s entries chunks shares = Some vector.
  Proof.
    intros s entries chunks shares Hproposers Hcover Hslots Hchunks
      Hquorums Hdistinct Hshares Hcount.
    eapply try_recover_protocol_inputs_complete; try eassumption.
    { exact (decoded_key_reconstruction_correct recovery_primitives). }
    intros v share Hin. split; [apply validators_all|].
    apply bool_decide_eq_true_2.
    apply Forall_forall with (x:=(v, share)) in Hshares; assumption.
  Qed.

  Lemma cadence_decoded_safety_adapter
      (tr : list CadencePublicEventT) (net : CadencePublicNetworkT) :
    CadenceSafetyPrimitiveEnvironment registered_signer tr net ->
    CadenceSafetyEnvironment registered_signer tr net.
  Proof.
    intro Henv. constructor.
    { exact Henv. }
    { intros. eapply try_recover_slot; eassumption. }
    { intros. eapply try_recover_well_formed; eassumption. }
    { intros. eapply try_recover_consistent; try eassumption.
      { exact (decoded_verified_leaf_binding recovery_primitives). }
      { exact (decoded_erasure_correct recovery_primitives). }
      { exact (decoded_key_reconstruction_correct recovery_primitives). } }
    { intros mb cert Hvalid. exact Hvalid. }
    { apply fallback_decode_source_in_inputs. }
  Qed.

  Theorem cadence_decoded_safety_holds
      (tr : list CadencePublicEventT) (net : CadencePublicNetworkT) :
    initialized_timed_execution tr net ->
    CadenceSafetyPrimitiveEnvironment registered_signer tr net ->
    cadence_public_safety_property tr.
  Proof.
    intros Hexec Henv.
    eapply cadence_public_safety_target_holds.
    { exact Hexec. }
    { apply cadence_decoded_safety_adapter. exact Henv. }
  Qed.

  (** Primitive signature-verifier soundness for an accepted chunk header.
      There is deliberately no premise about decoder results or protocol
      progress. This equation binds the exact slot, proposer, and root. *)
  Definition decoded_chunk_header_sound : Prop :=
    forall chunk,
      valid_chunk_message chunk = true ->
      chunk_header_signature (chunk_message_header chunk) =
        cadence_validator_sign_proposal_root
          (chunk_header_proposer (chunk_message_header chunk))
          (chunk_header_slot (chunk_message_header chunk))
          (chunk_header_root (chunk_message_header chunk)).

  Theorem cadence_decoded_liveness_holds
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT) (net : CadencePublicNetworkT) :
    initialized_timed_execution tr net ->
    CadenceSafetyPrimitiveEnvironment registered_signer tr net ->
    decoded_chunk_header_sound ->
    encoded_chunks_valid validators valid_chunk_message encode commit_codeword
      make_merkle_proof ->
    CadenceLivenessPrimitiveEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    cadence_public_liveness_property
      GST ell conductor_open_lag mvba_latency watched_slots tr.
  Proof.
    intros Hexec Hsafety Hchunks Hencode Hlive.
    eapply cadence_public_liveness_target_holds.
    { exact cadence_decoded_recovery_complete. }
    { exact Hexec. }
    { apply cadence_decoded_safety_adapter. exact Hsafety. }
    constructor.
    { exact Hlive. }
    { intros. eapply try_recover_slot; eassumption. }
    { intros. eapply try_recover_well_formed; eassumption. }
    { apply fallback_decode_authentic. exact Hchunks. }
    intros me s proposer votes chunks root signature dst Hdst Hdecoded.
    eapply fallback_decode_reencoded_valid; eauto.
  Qed.
End CadenceDecodedModel.

(* begin hide *)
Set Printing Fully Qualified.
Print Assumptions cadence_decoded_safety_holds.
Print Assumptions cadence_decoded_liveness_holds.
Unset Printing Fully Qualified.
(* end hide *)

(** Fully qualified assumption audit (notation rendered in ASCII).
    Configuration and the explicit environment/primitive premises are
    universally quantified theorem arguments, not global axioms.
<<
Print Assumptions cadence_decoded_safety_holds.
Axioms:
Stdlib.Logic.Eqdep.Eq_rect_eq.eq_rect_eq :
  forall (U : Type) (p : U) (Q : U -> Type) (x : Q p) (h : p = p),
    x = Corelib.Init.Logic.eq_rect p Q x p h

Print Assumptions cadence_decoded_liveness_holds.
Axioms:
Stdlib.Logic.Eqdep.Eq_rect_eq.eq_rect_eq :
  forall (U : Type) (p : U) (Q : U -> Type) (x : Q p) (h : p = p),
    x = Corelib.Init.Logic.eq_rect p Q x p h
Stdlib.Logic.Classical_Prop.classic : forall P : Prop, P \/ ~ P
>>
*)
