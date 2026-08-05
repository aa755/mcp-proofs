(**
  Public liveness of the executable Cadence/Conductor--Chorus composition.

  This file instantiates the generic Cadence projection with the concrete
  key-parametric Chorus implementation.  It derives the standalone Chorus
  obligations from the source execution, applies the existing per-slot
  liveness theorem, and transfers finalization and visible-log progress back
  to Cadence.
*)

From Stdlib Require Import Arith Bool Classical List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_fallback_construction_proofs.
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_reactive_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_stale_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_timer_invariant_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_periodic_config.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_cadence_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_cadence_trace_observations.
Require Import monad.proofs.consensus.mcp.mcp_cadence_acs_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_concrete_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_chorus_projection.
Require Import monad.proofs.consensus.mcp.mcp_cadence_chorus_projection_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_liveness_proofs.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section CadencePublicLiveness.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           MvbaCert PrivateKey : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.
  Context `{!EqDecision MvbaCert}.
  Context `{!EqDecision PrivateKey}.

  Let SlotT : Type := @Slot Validator.
  Let ProposalT : Type := @Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let SignedEntryT : Type := @SignedEntry Validator Root Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Share Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Sig.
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
  Variable fallback_reencoded_chunk :
    SlotT -> Validator -> Root -> Validator -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT -> @ProposalVector Validator Payload.
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator ->
    list VoteMessageT -> list ChunkMessageT -> option (Root * Sig).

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
  Variable valid_mvba_certificate : MetaBlockT -> MvbaCert -> bool.

  Let cadence_valid_commit_vote :
      Validator -> CommitVoteRecordT -> bool :=
    concrete_valid_commit_vote cadence_validator_sign_commit_entries.

  Let cadence_valid_fast_commit_certificate :
      SlotT -> list EntryT -> FastCommitCertT -> bool :=
    fast_commit_certificate_valid
      validators cadence_validator_sign_commit_entries.

  Let cadence_try_fast_commit_certificate :
      SlotT -> list EntryT -> list CommitVoteRecordT ->
      option FastCommitCertT :=
    try_concrete_fast_commit_certificate
      validators cadence_validator_sign_commit_entries.

  Let cadence_valid_fast_metablock : MetaBlockT -> bool :=
    concrete_valid_fast_metablock validators cadence_validator_sign_entry.

  Let cadence_valid_mvba_input : MetaBlockT -> bool :=
    concrete_valid_mvba_input
      validators
      cadence_validator_sign_proposal_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot.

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
      decrypt_share recover_proposals fallback_decoded_root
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

  Let CadencePublicProjectedMcpTimedParams
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT) : TimedParams :=
    @CadenceProjectedMcpTimedParams
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert CadenceByzantineDataT
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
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
      cadence_public_byzantine_timer_handler local_clock
      source_trace watched_slot.

  Lemma cadence_fallback_signed_evidence_valid
      (me : Validator) (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (proposer : Validator)
      (item : Validator * @Evidence Validator Root Sig)
      (messages : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    (forall root proposer_signature,
      fallback_decoded_root
        me s proposer
        (mss_votes slot_state) (mss_chunks slot_state) =
          Some (root, proposer_signature) ->
      proposer_signature =
        cadence_validator_sign_proposal_root proposer s root) ->
    fallback_signed_evidence_and_messages_for_proposer
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      me s slot_state proposer = (item, messages) ->
    fst item = proposer /\
    fallback_vote_evidence_valid
      validators
      cadence_validator_sign_proposal_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      s me (fst item) (snd item) = true.
  Proof.
    intros Hdecoded Hresult.
    unfold fallback_signed_evidence_and_messages_for_proposer in Hresult.
    destruct
      (fallback_decoded_root
         me s proposer
         (mss_votes slot_state) (mss_chunks slot_state))
      as [[root proposer_signature] |] eqn:Hroot.
    {
      inversion Hresult; subst item messages; clear Hresult.
      split.
      {
        reflexivity.
      }
      {
        unfold fallback_vote_evidence_valid.
        cbn.
        repeat rewrite bool_decide_eq_true_2 by reflexivity.
        rewrite (Hdecoded root proposer_signature eq_refl).
        rewrite bool_decide_eq_true_2 by reflexivity.
        reflexivity.
      }
    }
    {
      unfold fallback_signed_evidence_for_proposer,
        fallback_entry_and_proposer_signature in Hresult.
      rewrite Hroot in Hresult.
      inversion Hresult; subst item messages; clear Hresult.
      split.
      {
        reflexivity.
      }
      {
        unfold fallback_vote_evidence_valid.
        cbn.
        repeat rewrite bool_decide_eq_true_2 by reflexivity.
        reflexivity.
      }
    }
  Qed.

  Lemma cadence_fallback_evidence_and_messages_valid
      (me : Validator) (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (proposers : list Validator)
      (evidence : list (Validator * @Evidence Validator Root Sig))
      (messages : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    fallback_harvested_valid
      validators cadence_validator_sign_entry
      s (mss_evidence slot_state) ->
    (forall proposer root proposer_signature,
      fallback_decoded_root
        me s proposer
        (mss_votes slot_state) (mss_chunks slot_state) =
          Some (root, proposer_signature) ->
      proposer_signature =
        cadence_validator_sign_proposal_root proposer s root) ->
    fallback_evidence_and_messages_for_proposers
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      me s slot_state proposers = (evidence, messages) ->
    List.map fst evidence = proposers /\
    Forall
      (fun item =>
        fallback_vote_evidence_valid
          validators
          cadence_validator_sign_proposal_root
          cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          s me (fst item) (snd item) = true)
      evidence.
  Proof.
    intros Hstate Hdecoded.
    revert evidence messages.
    induction proposers as [|proposer rest IH];
      intros evidence messages Hresult.
    {
      inversion Hresult; subst evidence messages.
      split; [reflexivity | constructor].
    }
    {
      simpl in Hresult.
      destruct
        (fallback_evidence_and_messages_for_proposers
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           cadence_validator_sign_fallback_entry
           me s slot_state rest)
        as [rest_evidence rest_messages] eqn:Hrest.
      destruct (IH rest_evidence rest_messages eq_refl)
        as [Hrest_keys Hrest_valid].
      destruct (lookup_evidence proposer (mss_evidence slot_state))
        as [old |] eqn:Hold.
      {
        destruct old.
        {
          inversion Hresult; subst evidence messages.
          split.
          {
            simpl.
            rewrite Hrest_keys.
            reflexivity.
          }
          {
            constructor.
            {
              exact (Hstate proposer _ Hold).
            }
            {
              exact Hrest_valid.
            }
          }
        }
        all:
          destruct
            (fallback_signed_evidence_and_messages_for_proposer
               validators fallback_reencoded_chunk
               fallback_reencoded_merkle_proof fallback_decoded_root
               cadence_validator_sign_fallback_entry
               me s slot_state proposer)
            as [item item_messages] eqn:Hitem;
          cbn in Hresult;
          inversion Hresult; subst evidence messages;
          destruct
            (@cadence_fallback_signed_evidence_valid
               me s slot_state proposer item item_messages
               (Hdecoded proposer) Hitem)
            as [Hitem_key Hitem_valid];
          split.
        all:
          try solve
            [ simpl;
              rewrite Hitem_key, Hrest_keys;
              reflexivity ].
        all:
          constructor; [exact Hitem_valid | exact Hrest_valid].
      }
      {
        destruct
          (fallback_signed_evidence_and_messages_for_proposer
             validators fallback_reencoded_chunk
             fallback_reencoded_merkle_proof fallback_decoded_root
             cadence_validator_sign_fallback_entry
             me s slot_state proposer)
          as [item item_messages] eqn:Hitem.
        cbn in Hresult.
        inversion Hresult; subst evidence messages.
        destruct
          (@cadence_fallback_signed_evidence_valid
             me s slot_state proposer item item_messages
             (Hdecoded proposer) Hitem)
          as [Hitem_key Hitem_valid].
        split.
        {
          simpl.
          rewrite Hitem_key, Hrest_keys.
          reflexivity.
        }
        {
          constructor; [exact Hitem_valid | exact Hrest_valid].
        }
      }
    }
  Qed.

  Lemma cadence_fallback_vote_and_messages_valid
      (me : Validator) (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (vote : FallbackVoteMessageT)
      (messages : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    In me validators ->
    fallback_harvested_valid
      validators cadence_validator_sign_entry
      s (mss_evidence slot_state) ->
    (forall proposer root proposer_signature,
      fallback_decoded_root
        me s proposer
        (mss_votes slot_state) (mss_chunks slot_state) =
          Some (root, proposer_signature) ->
      proposer_signature =
        cadence_validator_sign_proposal_root proposer s root) ->
    fallback_vote_and_messages_for
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me s slot_state = (vote, messages) ->
    cadence_valid_fallback_vote me vote = true.
  Proof.
    intros Hmember Hstate Hdecoded Hresult.
    unfold fallback_vote_and_messages_for in Hresult.
    destruct
      (fallback_evidence_and_messages_for_proposers
         validators fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         cadence_validator_sign_fallback_entry
         me s slot_state (slot_proposers s))
      as [evidence redisseminated] eqn:Hevidence.
    inversion Hresult; subst vote messages; clear Hresult.
    destruct
      (@cadence_fallback_evidence_and_messages_valid
         me s slot_state (slot_proposers s)
         evidence redisseminated Hstate Hdecoded Hevidence)
      as [Hkeys Hitems].
    unfold cadence_valid_fallback_vote, concrete_valid_fallback_vote.
    cbn.
    assert (Hmemberb : validator_member validators me = true).
    {
      apply validator_member_true_iff.
      exact Hmember.
    }
    rewrite Hmemberb.
    repeat rewrite bool_decide_eq_true_2 by reflexivity.
    rewrite bool_decide_eq_true_2 by exact Hkeys.
    apply List.forallb_forall.
    rewrite Forall_forall in Hitems.
    exact Hitems.
  Qed.

  Lemma cadence_concrete_fast_metablock_mvba_valid
      (mb : MetaBlockT) :
    cadence_valid_fast_metablock mb = true ->
    cadence_valid_mvba_input mb = true.
  Proof.
    unfold cadence_valid_fast_metablock, cadence_valid_mvba_input,
      concrete_valid_fast_metablock, concrete_valid_mvba_input.
    destruct (metablock_fallback_certificate mb); simpl; congruence.
  Qed.

  Lemma cadence_fast_evidence_for_proposers_complete
      (s : SlotT) (proposers : list Validator)
      (evidence : list (Validator * @Evidence Validator Root Sig)) :
    (forall proposer,
      In proposer proposers ->
      exists ev,
        lookup_evidence proposer evidence = Some ev /\
        fast_evidence_valid
          validators cadence_validator_sign_entry s proposer ev = true) ->
    exists selected,
      fast_evidence_for_proposers s proposers evidence = Some selected /\
      List.map fst selected = proposers /\
      Forall
        (fun item =>
          fast_evidence_valid
            validators cadence_validator_sign_entry
            s (fst item) (snd item) = true)
        selected.
  Proof.
    induction proposers as [|proposer rest IH].
    {
      intros _Havailable.
      exists [].
      repeat split.
      constructor.
    }
    {
      intros Havailable.
      destruct
        (Havailable proposer (or_introl eq_refl))
        as [ev [Hlookup Hvalid]].
      assert
        (Hvalid_for_slot :
          evidence_for_slot_proposer s proposer ev = true).
      {
        eapply fast_evidence_valid_for_slot_proposer.
        exact Hvalid.
      }
      assert
        (Hvalid_fast_for_slot :
          evidence_fast_qc_for_slot_proposer s proposer ev = true).
      {
        destruct ev; simpl in Hvalid_for_slot |-; try discriminate.
        exact Hvalid_for_slot.
      }
      destruct IH as [selected [Hselected [Hkeys Hall]]].
      {
        intros proposer' Hin.
        eapply Havailable.
        right.
        exact Hin.
      }
      exists ((proposer, ev) :: selected).
      simpl.
      rewrite Hlookup, Hvalid_fast_for_slot, Hselected.
      repeat split; try reflexivity.
      {
        rewrite Hkeys.
        reflexivity.
      }
      {
        constructor; assumption.
      }
    }
  Qed.

  Lemma cadence_lookup_evidence_app_left
      (proposer : Validator)
      (left right : list (Validator * @Evidence Validator Root Sig))
      (ev : @Evidence Validator Root Sig) :
    lookup_evidence proposer left = Some ev ->
    lookup_evidence proposer (left ++ right) = Some ev.
  Proof.
    induction left as [|[candidate candidate_ev] rest IH]; simpl.
    {
      discriminate.
    }
    {
      destruct (bool_decide (candidate = proposer)).
      {
        exact (fun H => H).
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma cadence_fast_evidence_for_proposers_app_left
      (s : SlotT) (proposers : list Validator)
      (left right selected :
        list (Validator * @Evidence Validator Root Sig)) :
    fast_evidence_for_proposers s proposers left = Some selected ->
    fast_evidence_for_proposers s proposers (left ++ right) =
      Some selected.
  Proof.
    revert left right selected.
    induction proposers as [|proposer rest IH];
      intros left right selected Hselected.
    {
      exact Hselected.
    }
    {
      simpl in Hselected |- *.
      destruct (lookup_evidence proposer left) as [ev |] eqn:Hlookup;
        [|discriminate].
      rewrite
        (cadence_lookup_evidence_app_left
           proposer left right Hlookup).
      destruct (evidence_fast_qc_for_slot_proposer s proposer ev);
        [|discriminate].
      destruct (fast_evidence_for_proposers s rest left)
        as [rest_selected |] eqn:Hrest;
        [|discriminate].
      inversion Hselected; subst selected.
      rewrite (IH left right rest_selected Hrest).
      reflexivity.
    }
  Qed.

  Lemma cadence_concrete_fast_metablock_merge_usable
      (s : SlotT) (mb : MetaBlockT)
      (evidence : list (Validator * @Evidence Validator Root Sig)) :
    cadence_valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    exists reconstructed,
      fast_metablock_from_evidence
        s (metablock_evidence mb ++ evidence) =
          Some reconstructed /\
      cadence_valid_fast_metablock reconstructed = true.
  Proof.
    intros Hvalid Hslot.
    unfold cadence_valid_fast_metablock,
      concrete_valid_fast_metablock in Hvalid.
    destruct (metablock_fallback_certificate mb) as [cert |]
      eqn:Hfallback; try discriminate.
    pose proof
      (cadence_all_fast_evidence_valid_facts
         validators validator_private_key sign
         (metablock_slot mb) (metablock_evidence mb) Hvalid)
      as [Hkeys Hall].
    assert
      (Havailable :
        forall proposer,
          In proposer (slot_proposers s) ->
          exists ev,
            lookup_evidence proposer (metablock_evidence mb) = Some ev /\
            fast_evidence_valid
              validators cadence_validator_sign_entry s proposer ev = true).
    {
      intros proposer Hproposer.
      assert
        (Hin_keys :
          In proposer (List.map fst (metablock_evidence mb))).
      {
        rewrite Hkeys, Hslot.
        exact Hproposer.
      }
      destruct
        (lookup_evidence_complete
           proposer (metablock_evidence mb) Hin_keys)
        as [ev [Hlookup Hin]].
      exists ev.
      split.
      {
        exact Hlookup.
      }
      {
        apply Forall_forall with (x:=(proposer, ev)) in Hall; [|exact Hin].
        rewrite Hslot in Hall.
        exact Hall.
      }
    }
    destruct
      (cadence_fast_evidence_for_proposers_complete
         s (slot_proposers s) (metablock_evidence mb) Havailable)
      as [selected [Hselected [Hselected_keys Hselected_valid]]].
    exists (mkMetaBlock s selected None).
    split.
    {
      unfold fast_metablock_from_evidence.
      rewrite
        (cadence_fast_evidence_for_proposers_app_left
           s (slot_proposers s)
           (metablock_evidence mb) evidence Hselected).
      reflexivity.
    }
    {
      unfold cadence_valid_fast_metablock,
        concrete_valid_fast_metablock.
      simpl.
      unfold all_fast_evidence_valid, evidence_covers_slot_proposers.
      apply andb_true_iff.
      split.
      {
        apply bool_decide_eq_true_2.
        exact Hselected_keys.
      }
      {
        apply List.forallb_forall.
        rewrite Forall_forall in Hselected_valid.
        exact Hselected_valid.
      }
    }
  Qed.

  Lemma cadence_concrete_fast_metablock_shape
      (s : SlotT) (mb : MetaBlockT) :
    cadence_valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    mcp_fast_metablock_fast_qc_shape validators s mb.
  Proof.
    intros Hvalid Hslot.
    unfold cadence_valid_fast_metablock,
      concrete_valid_fast_metablock in Hvalid.
    destruct (metablock_fallback_certificate mb) as [cert |]
      eqn:Hfallback; try discriminate.
    pose proof
      (cadence_all_fast_evidence_valid_facts
         validators validator_private_key sign
         (metablock_slot mb) (metablock_evidence mb) Hvalid)
      as [Hkeys Hall].
    unfold mcp_fast_metablock_fast_qc_shape.
    split.
    {
      exact Hslot.
    }
    split.
    {
      exact Hfallback.
    }
    intros proposer Hproposer.
    assert
      (Hkey :
        In proposer (List.map fst (metablock_evidence mb))).
    {
      rewrite Hkeys, Hslot.
      exact Hproposer.
    }
    apply List.in_map_iff in Hkey.
    destruct Hkey as [[proposer' ev] [Hproposer' Hin]].
    simpl in Hproposer'.
    subst proposer'.
    apply Forall_forall with (x:=(proposer, ev)) in Hall; [|exact Hin].
    destruct
      (cadence_fast_evidence_valid_facts
         validators validator_private_key sign
         (metablock_slot mb) proposer ev Hall)
      as [entry [votes
        [Hev [Hentry_slot [Hentry_proposer Hqc]]]]].
    subst ev.
    destruct
      (cadence_fast_qc_valid_facts
         validators validator_private_key sign entry votes Hqc)
      as [Hquorum [Hnodup Hvotes]].
    exists entry, votes.
    unfold mcp_fast_metablock_has_fast_qc, mcp_fast_qc_for_entry.
    repeat split; try assumption.
    {
      rewrite Hentry_slot.
      exact Hslot.
    }
    {
      rewrite Hentry_proposer.
      exact Hproposer.
    }
    all:
      apply Forall_forall with (x:=signed) in Hvotes; [|exact H];
      tauto.
  Qed.

  Lemma cadence_concrete_fallback_aggregation_complete
      (s : SlotT) (votes : list FallbackVoteMessageT) :
    @mcp_contains_fallback_quorum_for_slot
      Validator Root Sig validators cadence_valid_fallback_vote s votes ->
    exists mb,
      cadence_try_fallback_metablock s votes = Some mb /\
      metablock_for_slot s mb = true /\
      cadence_valid_mvba_input mb = true.
  Proof.
    intros Hquorum.
    exists
      (fallback_metablock_from_votes
         validators
         cadence_validator_sign_proposal_root
         cadence_validator_sign_entry
         cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         s votes).
    split.
    {
      reflexivity.
    }
    split.
    {
      unfold metablock_for_slot.
      rewrite bool_decide_eq_true_2 by reflexivity.
      reflexivity.
    }
    {
      unfold cadence_valid_mvba_input.
      eapply fallback_metablock_from_vote_quorum_mvba_valid.
      {
        exact validators_nodup.
      }
      {
        exact Hquorum.
      }
    }
  Qed.

  Lemma cadence_valid_fast_metablock_signed_entry_facts
      (s : SlotT) (mb : MetaBlockT)
      (proposer : Validator) (entry : EntryT)
      (votes : list SignedEntryT) (signed : SignedEntryT) :
    cadence_valid_fast_metablock mb = true ->
    mcp_fast_metablock_has_fast_qc
      validators s mb proposer entry votes ->
    In signed votes ->
    signed_entry_signature signed =
      cadence_validator_sign_entry
        (signed_entry_voter signed) entry.
  Proof.
    intros Hvalid Hqc Hsigned.
    unfold cadence_valid_fast_metablock,
      concrete_valid_fast_metablock in Hvalid.
    destruct (metablock_fallback_certificate mb) as [cert |] eqn:Hcert.
    {
      discriminate.
    }
    pose proof
      (cadence_all_fast_evidence_valid_facts
         validators validator_private_key sign
         (metablock_slot mb) (metablock_evidence mb) Hvalid)
      as [_ Hall].
    destruct Hqc as
      [Hslot [_Hproposer [Hevidence [_Hentry_proposer _Hqc]]]].
    apply Forall_forall with
      (x:=(proposer, EvidenceFastQC entry votes)) in Hall.
    2: {
      exact Hevidence.
    }
    destruct
      (cadence_fast_evidence_valid_facts
         validators validator_private_key sign
         (metablock_slot mb) proposer
         (EvidenceFastQC entry votes) Hall)
      as [entry' [votes'
        [Heq [_Hvalid_entry_slot [_Hvalid_entry_proposer Hfast]]]]].
    inversion Heq; subst entry' votes'.
    pose proof
      (cadence_fast_qc_valid_facts
         validators validator_private_key sign entry votes Hfast)
      as [_Hquorum [_Hnodup Hfacts]].
    apply Forall_forall with (x:=signed) in Hfacts.
    2: {
      exact Hsigned.
    }
    exact (proj2 (proj2 Hfacts)).
  Qed.

  Definition cadence_slot_harvested_evidence_valid
      (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) : Prop :=
    fallback_harvested_valid
      validators cadence_validator_sign_entry
      s (mss_evidence slot_state).

  Definition cadence_local_harvested_evidence_valid
      (st :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT) : Prop :=
    forall s,
      cadence_slot_harvested_evidence_valid s (get_slot_state s st).

  Lemma cadence_lookup_evidence_app
      (proposer : Validator)
      (left right : list (Validator * @Evidence Validator Root Sig)) :
    lookup_evidence proposer (left ++ right) =
    match lookup_evidence proposer left with
    | Some ev => Some ev
    | None => lookup_evidence proposer right
    end.
  Proof.
    induction left as [|[candidate candidate_ev] rest IH]; simpl.
    {
      reflexivity.
    }
    {
      destruct (bool_decide (candidate = proposer)); [reflexivity | exact IH].
    }
  Qed.

  Lemma cadence_fallback_harvested_valid_app
      (s : SlotT)
      (left right : list (Validator * @Evidence Validator Root Sig)) :
    fallback_harvested_valid
      validators cadence_validator_sign_entry s left ->
    fallback_harvested_valid
      validators cadence_validator_sign_entry s right ->
    fallback_harvested_valid
      validators cadence_validator_sign_entry s (left ++ right).
  Proof.
    intros Hleft Hright proposer ev Hlookup.
    rewrite cadence_lookup_evidence_app in Hlookup.
    destruct (lookup_evidence proposer left) as [left_ev |] eqn:Hleft_lookup.
    {
      inversion Hlookup; subst ev.
      exact (Hleft proposer left_ev Hleft_lookup).
    }
    {
      exact (Hright proposer ev Hlookup).
    }
  Qed.

  Lemma cadence_valid_fast_metablock_harvested_evidence
      (mb : MetaBlockT) :
    cadence_valid_fast_metablock mb = true ->
    fallback_harvested_valid
      validators cadence_validator_sign_entry
      (metablock_slot mb) (metablock_evidence mb).
  Proof.
    intros Hvalid proposer ev Hlookup.
    unfold cadence_valid_fast_metablock,
      concrete_valid_fast_metablock in Hvalid.
    destruct (metablock_fallback_certificate mb) as [cert |] eqn:Hfallback;
      [discriminate |].
    destruct
      (cadence_all_fast_evidence_valid_facts
         validators validator_private_key sign
         (metablock_slot mb) (metablock_evidence mb) Hvalid)
      as [_ Hitems].
    apply Forall_forall with (x:=(proposer, ev)) in Hitems.
    {
      exact Hitems.
    }
    {
      eapply lookup_evidence_in.
      exact Hlookup.
    }
  Qed.

  Lemma cadence_record_fallback_vote_harvested_evidence
      (s : SlotT) (vote : FallbackVoteMessageT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    fallback_vote_slot vote = s ->
    cadence_valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    cadence_slot_harvested_evidence_valid s slot_state ->
    cadence_slot_harvested_evidence_valid
      s (record_fallback_vote vote slot_state).
  Proof.
    intros Hslot Hvote Hstate.
    unfold record_fallback_vote.
    destruct
      (fallback_vote_seen vote (mss_fallback_votes slot_state));
      [exact Hstate |].
    rewrite Hslot.
    cbn [cadence_slot_harvested_evidence_valid mss_evidence].
    apply fallback_harvested_valid_merge.
    {
      eapply fallback_vote_harvestable_items_valid.
      {
        exact Hslot.
      }
      {
        exact Hvote.
      }
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_slot_vote_phase_preserves_harvested_evidence
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    slot_vote_phase_step
      validators decrypt_share cadence_validator_sign_entry
      me now s slot_state = (slot_state', sent) ->
    cadence_slot_harvested_evidence_valid s slot_state ->
    cadence_slot_harvested_evidence_valid s slot_state'.
  Proof.
    intros Hstep Hstate.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false));
      inversion Hstep; subst slot_state' sent; clear Hstep;
      exact Hstate.
  Qed.

  Lemma cadence_slot_mvba_phase_preserves_harvested_evidence
      (now : LocalTime) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig)) :
    slot_mvba_phase_step
      phase_gap
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      now s slot_state = (slot_state', outputs) ->
    cadence_slot_harvested_evidence_valid s slot_state ->
    cadence_slot_harvested_evidence_valid s slot_state'.
  Proof.
    intros Hstep Hstate.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)).
    2: {
      inversion Hstep; subst slot_state' outputs.
      exact Hstate.
    }
    destruct
      (cadence_try_fallback_metablock
         s (mss_fallback_votes slot_state)) as [fallback_mb |].
    all:
      try destruct
        (bool_decide
           (metablock_for_slot s fallback_mb = true /\
            cadence_valid_mvba_input fallback_mb = true)).
    all:
      destruct
        (fast_metablock_from_evidence
           s (mss_evidence slot_state)) as [fast_mb |].
    all:
      try destruct
        (bool_decide
           (cadence_valid_fast_metablock fast_mb = true /\
            cadence_valid_mvba_input fast_mb = true)).
    all:
      inversion Hstep; subst slot_state' outputs; clear Hstep;
      exact Hstate.
  Qed.

  Lemma cadence_slot_fallback_phase_preserves_harvested_evidence
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    slot_fallback_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me now s slot_state = (slot_state', sent) ->
    cadence_slot_harvested_evidence_valid s slot_state ->
    cadence_slot_harvested_evidence_valid s slot_state'.
  Proof.
    intros Hstep Hstate.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true)).
    2: {
      inversion Hstep; subst slot_state' sent.
      exact Hstate.
    }
    destruct
      (fallback_vote_and_messages_for
         validators fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         me s slot_state) as [vote sent_chunks] eqn:Hvote.
    inversion Hstep; subst slot_state' sent; clear Hstep.
    assert
      (Hvote_fields :
        fallback_vote_slot vote = s /\
        fallback_vote_voter vote = me).
    {
      eapply mcp_liveness_fallback_vote_and_messages_for_slot_voter.
      exact Hvote.
    }
    assert
      (Hvote_valid :
        cadence_valid_fallback_vote me vote = true).
    {
      eapply cadence_fallback_vote_and_messages_valid.
      {
        apply validators_all.
      }
      {
        exact Hstate.
      }
      {
        intros proposer root proposer_signature Hdecoded.
        eapply decode_authentic.
        exact Hdecoded.
      }
      {
        exact Hvote.
      }
    }
    cbn [cadence_slot_harvested_evidence_valid mss_evidence].
    eapply cadence_record_fallback_vote_harvested_evidence.
    {
      exact (proj1 Hvote_fields).
    }
    {
      rewrite (proj2 Hvote_fields).
      exact Hvote_valid.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_initial_local_harvested_evidence_valid :
    cadence_local_harvested_evidence_valid
      (@initial_mcp_local_state
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT).
  Proof.
    intros s.
    unfold cadence_slot_harvested_evidence_valid.
    cbn [get_slot_state initial_mcp_local_state lookup_slot_state
      initial_slot_state mss_evidence].
    apply fallback_harvested_valid_nil.
  Qed.

  Lemma cadence_put_slot_state_preserves_harvested_evidence
      (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (st :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT) :
    cadence_local_harvested_evidence_valid st ->
    cadence_slot_harvested_evidence_valid s slot_state ->
    cadence_local_harvested_evidence_valid
      (put_slot_state s slot_state st).
  Proof.
    intros Hstate Hslot candidate.
    destruct (decide (candidate = s)) as [-> | Hneq].
    {
      rewrite mcp_liveness_get_put_slot_state_eq.
      exact Hslot.
    }
    {
      rewrite mcp_liveness_get_put_slot_state_neq by exact Hneq.
      exact (Hstate candidate).
    }
  Qed.

  Lemma cadence_process_fast_metablock_preserves_harvested_evidence
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    cadence_valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    process_fast_metablock
      validators recover_proposals
      cadence_validator_sign_commit_entries
      me s mb slot_state = (slot_state', outputs, sent) ->
    cadence_slot_harvested_evidence_valid s slot_state ->
    cadence_slot_harvested_evidence_valid s slot_state'.
  Proof.
    intros Hvalid Hslot Hstep Hstate.
    assert
      (Hmb :
        fallback_harvested_valid
          validators cadence_validator_sign_entry
          s (metablock_evidence mb)).
    {
      rewrite <- Hslot.
      apply cadence_valid_fast_metablock_harvested_evidence.
      exact Hvalid.
    }
    assert
      (Hmerged :
        fallback_harvested_valid
          validators cadence_validator_sign_entry
          s (metablock_evidence mb ++ mss_evidence slot_state)).
    {
      apply cadence_fallback_harvested_valid_app.
      {
        exact Hmb.
      }
      {
        exact Hstate.
      }
    }
    assert
      (Hevidence :
        mss_evidence slot_state' =
        metablock_evidence mb ++ mss_evidence slot_state).
    {
      unfold process_fast_metablock in Hstep.
      repeat
        match type of Hstep with
        | context [if ?condition then _ else _] =>
            destruct condition eqn:?
        end;
        inversion Hstep;
        subst;
        clear Hstep;
        repeat
          match goal with
          | |- context [record_commit_vote ?vote ?state] =>
              unfold record_commit_vote;
              destruct
                (commit_vote_seen vote (mss_commit_votes state))
          end;
        cbn [set_path_vote_fast mss_evidence];
        reflexivity.
    }
    unfold cadence_slot_harvested_evidence_valid in *.
    rewrite Hevidence.
    exact Hmerged.
  Qed.

  Lemma
      cadence_process_fast_metablock_and_due_mvba_preserves_harvested_evidence
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    cadence_valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s mb slot_state = (slot_state', outputs, sent) ->
    cadence_slot_harvested_evidence_valid s slot_state ->
    cadence_slot_harvested_evidence_valid s slot_state'.
  Proof.
    intros Hvalid Hslot Hprocess Hstate.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock
         validators recover_proposals cadence_validator_sign_commit_entries
         me s mb slot_state)
      as [[slot_state1 outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap cadence_valid_fast_metablock cadence_valid_mvba_input
         cadence_try_fallback_metablock now s slot_state1)
      as [slot_state2 outputs_mvba] eqn:Hmvba.
    inversion Hprocess; subst slot_state' outputs sent; clear Hprocess.
    eapply cadence_slot_mvba_phase_preserves_harvested_evidence.
    {
      exact Hmvba.
    }
    {
      eapply cadence_process_fast_metablock_preserves_harvested_evidence.
      {
        exact Hvalid.
      }
      {
        exact Hslot.
      }
      {
        exact Hfast.
      }
      {
        exact Hstate.
      }
    }
  Qed.

  Lemma cadence_slot_phase_preserves_harvested_evidence
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    slot_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    cadence_local_harvested_evidence_valid st ->
    cadence_local_harvested_evidence_valid st'.
  Proof.
    intros Hstep Hstate.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    2: {
      inversion Hstep; subst outputs st' sent.
      exact Hstate.
    }
    destruct
      (slot_vote_phase_step
         validators decrypt_share cadence_validator_sign_entry
         me now s (get_slot_state s st))
      as [slot_state1 sent_vote] eqn:Hvote.
    destruct
      (slot_fallback_phase_step
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         fallback_decoded_root
         cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         me now s slot_state1)
      as [slot_state2 sent_fallback] eqn:Hfallback.
    destruct
      (slot_mvba_phase_step
         phase_gap cadence_valid_fast_metablock cadence_valid_mvba_input
         cadence_try_fallback_metablock now s slot_state2)
      as [slot_state3 outputs_mvba] eqn:Hmvba.
    inversion Hstep; subst outputs st' sent; clear Hstep.
    eapply cadence_put_slot_state_preserves_harvested_evidence.
    {
      exact Hstate.
    }
    {
      eapply cadence_slot_mvba_phase_preserves_harvested_evidence.
      {
        exact Hmvba.
      }
      {
        eapply cadence_slot_fallback_phase_preserves_harvested_evidence.
        {
          exact decode_authentic.
        }
        {
          exact Hfallback.
        }
        {
          eapply cadence_slot_vote_phase_preserves_harvested_evidence.
          {
            exact Hvote.
          }
          {
            exact (Hstate s).
          }
        }
      }
    }
  Qed.

  Lemma cadence_slot_fallback_phase_sent_vote_valid
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (me dst : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (vote : FallbackVoteMessageT) :
    slot_fallback_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me now s slot_state = (slot_state', sent) ->
    cadence_slot_harvested_evidence_valid s slot_state ->
    In (dst, MMsgFallbackVote vote) sent ->
    fallback_vote_voter vote = me /\
    cadence_valid_fallback_vote me vote = true.
  Proof.
    intros Hstep Hstate Hin.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true)).
    2: {
      inversion Hstep; subst slot_state' sent.
      contradiction.
    }
    destruct
      (fallback_vote_and_messages_for
         validators fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         me s slot_state)
      as [fallback_vote sent_chunks] eqn:Hfallback.
    inversion Hstep; subst slot_state' sent; clear Hstep.
    apply List.in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    {
      destruct
        (@cadence_fallback_vote_extra_messages_are_chunks
           Validator Root Chunk MerkleProof Share Sig MvbaCert PrivateKey _
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           validator_private_key sign
           me s slot_state fallback_vote sent_chunks
           Hfallback dst (MMsgFallbackVote vote) Hin)
        as [chunk Heq].
      discriminate Heq.
    }
    {
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq _]].
      inversion Heq; subst receiver vote.
      split.
      {
        eapply mcp_liveness_fallback_vote_and_messages_for_slot_voter.
        exact Hfallback.
      }
      {
        eapply cadence_fallback_vote_and_messages_valid.
        {
          apply validators_all.
        }
        {
          exact Hstate.
        }
        {
          intros proposer root proposer_signature Hdecoded.
          eapply decode_authentic.
          exact Hdecoded.
        }
        {
          exact Hfallback.
        }
      }
    }
  Qed.

  Lemma cadence_slot_phase_sent_fallback_vote_valid
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (vote : FallbackVoteMessageT) :
    slot_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    cadence_local_harvested_evidence_valid st ->
    In (dst, MMsgFallbackVote vote) sent ->
    fallback_vote_voter vote = me /\
    cadence_valid_fallback_vote me vote = true.
  Proof.
    intros Hstep Hstate Hin.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    2: {
      inversion Hstep; subst outputs st' sent.
      contradiction.
    }
    destruct
      (slot_vote_phase_step
         validators decrypt_share cadence_validator_sign_entry
         me now s (get_slot_state s st))
      as [slot_state1 sent_vote] eqn:Hvote.
    destruct
      (slot_fallback_phase_step
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         fallback_decoded_root
         cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         me now s slot_state1)
      as [slot_state2 sent_fallback] eqn:Hfallback.
    destruct
      (slot_mvba_phase_step
         phase_gap cadence_valid_fast_metablock cadence_valid_mvba_input
         cadence_try_fallback_metablock now s slot_state2)
      as [slot_state3 outputs_mvba] eqn:Hmvba.
    inversion Hstep; subst outputs st' sent; clear Hstep.
    apply List.in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    {
      exfalso.
      eapply cadence_slot_vote_phase_sends_no_fallback_vote.
      {
        exact Hvote.
      }
      {
        exact Hin.
      }
    }
    {
      eapply cadence_slot_fallback_phase_sent_vote_valid.
      {
        exact decode_authentic.
      }
      {
        exact Hfallback.
      }
      {
        eapply cadence_slot_vote_phase_preserves_harvested_evidence.
        {
          exact Hvote.
        }
        {
          exact (Hstate s).
        }
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_same_slots_preserves_harvested_evidence
      (st st' :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT) :
    (forall s, get_slot_state s st' = get_slot_state s st) ->
    cadence_local_harvested_evidence_valid st ->
    cadence_local_harvested_evidence_valid st'.
  Proof.
    intros Hslots Hstate s.
    rewrite Hslots.
    exact (Hstate s).
  Qed.

  Lemma cadence_same_slot_evidence_preserves_harvested_evidence
      (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mss_evidence slot_state' = mss_evidence slot_state ->
    cadence_slot_harvested_evidence_valid s slot_state ->
    cadence_slot_harvested_evidence_valid s slot_state'.
  Proof.
    intros Hevidence Hstate.
    unfold cadence_slot_harvested_evidence_valid in *.
    rewrite Hevidence.
    exact Hstate.
  Qed.

  Lemma cadence_record_chunk_preserves_harvested_evidence
      (eligible : bool) (chunk : ChunkMessageT) (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_slot_harvested_evidence_valid s slot_state ->
    cadence_slot_harvested_evidence_valid
      s (record_chunk eligible chunk slot_state).
  Proof.
    intro Hstate.
    eapply cadence_same_slot_evidence_preserves_harvested_evidence.
    {
      unfold record_chunk.
      destruct (chunk_seen chunk (mss_chunks slot_state)); [reflexivity |].
      destruct
        (eligible && negb (mss_own_vote_sent slot_state));
        [ destruct (chunk_seen chunk (mss_vote_chunks slot_state))
        | ];
        reflexivity.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_record_vote_preserves_harvested_evidence
      (vote : VoteMessageT) (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_slot_harvested_evidence_valid s slot_state ->
    cadence_slot_harvested_evidence_valid s (record_vote vote slot_state).
  Proof.
    intro Hstate.
    eapply cadence_same_slot_evidence_preserves_harvested_evidence.
    {
      unfold record_vote.
      destruct (vote_seen vote (mss_votes slot_state)); reflexivity.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_record_commit_vote_preserves_harvested_evidence
      (vote : CommitVoteRecordT) (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_slot_harvested_evidence_valid s slot_state ->
    cadence_slot_harvested_evidence_valid
      s (record_commit_vote vote slot_state).
  Proof.
    intro Hstate.
    eapply cadence_same_slot_evidence_preserves_harvested_evidence.
    {
      unfold record_commit_vote.
      destruct
        (commit_vote_seen vote (mss_commit_votes slot_state));
        reflexivity.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_record_fallback_commit_vote_preserves_harvested_evidence
      (vote :
        @FallbackCommitVoteRecord Validator Root Sig)
      (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_slot_harvested_evidence_valid s slot_state ->
    cadence_slot_harvested_evidence_valid
      s (record_fallback_commit_vote vote slot_state).
  Proof.
    intro Hstate.
    eapply cadence_same_slot_evidence_preserves_harvested_evidence.
    {
      unfold record_fallback_commit_vote.
      destruct
        (fallback_commit_vote_seen
           vote (mss_fallback_commit_votes slot_state));
        reflexivity.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_mark_slot_finalized_preserves_harvested_evidence
      (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_slot_harvested_evidence_valid s slot_state ->
    cadence_slot_harvested_evidence_valid
      s (mark_slot_finalized slot_state).
  Proof.
    intro Hstate.
    eapply cadence_same_slot_evidence_preserves_harvested_evidence.
    {
      reflexivity.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_buffer_message_preserves_harvested_evidence
      (should_buffer : bool) (s : SlotT) (src : Validator)
      (msg :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (st :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT) :
    cadence_local_harvested_evidence_valid st ->
    cadence_local_harvested_evidence_valid
      (buffer_message_for_slot should_buffer s src msg st).
  Proof.
    intro Hstate.
    unfold buffer_message_for_slot.
    eapply cadence_put_slot_state_preserves_harvested_evidence.
    {
      exact Hstate.
    }
    {
      eapply cadence_same_slot_evidence_preserves_harvested_evidence.
      {
        reflexivity.
      }
      {
        exact (Hstate s).
      }
    }
  Qed.

  Lemma cadence_set_pending_preserves_harvested_evidence
      (pending : list ProposalT)
      (st :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT) :
    cadence_local_harvested_evidence_valid st ->
    cadence_local_harvested_evidence_valid
      (set_pending_proposals pending st).
  Proof.
    apply cadence_same_slots_preserves_harvested_evidence.
    intros s.
    reflexivity.
  Qed.

  Lemma cadence_add_pending_preserves_harvested_evidence
      (proposal : ProposalT)
      (st :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT) :
    cadence_local_harvested_evidence_valid st ->
    cadence_local_harvested_evidence_valid
      (add_pending_proposal proposal st).
  Proof.
    apply cadence_same_slots_preserves_harvested_evidence.
    intros s.
    apply cadence_get_slot_state_add_pending_proposal.
  Qed.

  Lemma cadence_open_slot_preserves_harvested_evidence
      (opened : SlotT)
      (st :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT) :
    cadence_local_harvested_evidence_valid st ->
    cadence_local_harvested_evidence_valid
      (open_slot_and_skip_lower opened st).
  Proof.
    apply cadence_same_slots_preserves_harvested_evidence.
    intros s.
    apply cadence_get_slot_state_open_slot_and_skip_lower.
  Qed.

  Lemma cadence_remember_finalization_preserves_harvested_evidence
      (cert :
        @RetainedFinalizationCertificate
          Validator Root Sig FastCommitCertT)
      (st :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT) :
    cadence_local_harvested_evidence_valid st ->
    cadence_local_harvested_evidence_valid
      (remember_finalization_certificate cert st).
  Proof.
    apply cadence_same_slots_preserves_harvested_evidence.
    intros s.
    reflexivity.
  Qed.

  Lemma cadence_finalize_retained_preserves_harvested_evidence
      (cert :
        @RetainedFinalizationCertificate
          Validator Root Sig FastCommitCertT)
      (st st' :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    finalize_retained_certificate validators recover_proposals cert st =
      (outputs, st', sent) ->
    cadence_local_harvested_evidence_valid st ->
    cadence_local_harvested_evidence_valid st'.
  Proof.
    intros Hfinalize Hstate.
    unfold finalize_retained_certificate in Hfinalize.
    destruct
      (emit_finalization_outputs
         (retained_finalization_slot cert)
         (recover_proposals
            (retained_finalization_slot cert)
            (retained_finalization_entries cert))
         st)
      as [emitted emitted_state] eqn:Hemit.
    inversion Hfinalize; subst outputs st' sent; clear Hfinalize.
    eapply cadence_put_slot_state_preserves_harvested_evidence.
    {
      eapply cadence_same_slots_preserves_harvested_evidence.
      2: {
        exact Hstate.
      }
      intros s.
      unfold emit_finalization_outputs in Hemit.
      inversion Hemit; subst emitted emitted_state.
      reflexivity.
    }
    {
      eapply cadence_mark_slot_finalized_preserves_harvested_evidence.
      eapply cadence_same_slots_preserves_harvested_evidence.
      2: {
        exact Hstate.
      }
      intros s.
      unfold emit_finalization_outputs in Hemit.
      inversion Hemit; subst emitted emitted_state.
      reflexivity.
    }
  Qed.

  Lemma cadence_honest_input_preserves_harvested_evidence
      (me : Validator)
      (inp :
        @McpInput Validator Payload Root Sig MvbaCert)
      (st st' :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    honest_input_handler
      validators recover_proposals
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    cadence_local_harvested_evidence_valid st ->
    cadence_local_harvested_evidence_valid st'.
  Proof.
    intros Hhandler Hstate.
    destruct inp as [proposal | opened | s mb cert].
    {
      unfold honest_input_handler in Hhandler.
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)).
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply cadence_add_pending_preserves_harvested_evidence.
        exact Hstate.
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hstate.
      }
    }
    {
      unfold honest_input_handler in Hhandler.
      destruct (slot_opened opened st || slot_resolved opened st).
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hstate.
      }
      remember (open_slot_and_skip_lower opened st) as st_open eqn:Hopen.
      assert
        (Hopen_valid : cadence_local_harvested_evidence_valid st_open).
      {
        subst st_open.
        apply cadence_open_slot_preserves_harvested_evidence.
        exact Hstate.
      }
      destruct
        (finalization_certificate_for
           opened (mls_finalization_certificates st_open))
        as [retained |] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries
             cadence_valid_fast_commit_certificate retained).
        {
          destruct
            (finalize_retained_certificate
               validators recover_proposals retained st_open)
            as [[final_outputs final_state] final_sent] eqn:Hfinalize.
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          eapply cadence_finalize_retained_preserves_harvested_evidence.
          {
            exact Hfinalize.
          }
          {
            exact Hopen_valid.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hopen_valid.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hopen_valid.
      }
    }
    {
      unfold honest_input_handler in Hhandler.
      destruct
        (bool_decide
           (cadence_valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = s /\
            active_participating s st = true /\
            mss_mvba_invoked (get_slot_state s st) = true /\
            slot_finalized s st = false)).
      all:
        inversion Hhandler; subst outputs st' sent; clear Hhandler;
        exact Hstate.
    }
  Qed.

  Lemma cadence_honest_timer_preserves_harvested_evidence
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (now : LocalTime) (me : Validator)
      (tm : @McpTimer Validator)
      (st st' :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (commands : list (timer_command (@McpTimer Validator))) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      now me tm st = (outputs, st', sent, commands) ->
    cadence_local_harvested_evidence_valid st ->
    cadence_local_harvested_evidence_valid st'.
  Proof.
    intros Hhandler Hstate.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s | s | s | s].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_slot_start_proposals
           validators network_delta
           proposal_root proposal_chunk proposal_merkle_proof
           cadence_validator_sign_proposal_root
           me now s st (mls_pending_proposals st))
        as [remaining proposals] eqn:Hpartition.
      inversion Hhandler; subst outputs st' sent commands; clear Hhandler.
      apply cadence_set_pending_preserves_harvested_evidence.
      exact Hstate.
    }
    all:
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           me now s st)
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst outputs st' sent commands; clear Hhandler;
      eapply cadence_slot_phase_preserves_harvested_evidence;
      [ exact decode_authentic | exact Hphase | exact Hstate ].
  Qed.

  Lemma cadence_honest_timer_sent_fallback_vote_valid
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (now : LocalTime) (me dst : Validator)
      (tm : @McpTimer Validator)
      (st st' :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (commands : list (timer_command (@McpTimer Validator)))
      (vote : FallbackVoteMessageT) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      now me tm st = (outputs, st', sent, commands) ->
    cadence_local_harvested_evidence_valid st ->
    In (dst, MMsgFallbackVote vote) sent ->
    fallback_vote_voter vote = me /\
    cadence_valid_fallback_vote me vote = true.
  Proof.
    intros Hhandler Hstate Hin.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s | s | s | s].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_slot_start_proposals
           validators network_delta
           proposal_root proposal_chunk proposal_merkle_proof
           cadence_validator_sign_proposal_root
           me now s st (mls_pending_proposals st))
        as [remaining proposals] eqn:Hpartition.
      inversion Hhandler; subst outputs st' sent commands; clear Hhandler.
      destruct
        (@cadence_partition_slot_start_proposals_messages_are_chunks
           Validator Payload Root Chunk MerkleProof Share Sig MvbaCert
           PrivateKey _
           validators network_delta
           proposal_root proposal_chunk proposal_merkle_proof
           validator_private_key sign
           me now s st (mls_pending_proposals st)
           remaining proposals Hpartition
           dst (MMsgFallbackVote vote) Hin)
        as [chunk Heq].
      discriminate Heq.
    }
    all:
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           me now s st)
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst outputs st' sent commands; clear Hhandler;
      eapply cadence_slot_phase_sent_fallback_vote_valid;
      [ exact decode_authentic | exact Hphase | exact Hstate | exact Hin ].
  Qed.

  Lemma cadence_honest_startup_preserves_harvested_evidence
      (me : Validator)
      (st st' :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (commands : list (timer_command (@McpTimer Validator))) :
    honest_startup_handler me st = (outputs, st', sent, commands) ->
    cadence_local_harvested_evidence_valid st ->
    cadence_local_harvested_evidence_valid st'.
  Proof.
    intros Hhandler Hstate.
    inversion Hhandler; subst outputs st' sent commands.
    exact Hstate.
  Qed.

  Lemma cadence_honest_protocol_message_preserves_harvested_evidence
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (now : LocalTime) (me src : Validator)
      (msg :
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)
      (st st' :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    honest_protocol_message_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    cadence_local_harvested_evidence_valid st ->
    cadence_local_harvested_evidence_valid st'.
  Proof.
    intros Hhandler Hstate.
    destruct msg as
      [chunk
      | vote
      | fast_s fast_mb
      | commit_vote
      | fast_commit_s fast_commit_entries fast_commit_cert
      | fallback_vote
      | fallback_commit_vote
      | fallback_commit_s fallback_commit_entries fallback_commit_cert
      | commit_s commit_mb commit_cert
      | replay_src replay_msg].
    {
      simpl in Hhandler.
      destruct (valid_chunk_message chunk).
      2: {
        inversion Hhandler; subst outputs st' sent.
        exact Hstate.
      }
      destruct
        (bool_decide
           (chunk_seen
              chunk
              (mss_chunks
                 (get_slot_state
                    (chunk_header_slot (chunk_message_header chunk)) st)) =
            false)).
      2: {
        inversion Hhandler; subst outputs st' sent.
        exact Hstate.
      }
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_put_slot_state_preserves_harvested_evidence.
      {
        exact Hstate.
      }
      {
        apply cadence_record_chunk_preserves_harvested_evidence.
        apply Hstate.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard.
      2: {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply cadence_buffer_message_preserves_harvested_evidence.
        exact Hstate.
      }
      set (s := vote_message_slot vote) in *.
      set (slot_state0 := get_slot_state s st) in *.
      set
        (slot_state :=
           if vote_seen vote (mss_votes slot_state0)
           then slot_state0
           else record_vote vote slot_state0) in *.
      assert
        (Hslot :
          cadence_slot_harvested_evidence_valid s slot_state).
      {
        subst slot_state slot_state0.
        destruct
          (vote_seen vote (mss_votes (get_slot_state s st))).
        {
          apply Hstate.
        }
        {
          apply cadence_record_vote_preserves_harvested_evidence.
          apply Hstate.
        }
      }
      assert
        (Hput :
          cadence_local_harvested_evidence_valid
            (put_slot_state s slot_state st)).
      {
        apply cadence_put_slot_state_preserves_harvested_evidence;
          assumption.
      }
      destruct
        (cadence_try_fast_metablock s (mss_votes slot_state))
        as [mb |] eqn:Hfast.
      2: {
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             cadence_validator_sign_entry
             cadence_validator_sign_fallback_entry
             cadence_validator_sign_fallback_slot
             cadence_valid_fast_metablock cadence_valid_mvba_input
             cadence_try_fallback_metablock
             me now s (put_slot_state s slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply cadence_slot_phase_preserves_harvested_evidence;
          [exact decode_authentic | exact Hphase | exact Hput].
      }
      destruct
        (bool_decide
           (metablock_for_slot s mb = true /\
            cadence_valid_fast_metablock mb = true))
        eqn:Hfast_valid.
      2: {
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             cadence_validator_sign_entry
             cadence_validator_sign_fallback_entry
             cadence_validator_sign_fallback_slot
             cadence_valid_fast_metablock cadence_valid_mvba_input
             cadence_try_fallback_metablock
             me now s (put_slot_state s slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply cadence_slot_phase_preserves_harvested_evidence;
          [exact decode_authentic | exact Hphase | exact Hput].
      }
      apply bool_decide_eq_true_1 in Hfast_valid.
      destruct Hfast_valid as [Hmb_slot Hmb_valid].
      unfold metablock_for_slot in Hmb_slot.
      apply bool_decide_eq_true_1 in Hmb_slot.
      destruct
        (process_fast_metablock_and_due_mvba
           validators phase_gap recover_proposals
           cadence_validator_sign_commit_entries
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           me now s mb slot_state)
        as [[fast_state fast_outputs] fast_sent] eqn:Hprocess.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_put_slot_state_preserves_harvested_evidence.
      {
        exact Hstate.
      }
      {
        eapply
          cadence_process_fast_metablock_and_due_mvba_preserves_harvested_evidence;
          [exact Hmb_valid | exact Hmb_slot | exact Hprocess | exact Hslot].
      }
    }
    {
      simpl in Hhandler.
      destruct
        (bool_decide
           (cadence_valid_fast_metablock fast_mb = true /\
            metablock_slot fast_mb = fast_s /\
            active_participating fast_s st = true))
        eqn:Hguard.
      2: {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply cadence_buffer_message_preserves_harvested_evidence.
        exact Hstate.
      }
      apply bool_decide_eq_true_1 in Hguard.
      destruct Hguard as [Hvalid [Hslot _Hactive]].
      destruct
        (process_fast_metablock_and_due_mvba
           validators phase_gap recover_proposals
           cadence_validator_sign_commit_entries
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           me now fast_s fast_mb (get_slot_state fast_s st))
        as [[fast_state fast_outputs] fast_sent] eqn:Hprocess.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_put_slot_state_preserves_harvested_evidence.
      {
        exact Hstate.
      }
      {
        eapply
          cadence_process_fast_metablock_and_due_mvba_preserves_harvested_evidence;
          [exact Hvalid | exact Hslot | exact Hprocess | apply Hstate].
      }
    }
    {
      simpl in Hhandler.
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter commit_vote) = true /\
            cadence_valid_commit_vote
              (commit_vote_voter commit_vote) commit_vote = true /\
            active_participating (commit_vote_slot commit_vote) st = true /\
            commit_vote_seen
              commit_vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot commit_vote) st)) =
              false)).
      2: {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply cadence_buffer_message_preserves_harvested_evidence.
        exact Hstate.
      }
      set (s := commit_vote_slot commit_vote) in *.
      set
        (slot_state :=
           record_commit_vote commit_vote (get_slot_state s st)) in *.
      assert
        (Hslot :
          cadence_slot_harvested_evidence_valid s slot_state).
      {
        subst slot_state.
        apply cadence_record_commit_vote_preserves_harvested_evidence.
        apply Hstate.
      }
      assert
        (Hput :
          cadence_local_harvested_evidence_valid
            (put_slot_state s slot_state st)).
      {
        apply cadence_put_slot_state_preserves_harvested_evidence;
          assumption.
      }
      destruct
        (cadence_try_fast_commit_certificate
           s (commit_vote_entries commit_vote)
           (mss_commit_votes slot_state))
        as [cert |].
      2: {
        inversion Hhandler; subst outputs st' sent.
        exact Hput.
      }
      destruct
        (bool_decide
           (cadence_valid_fast_commit_certificate
              s (commit_vote_entries commit_vote) cert = true)).
      2: {
        inversion Hhandler; subst outputs st' sent.
        exact Hput.
      }
      remember
        (@RetainedFastCommitCertificate
           Validator Root Sig FastCommitCertT
           s (commit_vote_entries commit_vote) cert)
        as retained.
      remember
        (remember_finalization_certificate
           retained (put_slot_state s slot_state st))
        as retained_state.
      assert
        (Hretained :
          cadence_local_harvested_evidence_valid retained_state).
      {
        subst retained_state.
        apply cadence_remember_finalization_preserves_harvested_evidence.
        exact Hput.
      }
      destruct
        (finalize_retained_certificate
           validators recover_proposals retained retained_state)
        as [[final_outputs final_state] final_sent] eqn:Hfinalize.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_finalize_retained_preserves_harvested_evidence;
        eassumption.
    }
    {
      simpl in Hhandler.
      destruct
        (bool_decide
           (cadence_valid_fast_commit_certificate
              fast_commit_s fast_commit_entries fast_commit_cert = true /\
            slot_finalized fast_commit_s st = false /\
            slot_skipped fast_commit_s st = false)).
      2: {
        inversion Hhandler; subst outputs st' sent.
        exact Hstate.
      }
      remember
        (@RetainedFastCommitCertificate
           Validator Root Sig FastCommitCertT
           fast_commit_s fast_commit_entries fast_commit_cert)
        as retained.
      remember (remember_finalization_certificate retained st) as retained_state.
      assert
        (Hretained :
          cadence_local_harvested_evidence_valid retained_state).
      {
        subst retained_state.
        apply cadence_remember_finalization_preserves_harvested_evidence.
        exact Hstate.
      }
      destruct (active_participating fast_commit_s st).
      2: {
        inversion Hhandler; subst outputs st' sent.
        exact Hretained.
      }
      destruct
        (finalize_retained_certificate
           validators recover_proposals retained retained_state)
        as [[final_outputs final_state] final_sent] eqn:Hfinalize.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_finalize_retained_preserves_harvested_evidence;
        eassumption.
    }
    {
      simpl in Hhandler.
      destruct
        (bool_decide
           (validator_member
              validators (fallback_vote_voter fallback_vote) = true /\
            cadence_valid_fallback_vote
              (fallback_vote_voter fallback_vote) fallback_vote = true /\
            active_participating (fallback_vote_slot fallback_vote) st = true))
        eqn:Hguard.
      2: {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply cadence_buffer_message_preserves_harvested_evidence.
        exact Hstate.
      }
      apply bool_decide_eq_true_1 in Hguard.
      destruct Hguard as [_Hmember [Hvalid _Hactive]].
      set (s := fallback_vote_slot fallback_vote) in *.
      set
        (slot_state :=
           record_fallback_vote fallback_vote (get_slot_state s st)) in *.
      assert
        (Hslot :
          cadence_slot_harvested_evidence_valid s slot_state).
      {
        subst slot_state.
        eapply cadence_record_fallback_vote_harvested_evidence.
        {
          reflexivity.
        }
        {
          exact Hvalid.
        }
        {
          apply Hstate.
        }
      }
      assert
        (Hput :
          cadence_local_harvested_evidence_valid
            (put_slot_state s slot_state st)).
      {
        apply cadence_put_slot_state_preserves_harvested_evidence;
          assumption.
      }
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           me now s (put_slot_state s slot_state st))
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_slot_phase_preserves_harvested_evidence;
        [exact decode_authentic | exact Hphase | exact Hput].
    }
    {
      simpl in Hhandler.
      destruct
        (bool_decide
           (validator_member
              validators
              (fallback_commit_vote_voter fallback_commit_vote) = true /\
            valid_fallback_commit_vote
              cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              (fallback_commit_vote_voter fallback_commit_vote)
              fallback_commit_vote = true /\
            active_participating
              (fallback_commit_vote_slot fallback_commit_vote) st = true)).
      2: {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply cadence_buffer_message_preserves_harvested_evidence.
        exact Hstate.
      }
      set (s := fallback_commit_vote_slot fallback_commit_vote) in *.
      set
        (slot_state :=
           record_fallback_commit_vote
             fallback_commit_vote (get_slot_state s st)) in *.
      assert
        (Hslot :
          cadence_slot_harvested_evidence_valid s slot_state).
      {
        subst slot_state.
        apply
          cadence_record_fallback_commit_vote_preserves_harvested_evidence.
        apply Hstate.
      }
      assert
        (Hput :
          cadence_local_harvested_evidence_valid
            (put_slot_state s slot_state st)).
      {
        apply cadence_put_slot_state_preserves_harvested_evidence;
          assumption.
      }
      destruct
        (try_fallback_commit_certificate
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           s (fallback_commit_vote_entries fallback_commit_vote)
           (mss_fallback_commit_votes slot_state))
        as [cert |].
      2: {
        inversion Hhandler; subst outputs st' sent.
        exact Hput.
      }
      destruct
        (fallback_commit_certificate_valid
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           s (fallback_commit_vote_entries fallback_commit_vote) cert).
      2: {
        inversion Hhandler; subst outputs st' sent.
        exact Hput.
      }
      remember
        (@RetainedFallbackCommitCertificate
           Validator Root Sig FastCommitCertT
           s (fallback_commit_vote_entries fallback_commit_vote) cert)
        as retained.
      remember
        (remember_finalization_certificate
           retained (put_slot_state s slot_state st))
        as retained_state.
      assert
        (Hretained :
          cadence_local_harvested_evidence_valid retained_state).
      {
        subst retained_state.
        apply cadence_remember_finalization_preserves_harvested_evidence.
        exact Hput.
      }
      destruct
        (finalize_retained_certificate
           validators recover_proposals retained retained_state)
        as [[final_outputs final_state] final_sent] eqn:Hfinalize.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_finalize_retained_preserves_harvested_evidence;
        eassumption.
    }
    {
      simpl in Hhandler.
      destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              fallback_commit_s fallback_commit_entries
              fallback_commit_cert = true /\
            slot_finalized fallback_commit_s st = false /\
            slot_skipped fallback_commit_s st = false)).
      2: {
        inversion Hhandler; subst outputs st' sent.
        exact Hstate.
      }
      remember
        (@RetainedFallbackCommitCertificate
           Validator Root Sig FastCommitCertT
           fallback_commit_s fallback_commit_entries fallback_commit_cert)
        as retained.
      remember (remember_finalization_certificate retained st) as retained_state.
      assert
        (Hretained :
          cadence_local_harvested_evidence_valid retained_state).
      {
        subst retained_state.
        apply cadence_remember_finalization_preserves_harvested_evidence.
        exact Hstate.
      }
      destruct (active_participating fallback_commit_s st).
      2: {
        inversion Hhandler; subst outputs st' sent.
        exact Hretained.
      }
      destruct
        (finalize_retained_certificate
           validators recover_proposals retained retained_state)
        as [[final_outputs final_state] final_sent] eqn:Hfinalize.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_finalize_retained_preserves_harvested_evidence;
        eassumption.
    }
    all:
      simpl in Hhandler;
      inversion Hhandler; subst outputs st' sent;
      exact Hstate.
  Qed.

  Lemma cadence_honest_net_preserves_harvested_evidence
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (now : LocalTime) (me src : Validator)
      (msg :
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)
      (st st' :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    cadence_local_harvested_evidence_valid st ->
    cadence_local_harvested_evidence_valid st'.
  Proof.
    intros Hhandler Hstate.
    unfold honest_net_handler in Hhandler.
    eapply cadence_honest_protocol_message_preserves_harvested_evidence.
    {
      exact decode_authentic.
    }
    {
      exact Hhandler.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_honest_net_sent_fallback_vote_valid
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (now : LocalTime) (me src dst : Validator)
      (msg :
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)
      (st st' :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (vote : FallbackVoteMessageT) :
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    cadence_local_harvested_evidence_valid st ->
    In (dst, MMsgFallbackVote vote) sent ->
    cadence_valid_fallback_vote me vote = true.
  Proof.
    intros Hhandler Hstate Hin.
    unfold honest_net_handler in Hhandler.
    cbn zeta in Hhandler.
    remember
      (erm_message (effective_received_message src msg))
      as effective_msg eqn:Heffective_msg in Hhandler.
    destruct effective_msg as
      [chunk | incoming_vote | fast_slot mb | incoming_commit_vote |
       qc_slot entries cert | incoming_fallback_vote |
       incoming_fallback_commit_vote | fallback_qc_slot fallback_entries
       fallback_cert | commit_slot commit_mb commit_cert |
       original_src buffered].
    all: simpl in Hhandler.
    {
      destruct (valid_chunk_message chunk).
      {
        set
          (msg_slot :=
             chunk_header_slot (chunk_message_header chunk)) in *.
        set (slot_state := get_slot_state msg_slot st) in *.
        destruct
          (bool_decide
             (chunk_seen chunk (mss_chunks slot_state) = false));
          inversion Hhandler; subst; clear Hhandler;
          contradiction.
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        contradiction.
      }
    }
    {
      set (msg_slot := vote_message_slot incoming_vote) in *.
      set (slot_state0 := get_slot_state msg_slot st) in *.
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter incoming_vote) =
              true /\
            valid_vote_message
              (vote_message_voter incoming_vote) incoming_vote = true /\
            active_participating msg_slot st = true)).
      2: {
        inversion Hhandler; subst; clear Hhandler.
        contradiction.
      }
      set
        (slot_state :=
           if vote_seen incoming_vote (mss_votes slot_state0)
           then slot_state0
           else record_vote incoming_vote slot_state0) in *.
      assert
        (Hslot :
          cadence_slot_harvested_evidence_valid msg_slot slot_state).
      {
        subst slot_state slot_state0.
        destruct
          (vote_seen
             incoming_vote
             (mss_votes (get_slot_state msg_slot st))).
        {
          apply Hstate.
        }
        {
          apply cadence_record_vote_preserves_harvested_evidence.
          apply Hstate.
        }
      }
      assert
        (Hput :
          cadence_local_harvested_evidence_valid
            (put_slot_state msg_slot slot_state st)).
      {
        apply cadence_put_slot_state_preserves_harvested_evidence;
          assumption.
      }
      destruct
        (cadence_try_fast_metablock msg_slot (mss_votes slot_state))
        as [mb |] eqn:Hfast.
      {
        destruct
          (bool_decide
             (metablock_for_slot msg_slot mb = true /\
              cadence_valid_fast_metablock mb = true)).
        {
          destruct
            (process_fast_metablock_and_due_mvba
               validators phase_gap recover_proposals
               cadence_validator_sign_commit_entries
               cadence_valid_fast_metablock cadence_valid_mvba_input
               cadence_try_fallback_metablock
               me now msg_slot mb slot_state)
            as [[slot_state_after fast_outputs] fast_sent]
            eqn:Hprocess.
          inversion Hhandler; subst; clear Hhandler.
          exfalso.
          eapply
            mcp_liveness_process_fast_metablock_and_due_mvba_no_fallback_vote.
          {
            exact Hprocess.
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
               cadence_validator_sign_entry
               cadence_validator_sign_fallback_entry
               cadence_validator_sign_fallback_slot
               cadence_valid_fast_metablock cadence_valid_mvba_input
               cadence_try_fallback_metablock
               me now msg_slot (put_slot_state msg_slot slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst; clear Hhandler.
          exact
            (proj2
               (cadence_slot_phase_sent_fallback_vote_valid
                  decode_authentic me dst now msg_slot vote
                  Hphase Hput Hin)).
        }
      }
      {
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             cadence_validator_sign_entry
             cadence_validator_sign_fallback_entry
             cadence_validator_sign_fallback_slot
             cadence_valid_fast_metablock cadence_valid_mvba_input
             cadence_try_fallback_metablock
             me now msg_slot (put_slot_state msg_slot slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst; clear Hhandler.
        exact
          (proj2
             (cadence_slot_phase_sent_fallback_vote_valid
                decode_authentic me dst now msg_slot vote
                Hphase Hput Hin)).
      }
    }
    {
      destruct
        (bool_decide
           (cadence_valid_fast_metablock mb = true /\
            metablock_slot mb = fast_slot /\
            active_participating fast_slot st = true)).
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap recover_proposals
             cadence_validator_sign_commit_entries
             cadence_valid_fast_metablock cadence_valid_mvba_input
             cadence_try_fallback_metablock
             me now fast_slot mb (get_slot_state fast_slot st))
          as [[slot_state_after fast_outputs] fast_sent] eqn:Hprocess.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        eapply
          mcp_liveness_process_fast_metablock_and_due_mvba_no_fallback_vote.
        {
          exact Hprocess.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        contradiction.
      }
    }
    {
      set (msg_slot := commit_vote_slot incoming_commit_vote) in *.
      set (slot_state0 := get_slot_state msg_slot st) in *.
      destruct
        (bool_decide
           (validator_member validators
              (commit_vote_voter incoming_commit_vote) = true /\
            cadence_valid_commit_vote
              (commit_vote_voter incoming_commit_vote)
              incoming_commit_vote = true /\
            active_participating msg_slot st = true /\
            commit_vote_seen incoming_commit_vote
              (mss_commit_votes slot_state0) = false)).
      {
        set
          (slot_state :=
             record_commit_vote incoming_commit_vote slot_state0) in *.
        destruct
          (cadence_try_fast_commit_certificate
             msg_slot (commit_vote_entries incoming_commit_vote)
             (mss_commit_votes slot_state))
          as [fast_cert |] eqn:Hcert.
        {
          destruct
            (bool_decide
               (cadence_valid_fast_commit_certificate
                  msg_slot (commit_vote_entries incoming_commit_vote)
                  fast_cert = true)).
          {
            pose proof
              (mcp_liveness_finalize_retained_certificate_sent_message
                 dst (MMsgFallbackVote vote) Hhandler Hin)
              as Hmessage.
            discriminate Hmessage.
          }
          {
            inversion Hhandler; subst; clear Hhandler.
            contradiction.
          }
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        contradiction.
      }
    }
    {
      destruct
        (bool_decide
           (cadence_valid_fast_commit_certificate
              qc_slot entries cert = true /\
            slot_finalized qc_slot st = false /\
            slot_skipped qc_slot st = false)).
      {
        set
          (retained :=
             @RetainedFastCommitCertificate
               Validator Root Sig FastCommitCertT
               qc_slot entries cert) in *.
        destruct (active_participating qc_slot st).
        {
          pose proof
            (mcp_liveness_finalize_retained_certificate_sent_message
               dst (MMsgFallbackVote vote) Hhandler Hin)
            as Hmessage.
          subst retained.
          discriminate Hmessage.
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        contradiction.
      }
    }
    {
      set (msg_slot := fallback_vote_slot incoming_fallback_vote) in *.
      set (slot_state0 := get_slot_state msg_slot st) in *.
      destruct
        (bool_decide
           (validator_member validators
              (fallback_vote_voter incoming_fallback_vote) = true /\
            cadence_valid_fallback_vote
              (fallback_vote_voter incoming_fallback_vote)
              incoming_fallback_vote = true /\
            active_participating msg_slot st = true))
        eqn:Hguard.
      {
        apply bool_decide_eq_true_1 in Hguard.
        destruct Hguard as [_Hmember [Hincoming_valid _Hactive]].
        set
          (slot_state :=
             record_fallback_vote
               incoming_fallback_vote slot_state0) in *.
        assert
          (Hslot :
            cadence_slot_harvested_evidence_valid msg_slot slot_state).
        {
          subst slot_state slot_state0.
          eapply cadence_record_fallback_vote_harvested_evidence.
          {
            reflexivity.
          }
          {
            exact Hincoming_valid.
          }
          {
            apply Hstate.
          }
        }
        assert
          (Hput :
            cadence_local_harvested_evidence_valid
              (put_slot_state msg_slot slot_state st)).
        {
          apply cadence_put_slot_state_preserves_harvested_evidence;
            assumption.
        }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             cadence_validator_sign_entry
             cadence_validator_sign_fallback_entry
             cadence_validator_sign_fallback_slot
             cadence_valid_fast_metablock cadence_valid_mvba_input
             cadence_try_fallback_metablock
             me now msg_slot (put_slot_state msg_slot slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst; clear Hhandler.
        exact
          (proj2
             (cadence_slot_phase_sent_fallback_vote_valid
                decode_authentic me dst now msg_slot vote
                Hphase Hput Hin)).
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        contradiction.
      }
    }
    {
      set
        (msg_slot :=
           fallback_commit_vote_slot incoming_fallback_commit_vote) in *.
      set
        (entries :=
           fallback_commit_vote_entries incoming_fallback_commit_vote) in *.
      set (slot_state0 := get_slot_state msg_slot st) in *.
      destruct
        (bool_decide
           (validator_member validators
              (fallback_commit_vote_voter incoming_fallback_commit_vote) =
                true /\
            valid_fallback_commit_vote
              cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              (fallback_commit_vote_voter incoming_fallback_commit_vote)
              incoming_fallback_commit_vote = true /\
            active_participating msg_slot st = true)).
      {
        set
          (slot_state :=
             record_fallback_commit_vote
               incoming_fallback_commit_vote slot_state0) in *.
        destruct
          (try_fallback_commit_certificate
             validators cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries
             msg_slot entries (mss_fallback_commit_votes slot_state))
          as [cert' |] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
               validators cadence_validator_sign_fallback_entry
               cadence_validator_sign_commit_entries
               msg_slot entries cert').
          {
            pose proof
              (mcp_liveness_finalize_retained_certificate_sent_message
                 dst (MMsgFallbackVote vote) Hhandler Hin)
              as Hmessage.
            discriminate Hmessage.
          }
          {
            inversion Hhandler; subst; clear Hhandler.
            contradiction.
          }
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        contradiction.
      }
    }
    {
      destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              fallback_qc_slot fallback_entries fallback_cert = true /\
            slot_finalized fallback_qc_slot st = false /\
            slot_skipped fallback_qc_slot st = false)).
      {
        set
          (retained :=
             @RetainedFallbackCommitCertificate
               Validator Root Sig FastCommitCertT
               fallback_qc_slot fallback_entries fallback_cert) in *.
        destruct (active_participating fallback_qc_slot st).
        {
          pose proof
            (mcp_liveness_finalize_retained_certificate_sent_message
               dst (MMsgFallbackVote vote) Hhandler Hin)
            as Hmessage.
          subst retained.
          discriminate Hmessage.
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        contradiction.
      }
    }
    all:
      inversion Hhandler; subst; clear Hhandler;
      contradiction.
  Qed.

  Lemma cadence_open_chorus_slot_preserves_harvested_evidence
      (me : Validator) (s : SlotT)
      (chorus chorus' :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (timers : list (timer_command (@McpTimer Validator))) :
    cadence_open_chorus_slot
      validators network_delta phase_gap clock_epsilon
      recover_proposals cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate
      me s chorus = (outputs, chorus', sent, timers) ->
    cadence_local_harvested_evidence_valid chorus ->
    cadence_local_harvested_evidence_valid chorus'.
  Proof.
    intros Hopen Hstate.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus).
    {
      inversion Hopen; subst outputs chorus' sent timers.
      exact Hstate.
    }
    remember (open_slot_and_skip_lower s chorus) as opened.
    assert
      (Hopened : cadence_local_harvested_evidence_valid opened).
    {
      subst opened.
      apply cadence_open_slot_preserves_harvested_evidence.
      exact Hstate.
    }
    destruct
      (finalization_certificate_for
         s (mls_finalization_certificates opened))
      as [cert |] eqn:Hcert.
    2: {
      inversion Hopen; subst outputs chorus' sent timers.
      exact Hopened.
    }
    destruct
      (retained_finalization_certificate_valid
         validators cadence_validator_sign_fallback_entry
         cadence_validator_sign_commit_entries
         cadence_valid_fast_commit_certificate cert).
    2: {
      inversion Hopen; subst outputs chorus' sent timers.
      exact Hopened.
    }
    destruct
      (finalize_retained_certificate
         validators recover_proposals cert opened)
      as [[final_outputs final_state] final_sent] eqn:Hfinalize.
    inversion Hopen; subst outputs chorus' sent timers.
    eapply cadence_finalize_retained_preserves_harvested_evidence.
    {
      exact Hfinalize.
    }
    {
      exact Hopened.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_preserves_harvested_evidence
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' :
        @McpLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (timers : list (timer_command (@McpTimer Validator))) :
    cadence_open_scheduled_prefix
      validators network_delta phase_gap clock_epsilon
      recover_proposals cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    cadence_local_harvested_evidence_valid chorus ->
    cadence_local_harvested_evidence_valid chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [|slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Hstate.
    {
      cbn [cadence_open_scheduled_prefix] in Hprefix.
      inversion Hprefix; subst outputs chorus' sent timers.
      exact Hstate.
    }
    cbn [cadence_open_scheduled_prefix] in Hprefix.
    destruct (bool_decide (slot_no <= target_slot_no)).
    {
      destruct
        (cadence_open_chorus_slot
           validators network_delta phase_gap clock_epsilon
           recover_proposals cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate me
           (acs_slot_at conductor_config slot_no) chorus)
        as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate conductor_config
           me target_slot_no rest chorus1)
        as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
      inversion Hprefix; subst outputs chorus' sent timers.
      eapply IH.
      {
        exact Hrest.
      }
      {
        eapply cadence_open_chorus_slot_preserves_harvested_evidence.
        {
          exact Hopen.
        }
        {
          exact Hstate.
        }
      }
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate conductor_config
           me target_slot_no rest chorus)
        as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
      inversion Hprefix; subst outputs chorus' sent timers.
      eapply IH.
      {
        exact Hrest.
      }
      {
        exact Hstate.
      }
    }
  Qed.

  Lemma cadence_composed_honest_net_preserves_harvested_evidence
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (now : LocalTime) (me src : Validator) (msg : CadenceMessageT)
      (st st' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    cadence_local_harvested_evidence_valid (cls_chorus st').
  Proof.
    intros Hhandler Hstate.
    unfold cadence_honest_net_handler in Hhandler.
    destruct
      (cadence_honest_net_handler_full
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         cadence_validator_sign_entry cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         cadence_validator_sign_commit_entries
         valid_chunk_message valid_vote_message cadence_valid_fast_metablock
         cadence_valid_commit_vote cadence_valid_fast_commit_certificate
         cadence_valid_fallback_vote cadence_valid_mvba_input
         cadence_try_fast_metablock cadence_try_fast_commit_certificate
         cadence_try_fallback_metablock conductor_config acs_decision_delay
         now me src msg st)
      as [[[full_outputs full_state] full_sent] full_timers]
      eqn:Hfull.
    inversion Hhandler; subst outputs st' sent; clear Hhandler.
    unfold cadence_honest_net_handler_full in Hfull.
    destruct msg as [chorus_msg | acs_msg].
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hfull; subst full_outputs full_state full_sent full_timers.
      assert (Hchorus : cls_chorus routed_state = chorus').
      {
        eapply cadence_finish_chorus_step_preserves_chorus.
        exact Hfinish.
      }
      rewrite Hchorus.
      eapply cadence_honest_net_preserves_harvested_evidence.
      {
        exact decode_authentic.
      }
      {
        exact Hmcp.
      }
      {
        exact Hstate.
      }
    }
    {
      destruct
        (cadence_acs_handle_message
           validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[routed_outputs routed_state] routed_timers] eqn:Hfinish.
      inversion Hfull; subst full_outputs full_state full_sent full_timers.
      assert (Hchorus : cls_chorus routed_state = cls_chorus st).
      {
        eapply cadence_finish_acs_step_preserves_chorus.
        exact Hfinish.
      }
      rewrite Hchorus.
      exact Hstate.
    }
  Qed.

  Lemma cadence_composed_honest_input_preserves_harvested_evidence
      (me : Validator) (inp :
        @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate cadence_valid_mvba_input
      valid_mvba_certificate conductor_config acs_decision_delay
      me inp st = (outputs, st', sent) ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    cadence_local_harvested_evidence_valid (cls_chorus st').
  Proof.
    intros Hhandler Hstate.
    unfold cadence_honest_input_handler in Hhandler.
    destruct inp as [proposal | now s mb cert].
    {
      destruct
        (honest_input_handler
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate cadence_valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      inversion Hhandler; subst outputs st' sent.
      cbn.
      eapply cadence_honest_input_preserves_harvested_evidence.
      {
        exact Hmcp.
      }
      {
        exact Hstate.
      }
    }
    {
      destruct
        (honest_input_handler
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate cadence_valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent.
      assert (Hchorus : cls_chorus routed_state = chorus').
      {
        eapply cadence_finish_chorus_step_preserves_chorus.
        exact Hfinish.
      }
      rewrite Hchorus.
      eapply cadence_honest_input_preserves_harvested_evidence.
      {
        exact Hmcp.
      }
      {
        exact Hstate.
      }
    }
  Qed.

  Lemma cadence_composed_honest_startup_preserves_harvested_evidence
      (me : Validator)
      (st st' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, commands) ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    cadence_local_harvested_evidence_valid (cls_chorus st').
  Proof.
    intros Hhandler Hstate.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    remember
      (cadence_route_conductor_outputs
         validators conductor_config acs_decision_delay
         me 0 conductor_outputs conductor' (cls_acs st))
      as routed.
    inversion Hhandler; subst outputs st' sent commands.
    exact Hstate.
  Qed.

  Lemma cadence_composed_honest_timer_preserves_harvested_evidence
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (now : LocalTime) (me : Validator)
      (tm : @CadenceTimer Validator)
      (st st' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, commands) ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    cadence_local_harvested_evidence_valid (cls_chorus st').
  Proof.
    intros Hhandler Hstate.
    unfold cadence_honest_timer_handler in Hhandler.
    destruct tm as [chorus_timer | s | window].
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timers] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent commands.
      assert (Hchorus : cls_chorus routed_state = chorus').
      {
        eapply cadence_finish_chorus_step_preserves_chorus.
        exact Hfinish.
      }
      rewrite Hchorus.
      eapply cadence_honest_timer_preserves_harvested_evidence.
      {
        exact decode_authentic.
      }
      {
        exact Hmcp.
      }
      {
        exact Hstate.
      }
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timers] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent commands.
      assert (Hchorus : cls_chorus routed_state = chorus').
      {
        eapply cadence_finish_chorus_step_preserves_chorus.
        exact Hfinish.
      }
      rewrite Hchorus.
      eapply cadence_open_scheduled_prefix_preserves_harvested_evidence.
      {
        exact Hopen.
      }
      {
        exact Hstate.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[routed_outputs routed_state] routed_timers] eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent commands.
      assert (Hchorus : cls_chorus routed_state = cls_chorus st).
      {
        eapply cadence_finish_acs_step_preserves_chorus.
        exact Hfinish.
      }
      rewrite Hchorus.
      exact Hstate.
    }
  Qed.

  Lemma cadence_composed_honest_net_sent_fallback_vote_valid
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (now : LocalTime) (me src dst : Validator)
      (msg : CadenceMessageT)
      (st st' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : FallbackVoteMessageT) :
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    In (dst, CMsgChorus (MMsgFallbackVote vote)) sent ->
    cadence_valid_fallback_vote me vote = true.
  Proof.
    intros Hhandler Hstate Hin.
    destruct msg as [chorus_msg | acs_msg].
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        pose proof
          (cadence_wrap_mcp_sent_chorus_inv
             mcp_sent dst (MMsgFallbackVote vote) Hin)
          as Hmcp_sent.
        eapply cadence_honest_net_sent_fallback_vote_valid.
        {
          exact decode_authentic.
        }
        {
          exact Hmcp.
        }
        {
          exact Hstate.
        }
        {
          exact Hmcp_sent.
        }
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent.
        {
          exact Hfinish.
        }
        {
          exact Hin.
        }
      }
    }
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] commands] eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      exfalso.
      eapply cadence_wrap_acs_sent_no_chorus.
      exact Hin.
    }
  Qed.

  Lemma cadence_composed_honest_timer_sent_fallback_vote_valid
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (now : LocalTime) (me dst : Validator)
      (tm : @CadenceTimer Validator)
      (st st' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command (@CadenceTimer Validator)))
      (vote : FallbackVoteMessageT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, commands) ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    In (dst, CMsgChorus (MMsgFallbackVote vote)) sent ->
    cadence_valid_fallback_vote me vote = true.
  Proof.
    intros Hhandler Hstate Hin.
    destruct tm as [chorus_timer | open_slot | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        pose proof
          (cadence_wrap_mcp_sent_chorus_inv
             mcp_sent dst (MMsgFallbackVote vote) Hin)
          as Hmcp_in.
        eapply cadence_honest_timer_sent_fallback_vote_valid.
        {
          exact decode_authentic.
        }
        {
          exact Hmcp.
        }
        {
          exact Hstate.
        }
        {
          exact Hmcp_in.
        }
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_open_scheduled_prefix
           (MvbaCert:=MvbaCert)
           validators network_delta phase_gap clock_epsilon
           recover_proposals cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate conductor_config
           me (slot_number open_slot)
           (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        pose proof
          (cadence_wrap_mcp_sent_chorus_inv
             mcp_sent dst (MMsgFallbackVote vote) Hin)
          as Hmcp_in.
        destruct
          (@cadence_open_scheduled_prefix_sent_certificate_message
             Validator Payload Root Chunk MerkleProof Share Sig MvbaCert
             PrivateKey _ _ _
             validators network_delta phase_gap clock_epsilon
             recover_proposals validator_private_key sign
             window_size readiness_threshold slot_period slot_proposers_at
             me dst (slot_number open_slot)
             (acs_scheduled_slots (cls_conductor st)) (cls_chorus st)
             chorus' mcp_outputs mcp_sent mcp_commands
             (MMsgFallbackVote vote)
             Hopen Hmcp_in I)
          as [[s0 [entries0 [cert0 Heq]]] |
              [s0 [entries0 [cert0 Heq]]]];
          discriminate Heq.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] routed_commands] eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands.
      contradiction.
    }
  Qed.

  Lemma cadence_public_net_handler_preserves_harvested_evidence
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (now : LocalTime) (me src : Validator) (msg : CadenceMessageT)
      (st st' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    @net_handlers CadencePublicTimedParamsT
      now me src msg (CadenceHonestNodeState st) =
      (outputs, CadenceHonestNodeState st', sent) ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    cadence_local_harvested_evidence_valid (cls_chorus st').
  Proof.
    intros Hhandler Hstate.
    cbn in Hhandler.
    unfold cadence_net_handler in Hhandler.
    destruct
      (cadence_honest_net_handler
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         cadence_validator_sign_entry cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         cadence_validator_sign_commit_entries
         valid_chunk_message valid_vote_message cadence_valid_fast_metablock
         cadence_valid_commit_vote cadence_valid_fast_commit_certificate
         cadence_valid_fallback_vote cadence_valid_mvba_input
         cadence_try_fast_metablock cadence_try_fast_commit_certificate
         cadence_try_fallback_metablock conductor_config acs_decision_delay
         now me src msg st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst outputs st' sent.
    eapply cadence_composed_honest_net_preserves_harvested_evidence.
    {
      exact decode_authentic.
    }
    {
      exact Hhonest.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_public_input_handler_preserves_harvested_evidence
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    @input_handlers CadencePublicTimedParamsT
      me inp (CadenceHonestNodeState st) =
      (outputs, CadenceHonestNodeState st', sent) ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    cadence_local_harvested_evidence_valid (cls_chorus st').
  Proof.
    intros Hhandler Hstate.
    cbn in Hhandler.
    unfold cadence_input_handler in Hhandler.
    destruct
      (cadence_honest_input_handler
         validators recover_proposals cadence_validator_sign_fallback_entry
         cadence_validator_sign_commit_entries
         cadence_valid_fast_commit_certificate
         cadence_valid_mvba_input valid_mvba_certificate
         conductor_config acs_decision_delay me inp st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst outputs st' sent.
    eapply cadence_composed_honest_input_preserves_harvested_evidence.
    {
      exact Hhonest.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_public_startup_handler_preserves_harvested_evidence
      (me : Validator)
      (st st' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator))) :
    @startup_handler CadencePublicTimedParamsT
      me (CadenceHonestNodeState st) =
      (outputs, CadenceHonestNodeState st', sent, timers) ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    cadence_local_harvested_evidence_valid (cls_chorus st').
  Proof.
    intros Hhandler Hstate.
    destruct
      (@cadence_honest_startup_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me st)
      as [[[honest_outputs honest_state'] honest_sent] honest_timers]
      eqn:Hhonest.
    cbn
      [startup_handler timed_protocol_params
       CadencePublicTimedParamsT CadenceTimedParams
       CadenceTimedProtocolParams]
      in Hhandler.
    unfold cadence_startup_handler in Hhandler.
    rewrite Hhonest in Hhandler.
    inversion Hhandler; subst outputs st' sent timers.
    eapply cadence_composed_honest_startup_preserves_harvested_evidence.
    {
      exact Hhonest.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_public_timer_handler_preserves_harvested_evidence
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (now : LocalTime) (me : Validator) (tm : @CadenceTimer Validator)
      (st st' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator))) :
    @handle_timer CadencePublicTimedParamsT
      now me tm (CadenceHonestNodeState st) =
      (outputs, CadenceHonestNodeState st', sent, timers) ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    cadence_local_harvested_evidence_valid (cls_chorus st').
  Proof.
    intros Hhandler Hstate.
    cbn in Hhandler.
    unfold cadence_timer_handler in Hhandler.
    destruct
      (cadence_honest_timer_handler
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         cadence_validator_sign_proposal_root cadence_validator_sign_entry
         cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         cadence_validator_sign_commit_entries
         cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
         cadence_valid_mvba_input cadence_try_fallback_metablock
         conductor_config acs_decision_delay
         now me tm st)
      as [[[honest_outputs honest_state'] honest_sent] honest_timers]
      eqn:Hhonest.
    inversion Hhandler; subst outputs st' sent timers.
    eapply cadence_composed_honest_timer_preserves_harvested_evidence.
    {
      exact decode_authentic.
    }
    {
      exact Hhonest.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_public_net_handler_sent_fallback_vote_valid
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (now : LocalTime) (me src dst : Validator) (msg : CadenceMessageT)
      (st :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (d : @CadenceNodeState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT
        CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : FallbackVoteMessageT) :
    @net_handlers CadencePublicTimedParamsT
      now me src msg (CadenceHonestNodeState st) =
      (outputs, d, sent) ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    In (dst, CMsgChorus (MMsgFallbackVote vote)) sent ->
    fallback_vote_voter vote = me /\
    cadence_valid_fallback_vote me vote = true.
  Proof.
    intros Hhandler Hstate Hin.
    cbn in Hhandler.
    unfold cadence_net_handler in Hhandler.
    destruct
      (cadence_honest_net_handler
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         cadence_validator_sign_entry cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         cadence_validator_sign_commit_entries
         valid_chunk_message valid_vote_message cadence_valid_fast_metablock
         cadence_valid_commit_vote cadence_valid_fast_commit_certificate
         cadence_valid_fallback_vote cadence_valid_mvba_input
         cadence_try_fast_metablock cadence_try_fast_commit_certificate
         cadence_try_fallback_metablock conductor_config acs_decision_delay
         now me src msg st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst d outputs sent.
    split.
    {
      destruct
        (@cadence_combined_honest_net_handler_sent_fallback_sets_path
           Validator Payload Root Chunk MerkleProof Share Sig MvbaCert
           PrivateKey _ _ _ _ _
           validators network_delta phase_gap clock_epsilon
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           validator_private_key sign valid_chunk_message valid_vote_message
           window_size readiness_threshold slot_period slot_proposers_at
           acs_decision_delay now me src dst msg st
           honest_state' honest_outputs honest_sent vote Hhonest Hin)
        as [_ Hvoter].
      exact Hvoter.
    }
    {
      eapply cadence_composed_honest_net_sent_fallback_vote_valid.
      {
        exact decode_authentic.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_public_timer_handler_sent_fallback_vote_valid
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (now : LocalTime) (me dst : Validator) (tm : @CadenceTimer Validator)
      (st :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (d : @CadenceNodeState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT
        CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (vote : FallbackVoteMessageT) :
    @handle_timer CadencePublicTimedParamsT
      now me tm (CadenceHonestNodeState st) =
      (outputs, d, sent, timers) ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    In (dst, CMsgChorus (MMsgFallbackVote vote)) sent ->
    fallback_vote_voter vote = me /\
    cadence_valid_fallback_vote me vote = true.
  Proof.
    intros Hhandler Hstate Hin.
    cbn in Hhandler.
    unfold cadence_timer_handler in Hhandler.
    destruct
      (cadence_honest_timer_handler
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         cadence_validator_sign_proposal_root cadence_validator_sign_entry
         cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         cadence_validator_sign_commit_entries
         cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
         cadence_valid_mvba_input cadence_try_fallback_metablock
         conductor_config acs_decision_delay
         now me tm st)
      as [[[honest_outputs honest_state'] honest_sent] honest_timers]
      eqn:Hhonest.
    inversion Hhandler; subst d outputs sent timers.
    split.
    {
      destruct
        (@cadence_combined_honest_timer_handler_sent_fallback_sets_path
           Validator Payload Root Chunk MerkleProof Share Sig MvbaCert
           PrivateKey _ _ _
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           validator_private_key sign
           window_size readiness_threshold slot_period slot_proposers_at
           acs_decision_delay now me dst tm st
           honest_state' honest_outputs honest_sent honest_timers
           vote Hhonest Hin)
        as [_ Hvoter].
      exact Hvoter.
    }
    {
      eapply cadence_composed_honest_timer_sent_fallback_vote_valid.
      {
        exact decode_authentic.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_public_input_handler_sent_is_fallback_commit
      (me dst : Validator) (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (d : @CadenceNodeState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT
        CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) (msg : @McpMessage
        Validator Root Chunk MerkleProof Share Sig FastCommitCertT MvbaCert) :
    @input_handlers CadencePublicTimedParamsT
      me inp (CadenceHonestNodeState st) =
      (outputs, d, sent) ->
    In (dst, CMsgChorus msg) sent ->
    exists vote, msg = MMsgFallbackCommitVote vote.
  Proof.
    intros Hhandler Hin.
    cbn in Hhandler.
    unfold cadence_input_handler in Hhandler.
    destruct
      (cadence_honest_input_handler
         validators recover_proposals cadence_validator_sign_fallback_entry
         cadence_validator_sign_commit_entries
         cadence_valid_fast_commit_certificate
         cadence_valid_mvba_input valid_mvba_certificate
         conductor_config acs_decision_delay me inp st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst d outputs sent.
    eapply cadence_combined_honest_input_handler_sent_is_fallback_commit.
    {
      exact Hhonest.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_public_startup_handler_sends_no_chorus
      (me dst : Validator)
      (st :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT)
      (d : @CadenceNodeState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT
        CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command (@CadenceTimer Validator)))
      (msg : @McpMessage
        Validator Root Chunk MerkleProof Share Sig FastCommitCertT MvbaCert) :
    @startup_handler CadencePublicTimedParamsT
      me (CadenceHonestNodeState st) =
      (outputs, d, sent, commands) ->
    ~ In (dst, CMsgChorus msg) sent.
  Proof.
    intros Hhandler Hin.
    cbn [cadence_startup_handler cadence_honest_startup_handler] in Hhandler.
    inversion Hhandler; subst d outputs sent commands.
    eapply cadence_route_conductor_outputs_no_chorus_sent.
    exact Hin.
  Qed.

  Lemma cadence_public_timed_step_honest_fallback_packet_valid
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (net net' : CadencePublicNetworkT) (ev : CadencePublicEventT)
      (packet : CadencePublicPacketT) (vote : FallbackVoteMessageT)
      (st :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT) :
    @timed_step CadencePublicTimedParamsT net net' ev ->
    tn_state net (tp_sender packet) = CadenceHonestNodeState st ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    In packet (@event_sent_packets CadencePublicTimedParamsT ev) ->
    tp_body packet = CMsgChorus (MMsgFallbackVote vote) ->
    fallback_vote_voter vote = tp_sender packet /\
    cadence_valid_fallback_vote (tp_sender packet) vote = true.
  Proof.
    intros Hstep Hstate Hvalid Hpacket Hbody.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      cbn [event_sent_packets] in Hpacket.
      destruct
        (net_timer_commands
           (local_time (tp_dst delivered) event_time)
           (tp_dst delivered) (tp_src delivered) (tp_body delivered)
           (tn_state net0 (tp_dst delivered)));
        cbn in Hpacket.
      all:
        pose proof
          (@tag_packets_from_sender CadencePublicTimedParamsT
             event_time (tn_next_id net0) (tp_dst delivered) sent
             new_packets next_id' packet Htag Hpacket) as Hsender;
        destruct
          (@tag_packets_from_in CadencePublicTimedParamsT
             event_time (tn_next_id net0) (tp_dst delivered) sent
             new_packets next_id' packet Htag Hpacket)
          as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]];
        rewrite Hsender in Hstate;
        rewrite Hstate in Hhandler;
        rewrite Hbody in Hpacket_body;
        subst body dst;
        pose proof
          (cadence_public_net_handler_sent_fallback_vote_valid
             decode_authentic
             (local_time (tp_dst delivered) event_time)
             (tp_dst delivered) (tp_src delivered) (tp_dst packet)
             (tp_body delivered) st
             (d:=d) (outputs:=outputs) (sent:=sent)
             vote Hhandler Hvalid Hin)
          as Hfacts;
        rewrite Hsender;
        exact Hfacts.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadencePublicTimedParamsT
           event_time (tn_next_id net0) node sent new_packets next_id'
           packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadencePublicTimedParamsT
           event_time (tn_next_id net0) node sent new_packets next_id'
           packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      destruct
        (cadence_public_input_handler_sent_is_fallback_commit
           node (tp_dst packet) inp st
           (outputs:=outputs) (sent:=sent)
           (MMsgFallbackVote vote) Hhandler Hin)
        as [fallback_vote Heq].
      discriminate Heq.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadencePublicTimedParamsT
           event_time (tn_next_id net0) node sent new_packets next_id'
           packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadencePublicTimedParamsT
           event_time (tn_next_id net0) node sent new_packets next_id'
           packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      destruct
        (cadence_public_input_handler_sent_is_fallback_commit
           node (tp_dst packet) inp st
           (outputs:=outputs) (sent:=sent)
           (MMsgFallbackVote vote) Hhandler Hin)
        as [fallback_vote Heq].
      discriminate Heq.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadencePublicTimedParamsT
           event_time (tn_next_id net0) node sent new_packets next_id'
           packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadencePublicTimedParamsT
           event_time (tn_next_id net0) node sent new_packets next_id'
           packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      exfalso.
      eapply cadence_public_startup_handler_sends_no_chorus.
      {
        exact Hhandler.
      }
      {
        exact Hin.
      }
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadencePublicTimedParamsT
           event_time (tn_next_id net0) (st_owner scheduled) sent
           new_packets next_id' packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadencePublicTimedParamsT
           event_time (tn_next_id net0) (st_owner scheduled) sent
           new_packets next_id' packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      pose proof
        (cadence_public_timer_handler_sent_fallback_vote_valid
           decode_authentic
           (local_time (st_owner scheduled) event_time)
           (st_owner scheduled) (tp_dst packet) (st_timer scheduled) st
           (d:=d) (outputs:=outputs) (sent:=sent)
           (timers:=timer_commands)
           vote Hhandler Hvalid Hin)
        as Hfacts.
      rewrite Hsender.
      exact Hfacts.
    }
    all: cbn [event_sent_packets] in Hpacket; contradiction.
  Qed.

  Lemma cadence_public_timed_step_preserves_harvested_evidence_for_node
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (net net' : CadencePublicNetworkT) (ev : CadencePublicEventT)
      (v : Validator)
      (st st' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT) :
    @timed_step CadencePublicTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    cadence_local_harvested_evidence_valid (cls_chorus st').
  Proof.
    intros Hstep Hstate Hstate_after Hvalid.
    destruct Hstep as
      [ net0 event_time pre post packet outputs d sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post packet Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst packet)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        rewrite Hstate_after in Hhandler.
        eapply cadence_public_net_handler_preserves_harvested_evidence.
        {
          exact decode_authentic.
        }
        {
          exact Hhandler.
        }
        {
          exact Hvalid.
        }
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hvalid.
      }
    }
    {
      destruct (decide (v = node)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        rewrite Hstate_after in Hhandler.
        eapply cadence_public_input_handler_preserves_harvested_evidence.
        {
          exact Hhandler.
        }
        {
          exact Hvalid.
        }
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hvalid.
      }
    }
    {
      destruct (decide (v = node)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        rewrite Hstate_after in Hhandler.
        eapply cadence_public_input_handler_preserves_harvested_evidence.
        {
          exact Hhandler.
        }
        {
          exact Hvalid.
        }
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hvalid.
      }
    }
    {
      destruct (decide (v = node)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        rewrite Hstate_after in Hhandler.
        eapply cadence_public_startup_handler_preserves_harvested_evidence.
        {
          exact Hhandler.
        }
        {
          exact Hvalid.
        }
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hvalid.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        rewrite Hstate_after in Hhandler.
        eapply cadence_public_timer_handler_preserves_harvested_evidence.
        {
          exact decode_authentic.
        }
        {
          exact Hhandler.
        }
        {
          exact Hvalid.
        }
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hvalid.
      }
    }
    all:
      rewrite Hstate in Hstate_after;
      inversion Hstate_after; subst st';
      exact Hvalid.
  Qed.

  Lemma cadence_public_timed_step_star_preserves_harvested_evidence_for_node
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (net net' : CadencePublicNetworkT) (tr : list CadencePublicEventT)
      (v : Validator)
      (st st' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT) :
    @timed_step_star CadencePublicTimedParamsT net net' tr ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    cadence_local_harvested_evidence_valid (cls_chorus st) ->
    cadence_local_harvested_evidence_valid (cls_chorus st').
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st0 st3 Hstate0 Hstate3 Hvalid.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      exact Hvalid.
    }
    {
      destruct
        (cadence_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      apply (IH st2 st3 Hstate2 Hstate3).
      eapply cadence_public_timed_step_preserves_harvested_evidence_for_node.
      {
        exact decode_authentic.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate0.
      }
      {
        exact Hstate2.
      }
      {
        exact Hvalid.
      }
    }
  Qed.

  Lemma cadence_public_initialized_harvested_evidence
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (tr : list CadencePublicEventT) (net : CadencePublicNetworkT)
      (v : Validator)
      (st :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof
          Share Sig FastCommitCertT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    node_is_honest v = true ->
    tn_state net v = CadenceHonestNodeState st ->
    cadence_local_harvested_evidence_valid (cls_chorus st).
  Proof.
    intros Hexec Hhonest Hstate.
    unfold initialized_timed_execution in Hexec.
    assert
      (Hstate0 :
        tn_state (@timed_init_network CadencePublicTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      change
        (@cadence_initial_node_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT CadenceByzantineDataT
           node_is_honest cadence_public_byzantine_init v =
         CadenceHonestNodeState cadence_initial_local_state).
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    eapply
      cadence_public_timed_step_star_preserves_harvested_evidence_for_node.
    {
      exact decode_authentic.
    }
    {
      exact Hexec.
    }
    {
      exact Hstate0.
    }
    {
      exact Hstate.
    }
    {
      cbn [cadence_initial_local_state].
      exact cadence_initial_local_harvested_evidence_valid.
    }
  Qed.

  Lemma cadence_public_initialized_honest_fallback_packet_valid
      (decode_authentic :
        forall me0 s0 proposer votes chunks root proposer_signature,
          fallback_decoded_root me0 s0 proposer votes chunks =
            Some (root, proposer_signature) ->
          proposer_signature =
            cadence_validator_sign_proposal_root proposer s0 root)
      (tr : list CadencePublicEventT) (net : CadencePublicNetworkT)
      (ev : CadencePublicEventT) (packet : CadencePublicPacketT)
      (vote : FallbackVoteMessageT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    In ev tr ->
    In packet (@event_sent_packets CadencePublicTimedParamsT ev) ->
    node_is_honest (tp_sender packet) = true ->
    tp_body packet = CMsgChorus (MMsgFallbackVote vote) ->
    fallback_vote_voter vote = tp_sender packet /\
    cadence_valid_fallback_vote (tp_sender packet) vote = true.
  Proof.
    intros Hexec Hevent Hpacket Hhonest Hbody.
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) ev (tp_sender packet)
         Hexec Hevent Hhonest)
      as (prefix & suffix & net_before & net_after & st_before
          & Htrace & Hprefix & Hstep & Hsuffix & Hstate).
    assert
      (Hvalid :
        cadence_local_harvested_evidence_valid
          (cls_chorus st_before)).
    {
      eapply cadence_public_initialized_harvested_evidence.
      {
        exact decode_authentic.
      }
      {
        exact Hprefix.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate.
      }
    }
    eapply cadence_public_timed_step_honest_fallback_packet_valid.
    {
      exact decode_authentic.
    }
    {
      exact Hstep.
    }
    {
      exact Hstate.
    }
    {
      exact Hvalid.
    }
    {
      exact Hpacket.
    }
    {
      exact Hbody.
    }
  Qed.

  Section ProjectedFallbackValidity.
    Variable source_trace : list CadencePublicEventT.
    Variable watched_slot : SlotT.

    Let TargetTimedParamsT : TimedParams :=
      CadencePublicProjectedMcpTimedParams source_trace watched_slot.

    Lemma cadence_projected_net_handler_preserves_harvested_evidence
        (decode_authentic :
          forall me0 s0 proposer votes chunks root proposer_signature,
            fallback_decoded_root me0 s0 proposer votes chunks =
              Some (root, proposer_signature) ->
            proposer_signature =
              cadence_validator_sign_proposal_root proposer s0 root)
        (now : LocalTime) (me src : Validator)
        (message :
          @McpMessage Validator Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert)
        (st st' :
          @McpLocalState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT)
        (outputs : list (@McpOutput Validator Payload Root Sig))
        (sent : list (Validator *
          @McpMessage Validator Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert)) :
      @net_handlers TargetTimedParamsT
        now me src message (McpHonestState st) =
        (outputs, McpHonestState st', sent) ->
      cadence_local_harvested_evidence_valid st ->
      cadence_local_harvested_evidence_valid st'.
    Proof.
      intros Hhandler Hvalid.
      cbn in Hhandler.
      unfold mcp_net_handler in Hhandler.
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src message st)
        as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent.
      eapply cadence_honest_net_preserves_harvested_evidence.
      {
        exact decode_authentic.
      }
      {
        exact Hhonest.
      }
      {
        exact Hvalid.
      }
    Qed.

    Lemma cadence_projected_input_handler_preserves_harvested_evidence
        (me : Validator)
        (inp : @McpInput Validator Payload Root Sig MvbaCert)
        (st st' :
          @McpLocalState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT)
        (outputs : list (@McpOutput Validator Payload Root Sig))
        (sent : list (Validator *
          @McpMessage Validator Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert)) :
      @input_handlers TargetTimedParamsT
        me inp (McpHonestState st) =
        (outputs, McpHonestState st', sent) ->
      cadence_local_harvested_evidence_valid st ->
      cadence_local_harvested_evidence_valid st'.
    Proof.
      intros Hhandler Hvalid.
      cbn in Hhandler.
      unfold mcp_input_handler in Hhandler.
      destruct
        (honest_input_handler
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me inp st)
        as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent.
      eapply cadence_honest_input_preserves_harvested_evidence.
      {
        exact Hhonest.
      }
      {
        exact Hvalid.
      }
    Qed.

    Lemma cadence_projected_startup_handler_preserves_harvested_evidence
        (me : Validator)
        (st st' :
          @McpLocalState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT)
        (outputs : list (@McpOutput Validator Payload Root Sig))
        (sent : list (Validator *
          @McpMessage Validator Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert))
        (commands : list (timer_command (@McpTimer Validator))) :
      @startup_handler TargetTimedParamsT
        me (McpHonestState st) =
        (outputs, McpHonestState st', sent, commands) ->
      cadence_local_harvested_evidence_valid st ->
      cadence_local_harvested_evidence_valid st'.
    Proof.
      intros Hhandler Hvalid.
      cbn in Hhandler.
      inversion Hhandler; subst outputs st' sent commands.
      exact Hvalid.
    Qed.

    Lemma cadence_projected_timer_handler_preserves_harvested_evidence
        (decode_authentic :
          forall me0 s0 proposer votes chunks root proposer_signature,
            fallback_decoded_root me0 s0 proposer votes chunks =
              Some (root, proposer_signature) ->
            proposer_signature =
              cadence_validator_sign_proposal_root proposer s0 root)
        (now : LocalTime) (me : Validator) (tm : @McpTimer Validator)
        (st st' :
          @McpLocalState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT)
        (outputs : list (@McpOutput Validator Payload Root Sig))
        (sent : list (Validator *
          @McpMessage Validator Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert))
        (commands : list (timer_command (@McpTimer Validator))) :
      @handle_timer TargetTimedParamsT
        now me tm (McpHonestState st) =
        (outputs, McpHonestState st', sent, commands) ->
      cadence_local_harvested_evidence_valid st ->
      cadence_local_harvested_evidence_valid st'.
    Proof.
      intros Hhandler Hvalid.
      cbn in Hhandler.
      unfold mcp_timer_handler in Hhandler.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           now me tm st)
        as [[[honest_outputs honest_state'] honest_sent] honest_commands]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent commands.
      eapply cadence_honest_timer_preserves_harvested_evidence.
      {
        exact decode_authentic.
      }
      {
        exact Hhonest.
      }
      {
        exact Hvalid.
      }
    Qed.

    Lemma cadence_projected_timed_step_preserves_harvested_evidence_for_node
        (decode_authentic :
          forall me0 s0 proposer votes chunks root proposer_signature,
            fallback_decoded_root me0 s0 proposer votes chunks =
              Some (root, proposer_signature) ->
            proposer_signature =
              cadence_validator_sign_proposal_root proposer s0 root)
        (net net' : @timed_network TargetTimedParamsT)
        (ev : @timed_event TargetTimedParamsT)
        (v : Validator)
        (st st' :
          @McpLocalState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT) :
      @timed_step TargetTimedParamsT net net' ev ->
      tn_state net v = McpHonestState st ->
      tn_state net' v = McpHonestState st' ->
      cadence_local_harvested_evidence_valid st ->
      cadence_local_harvested_evidence_valid st'.
    Proof.
      intros Hstep Hstate Hstate_after Hvalid.
      destruct Hstep as
        [ net0 event_time pre post packet outputs d sent new_packets
          next_id' Htime Hqueue Hstarted Hhandler Htag
        | net0 event_time node inp outputs d sent new_packets next_id'
          Htime Hstarted Hhandler Htimer_empty Htag
        | net0 event_time node inp outputs d sent timer_commands
          new_packets next_id' Htime Hstarted Hhandler Htimers Htag
        | net0 event_time node outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent
          timer_commands new_packets next_id' Htime Htimers Hstarted
          Hdeadline Hhandler Htag
        | net0 event_time pre post packet Htime Hqueue
        | net0 event_time Htime ];
        autorewrite with timed_network_state in *.
      {
        destruct (decide (v = tp_dst packet)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          rewrite Hstate_after in Hhandler.
          eapply cadence_projected_net_handler_preserves_harvested_evidence.
          {
            exact decode_authentic.
          }
          {
            exact Hhandler.
          }
          {
            exact Hvalid.
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          exact Hvalid.
        }
      }
      {
        destruct (decide (v = node)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          rewrite Hstate_after in Hhandler.
          eapply cadence_projected_input_handler_preserves_harvested_evidence.
          {
            exact Hhandler.
          }
          {
            exact Hvalid.
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          exact Hvalid.
        }
      }
      {
        destruct (decide (v = node)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          rewrite Hstate_after in Hhandler.
          eapply cadence_projected_input_handler_preserves_harvested_evidence.
          {
            exact Hhandler.
          }
          {
            exact Hvalid.
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          exact Hvalid.
        }
      }
      {
        destruct (decide (v = node)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          rewrite Hstate_after in Hhandler.
          eapply cadence_projected_startup_handler_preserves_harvested_evidence.
          {
            exact Hhandler.
          }
          {
            exact Hvalid.
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          exact Hvalid.
        }
      }
      {
        destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hstate_after.
          rewrite Hstate in Hhandler.
          rewrite Hstate_after in Hhandler.
          eapply cadence_projected_timer_handler_preserves_harvested_evidence.
          {
            exact decode_authentic.
          }
          {
            exact Hhandler.
          }
          {
            exact Hvalid.
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          exact Hvalid.
        }
      }
      all:
        rewrite Hstate in Hstate_after;
        inversion Hstate_after; subst st';
        exact Hvalid.
    Qed.

    Lemma cadence_projected_timed_step_star_preserves_harvested_evidence
        (decode_authentic :
          forall me0 s0 proposer votes chunks root proposer_signature,
            fallback_decoded_root me0 s0 proposer votes chunks =
              Some (root, proposer_signature) ->
            proposer_signature =
              cadence_validator_sign_proposal_root proposer s0 root)
        (net net' : @timed_network TargetTimedParamsT)
        (tr : list (@timed_event TargetTimedParamsT))
        (v : Validator)
        (st st' :
          @McpLocalState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT) :
      @timed_step_star TargetTimedParamsT net net' tr ->
      tn_state net v = McpHonestState st ->
      tn_state net' v = McpHonestState st' ->
      cadence_local_harvested_evidence_valid st ->
      cadence_local_harvested_evidence_valid st'.
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstate0 Hstate3 Hvalid.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst st3.
        exact Hvalid.
      }
      {
        destruct
          (mcp_timed_step_preserves_honest_state_shape_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) v Hstep Hstate0)
          as [st2 Hstate2].
        apply (IH st2 st3 Hstate2 Hstate3).
        eapply
          cadence_projected_timed_step_preserves_harvested_evidence_for_node.
        {
          exact decode_authentic.
        }
        {
          exact Hstep.
        }
        {
          exact Hstate0.
        }
        {
          exact Hstate2.
        }
        {
          exact Hvalid.
        }
      }
    Qed.

    Lemma cadence_projected_initialized_harvested_evidence
        (decode_authentic :
          forall me0 s0 proposer votes chunks root proposer_signature,
            fallback_decoded_root me0 s0 proposer votes chunks =
              Some (root, proposer_signature) ->
            proposer_signature =
              cadence_validator_sign_proposal_root proposer s0 root)
        (tr : list (@timed_event TargetTimedParamsT))
        (net : @timed_network TargetTimedParamsT)
        (v : Validator)
        (st :
          @McpLocalState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT) :
      @initialized_timed_execution TargetTimedParamsT tr net ->
      node_is_honest v = true ->
      tn_state net v = McpHonestState st ->
      cadence_local_harvested_evidence_valid st.
    Proof.
      intros Hexec Hhonest Hstate.
      unfold initialized_timed_execution in Hexec.
      assert
        (Hstate0 :
          tn_state (@timed_init_network TargetTimedParamsT) v =
          McpHonestState
            (@initial_mcp_local_state
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCertT)).
      {
        unfold timed_init_network.
        cbn.
        unfold TargetTimedParamsT, CadencePublicProjectedMcpTimedParams,
          CadenceProjectedMcpTimedParams, McpTimedParams.
        cbn.
        unfold initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      eapply cadence_projected_timed_step_star_preserves_harvested_evidence.
      {
        exact decode_authentic.
      }
      {
        exact Hexec.
      }
      {
        exact Hstate0.
      }
      {
        exact Hstate.
      }
      {
        exact cadence_initial_local_harvested_evidence_valid.
      }
    Qed.

    Lemma cadence_projected_net_handler_sent_fallback_vote_valid
        (decode_authentic :
          forall me0 s0 proposer votes chunks root proposer_signature,
            fallback_decoded_root me0 s0 proposer votes chunks =
              Some (root, proposer_signature) ->
            proposer_signature =
              cadence_validator_sign_proposal_root proposer s0 root)
        (now : LocalTime) (me src dst : Validator)
        (message :
          @McpMessage Validator Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert)
        (st :
          @McpLocalState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT)
        (d :
          @McpNodeState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT
            CadenceByzantineReplayState)
        (outputs : list (@McpOutput Validator Payload Root Sig))
        (sent : list (Validator *
          @McpMessage Validator Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert))
        (vote : FallbackVoteMessageT) :
      @net_handlers TargetTimedParamsT
        now me src message (McpHonestState st) =
        (outputs, d, sent) ->
      cadence_local_harvested_evidence_valid st ->
      In (dst, MMsgFallbackVote vote) sent ->
      fallback_vote_voter vote = me /\
      cadence_valid_fallback_vote me vote = true.
    Proof.
      intros Hhandler Hvalid Hin.
      cbn in Hhandler.
      unfold mcp_net_handler in Hhandler.
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src message st)
        as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
      inversion Hhandler; subst d outputs sent.
      split.
      {
        destruct
          (cadence_honest_net_handler_sent_fallback_sets_path
             validators
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
             validator_private_key sign
             valid_chunk_message valid_vote_message
             phase_gap now me src dst message st vote Hhonest Hin)
          as [_ Hvoter].
        exact Hvoter.
      }
      {
        eapply cadence_honest_net_sent_fallback_vote_valid.
        {
          exact decode_authentic.
        }
        {
          exact Hhonest.
        }
        {
          exact Hvalid.
        }
        {
          exact Hin.
        }
      }
    Qed.

    Lemma cadence_projected_timer_handler_sent_fallback_vote_valid
        (decode_authentic :
          forall me0 s0 proposer votes chunks root proposer_signature,
            fallback_decoded_root me0 s0 proposer votes chunks =
              Some (root, proposer_signature) ->
            proposer_signature =
              cadence_validator_sign_proposal_root proposer s0 root)
        (now : LocalTime) (me dst : Validator) (tm : @McpTimer Validator)
        (st :
          @McpLocalState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT)
        (d :
          @McpNodeState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT
            CadenceByzantineReplayState)
        (outputs : list (@McpOutput Validator Payload Root Sig))
        (sent : list (Validator *
          @McpMessage Validator Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert))
        (commands : list (timer_command (@McpTimer Validator)))
        (vote : FallbackVoteMessageT) :
      @handle_timer TargetTimedParamsT
        now me tm (McpHonestState st) =
        (outputs, d, sent, commands) ->
      cadence_local_harvested_evidence_valid st ->
      In (dst, MMsgFallbackVote vote) sent ->
      fallback_vote_voter vote = me /\
      cadence_valid_fallback_vote me vote = true.
    Proof.
      intros Hhandler Hvalid Hin.
      cbn in Hhandler.
      unfold mcp_timer_handler in Hhandler.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           now me tm st)
        as [[[honest_outputs honest_state'] honest_sent] honest_commands]
        eqn:Hhonest.
      inversion Hhandler; subst d outputs sent commands.
      split.
      {
        destruct
          (cadence_honest_timer_handler_sent_fallback_sets_path
             validators network_delta phase_gap
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             validator_private_key sign
             now me dst tm st vote Hhonest Hin)
          as [_ Hvoter].
        exact Hvoter.
      }
      {
        eapply cadence_honest_timer_sent_fallback_vote_valid.
        {
          exact decode_authentic.
        }
        {
          exact Hhonest.
        }
        {
          exact Hvalid.
        }
        {
          exact Hin.
        }
      }
    Qed.

    Lemma cadence_projected_input_handler_sends_no_fallback_vote
        (me dst : Validator)
        (inp : @McpInput Validator Payload Root Sig MvbaCert)
        (st :
          @McpLocalState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT)
        (d :
          @McpNodeState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT
            CadenceByzantineReplayState)
        (outputs : list (@McpOutput Validator Payload Root Sig))
        (sent : list (Validator *
          @McpMessage Validator Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert))
        (vote : FallbackVoteMessageT) :
      @input_handlers TargetTimedParamsT
        me inp (McpHonestState st) =
        (outputs, d, sent) ->
      ~ In (dst, MMsgFallbackVote vote) sent.
    Proof.
      intros Hhandler Hin.
      cbn in Hhandler.
      unfold mcp_input_handler in Hhandler.
      destruct
        (honest_input_handler
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me inp st)
        as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
      inversion Hhandler; subst d outputs sent.
      clear Hhandler.
      destruct inp as [proposal | s | s mb cert].
      {
        cbn [honest_input_handler] in Hhonest.
        destruct
          (own_slot_proposal me proposal &&
           negb (slot_resolved (proposal_slot proposal) st));
          inversion Hhonest; subst honest_sent;
          contradiction.
      }
      {
        cbn [honest_input_handler] in Hhonest.
        destruct (slot_opened s st || slot_resolved s st) eqn:Hresolved.
        {
          inversion Hhonest; subst honest_sent.
          contradiction.
        }
        destruct
          (finalization_certificate_for
             s
             (mls_finalization_certificates
                (open_slot_and_skip_lower s st)))
          as [retained |] eqn:Hretained.
        {
          destruct
            (retained_finalization_certificate_valid
               validators cadence_validator_sign_fallback_entry
               cadence_validator_sign_commit_entries
               cadence_valid_fast_commit_certificate retained)
            eqn:Hvalid_retained.
          {
            inversion Hhonest; subst honest_sent.
            unfold finalize_retained_certificate, broadcast in Hin.
            destruct retained;
              cbn [retained_finalization_message] in Hin;
              apply List.in_map_iff in Hin;
              destruct Hin as [recipient [Heq _]];
              inversion Heq.
          }
          {
            inversion Hhonest; subst honest_sent.
            unfold buffered_messages_for_replay in Hin.
            apply List.in_map_iff in Hin.
            destruct Hin as [buffered [Heq _]].
            inversion Heq.
          }
        }
        {
          inversion Hhonest; subst honest_sent.
          unfold buffered_messages_for_replay in Hin.
          apply List.in_map_iff in Hin.
          destruct Hin as [buffered [Heq _]].
          inversion Heq.
        }
      }
      {
        cbn [honest_input_handler] in Hhonest.
        destruct
          (bool_decide
             (cadence_valid_mvba_input mb = true /\
              valid_mvba_certificate mb cert = true /\
              metablock_slot mb = s /\
              active_participating s st = true /\
              mss_mvba_invoked (get_slot_state s st) = true /\
              slot_finalized s st = false));
          inversion Hhonest; subst honest_sent.
        {
          unfold broadcast in Hin.
          apply List.in_map_iff in Hin.
          destruct Hin as [recipient [Heq _]].
          inversion Heq.
        }
        {
          contradiction.
        }
      }
    Qed.

    Lemma cadence_projected_startup_handler_sends_no_packets
        (me : Validator)
        (st :
          @McpLocalState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT)
        (d :
          @McpNodeState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT
            CadenceByzantineReplayState)
        (outputs : list (@McpOutput Validator Payload Root Sig))
        (sent : list (Validator *
          @McpMessage Validator Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert))
        (commands : list (timer_command (@McpTimer Validator))) :
      @startup_handler TargetTimedParamsT
        me (McpHonestState st) =
        (outputs, d, sent, commands) ->
      sent = [].
    Proof.
      intros Hhandler.
      cbn in Hhandler.
      inversion Hhandler; subst d outputs sent commands.
      reflexivity.
    Qed.

    Lemma cadence_projected_timed_step_honest_fallback_packet_valid
        (decode_authentic :
          forall me0 s0 proposer votes chunks root proposer_signature,
            fallback_decoded_root me0 s0 proposer votes chunks =
              Some (root, proposer_signature) ->
            proposer_signature =
              cadence_validator_sign_proposal_root proposer s0 root)
        (net net' : @timed_network TargetTimedParamsT)
        (ev : @timed_event TargetTimedParamsT)
        (packet : @timed_packet TargetTimedParamsT)
        (vote : FallbackVoteMessageT)
        (st :
          @McpLocalState Validator Payload Root Chunk MerkleProof
            Share Sig FastCommitCertT) :
      @timed_step TargetTimedParamsT net net' ev ->
      tn_state net (tp_sender packet) = McpHonestState st ->
      cadence_local_harvested_evidence_valid st ->
      In packet (@event_sent_packets TargetTimedParamsT ev) ->
      tp_body packet = MMsgFallbackVote vote ->
      fallback_vote_voter vote = tp_sender packet /\
      cadence_valid_fallback_vote (tp_sender packet) vote = true.
    Proof.
      intros Hstep Hstate Hvalid Hpacket Hbody.
      destruct Hstep as
        [ net0 event_time pre post delivered outputs d sent new_packets
          next_id' Htime Hqueue Hstarted Hhandler Htag
        | net0 event_time node inp outputs d sent new_packets next_id'
          Htime Hstarted Hhandler Htimer_empty Htag
        | net0 event_time node inp outputs d sent timer_commands
          new_packets next_id' Htime Hstarted Hhandler Htimers Htag
        | net0 event_time node outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent
          timer_commands new_packets next_id' Htime Htimers Hstarted
          Hdeadline Hhandler Htag
        | net0 event_time pre post dropped Htime Hqueue
        | net0 event_time Htime ];
        autorewrite with timed_network_state in *.
      {
        cbn [event_sent_packets] in Hpacket.
        destruct
          (net_timer_commands
             (local_time (tp_dst delivered) event_time)
             (tp_dst delivered) (tp_src delivered) (tp_body delivered)
             (tn_state net0 (tp_dst delivered)));
          cbn in Hpacket.
        all:
          pose proof
            (@tag_packets_from_sender TargetTimedParamsT
               event_time (tn_next_id net0) (tp_dst delivered) sent
               new_packets next_id' packet Htag Hpacket) as Hsender;
          destruct
            (@tag_packets_from_in TargetTimedParamsT
               event_time (tn_next_id net0) (tp_dst delivered) sent
               new_packets next_id' packet Htag Hpacket)
            as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]];
          rewrite Hsender in Hstate;
          rewrite Hstate in Hhandler;
          rewrite Hbody in Hpacket_body;
          subst body dst;
          pose proof
            (cadence_projected_net_handler_sent_fallback_vote_valid
               decode_authentic
               (local_time (tp_dst delivered) event_time)
               (tp_dst delivered) (tp_src delivered) (tp_dst packet)
               (tp_body delivered)
               (st:=st) (d:=d) (outputs:=outputs) (sent:=sent)
               vote Hhandler Hvalid Hin)
            as Hfacts;
          rewrite Hsender;
          exact Hfacts.
      }
      {
        cbn [event_sent_packets] in Hpacket.
        pose proof
          (@tag_packets_from_sender TargetTimedParamsT
             event_time (tn_next_id net0) node sent new_packets next_id'
             packet Htag Hpacket) as Hsender.
        destruct
          (@tag_packets_from_in TargetTimedParamsT
             event_time (tn_next_id net0) node sent new_packets next_id'
             packet Htag Hpacket)
          as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
        rewrite Hsender in Hstate.
        rewrite Hstate in Hhandler.
        rewrite Hbody in Hpacket_body.
        subst body dst.
        exfalso.
        eapply cadence_projected_input_handler_sends_no_fallback_vote.
        {
          exact Hhandler.
        }
        {
          exact Hin.
        }
      }
      {
        cbn [event_sent_packets] in Hpacket.
        pose proof
          (@tag_packets_from_sender TargetTimedParamsT
             event_time (tn_next_id net0) node sent new_packets next_id'
             packet Htag Hpacket) as Hsender.
        destruct
          (@tag_packets_from_in TargetTimedParamsT
             event_time (tn_next_id net0) node sent new_packets next_id'
             packet Htag Hpacket)
          as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
        rewrite Hsender in Hstate.
        rewrite Hstate in Hhandler.
        rewrite Hbody in Hpacket_body.
        subst body dst.
        exfalso.
        eapply cadence_projected_input_handler_sends_no_fallback_vote.
        {
          exact Hhandler.
        }
        {
          exact Hin.
        }
      }
      {
        cbn [event_sent_packets] in Hpacket.
        pose proof
          (@tag_packets_from_sender TargetTimedParamsT
             event_time (tn_next_id net0) node sent new_packets next_id'
             packet Htag Hpacket) as Hsender.
        destruct
          (@tag_packets_from_in TargetTimedParamsT
             event_time (tn_next_id net0) node sent new_packets next_id'
             packet Htag Hpacket)
          as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
        rewrite Hsender in Hstate.
        rewrite Hstate in Hhandler.
        subst body dst.
        pose proof
          (cadence_projected_startup_handler_sends_no_packets
             (me:=node) (st:=st) (d:=d)
             (outputs:=outputs) (sent:=sent)
             (commands:=timer_commands) Hhandler)
          as Hsent.
        rewrite Hsent in Hin.
        contradiction.
      }
      {
        cbn [event_sent_packets] in Hpacket.
        pose proof
          (@tag_packets_from_sender TargetTimedParamsT
             event_time (tn_next_id net0) (st_owner scheduled) sent
             new_packets next_id' packet Htag Hpacket) as Hsender.
        destruct
          (@tag_packets_from_in TargetTimedParamsT
             event_time (tn_next_id net0) (st_owner scheduled) sent
             new_packets next_id' packet Htag Hpacket)
          as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
        rewrite Hsender in Hstate.
        rewrite Hstate in Hhandler.
        rewrite Hbody in Hpacket_body.
        subst body dst.
        pose proof
          (cadence_projected_timer_handler_sent_fallback_vote_valid
             decode_authentic
             (local_time (st_owner scheduled) event_time)
             (st_owner scheduled) (tp_dst packet) (st_timer scheduled)
             (st:=st) (d:=d) (outputs:=outputs) (sent:=sent)
             (commands:=timer_commands)
             vote Hhandler Hvalid Hin)
          as Hfacts.
        rewrite Hsender.
        exact Hfacts.
      }
      all: cbn [event_sent_packets] in Hpacket; contradiction.
    Qed.

    Lemma cadence_projected_initialized_honest_fallback_packets_verify
        (decode_authentic :
          forall me0 s0 proposer votes chunks root proposer_signature,
            fallback_decoded_root me0 s0 proposer votes chunks =
              Some (root, proposer_signature) ->
            proposer_signature =
              cadence_validator_sign_proposal_root proposer s0 root)
        (tr : list (@timed_event TargetTimedParamsT))
        (net : @timed_network TargetTimedParamsT) :
      @initialized_timed_execution TargetTimedParamsT tr net ->
      mcp_honest_fallback_packets_verify tr.
    Proof.
      intros Hexec.
      unfold mcp_honest_fallback_packets_verify.
      intros ev packet vote Hevent Hpacket Hhonest Hbody.
      unfold initialized_timed_execution in Hexec.
      destruct
        (@timed_step_star_event_step TargetTimedParamsT
           _ _ _ ev Hexec Hevent)
        as (prefix & suffix & net_before & net_after
            & Htrace & Hprefix & Hstep & Hsuffix).
      assert
        (Hstate0 :
          tn_state (@timed_init_network TargetTimedParamsT)
            (tp_sender packet) =
          McpHonestState
            (@initial_mcp_local_state
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCertT)).
      {
        unfold timed_init_network.
        cbn.
        unfold TargetTimedParamsT, CadencePublicProjectedMcpTimedParams,
          CadenceProjectedMcpTimedParams, McpTimedParams.
        cbn.
        unfold initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      destruct
        (mcp_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network TargetTimedParamsT)
           (net':=net_before) (tr:=prefix)
           (tp_sender packet) Hprefix Hstate0)
        as [st_before Hstate_before].
      assert
        (Hvalid :
          cadence_local_harvested_evidence_valid st_before).
      {
        eapply cadence_projected_initialized_harvested_evidence.
        {
          exact decode_authentic.
        }
        {
          exact Hprefix.
        }
        {
          exact Hhonest.
        }
        {
          exact Hstate_before.
        }
      }
      eapply cadence_projected_timed_step_honest_fallback_packet_valid.
      {
        exact decode_authentic.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hvalid.
      }
      {
        exact Hpacket.
      }
      {
        exact Hbody.
      }
    Qed.

  End ProjectedFallbackValidity.

  Lemma cadence_mvba_prior_proposals_prefix
      (tr prefix suffix : list CadencePublicEventT) :
    tr = prefix ++ suffix ->
    cadence_mvba_decisions_have_prior_proposals tr ->
    cadence_mvba_decisions_have_prior_proposals prefix.
  Proof.
    intros Htrace Hsource.
    unfold cadence_mvba_decisions_have_prior_proposals in *.
    intros callback_prefix callback callback_suffix
      v now s mb cert Hprefix Hinput.
    destruct
      (Hsource callback_prefix callback (callback_suffix ++ suffix)
         v now s mb cert)
      as [proposer [proposal_event [Hin Houtput]]].
    {
      rewrite Htrace, Hprefix.
      rewrite <- app_assoc.
      reflexivity.
    }
    {
      exact Hinput.
    }
    exists proposer, proposal_event.
    split; assumption.
  Qed.

  Lemma cadence_timed_step_event_sent_src_sender
      {params : TimedParams}
      (net net' : @timed_network params)
      (ev : @timed_event params)
      (packet : @timed_packet params) :
    @timed_step params net net' ev ->
    In packet (@event_sent_packets params ev) ->
    tp_src packet = tp_sender packet.
  Proof.
    intros Hstep Hpacket.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent
          new_packets next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hstarted Hhandler Hcommands Htag
      | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hstarted Hhandler Hcommands Htag
      | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ].
    {
      destruct
        (net_timer_commands
           (local_time (tp_dst delivered) event_time)
           (tp_dst delivered) (tp_src delivered) (tp_body delivered)
           (tn_state net0 (tp_dst delivered)));
        cbn [event_sent_packets] in Hpacket.
      all:
        pose proof
          (@tag_packets_from_sender params
             event_time (tn_next_id net0) (tp_dst delivered)
             sent new_packets next_id' packet Htag Hpacket)
          as Hsender;
        destruct
          (@tag_packets_from_in params
             event_time (tn_next_id net0) (tp_dst delivered)
             sent new_packets next_id' packet Htag Hpacket)
          as [dst [body [_ [Hsrc _]]]];
        congruence.
    }
    all:
      try (
        cbn [event_sent_packets] in Hpacket;
        match goal with
        | Htag :
            @tag_packets_from ?params0
              ?now ?next ?src ?sent = (?tagged, ?next') |- _ =>
          pose proof
            (@tag_packets_from_sender params0
               now next src sent tagged next' packet Htag Hpacket)
            as Hsender;
          destruct
            (@tag_packets_from_in params0
               now next src sent tagged next' packet Htag Hpacket)
            as [dst [body [_ [Hsrc _]]]];
          congruence
        end).
    all: contradiction.
  Qed.

  Lemma cadence_projected_fast_block_honest_vote_causality
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot))) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    cadence_mvba_decisions_have_prior_proposals source_trace ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    mcp_fast_block_honest_vote_causality_for_slot
      target_trace watched_slot.
  Proof.
    intros Hexec Hsafety Hmvba Hprojects.
    intros target_event target_packet sender mb proposer entry votes signed
      Htarget_event Htarget_packet Htarget_sender Htarget_body Hvalid Hqc
      Hsigned_in Hsigned_honest.
    destruct
      (cadence_forall2_projected_step_in_target
         target_event Hprojects Htarget_event)
      as [source_event [Hsource_event Hstep_projects]].
    assert
      (Htarget_watched :
        mcp_message_for_slot
          watched_slot (tp_body target_packet) = true).
    {
      rewrite Htarget_body.
      unfold mcp_message_for_slot.
      cbn [mcp_message_slot].
      rewrite bool_decide_eq_true_2 by reflexivity.
      reflexivity.
    }
    destruct
      (cadence_projected_step_target_sent_packet
         target_packet Hstep_projects Htarget_packet Htarget_watched)
      as [source_packet [Hsource_packet Hpacket_projects]].
    pose proof Hpacket_projects as Hpacket_fields.
    destruct Hpacket_fields as
      [Hpacket_sender [Hpacket_src [Hpacket_dst
        [Hpacket_sent_at [Hpacket_body _Hpacket_watched]]]]].
    assert
      (Hsource_body :
        tp_body source_packet =
          CMsgChorus (MMsgFastBlock watched_slot mb)).
    {
      transitivity (CMsgChorus (tp_body target_packet)).
      {
        exact Hpacket_body.
      }
      {
        f_equal.
        exact Htarget_body.
      }
    }
    pose proof Hstep_projects as Hstep_projects_full.
    destruct Hstep_projects_full as
      (prefix & rest
       & source_before & source_after & target_before & target_after
       & Htrace & Hprefix & Hsource_step & Htarget_step
       & Hbefore & Hafter & Hsent_by_time
       & Htimer_projects & Hschedule_projects
       & _Hmvba_proposals & _Hmvba_inputs).
    assert
      (Hprefix_exec :
        @initialized_timed_execution CadencePublicTimedParamsT
          (prefix ++ [source_event]) source_after).
    {
      unfold initialized_timed_execution in Hprefix |- *.
      eapply cadence_timed_step_star_snoc.
      {
        exact Hprefix.
      }
      {
        exact Hsource_step.
      }
    }
    assert
      (Htrace_prefix :
        source_trace = (prefix ++ [source_event]) ++ rest).
    {
      rewrite Htrace.
      rewrite <- app_assoc.
      reflexivity.
    }
    assert
      (Hprefix_mvba :
        cadence_mvba_decisions_have_prior_proposals
          (prefix ++ [source_event])).
    {
      eapply cadence_mvba_prior_proposals_prefix.
      {
        exact Htrace_prefix.
      }
      {
        exact Hmvba.
      }
    }
    assert
      (Htrace_safe :
        cadence_trace_signatures_safe
          validator_private_key sign byzantine_handlers
          (prefix ++ [source_event]) (tn_time source_after)).
    {
      eapply
        (cadence_initialized_trace_signatures_causally_safe
           validator_private_key sign).
      {
        exact (cadence_public_fallback_decode_source Hsafety).
      }
      {
        exact
          (cadence_public_byzantine_handler_parametricity Hsafety).
      }
      {
        exact Hprefix_exec.
      }
      {
        exact Hprefix_mvba.
      }
    }
    destruct Htrace_safe as [Hsent_safe _Houtputs_safe].
    assert
      (Hsource_event_prefix :
        In source_event (prefix ++ [source_event])).
    {
      apply in_or_app.
      right.
      simpl.
      left.
      reflexivity.
    }
    pose proof
      (Hsent_safe
         source_event Hsource_event_prefix source_packet Hsource_packet)
      as Hmessage_safe.
    pose proof
      (@eq_ind CadenceMessageT
         (tp_body source_packet)
         (fun msg =>
            cadence_message_signatures_safe
              (cadence_concrete_signature_safe
                 (prefix ++ [source_event]) (tn_time source_after))
              msg)
         Hmessage_safe
         (CMsgChorus (MMsgFastBlock watched_slot mb))
         Hsource_body)
      as Hfast_block_message_safe.
    pose proof
      (cadence_fast_block_message_safe Hfast_block_message_safe)
      as Hmetablock_safe.
    pose proof Hqc as Hqc_facts.
    destruct Hqc_facts as
      [Hmb_slot [Hproposer_in [Hevidence
        [Hentry_proposer Hfast_qc]]]].
    destruct Hfast_qc as
      [Hentry_slot [Hentry_proposer_in
        [Hquorum [Hnodup Hvoters]]]].
    destruct (Hvoters signed Hsigned_in)
      as [Hsigned_entry Hsigned_validator].
    assert
      (Hsignature_safe :
        cadence_concrete_signature_safe
          (prefix ++ [source_event]) (tn_time source_after)
          (signed_entry_signature signed)).
    {
      eapply metablock_fast_qc_signature_safe.
      {
        exact Hmetablock_safe.
      }
      {
        exact Hevidence.
      }
      {
        exact Hsigned_in.
      }
    }
    pose proof
      (cadence_valid_fast_metablock_signed_entry_facts
         signed Hvalid Hqc Hsigned_in)
      as Hsignature.
    assert
      (Hsignature_origin :
        cadence_honest_signature_sent_by_time
          (prefix ++ [source_event]) (tn_time source_after)
          (signed_entry_voter signed)
          (SignFirstRoundEntryPayload entry)
          (signed_entry_signature signed)).
    {
      eapply cadence_safe_signature_as_honest_has_direct_origin.
      {
        exact (cadence_public_validator_keys_registered Hsafety).
      }
      {
        exact (cadence_public_signature_binding Hsafety).
      }
      {
        exact Hsigned_honest.
      }
      {
        exact Hsignature_safe.
      }
      {
        exact Hsignature.
      }
    }
    destruct
      (cadence_honest_first_round_signature_origin Hsignature_origin)
      as [source_vote_event [source_vote_packet [vote [source_signed
        [Hsource_vote_event [Hsource_vote_time
          [Hsource_vote_packet [Hsource_vote_sender
            [Hsource_vote_body [Hvote_voter
              [Hsource_signed_in [Hsource_signed_voter
                [Hsource_signed_entry Hsource_signed_signature]]]]]]]]]]]]].
    assert (Hsource_signed_eq : source_signed = signed).
    {
      destruct source_signed as
        [source_signed_entry source_signed_voter source_signed_signature].
      destruct signed as
        [target_signed_entry target_signed_voter target_signed_signature].
      cbn in *.
      subst source_signed_entry.
      subst source_signed_voter.
      subst source_signed_signature.
      rewrite Hsigned_entry.
      reflexivity.
    }
    subst source_signed.
    destruct
      (cadence_initialized_honest_first_round_packet_snapshot_source
         validator_private_key sign byzantine_handlers
         (tr:=prefix ++ [source_event]) (net:=source_after)
         source_vote_event source_vote_packet (vote:=vote)
         Hprefix_exec)
      as [vote_pre [vote_post [vote_before [vote_after
        [vote_state_before [vote_state_after [vote_slot_state
          [Hvote_trace [Hvote_prefix [Hvote_step [Hvote_suffix
            [Hvote_state_before [Hvote_state_after
              [Hvote_snapshot [Hvote_snapshot_voter
                [Hvote_sent Hvote_chunks]]]]]]]]]]]]]]]].
    {
      rewrite Hsource_vote_sender.
      exact Hsigned_honest.
    }
    {
      exact Hsource_vote_event.
    }
    {
      exact Hsource_vote_packet.
    }
    {
      exact Hsource_vote_body.
    }
    assert (Hvote_slot : vote_message_slot vote = watched_slot).
    {
      assert
        (Hcarried_slot :
          entry_slot (signed_entry_entry signed) =
            vote_message_slot vote).
      {
        eapply cadence_vote_message_for_entry_slot.
        rewrite <- Hvote_snapshot.
        exact Hsource_signed_in.
      }
      rewrite Hsigned_entry in Hcarried_slot.
      rewrite <- Hcarried_slot.
      exact Hentry_slot.
    }
    assert (Hsource_vote_event_full : In source_vote_event source_trace).
    {
      rewrite Htrace_prefix.
      apply in_or_app.
      left.
      exact Hsource_vote_event.
    }
    destruct
      (cadence_forall2_projected_step_in_source
         source_vote_event Hprojects Hsource_vote_event_full)
      as [target_vote_event
        [Htarget_vote_event Hvote_step_projects]].
    assert
      (Hproject_vote_body :
        project_cadence_packet_body watched_slot source_vote_packet =
          Some (tp_dst source_vote_packet, MMsgVote vote)).
    {
      unfold project_cadence_packet_body.
      refine
        (@eq_ind CadenceMessageT
           (CMsgChorus (MMsgVote vote))
           (fun body =>
              match body with
              | CMsgChorus msg =>
                  if mcp_message_for_slot watched_slot msg
                  then Some (tp_dst source_vote_packet, msg)
                  else None
              | CMsgAcs _ => None
              end =
              Some (tp_dst source_vote_packet, MMsgVote vote))
           _ (tp_body source_vote_packet) (eq_sym Hsource_vote_body)).
      cbn.
      unfold mcp_message_for_slot.
      cbn [mcp_message_slot].
      rewrite bool_decide_eq_true_2 by exact Hvote_slot.
      reflexivity.
    }
    destruct
      (cadence_projected_step_source_sent_packet
         source_vote_packet Hvote_step_projects
         Hsource_vote_packet Hproject_vote_body)
      as [target_vote_packet
        [Htarget_vote_packet Hvote_packet_projects]].
    destruct Hvote_packet_projects as
      [Hvote_packet_sender [Hvote_packet_src [Hvote_packet_dst
        [Hvote_packet_sent_at
          [Hvote_packet_body _Hvote_packet_watched]]]]].
    assert
      (Htarget_vote_body :
        tp_body target_vote_packet = MMsgVote vote).
    {
      pose proof
        (eq_trans (eq_sym Hvote_packet_body) Hsource_vote_body)
        as Hwrapped_vote_body.
      injection Hwrapped_vote_body.
      tauto.
    }
    pose proof Hvote_step_projects as Hvote_steps.
    destruct Hvote_steps as
      (vote_source_prefix & vote_source_rest
       & vote_source_before & vote_source_after
       & vote_target_before & vote_target_after
       & Hvote_source_trace & Hvote_source_prefix_exec
       & Hvote_source_step & Hvote_target_step
       & Hvote_before_projects & Hvote_after_projects
       & Hvote_source_sent_by_time
       & Hvote_timer_projects & Hvote_schedule_projects
       & _Hvote_mvba_proposals & _Hvote_mvba_inputs).
    assert
      (Hsource_vote_src :
        tp_src source_vote_packet = tp_sender source_vote_packet).
    {
      eapply cadence_timed_step_event_sent_src_sender.
      {
        exact Hvote_source_step.
      }
      {
        exact Hsource_vote_packet.
      }
    }
    assert
      (Hsource_vote_sent_at :
        tp_sent_at source_vote_packet = te_time source_vote_event).
    {
      eapply timed_step_event_sent_at.
      {
        exact Hvote_source_step.
      }
      {
        exact Hsource_vote_packet.
      }
    }
    assert
      (Hsource_event_time :
        tn_time source_after = te_time source_event).
    {
      symmetry.
      exact (proj2 (timed_step_time Hsource_step)).
    }
    assert
      (Hvote_projection_time :
        te_time source_vote_event = te_time target_vote_event).
    {
      exact (cadence_projected_step_time Hvote_step_projects).
    }
    assert
      (Hfast_projection_time :
        te_time source_event = te_time target_event).
    {
      exact (cadence_projected_step_time Hstep_projects).
    }
    exists vote.
    split.
    {
      unfold mcp_vote_message_carries_signed_entry.
      repeat split; try assumption.
      exact (eq_sym Hvote_voter).
    }
    split.
    {
      exact Hvote_voter.
    }
    assert
      (Htarget_vote_time :
        te_time target_vote_event <= te_time target_event).
    {
      eapply Nat.le_trans.
      {
        apply Nat.eq_le_incl.
        exact (eq_sym Hvote_projection_time).
      }
      eapply Nat.le_trans.
      {
        exact Hsource_vote_time.
      }
      apply Nat.eq_le_incl.
      exact (eq_trans Hsource_event_time Hfast_projection_time).
    }
    assert
      (Htarget_vote_sender :
        tp_sender target_vote_packet = signed_entry_voter signed).
    {
      exact (eq_trans Hvote_packet_sender Hsource_vote_sender).
    }
    assert
      (Htarget_vote_src :
        tp_src target_vote_packet = signed_entry_voter signed).
    {
      exact
        (eq_trans Hvote_packet_src
           (eq_trans Hsource_vote_src Hsource_vote_sender)).
    }
    assert
      (Htarget_vote_sent_at :
        tp_sent_at target_vote_packet = te_time target_vote_event).
    {
      exact
        (eq_trans Hvote_packet_sent_at
           (eq_trans Hsource_vote_sent_at Hvote_projection_time)).
    }
    exists target_vote_event, target_vote_packet.
    repeat split; assumption.
  Qed.

  Lemma cadence_projected_timer_clock_environment
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot)) :
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    cadence_network_projects
      (source_trace:=source_trace) (watched_slot:=watched_slot)
      [] source_net target_net ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    McpLocalTimerClockEnvironment
      timer_lag [watched_slot] target_trace (tn_time target_net).
  Proof.
    intros Htarget_exec Hfinal_projects Hstep_projects Henv.
    constructor.
    {
      exact (cadence_public_liveness_bounded_clock_skew Henv).
    }
    {
      exact (cadence_public_liveness_monotone_local_clock Henv).
    }
    {
      intros h tm ev Hhonest _Hwatched Hin Htimer.
      eapply mcp_initialized_timer_not_early.
      {
        exact Htarget_exec.
      }
      {
        exact Hhonest.
      }
      {
        exact Hin.
      }
      {
        exact Htimer.
      }
    }
    {
      eapply cadence_bounded_timer_fairness_projects.
      {
        exact Hstep_projects.
      }
      {
        exact
          (eq_rect
             (tn_time source_net)
             (fun end_time =>
                @bounded_local_timer_fairness
                  CadencePublicTimedParamsT
                  timer_lag source_trace end_time)
             (cadence_public_liveness_timer_fairness Henv)
             (tn_time target_net)
             (cadence_projected_time Hfinal_projects)).
      }
    }
  Qed.

  Lemma cadence_public_open_chorus_slot_opening_exact
      (me : Validator) (s opened : SlotT)
      (chorus chorus' : @McpLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list
        (Validator *
         @McpMessage
           Validator Root Chunk MerkleProof Share Sig FastCommitCertT MvbaCert))
      (timers : list (timer_command (@McpTimer Validator))) :
    cadence_open_chorus_slot
      validators network_delta phase_gap clock_epsilon
      recover_proposals cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate me s chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputOpened opened) outputs ->
    slot_opened opened chorus = false /\
    slot_opened opened chorus' = true.
  Proof.
    intros Hopen Houtput.
    assert (Hopened : opened = s).
    {
      eapply cadence_open_chorus_slot_opened_output_eq.
      {
        exact Hopen.
      }
      {
        exact Houtput.
      }
    }
    subst opened.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus)
      eqn:Hresolved.
    {
      inversion Hopen; subst; clear Hopen.
      simpl in Houtput.
      contradiction.
    }
    assert (Hnot_opened : slot_opened s chorus = false).
    {
      destruct (slot_opened s chorus); simpl in Hresolved.
      {
        discriminate.
      }
      {
        reflexivity.
      }
    }
    split.
    {
      exact Hnot_opened.
    }
    remember (open_slot_and_skip_lower s chorus) as opened_state.
    destruct
      (finalization_certificate_for
         s (mls_finalization_certificates opened_state))
      as [cert |] eqn:Hcertificate.
    {
      destruct
        (retained_finalization_certificate_valid
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate cert)
        eqn:Hvalid.
      {
        destruct
          (finalize_retained_certificate
             validators recover_proposals cert opened_state)
          as [[cert_outputs cert_state] cert_sent] eqn:Hfinalize.
        assert
          (Hopen_slots :
            mls_open_slots cert_state = mls_open_slots opened_state).
        {
          eapply projection_finalize_retained_certificate_preserves_open_slots.
          exact Hfinalize.
        }
        inversion Hopen; subst; clear Hopen.
        unfold slot_opened.
        rewrite Hopen_slots.
        pose proof (projection_slot_opened_open_self s chorus) as Hopened.
        unfold slot_opened in Hopened.
        exact Hopened.
      }
      {
        inversion Hopen; subst; clear Hopen.
        exact (projection_slot_opened_open_self s chorus).
      }
    }
    {
      inversion Hopen; subst; clear Hopen.
      exact (projection_slot_opened_open_self s chorus).
    }
  Qed.

  Lemma cadence_public_open_chorus_slot_preserves_opened
      (me : Validator) (s opened : SlotT)
      (chorus chorus' : @McpLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list
        (Validator *
         @McpMessage
           Validator Root Chunk MerkleProof Share Sig FastCommitCertT MvbaCert))
      (timers : list (timer_command (@McpTimer Validator))) :
    cadence_open_chorus_slot
      validators network_delta phase_gap clock_epsilon
      recover_proposals cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate me s chorus =
      (outputs, chorus', sent, timers) ->
    slot_opened opened chorus = true ->
    slot_opened opened chorus' = true.
  Proof.
    intros Hopen Hopened.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus)
      eqn:Hresolved.
    {
      inversion Hopen; subst; clear Hopen.
      exact Hopened.
    }
    assert
      (Hopened_after_open :
        slot_opened opened (open_slot_and_skip_lower s chorus) = true).
    {
      destruct (decide (opened = s)) as [Heq | Hneq].
      {
        subst opened.
        exact (projection_slot_opened_open_self s chorus).
      }
      {
        rewrite projection_slot_opened_open_lower by exact Hneq.
        exact Hopened.
      }
    }
    remember (open_slot_and_skip_lower s chorus) as opened_state.
    destruct
      (finalization_certificate_for
         s (mls_finalization_certificates opened_state))
      as [cert |] eqn:Hcertificate.
    {
      destruct
        (retained_finalization_certificate_valid
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate cert)
        eqn:Hvalid.
      {
        destruct
          (finalize_retained_certificate
             validators recover_proposals cert opened_state)
          as [[cert_outputs cert_state] cert_sent] eqn:Hfinalize.
        assert
          (Hopen_slots :
            mls_open_slots cert_state = mls_open_slots opened_state).
        {
          eapply projection_finalize_retained_certificate_preserves_open_slots.
          exact Hfinalize.
        }
        inversion Hopen; subst; clear Hopen.
        unfold slot_opened.
        rewrite Hopen_slots.
        unfold slot_opened in Hopened_after_open.
        exact Hopened_after_open.
      }
      {
        inversion Hopen; subst; clear Hopen.
        exact Hopened_after_open.
      }
    }
    {
      inversion Hopen; subst; clear Hopen.
      exact Hopened_after_open.
    }
  Qed.

  Lemma cadence_public_open_scheduled_prefix_preserves_opened
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat) (opened : SlotT)
      (chorus chorus' : @McpLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list
        (Validator *
         @McpMessage
           Validator Root Chunk MerkleProof Share Sig FastCommitCertT MvbaCert))
      (timers : list (timer_command (@McpTimer Validator))) :
    cadence_open_scheduled_prefix
      validators network_delta phase_gap clock_epsilon
      recover_proposals cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    slot_opened opened chorus = true ->
    slot_opened opened chorus' = true.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [|slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Hopened.
    {
      cbn [cadence_open_scheduled_prefix] in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      exact Hopened.
    }
    {
      cbn [cadence_open_scheduled_prefix] in Hprefix.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             validators network_delta phase_gap clock_epsilon
             recover_proposals cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries
             cadence_valid_fast_commit_certificate me
             (acs_slot_at conductor_config slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             validators network_delta phase_gap clock_epsilon
             recover_proposals cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries
             cadence_valid_fast_commit_certificate conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        {
          exact Hrest.
        }
        {
          eapply cadence_public_open_chorus_slot_preserves_opened.
          {
            exact Hopen.
          }
          {
            exact Hopened.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             validators network_delta phase_gap clock_epsilon
             recover_proposals cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries
             cadence_valid_fast_commit_certificate conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply IH.
        {
          exact Hrest.
        }
        {
          exact Hopened.
        }
      }
    }
  Qed.

  Lemma cadence_public_open_scheduled_prefix_opening_exact
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat) (opened : SlotT)
      (chorus chorus' : @McpLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list
        (Validator *
         @McpMessage
           Validator Root Chunk MerkleProof Share Sig FastCommitCertT MvbaCert))
      (timers : list (timer_command (@McpTimer Validator))) :
    cadence_open_scheduled_prefix
      validators network_delta phase_gap clock_epsilon
      recover_proposals cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    In (MOutputOpened opened) outputs ->
    slot_opened opened chorus = false /\
    slot_opened opened chorus' = true.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [|slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix Houtput.
    {
      cbn [cadence_open_scheduled_prefix] in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      simpl in Houtput.
      contradiction.
    }
    {
      cbn [cadence_open_scheduled_prefix] in Hprefix.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             validators network_delta phase_gap clock_epsilon
             recover_proposals cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries
             cadence_valid_fast_commit_certificate me
             (acs_slot_at conductor_config slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             validators network_delta phase_gap clock_epsilon
             recover_proposals cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries
             cadence_valid_fast_commit_certificate conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        unfold coalesce_prefix_open_outputs in Houtput.
        apply in_app_or in Houtput.
        destruct Houtput as [Houtput | Houtput].
        {
          assert (Houtput1 : In (MOutputOpened opened) outputs1).
          {
            destruct (mcp_outputs_have_log outputs2).
            {
              apply mcp_outputs_without_logs_opened_inv.
              exact Houtput.
            }
            {
              exact Houtput.
            }
          }
          assert
            (Hexact :
              slot_opened opened chorus = false /\
              slot_opened opened chorus1 = true).
          {
            eapply cadence_public_open_chorus_slot_opening_exact.
            {
              exact Hopen.
            }
            {
              exact Houtput1.
            }
          }
          destruct Hexact as [Hnot_opened Hopened1].
          split.
          {
            exact Hnot_opened.
          }
          {
            eapply cadence_public_open_scheduled_prefix_preserves_opened.
            {
              exact Hrest.
            }
            {
              exact Hopened1.
            }
          }
        }
        {
          destruct (IH chorus1 outputs2 chorus' sent2 timers2 Hrest Houtput)
            as [Hnot_opened1 Hopened_after].
          split.
          {
            destruct (slot_opened opened chorus) eqn:Hopened_before.
            {
              assert
                (Hpreserved : slot_opened opened chorus1 = true).
              {
                eapply cadence_public_open_chorus_slot_preserves_opened.
                {
                  exact Hopen.
                }
                {
                  exact Hopened_before.
                }
              }
              rewrite Hnot_opened1 in Hpreserved.
              discriminate.
            }
            {
              reflexivity.
            }
          }
          {
            exact Hopened_after.
          }
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             validators network_delta phase_gap clock_epsilon
             recover_proposals cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries
             cadence_valid_fast_commit_certificate conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left in Houtput.
        eapply IH.
        {
          exact Hrest.
        }
        {
          exact Houtput.
        }
      }
    }
  Qed.

  Lemma cadence_public_honest_timer_opening_exact
      (now : LocalTime) (me : Validator)
      (tm : @CadenceTimer Validator)
      (st st' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (opened : SlotT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputOpened opened)) outputs ->
    slot_opened opened (cls_chorus st) = false /\
    slot_opened opened (cls_chorus st') = true.
  Proof.
    intros Hhandler Houtput.
    assert
      (Hopen_timer :
        exists fired,
          tm = CTimerOpenSlot fired).
    {
      eapply
        (cadence_honest_timer_handler_opened_output_inv
           (CadenceByzantineData:=CadenceByzantineDataT)).
      {
        exact Hhandler.
      }
      {
        exact Houtput.
      }
    }
    destruct Hopen_timer as [fired Htimer].
    subst tm.
    cbn [cadence_honest_timer_handler] in Hhandler.
    destruct
      (cadence_open_scheduled_prefix
         validators network_delta phase_gap clock_epsilon
         recover_proposals cadence_validator_sign_fallback_entry
         cadence_validator_sign_commit_entries
         cadence_valid_fast_commit_certificate conductor_config
         me (slot_number fired)
         (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_timers] eqn:Hopen.
    destruct
      (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCertT) (MvbaCert:=MvbaCert)
         validators conductor_config acs_decision_delay me now
         mcp_outputs chorus' (cls_conductor st) (cls_acs st))
      as [[[cadence_outputs st_final] routed_sent] routed_timers]
      eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    assert (Hmcp_output : In (MOutputOpened opened) mcp_outputs).
    {
      eapply cadence_finish_chorus_step_chorus_output_inv.
      {
        exact Hfinish.
      }
      {
        exact Houtput.
      }
    }
    assert
      (Hexact :
        slot_opened opened (cls_chorus st) = false /\
        slot_opened opened chorus' = true).
    {
      eapply cadence_public_open_scheduled_prefix_opening_exact.
      {
        exact Hopen.
      }
      {
        exact Hmcp_output.
      }
    }
    unfold cadence_finish_chorus_step in Hfinish.
    destruct
      (cadence_feed_chorus_completions
         validators conductor_config acs_decision_delay me now
         mcp_outputs (cls_conductor st) (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent' routed_timers'] eqn:Hrouted.
    inversion Hfinish; subst; clear Hfinish.
    exact Hexact.
  Qed.

  Lemma cadence_public_timed_step_opening_exact
      (net net' : CadencePublicNetworkT) (ev : CadencePublicEventT)
      (v : Validator)
      (st : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (opened : SlotT) :
    @timed_step CadencePublicTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadencePublicTimedParamsT
      v (COutputChorus (MOutputOpened opened)) ev ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      slot_opened opened (cls_chorus st) = false /\
      slot_opened opened (cls_chorus st') = true.
  Proof.
    intros Hstep Hstate Houtput.
    assert
      (Hopen_timer :
        exists fired,
          cadence_open_slot_timer_event v fired ev).
    {
      eapply cadence_timed_step_honest_opened_output_is_open_timer.
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Houtput.
      }
    }
    destruct Hopen_timer as [fired Htimer_event].
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      cbn
        [net_handlers input_handlers input_timer_commands startup_handler
         handle_timer local_time environment_local_time
         timed_protocol_params timed_environment_params
         CadencePublicTimedParamsT CadenceTimedParams
         CadenceTimedProtocolParams CadenceTimedEnvironmentParams]
        in *;
      autorewrite with timed_network_state in *;
      unfold cadence_open_slot_timer_event in Htimer_event;
      simpl in Htimer_event.
    all:
      repeat match goal with
      | H : context[match ?commands with [] => _ | _ :: _ => _ end] |- _ =>
          destruct commands; simpl in H
      end.
    all:
      try contradiction.
    destruct Htimer_event as [Howner Htimer].
    subst v.
    rewrite Hstate in Hhandler.
    simpl in Hhandler.
    simpl in Houtput.
    destruct Houtput as [_ Houtput].
    destruct
      (cadence_honest_timer_handler
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         cadence_validator_sign_proposal_root cadence_validator_sign_entry
         cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         cadence_validator_sign_commit_entries
         cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
         cadence_valid_mvba_input cadence_try_fallback_metablock
         conductor_config acs_decision_delay
         (local_clock (st_owner scheduled) event_time)
         (st_owner scheduled) (st_timer scheduled) st)
      as [[[outputs_h st_h] sent_h] timers_h] eqn:Hhonest.
    inversion Hhandler; subst; clear Hhandler.
    assert
      (Hexact :
        slot_opened opened (cls_chorus st) = false /\
        slot_opened opened (cls_chorus st_h) = true).
    {
      eapply cadence_public_honest_timer_opening_exact.
      {
        exact Hhonest.
      }
      {
        exact Houtput.
      }
    }
    exists st_h.
    split.
    {
      rewrite update_node_state_eq.
      reflexivity.
    }
    {
      exact Hexact.
    }
  Qed.

  Lemma cadence_public_projected_source_opening
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT)
      (source_event : CadencePublicEventT)
      (target_event :
        @timed_event
          (CadencePublicProjectedMcpTimedParams source_trace watched_slot))
      (v : Validator) :
    cadence_timed_step_projects
      (source_trace:=source_trace) (watched_slot:=watched_slot)
      source_event target_event ->
    node_is_honest v = true ->
    @event_outputs CadencePublicTimedParamsT
      v (COutputChorus (MOutputOpened watched_slot)) source_event ->
    @event_outputs
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      v (MOutputOpened watched_slot) target_event.
  Proof.
    intros Hstep_projects Hhonest Hsource_output.
    destruct Hstep_projects as
      (prefix & rest
       & source_before & source_after & target_before & target_after
       & Htrace & Hprefix & Hsource_step & Htarget_step
       & Hbefore & Hafter & Hsource_sent_by_time
       & Htimer_projects & Hschedule_projects
       & _Hmvba_proposals & _Hmvba_inputs).
    destruct
      (cadence_network_projects_honest_states v Hbefore Hhonest)
      as [source_local_before
        [target_local_before
          [Hsource_state_before
            [Htarget_state_before Hlocal_before]]]].
    assert
      (Hsource_exact :
        exists source_local_after',
          tn_state source_after v =
            CadenceHonestNodeState source_local_after' /\
          slot_opened watched_slot (cls_chorus source_local_before) = false /\
          slot_opened watched_slot (cls_chorus source_local_after') = true).
    {
      eapply cadence_public_timed_step_opening_exact.
      {
        exact Hsource_step.
      }
      {
        exact Hsource_state_before.
      }
      {
        exact Hsource_output.
      }
    }
    destruct Hsource_exact as
      [source_local_after'
        [Hsource_state_after'
          [Hsource_not_opened Hsource_opened]]].
    destruct
      (cadence_network_projects_honest_states v Hafter Hhonest)
      as [source_local_after
        [target_local_after
          [Hsource_state_after
            [Htarget_state_after Hlocal_after]]]].
    assert
      (Hsource_local_after :
        source_local_after' = source_local_after).
    {
      congruence.
    }
    subst source_local_after'.
    assert
      (Htarget_not_opened :
        slot_opened watched_slot target_local_before = false).
    {
      rewrite <- (cadence_projected_opened Hlocal_before).
      exact Hsource_not_opened.
    }
    assert
      (Htarget_opened :
        slot_opened watched_slot target_local_after = true).
    {
      rewrite <- (cadence_projected_opened Hlocal_after).
      exact Hsource_opened.
    }
    assert
      (Htarget_opened_in :
        In watched_slot (mls_open_slots target_local_after)).
    {
      exact
        (slot_opened_true_in
           watched_slot target_local_after Htarget_opened).
    }
    assert
      (Htarget_source :
        In watched_slot (mls_open_slots target_local_before) \/
        @event_outputs
          (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
          v (MOutputOpened watched_slot) target_event).
    {
      eapply mcp_timed_step_exact_opened_slots_source_for_node.
      {
        exact Htarget_step.
      }
      {
        exact Htarget_state_before.
      }
      {
        exact Htarget_state_after.
      }
      {
        exact Htarget_opened_in.
      }
    }
    destruct Htarget_source as
      [Htarget_opened_before | Htarget_output].
    {
      assert
        (Htarget_opened_before_true :
          slot_opened watched_slot target_local_before = true).
      {
        unfold slot_opened.
        apply List.existsb_exists.
        exists watched_slot.
        split.
        {
          exact Htarget_opened_before.
        }
        {
          apply bool_decide_eq_true_2.
          reflexivity.
        }
      }
      rewrite Htarget_not_opened in Htarget_opened_before_true.
      discriminate.
    }
    {
      exact Htarget_output.
    }
  Qed.

  Lemma cadence_public_projected_opening_by_time
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot))
      (deadline : GlobalTime) (v : Validator) :
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    node_is_honest v = true ->
    cadence_slot_opened_by_time
      source_trace deadline v watched_slot ->
    exists target_event,
      In target_event target_trace /\
      @event_input
        (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
        v (MInputOpenSlot watched_slot) target_event /\
      @event_outputs
        (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
        v (MOutputOpened watched_slot) target_event /\
      te_time target_event <= deadline.
  Proof.
    intros Htarget_exec Hsteps Hhonest Hopened.
    destruct Hopened as
      [source_event
        [Hsource_event [Hsource_time Hsource_output]]].
    change
      (@event_outputs CadencePublicTimedParamsT
         v (COutputChorus (MOutputOpened watched_slot)) source_event)
      in Hsource_output.
    destruct
      (cadence_forall2_projected_step_in_source
         source_event Hsteps Hsource_event)
      as [target_event [Htarget_event Hstep_projects]].
    assert
      (Htarget_output :
        @event_outputs
          (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
          v (MOutputOpened watched_slot) target_event).
    {
      eapply cadence_public_projected_source_opening.
      {
        exact Hstep_projects.
      }
      {
        exact Hhonest.
      }
      {
        exact Hsource_output.
      }
    }
    assert
      (Htarget_input :
        @event_input
          (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
          v (MInputOpenSlot watched_slot) target_event).
    {
      eapply mcp_opened_event_source.
      {
        exact Htarget_exec.
      }
      {
        exact Hhonest.
      }
      {
        exact Htarget_event.
      }
      {
        exact Htarget_output.
      }
    }
    exists target_event.
    repeat split; try assumption.
    pose proof (cadence_projected_step_time Hstep_projects) as Htime.
    eapply Nat.le_trans.
    {
      apply Nat.eq_le_incl.
      symmetry.
      exact Htime.
    }
    {
      exact Hsource_time.
    }
  Qed.

  (**
    A watched-slot MVBA proposal in the projected Chorus trace is the wrapped
    proposal emitted by the paired executable Cadence event.  The projection
    preserves global event time, so bounded proposal observations transfer
    without changing their deadline.
  *)
  Lemma cadence_public_projected_mvba_proposal_to_source_by_time
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (deadline : GlobalTime) (v : Validator) (mb : MetaBlockT) :
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    node_is_honest v = true ->
    mcp_mvba_proposed_by_time
      target_trace deadline v watched_slot mb ->
    cadence_mvba_proposed_by_time
      source_trace deadline v watched_slot mb.
  Proof.
    intros Hsteps Hhonest Hproposed.
    unfold mcp_mvba_proposed_by_time in Hproposed.
    unfold cadence_mvba_proposed_by_time.
    destruct Hproposed as
      [target_event
        [Htarget_event [Htarget_time Htarget_output]]].
    destruct
      (cadence_forall2_projected_step_in_target
         target_event Hsteps Htarget_event)
      as [source_event [Hsource_event Hstep_projects]].
    pose proof
      (cadence_projected_step_time Hstep_projects)
      as Htime.
    destruct Hstep_projects as
      (prefix & rest
       & source_before & source_after & target_before & target_after
       & Htrace & Hprefix & Hsource_step & Htarget_step
       & Hbefore & Hafter & Hsource_sent_by_time
       & Htimer_projects & Hschedule_projects
       & Hmvba_proposals & Hmvba_inputs).
    exists source_event.
    split.
    {
      exact Hsource_event.
    }
    split.
    {
      change
        (@te_time CadencePublicTimedParamsT source_event <= deadline)%nat.
      eapply Nat.le_trans.
      {
        apply Nat.eq_le_incl.
        exact Htime.
      }
      {
        exact Htarget_time.
      }
    }
    {
      change
        (@event_outputs CadencePublicTimedParamsT
          v (COutputChorus (MOutputMvbaPropose watched_slot mb))
          source_event).
      apply Hmvba_proposals.
      {
        exact Hhonest.
      }
      {
        change
          (@event_outputs
            (CadencePublicProjectedMcpTimedParams
               source_trace watched_slot)
            v (MOutputMvbaPropose watched_slot mb) target_event)
          in Htarget_output.
        exact Htarget_output.
      }
    }
  Qed.

  (**
    A watched-slot MVBA callback delivered to executable Cadence is delivered
    to the paired projected Chorus step.  Both ends retain the same global
    event time, even though the projection erases Cadence's local-clock input
    argument.
  *)
  Lemma cadence_public_projected_mvba_input_from_source_between
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (start deadline : GlobalTime)
      (v : Validator) (mb : MetaBlockT) (cert : MvbaCert) :
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    node_is_honest v = true ->
    cadence_mvba_decision_input_between
      source_trace start deadline v watched_slot mb cert ->
    mcp_mvba_decision_input_between
      target_trace start deadline v watched_slot mb cert.
  Proof.
    intros Hsteps Hhonest Hdecision.
    unfold cadence_mvba_decision_input_between in Hdecision.
    unfold mcp_mvba_decision_input_between.
    destruct Hdecision as
      [source_event
        [Hsource_event
          [Hsource_start [Hsource_deadline Hsource_input]]]].
    destruct
      (cadence_forall2_projected_step_in_source
         source_event Hsteps Hsource_event)
      as [target_event [Htarget_event Hstep_projects]].
    pose proof
      (cadence_projected_step_time Hstep_projects)
      as Htime.
    destruct Hstep_projects as
      (prefix & rest
       & source_before & source_after & target_before & target_after
       & Htrace & Hprefix & Hsource_step & Htarget_step
       & Hbefore & Hafter & Hsource_sent_by_time
       & Htimer_projects & Hschedule_projects
       & Hmvba_proposals & Hmvba_inputs).
    exists target_event.
    split.
    {
      exact Htarget_event.
    }
    split.
    {
      change
        (start <=
          @te_time
            (CadencePublicProjectedMcpTimedParams
               source_trace watched_slot)
            target_event)%nat.
      eapply Nat.le_trans.
      {
        exact Hsource_start.
      }
      {
        apply Nat.eq_le_incl.
        exact Htime.
      }
    }
    split.
    {
      change
        (@te_time
            (CadencePublicProjectedMcpTimedParams
               source_trace watched_slot)
            target_event <= deadline)%nat.
      eapply Nat.le_trans.
      {
        apply Nat.eq_le_incl.
        symmetry.
        exact Htime.
      }
      {
        exact Hsource_deadline.
      }
    }
    {
      assert
        (Htarget_input :
          @event_input
            (CadencePublicProjectedMcpTimedParams
               source_trace watched_slot)
            v (MInputMvbaDecision watched_slot mb cert) target_event).
      {
        apply (proj1 (Hmvba_inputs v mb cert Hhonest)).
        exists (local_clock v (te_time source_event)).
        exact Hsource_input.
      }
      destruct target_event as [target_time target_kind].
      destruct target_kind;
        cbn [event_input] in Htarget_input |- *;
        try contradiction.
      destruct Htarget_input as [Hdst Hinp].
      subst.
      repeat split; reflexivity.
    }
  Qed.

  Lemma list_find_some_split
      {A : Type} (f : A -> bool) (xs : list A) (x : A) :
    List.find f xs = Some x ->
    exists prefix suffix,
      xs = prefix ++ x :: suffix /\
      (forall y, In y prefix -> f y = false) /\
      f x = true.
  Proof.
    induction xs as [|head tail IH]; simpl.
    {
      discriminate.
    }
    {
      destruct (f head) eqn:Hhead.
      {
        intros Hfind.
        inversion Hfind; subst head.
        exists [], tail.
        split.
        {
          reflexivity.
        }
        split.
        {
          intros y Hin.
          contradiction.
        }
        {
          exact Hhead.
        }
      }
      {
        intros Hfind.
        destruct (IH Hfind)
          as [prefix [suffix [Htail [Hprefix Hx]]]].
        exists (head :: prefix), suffix.
        split.
        {
          simpl.
          rewrite Htail.
          reflexivity.
        }
        split.
        {
          intros y [Hy | Hy].
          {
            subst y.
            exact Hhead.
          }
          {
            exact (Hprefix y Hy).
          }
        }
        {
          exact Hx.
        }
      }
    }
  Qed.

  Lemma timed_step_star_prefix_event_before
      {params : TimedParams}
      (net net' : @timed_network params)
      (prefix suffix : list (@timed_event params))
      (earlier later : @timed_event params) :
    @timed_step_star params
      net net' (prefix ++ later :: suffix) ->
    In earlier prefix ->
    te_time earlier < te_time later.
  Proof.
    revert net.
    induction prefix as [|head tail IH]; intros net Hstar Hin.
    {
      contradiction.
    }
    {
      simpl in Hstar.
      inversion Hstar as
        [|net0 net1 net2 event events Hstep Hrest];
        subst.
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst head.
        destruct (timed_step_time Hstep) as [_ Hafter].
        pose proof
          (@event_time_in_timed_step_star_bounds
             params net1 net' (tail ++ later :: suffix)
             later Hrest) as [Hbefore _].
        {
          apply in_app_iff.
          right.
          simpl.
          left.
          reflexivity.
        }
        lia.
      }
      {
        eapply IH; eassumption.
      }
    }
  Qed.

  Lemma timed_step_timer_started_before
      {params : TimedParams}
      (net net' : @timed_network params)
      (ev : @timed_event params)
      (h : @name params) (tm : @timer_payload params) :
    @timed_step params net net' ev ->
    @event_timer params h tm ev ->
    In h (tn_started net).
  Proof.
    intros Hstep Htimer.
    destruct Hstep;
      simpl in Htimer;
      try contradiction.
    {
      destruct timer_commands;
        contradiction.
    }
    destruct Htimer as [Howner _Htimer].
    subst h.
    assumption.
  Qed.

  Lemma timed_step_star_bounded_distinct_event_in_prefix
      {params : TimedParams}
      (net net' : @timed_network params)
      (prefix suffix : list (@timed_event params))
      (earlier later : @timed_event params) :
    @timed_step_star params
      net net' (prefix ++ later :: suffix) ->
    In earlier (prefix ++ later :: suffix) ->
    te_time earlier <= te_time later ->
    earlier <> later ->
    In earlier prefix.
  Proof.
    intros Hstar Hin Htime Hdistinct.
    apply in_app_iff in Hin.
    destruct Hin as [Hin_prefix | Hin_later].
    {
      exact Hin_prefix.
    }
    simpl in Hin_later.
    destruct Hin_later as [Heq | Hin_suffix].
    {
      subst later.
      exfalso.
      exact (Hdistinct eq_refl).
    }
    apply in_split in Hin_suffix.
    destruct Hin_suffix as [middle [rest Hsuffix]].
    assert (Hlater_before : te_time later < te_time earlier).
    {
      eapply
        (@timed_step_star_prefix_event_before
           params net net'
           (prefix ++ later :: middle) rest later earlier).
      {
        rewrite Hsuffix in Hstar.
        pose proof
          (List.app_assoc prefix (later :: middle) (earlier :: rest))
          as Htrace_eq.
        simpl in Htrace_eq.
        rewrite Htrace_eq in Hstar.
        exact Hstar.
      }
      {
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
    }
    lia.
  Qed.

  Lemma acs_conductor_ready_next_decision_schedules_slot_exact
      (now : LocalTime) (window : nat)
      (pairs : list (Validator * nat))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator))
      (slot_no : nat) :
    window = S (acs_current_window conductor) ->
    acs_conductor_ready conductor_config conductor = true ->
    In slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    acs_conductor_handle_input
      conductor_config
      (AcsCInputAcsDecided window pairs now)
      conductor =
      (outputs, conductor') ->
    exists deadline,
      deadline = acs_conductor_schedule_time conductor_config now slot_no /\
      In
        (AcsCOutputScheduleOpen
           (acs_slot_at conductor_config slot_no) deadline)
        outputs.
  Proof.
    intros Hwindow Hready Hin Hhandle.
    cbn [acs_conductor_handle_input] in Hhandle.
    unfold acs_conductor_after_decision in Hhandle.
    unfold acs_conductor_maybe_enter_decided_window in Hhandle.
    case_bool_decide.
    2: {
      contradiction.
    }
    change
      (acs_conductor_ready
         conductor_config
         {|
           acs_current_window := acs_current_window conductor;
           acs_scheduled_slots := acs_scheduled_slots conductor;
           acs_completed_slots := acs_completed_slots conductor;
           acs_last_slots := acs_last_slots conductor;
           acs_proposed_windows := acs_proposed_windows conductor;
           acs_pending_decisions :=
             (window, pairs) :: acs_pending_decisions conductor;
         |})
      with (acs_conductor_ready conductor_config conductor)
      in Hhandle.
    rewrite Hready in Hhandle.
    cbn [acs_conductor_enter_window] in Hhandle.
    inversion Hhandle; subst outputs conductor'; clear Hhandle.
    exists (acs_conductor_schedule_time conductor_config now slot_no).
    split.
    {
      reflexivity.
    }
    unfold acs_conductor_schedule_window_outputs.
    change
      (In
         (acs_conductor_schedule_open_output
            conductor_config now slot_no)
         (List.map
            (acs_conductor_schedule_open_output conductor_config now)
            (acs_conductor_window_slots
               conductor_config
               (acs_conductor_decision_first_slot
                  conductor_config pairs)))).
    apply in_map.
    exact Hin.
  Qed.

  Lemma acs_conductor_ready_next_decision_schedules_slot
      (now : LocalTime) (window : nat)
      (pairs : list (Validator * nat))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator))
      (slot_no : nat) :
    window = S (acs_current_window conductor) ->
    acs_conductor_ready conductor_config conductor = true ->
    In slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    acs_conductor_handle_input
      conductor_config
      (AcsCInputAcsDecided window pairs now)
      conductor =
      (outputs, conductor') ->
    exists deadline,
      In
        (AcsCOutputScheduleOpen
           (acs_slot_at conductor_config slot_no) deadline)
        outputs.
  Proof.
    intros Hwindow Hready Hin Hhandle.
    destruct
      (@acs_conductor_ready_next_decision_schedules_slot_exact
         now window pairs conductor conductor' outputs slot_no
         Hwindow Hready Hin Hhandle)
      as [deadline [_ Hschedule]].
    exists deadline.
    exact Hschedule.
  Qed.

  (**
    Completion transfers from the executable Cadence trace to its watched-slot
    Chorus projection.  The proof selects the first source completion event.
    Therefore the source state immediately before that event cannot already
    contain the completed slot.  Exact pre/post state projection and the
    standalone handler's completed-slot source property then force the paired
    target step to emit [MOutputCompleted].
  *)
  Lemma cadence_public_projected_completion_by_time_from_source
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (deadline : GlobalTime) (v : Validator) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    node_is_honest v = true ->
    cadence_slot_completed_by_time
      source_trace deadline v (slot_number watched_slot) ->
    mcp_slot_completed_by_time
      target_trace deadline v (slot_number watched_slot).
  Proof.
    intros Hsource_exec Hsteps Hhonest Hsource_completed.
    assert
      (completion_decision :
        forall ev : CadencePublicEventT,
          Decision
            (@event_outputs CadencePublicTimedParamsT
               v
               (COutputChorus
                  (MOutputCompleted (slot_number watched_slot)))
               ev)).
    {
      intros ev.
      destruct ev as [event_time event_kind].
      destruct event_kind;
        cbn.
      all:
        lazymatch goal with
        | |- Decision (?lhs = ?rhs /\ In ?out ?outputs) =>
            destruct (decide (lhs = rhs)) as [Heq | Hneq];
            [ destruct
                (List.in_dec eq_dec_of_decision out outputs)
                as [Hin | Hnot_in];
              [ left; split; assumption
              | right; intros [_ Hin]; contradiction ]
            | right; intros [Heq _]; contradiction ]
        | |- Decision False =>
            right; tauto
        end.
    }
    set
      (is_completion :=
         fun ev : CadencePublicEventT =>
           @bool_decide
             (@event_outputs CadencePublicTimedParamsT
                v
                (COutputChorus
                   (MOutputCompleted (slot_number watched_slot)))
                ev)
             (completion_decision ev)).
    destruct (List.find is_completion source_trace)
      as [source_event |] eqn:Hfind.
    2: {
      destruct Hsource_completed as
        [completed_event
          [Hcompleted_in [_Hcompleted_time Hcompleted_output]]].
      pose proof
        (List.find_none
           is_completion source_trace Hfind
           completed_event Hcompleted_in)
        as Hfalse.
      unfold is_completion in Hfalse.
      change
        (@bool_decide
           (@event_outputs CadencePublicTimedParamsT
              v
              (COutputChorus
                 (MOutputCompleted (slot_number watched_slot)))
              completed_event)
           (completion_decision completed_event) = false)
        in Hfalse.
      rewrite
        (@bool_decide_eq_true_2
           (@event_outputs CadencePublicTimedParamsT
              v
              (COutputChorus
                 (MOutputCompleted (slot_number watched_slot)))
              completed_event)
           (completion_decision completed_event)
           Hcompleted_output)
        in Hfalse.
      discriminate.
    }
    destruct
      (list_find_some_split
         is_completion source_trace (x:=source_event) Hfind)
      as [first_prefix
        [first_suffix
          [Hfirst_trace [Hfirst_prefix Hfirst_output_bool]]]].
    assert
      (Hsource_output :
        @event_outputs CadencePublicTimedParamsT
          v
          (COutputChorus
             (MOutputCompleted (slot_number watched_slot)))
          source_event).
    {
      unfold is_completion in Hfirst_output_bool.
      exact
        (@bool_decide_eq_true_1
           (@event_outputs CadencePublicTimedParamsT
              v
              (COutputChorus
                 (MOutputCompleted (slot_number watched_slot)))
              source_event)
           (completion_decision source_event)
           Hfirst_output_bool).
    }
    assert
      (Hsource_event_in : In source_event source_trace).
    {
      rewrite Hfirst_trace.
      apply in_app_iff.
      right.
      simpl.
      left.
      reflexivity.
    }
    assert
      (Hsource_time : te_time source_event <= deadline).
    {
      destruct Hsource_completed as
        [completed_event
          [Hcompleted_in [Hcompleted_time Hcompleted_output]]].
      rewrite Hfirst_trace in Hcompleted_in.
      apply in_app_iff in Hcompleted_in.
      destruct Hcompleted_in as
        [Hcompleted_prefix | [Hcompleted_eq | Hcompleted_suffix]].
      {
        specialize
          (Hfirst_prefix completed_event Hcompleted_prefix).
        unfold is_completion in Hfirst_prefix.
        change
          (@bool_decide
             (@event_outputs CadencePublicTimedParamsT
                v
                (COutputChorus
                   (MOutputCompleted (slot_number watched_slot)))
                completed_event)
             (completion_decision completed_event) = false)
          in Hfirst_prefix.
        rewrite
          (@bool_decide_eq_true_2
             (@event_outputs CadencePublicTimedParamsT
                v
                (COutputChorus
                   (MOutputCompleted (slot_number watched_slot)))
                completed_event)
             (completion_decision completed_event)
             Hcompleted_output)
          in Hfirst_prefix.
        discriminate.
      }
      {
        subst completed_event.
        exact Hcompleted_time.
      }
      {
        apply in_split in Hcompleted_suffix.
        destruct Hcompleted_suffix as
          [middle [suffix Hfirst_suffix_split]].
        assert
          (Hbefore :
            te_time source_event < te_time completed_event).
        {
          eapply
            (@timed_step_star_prefix_event_before
               CadencePublicTimedParamsT
               (@timed_init_network CadencePublicTimedParamsT)
               source_net
               (first_prefix ++ source_event :: middle)
               suffix source_event completed_event).
          {
            unfold initialized_timed_execution in Hsource_exec.
            rewrite Hfirst_trace, Hfirst_suffix_split in Hsource_exec.
            rewrite <- app_assoc.
            exact Hsource_exec.
          }
          {
            apply in_app_iff.
            right.
            simpl.
            left.
            reflexivity.
          }
        }
        lia.
      }
    }
    destruct
      (cadence_forall2_projected_step_in_source
         source_event Hsteps Hsource_event_in)
      as [target_event [Htarget_event Hstep_projects]].
    pose proof
      (cadence_projected_step_time Hstep_projects)
      as Hprojected_time.
    destruct Hstep_projects as
      (prefix & rest
       & source_before & source_after & target_before & target_after
       & Htrace & Hprefix & Hsource_step & Htarget_step
       & Hbefore & Hafter
       & _Hsource_sent_by_time & _Htimer_projects & _Hschedule_projects
       & _Hmvba_proposals & _Hmvba_inputs).
    destruct
      (cadence_network_projects_honest_states
         v Hbefore Hhonest)
      as [source_local_before
        [target_local_before
          [Hsource_state_before
            [Htarget_state_before Hlocal_before]]]].
    destruct
      (cadence_network_projects_honest_states
         v Hafter Hhonest)
      as [source_local_after
        [target_local_after
          [Hsource_state_after
            [Htarget_state_after Hlocal_after]]]].
    destruct
      (cadence_timed_step_completed_output_matches_post_state
         (net:=source_before) (net':=source_after)
         (ev:=source_event) v (st:=source_local_before)
         (slot_number watched_slot)
         Hsource_step Hsource_state_before Hsource_output)
      as [source_local_after'
        [Hsource_state_after' Hsource_completed_after]].
    assert (Hsource_local_after_eq :
      source_local_after' = source_local_after).
    {
      pose proof
        (eq_trans
           (eq_sym Hsource_state_after')
           Hsource_state_after)
        as Hstate_eq.
      inversion Hstate_eq.
      reflexivity.
    }
    subst source_local_after'.
    assert
      (Hsource_not_completed_before :
        slot_number_completed
          (slot_number watched_slot)
          (mls_completed_slots (cls_chorus source_local_before)) = false).
    {
      destruct
        (slot_number_completed
           (slot_number watched_slot)
           (mls_completed_slots (cls_chorus source_local_before)))
        eqn:Hcompleted_before.
      2: {
        reflexivity.
      }
      assert
        (Hinitial_state :
          tn_state
            (@timed_init_network CadencePublicTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        change
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCertT CadenceByzantineDataT
             node_is_honest cadence_public_byzantine_init v =
           CadenceHonestNodeState cadence_initial_local_state).
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      destruct
        (cadence_timed_step_star_completed_slots_source_for_node
           (net:=@timed_init_network CadencePublicTimedParamsT)
           (net':=source_before) (tr:=prefix)
           (st:=cadence_initial_local_state)
           (st':=source_local_before)
           v Hprefix Hinitial_state Hsource_state_before
           (slot_number watched_slot) Hcompleted_before)
        as [Hinitial_completed
           | [earlier_event
                [Hearlier_in Hearlier_output]]].
      {
        cbn in Hinitial_completed.
        discriminate.
      }
      {
        assert
          (Hearlier_source : In earlier_event source_trace).
        {
          rewrite Htrace.
          apply in_app_iff.
          left.
          exact Hearlier_in.
        }
        assert
          (Hearlier_bool : is_completion earlier_event = true).
        {
          unfold is_completion.
          exact
            (@bool_decide_eq_true_2
               (@event_outputs CadencePublicTimedParamsT
                  v
                  (COutputChorus
                     (MOutputCompleted (slot_number watched_slot)))
                  earlier_event)
               (completion_decision earlier_event)
               Hearlier_output).
        }
        assert
          (Hfound_before_earlier :
            te_time source_event <= te_time earlier_event).
        {
          rewrite Hfirst_trace in Hearlier_source.
          apply in_app_iff in Hearlier_source.
          destruct Hearlier_source as
            [Hearlier_first_prefix
            | [Hearlier_eq | Hearlier_first_suffix]].
          {
            specialize
              (Hfirst_prefix earlier_event Hearlier_first_prefix).
            rewrite Hearlier_bool in Hfirst_prefix.
            discriminate.
          }
          {
            subst earlier_event.
            reflexivity.
          }
          {
            apply in_split in Hearlier_first_suffix.
            destruct Hearlier_first_suffix as
              [middle [suffix Hsuffix_split]].
            apply Nat.lt_le_incl.
            eapply
              (@timed_step_star_prefix_event_before
                 CadencePublicTimedParamsT
                 (@timed_init_network CadencePublicTimedParamsT)
                 source_net
                 (first_prefix ++ source_event :: middle)
                 suffix source_event earlier_event).
            {
              unfold initialized_timed_execution in Hsource_exec.
              rewrite Hfirst_trace, Hsuffix_split in Hsource_exec.
              rewrite <- app_assoc.
              exact Hsource_exec.
            }
            {
              apply in_app_iff.
              right.
              simpl.
              left.
              reflexivity.
            }
          }
        }
        pose proof
          (@event_time_in_timed_step_star_bounds
             CadencePublicTimedParamsT
             (@timed_init_network CadencePublicTimedParamsT)
             source_before prefix earlier_event
             Hprefix Hearlier_in)
          as [_ Hearlier_before].
        destruct (timed_step_time Hsource_step)
          as [Hsource_event_after _].
        exfalso.
        apply (Nat.lt_irrefl (te_time source_event)).
        eapply Nat.le_lt_trans.
        {
          eapply Nat.le_trans.
          {
            exact Hfound_before_earlier.
          }
          {
            exact Hearlier_before.
          }
        }
        {
          exact Hsource_event_after.
        }
      }
    }
    assert
      (Htarget_not_completed_before :
        slot_number_completed
          (slot_number watched_slot)
          (mls_completed_slots target_local_before) = false).
    {
      rewrite <-
        (cadence_projected_completed Hlocal_before).
      exact Hsource_not_completed_before.
    }
    assert
      (Htarget_completed_after :
        slot_number_completed
          (slot_number watched_slot)
          (mls_completed_slots target_local_after) = true).
    {
      rewrite <-
        (cadence_projected_completed Hlocal_after).
      exact Hsource_completed_after.
    }
    destruct
      (mcp_timed_step_completed_slots_source_for_node
         (net:=target_before) (net':=target_after)
         (ev:=target_event)
         (st:=target_local_before) (st':=target_local_after)
         v
         Htarget_step Htarget_state_before Htarget_state_after
         (slot_number watched_slot) Htarget_completed_after)
      as [Htarget_completed_before | Htarget_output].
    {
      rewrite Htarget_not_completed_before in Htarget_completed_before.
      discriminate.
    }
    {
      exists target_event.
      split.
      {
        exact Htarget_event.
      }
      split.
      {
        eapply Nat.le_trans.
        {
          apply Nat.eq_le_incl.
          symmetry.
          exact Hprojected_time.
        }
        {
          exact Hsource_time.
        }
      }
      {
        exact Htarget_output.
      }
    }
  Qed.

  (**
    A projected watched-slot MVBA callback has a source Cadence callback at
    the same global time.  The projection erases the source callback's
    local-clock argument, so the reverse witness exposes it existentially.
  *)
  Lemma cadence_public_projected_mvba_input_to_source_between
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (start deadline : GlobalTime)
      (v : Validator) (mb : MetaBlockT) (cert : MvbaCert) :
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    node_is_honest v = true ->
    mcp_mvba_decision_input_between
      target_trace start deadline v watched_slot mb cert ->
    exists source_event now,
      In source_event source_trace /\
      start <= te_time source_event /\
      te_time source_event <= deadline /\
      @event_input CadencePublicTimedParamsT
        v (CInputMvbaDecision now watched_slot mb cert) source_event.
  Proof.
    intros Hsteps Hhonest Hdecision.
    unfold mcp_mvba_decision_input_between in Hdecision.
    destruct Hdecision as
      [target_event
        [Htarget_event
          [Htarget_start [Htarget_deadline Htarget_input_shape]]]].
    assert
      (Htarget_input :
        @event_input
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot)
          v (MInputMvbaDecision watched_slot mb cert) target_event).
    {
      destruct target_event as [event_time event_kind].
      destruct event_kind;
        cbn [event_input] in Htarget_input_shape |- *;
        try contradiction.
      destruct inp;
        cbn [event_input] in Htarget_input_shape |- *;
        try contradiction.
      destruct Htarget_input_shape
        as [Hnode [Hslot [Hmb Hcert]]].
      subst.
      repeat split; reflexivity.
    }
    destruct
      (cadence_forall2_projected_step_in_target
         target_event Hsteps Htarget_event)
      as [source_event [Hsource_event Hstep_projects]].
    pose proof (cadence_projected_step_time Hstep_projects) as Htime.
    destruct Hstep_projects as
      (prefix & rest
       & source_before & source_after & target_before & target_after
       & Htrace & Hprefix & Hsource_step & Htarget_step
       & Hbefore & Hafter & Hsource_sent_by_time
       & Htimer_projects & Hschedule_projects
       & Hmvba_proposals & Hmvba_inputs).
    destruct
      (proj2 (Hmvba_inputs v mb cert Hhonest) Htarget_input)
      as [now Hsource_input].
    exists source_event, now.
    repeat split; try assumption.
    {
      eapply Nat.le_trans.
      {
        exact Htarget_start.
      }
      {
        exact (Nat.eq_le_incl _ _ (eq_sym Htime)).
      }
    }
    {
      eapply Nat.le_trans.
      {
        exact (Nat.eq_le_incl _ _ Htime).
      }
      {
        exact Htarget_deadline.
      }
    }
  Qed.

  (**
    Participation at the projected Chorus boundary implies participation at
    the executable Cadence boundary.  Opening transfers through event
    observations; completion transfers from source to target; and the
    executable Conductor proof rules out skipping an opened slot.
  *)
  Lemma cadence_public_projected_participant_to_source
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (t : GlobalTime) (v : Validator) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    node_is_honest v = true ->
    mcp_mvba_participating_by_time target_trace t v watched_slot ->
    cadence_mvba_participating_by_time
      source_trace t v watched_slot.
  Proof.
    intros Hsource_exec Henv Hobservations Hsteps Hhonest
      [Htarget_opened [Htarget_not_completed Htarget_not_skipped]].
    assert
      (Hsource_opened :
        cadence_slot_opened_by_time
          source_trace t v watched_slot).
    {
      destruct Htarget_opened as
        [target_event
          [Htarget_event [Htarget_time Htarget_output]]].
      destruct
        (cadence_forall2_projected_event_in_target
           target_event Hobservations Htarget_event)
        as [source_event [Hsource_event Hobservation]].
      destruct Hobservation as [Htime [_Hfinalization Hopening]].
      destruct (Hopening v watched_slot Hhonest Htarget_output)
        as [_Hslot Hsource_output].
      exists source_event.
      split.
      {
        exact Hsource_event.
      }
      split.
      {
        eapply Nat.le_trans.
        {
          exact (Nat.eq_le_incl _ _ Htime).
        }
        {
          exact Htarget_time.
        }
      }
      {
        exact Hsource_output.
      }
    }
    split.
    {
      exact Hsource_opened.
    }
    split.
    {
      intros Hsource_completed.
      apply Htarget_not_completed.
      eapply cadence_public_projected_completion_by_time_from_source;
        eauto.
    }
    {
      intros Hsource_skipped.
      eapply
        (cadence_public_liveness_no_honest_open_skip_conflict
           (tr:=source_trace) (net:=source_net)
           (v_open:=v) (v_skip:=v) (t_open:=t) (t_skip:=t)
           (slot_no:=slot_number watched_slot)
           Hsource_exec Henv);
        eauto.
      exists watched_slot.
      split; [reflexivity | exact Hsource_opened].
    }
  Qed.

  (**
    Participation at the executable Cadence boundary implies participation in
    the projected one-slot Chorus execution.  This is the converse adapter
    needed to transfer the source MVBA module's all-participants premise.
  *)
  Lemma cadence_public_source_participant_to_projected
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot))
      (t : GlobalTime) (v : Validator) :
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    node_is_honest v = true ->
    cadence_mvba_participating_by_time
      source_trace t v watched_slot ->
    mcp_mvba_participating_by_time target_trace t v watched_slot.
  Proof.
    intros Htarget_exec Hobservations Hsteps Hhonest
      [Hsource_opened [Hsource_not_completed Hsource_not_skipped]].
    destruct
      (cadence_public_projected_opening_by_time
         (source_trace:=source_trace) (watched_slot:=watched_slot)
         (target_trace:=target_trace) (target_net:=target_net)
         (deadline:=t) (v:=v)
         Htarget_exec Hsteps Hhonest Hsource_opened)
      as [target_event
        [Htarget_event [_Htarget_input
          [Htarget_output Htarget_time]]]].
    assert
      (Htarget_opened :
        mcp_slot_opened_by_time target_trace t v watched_slot).
    {
      exists target_event.
      repeat split; assumption.
    }
    split.
    {
      exact Htarget_opened.
    }
    split.
    {
      intros Htarget_completed.
      apply Hsource_not_completed.
      eapply cadence_completed_by_time_from_projected_trace; eauto.
    }
    {
      intros Htarget_skipped.
      destruct Htarget_skipped as
        [higher [skipped_event [Hlower
          [Hskipped_event [_Hskipped_time [Hhigher_output _Hrest]]]]]].
      destruct
        (cadence_forall2_projected_event_in_target
           skipped_event Hobservations Hskipped_event)
        as [source_event [_Hsource_event Hobservation]].
      destruct Hobservation as [_Htime [_Hfinalization Hopening]].
      destruct
        (Hopening v higher Hhonest Hhigher_output)
        as [Hhigher_eq _Hsource_output].
      subst higher.
      lia.
    }
  Qed.

  (**
    The distributed MVBA liveness contract transfers from executable Cadence
    to the projected one-slot Chorus trace.  All participation and proposal
    premises are translated through executable trace projection.  Callback
    agreement uses the public MVBA agreement contract from
    [CadenceSafetyEnvironment], not a protocol-progress assumption.
  *)
  Lemma cadence_public_projected_mvba_contract_unrestricted
      (GST source_ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot)) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST source_ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    forall s t deadline,
      In s [watched_slot] ->
      mcp_mvba_honest_participant_by_time target_trace t s ->
      mcp_mvba_all_participating_honest_proposed_by_time
        target_trace t s ->
      Nat.max t GST + mvba_latency <= deadline ->
      exists mb,
        mcp_mvba_common_decision_between
          target_trace t (Nat.max t GST) deadline s mb.
  Proof using EqDecision1.
    intros Hsource_exec Htarget_exec Hsafety Henv
      Hobservations Hsteps s t deadline Hin
      Htarget_participant Htarget_proposed Hdeadline.
    simpl in Hin.
    destruct Hin as [Hs | Hin]; [subst s | contradiction].
    assert
      (Hsource_participant :
        cadence_mvba_honest_participant_by_time
          source_trace t watched_slot).
    {
      destruct Htarget_participant as
        [v [Hhonest Hparticipating]].
      exists v.
      split.
      {
        exact Hhonest.
      }
      {
        eapply cadence_public_projected_participant_to_source; eauto.
      }
    }
    assert
      (Hsource_proposed :
        cadence_mvba_all_participating_honest_proposed_by_time
          source_trace t watched_slot).
    {
      intros v Hhonest Hsource_participating.
      assert
        (Htarget_participating :
          mcp_mvba_participating_by_time
            target_trace t v watched_slot).
      {
        eapply cadence_public_source_participant_to_projected; eauto.
      }
      destruct
        (Htarget_proposed v Hhonest Htarget_participating)
        as [mb [Htarget_mb [Hvalid Hslot]]].
      exists mb.
      split.
      {
        eapply cadence_public_projected_mvba_proposal_to_source_by_time;
          eauto.
      }
      split; assumption.
    }
    destruct
      (cadence_public_liveness_mvba_liveness Henv
         (s:=watched_slot) (t:=t) (deadline:=deadline)
         Hsource_participant Hsource_proposed Hdeadline)
      as [mb Hsource_common].
    exists mb.
    destruct Hsource_common as
      [Hvalid [Hslot [Hsource_callbacks Hsource_agreement]]].
    split.
    {
      exact Hvalid.
    }
    split.
    {
      exact Hslot.
    }
    split.
    {
      intros v Hhonest Htarget_participating.
      assert
        (Hsource_participating :
          cadence_mvba_participating_by_time
            source_trace t v watched_slot).
      {
        eapply cadence_public_projected_participant_to_source; eauto.
      }
      destruct
        (Hsource_callbacks v Hhonest Hsource_participating)
        as [cert [Hcert Hsource_callback]].
      exists cert.
      split.
      {
        exact Hcert.
      }
      {
        eapply cadence_public_projected_mvba_input_from_source_between;
          eauto.
      }
    }
    {
      intros v mb' cert' Hhonest Htarget_participating
        Hcert' Htarget_callback.
      assert
        (Hsource_participating :
          cadence_mvba_participating_by_time
            source_trace t v watched_slot).
      {
        eapply cadence_public_projected_participant_to_source; eauto.
      }
      destruct
        (Hsource_callbacks v Hhonest Hsource_participating)
        as [cert [Hcert Hsource_callback]].
      destruct Hsource_callback as
        [source_event
          [Hsource_event
            [Hsource_start [Hsource_deadline Hsource_input]]]].
      destruct
        (cadence_public_projected_mvba_input_to_source_between
           (source_trace:=source_trace) (watched_slot:=watched_slot)
           (target_trace:=target_trace)
           (start:=Nat.max t GST) (deadline:=deadline)
           (v:=v) (mb:=mb') (cert:=cert')
           Hsteps Hhonest Htarget_callback)
        as [source_event'
          [now'
            [Hsource_event'
              [Hsource_start'
                [Hsource_deadline' Hsource_input']]]]].
      symmetry.
      eapply
        (cadence_public_mvba_agreement Hsafety
           v v source_event source_event'
           (local_clock v (te_time source_event)) now'
           watched_slot mb mb' cert cert');
        eauto.
    }
  Qed.

  Lemma cadence_public_projected_mvba_contract_with_target_ell
      (GST source_ell target_ell
       conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot)) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST source_ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    forall s t deadline,
      In s [watched_slot] ->
      mcp_liveness_slot_eligible network_delta GST target_ell s ->
      mcp_mvba_honest_participant_by_time target_trace t s ->
      mcp_mvba_all_participating_honest_proposed_by_time
        target_trace t s ->
      Nat.max t GST + mvba_latency <= deadline ->
      exists mb,
        mcp_mvba_common_decision_between
          target_trace t (Nat.max t GST) deadline s mb.
  Proof using EqDecision1.
    intros Hsource_exec Htarget_exec Hsafety Henv
      Hobservations Hsteps s t deadline Hin _Heligible.
    eapply cadence_public_projected_mvba_contract_unrestricted; eauto.
  Qed.

  Lemma cadence_public_projected_mvba_contract
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot)) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    forall s t deadline,
      In s [watched_slot] ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      mcp_mvba_honest_participant_by_time target_trace t s ->
      mcp_mvba_all_participating_honest_proposed_by_time
        target_trace t s ->
      Nat.max t GST + mvba_latency <= deadline ->
      exists mb,
        mcp_mvba_common_decision_between
          target_trace t (Nat.max t GST) deadline s mb.
  Proof using EqDecision1.
    eapply
      cadence_public_projected_mvba_contract_with_target_ell.
  Qed.

  (**
    The concrete periodic configuration discharges the remaining finite slot
    search obligation in the generic Conductor implementation interface.
  *)
  Lemma cadence_public_periodic_conductor_implementation
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    @CadenceConductorImplementationObligations
      Validator validators node_is_honest
      network_delta clock_epsilon conductor_config.
  Proof.
    intros Henv.
    eapply cadence_public_liveness_conductor_implementation.
    {
      apply periodic_conductor_config_first_slot_oracle_correct.
      exact
        (cadence_public_slot_period_positive
           (cadence_public_liveness_recovery_timing Henv)).
    }
    {
      exact Henv.
    }
  Qed.

  (**
    Projection does not invent additional active slots.  Every opening in the
    standalone one-slot trace is proved by
    [cadence_event_openings_project] to be the watched slot, so any
    duplicate-free list of active slots has length at most one.
  *)
  Lemma cadence_public_projected_active_slot_bound_one
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot))) :
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    mcp_honest_active_slot_bound target_trace 1.
  Proof.
    intros Hobservations v t active_slots Hhonest Hnodup Hactive.
    assert
      (Honly_watched :
        forall s,
          In s active_slots ->
          s = watched_slot).
    {
      intros s Hin.
      destruct (Hactive s Hin) as [Hopened _Hnot_completed].
      destruct Hopened as
        [target_event
          [Htarget_event [_Htarget_time Htarget_output]]].
      destruct
        (cadence_forall2_projected_event_in_target
           target_event Hobservations Htarget_event)
        as [source_event [_Hsource_event Hobservation]].
      destruct Hobservation as [_Htime [_Hfinalization Hopening]].
      exact (proj1 (Hopening v s Hhonest Htarget_output)).
    }
    destruct active_slots as [|first rest].
    {
      simpl.
      lia.
    }
    {
      destruct rest as [|second rest].
      {
        simpl.
        lia.
      }
      {
        inversion Hnodup as [|first' rest' Hfirst_not_in _Hrest_nodup];
          subst first' rest'.
        assert (Hfirst : first = watched_slot).
        {
          apply Honly_watched.
          simpl.
          left.
          reflexivity.
        }
        assert (Hsecond : second = watched_slot).
        {
          apply Honly_watched.
          simpl.
          right.
          left.
          reflexivity.
        }
        exfalso.
        apply Hfirst_not_in.
        rewrite Hfirst, Hsecond.
        simpl.
        left.
        reflexivity.
      }
    }
  Qed.

  (**
    Any opening admitted by the projected one-slot execution is an opening of
    the watched canonical slot.  Thus the standalone environment's
    all-openings schedule condition follows from the public watched-slot
    schedule, rather than from an assumption about projected protocol
    behavior.
  *)
  Lemma cadence_public_projected_openings_scheduled_from_schedule
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot))) :
    slot_in_schedule (acs_slot_at conductor_config) watched_slot ->
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    forall v t s,
      node_is_honest v = true ->
      mcp_slot_opened_by_time target_trace t v s ->
      slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    intros Hwatched_scheduled Hobservations v t s Hhonest Hopened.
    destruct Hopened as
      [target_event
        [Htarget_event [_Htarget_time Htarget_output]]].
    destruct
      (cadence_forall2_projected_event_in_target
         target_event Hobservations Htarget_event)
      as [source_event [_Hsource_event Hobservation]].
    destruct Hobservation as [_Htime [_Hfinalization Hopening]].
    destruct (Hopening v s Hhonest Htarget_output)
      as [Hs _Hsource_output].
    subst s.
    exact Hwatched_scheduled.
  Qed.

  Lemma cadence_public_projected_openings_scheduled
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot))) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    In watched_slot watched_slots ->
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    forall v t s,
      node_is_honest v = true ->
      mcp_slot_opened_by_time target_trace t v s ->
      slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    intros Henv Hwatched Hobservations.
    eapply cadence_public_projected_openings_scheduled_from_schedule.
    {
      exact
        (cadence_public_liveness_watched_slots_scheduled
           Henv watched_slot Hwatched).
    }
    {
      exact Hobservations.
    }
  Qed.

  (**
    Honest startup transfers to the projected execution.  The public Cadence
    contract starts honest nodes by GST; the standalone slot theorem only asks
    for startup by the later boundary [GST + ell].
  *)
  Lemma cadence_public_projected_startup
      (GST ell : nat)
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot))) :
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    @startup_by CadencePublicTimedParamsT
      (fun v => node_is_honest v = true)
      (fun _ => GST) source_trace ->
    @startup_by
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      (fun v => node_is_honest v = true)
      (fun _ => GST + ell) target_trace.
  Proof.
    intros Hsteps Hstartup.
    eapply cadence_startup_by_projected_trace.
    {
      exact Hsteps.
    }
    {
      intros v Hhonest.
      destruct (Hstartup v Hhonest)
        as [source_event
          [Hsource_event [Hsource_startup Hsource_time]]].
      exists source_event.
      split.
      {
        exact Hsource_event.
      }
      split.
      {
        exact Hsource_startup.
      }
      {
        eapply Nat.le_trans.
        {
          exact Hsource_time.
        }
        {
          apply Nat.le_add_r.
        }
      }
    }
  Qed.

  (**
    Every honest opening visible in the one-slot projection is the projected
    watched slot.  This is the trace-level form of the opening component of
    [cadence_event_observations_project].
  *)
  Lemma cadence_public_projected_opened_slot_eq
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (deadline : GlobalTime) (v : Validator) (opened : SlotT) :
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    node_is_honest v = true ->
    mcp_slot_opened_by_time target_trace deadline v opened ->
    opened = watched_slot.
  Proof.
    intros Hobservations Hhonest Hopened.
    destruct Hopened as
      [target_event
        [Htarget_event [_Htarget_time Htarget_output]]].
    destruct
      (cadence_forall2_projected_event_in_target
         target_event Hobservations Htarget_event)
      as [source_event [_Hsource_event Hobservation]].
    destruct Hobservation as [_Htime [_Hfinalization Hopening]].
    exact (proj1 (Hopening v opened Hhonest Htarget_output)).
  Qed.

  (**
    A bounded source opening transfers to the projected standalone execution
    with the same physical deadline.  The target witness is the actual
    [MInputOpenSlot] transition and its [MOutputOpened] observation, not merely
    a projected state fact.
  *)
  Lemma cadence_public_projected_opens_watched_slot
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot))
      (deadline : GlobalTime) (v : Validator) :
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    node_is_honest v = true ->
    cadence_slot_opened_by_time
      source_trace deadline v watched_slot ->
    exists target_event,
      In target_event target_trace /\
      mcp_open_slot_input_event v watched_slot target_event /\
      mcp_event_outputs v (MOutputOpened watched_slot) target_event /\
      te_time target_event <= deadline.
  Proof.
    intros Htarget_exec Hsteps Hhonest Hsource_opened.
    exact
      (cadence_public_projected_opening_by_time
         (source_trace:=source_trace) (watched_slot:=watched_slot)
         (target_trace:=target_trace) (target_net:=target_net)
         (deadline:=deadline) (v:=v)
         Htarget_exec Hsteps Hhonest Hsource_opened).
  Qed.

  (**
    The executable source timer proof rules out early openings in the
    projection as well.  Projection preserves the opening slot and global
    event time, so no separate scheduler premise is needed for standalone
    Chorus.
  *)
  Lemma cadence_public_projected_no_early_open_scheduled
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_event :
        @timed_event
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot))
      (v : Validator) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    cadence_slot_in_schedule conductor_config watched_slot ->
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    node_is_honest v = true ->
    In target_event target_trace ->
    mcp_event_outputs v (MOutputOpened watched_slot) target_event ->
    slot_start network_delta watched_slot <= te_time target_event.
  Proof.
    intros Hsource_exec Henv Hwatched_scheduled Hobservations
      Hhonest Htarget_event Htarget_output.
    destruct
      (cadence_forall2_projected_event_in_target
         target_event Hobservations Htarget_event)
      as [source_event [Hsource_event Hobservation]].
    destruct Hobservation as [Htime [_Hfinalization Hopening]].
    destruct
      (Hopening v watched_slot Hhonest Htarget_output)
      as [_Hslot Hsource_output].
    eapply Nat.le_trans.
    {
      eapply cadence_public_liveness_no_early_open_scheduled.
      {
        exact Hsource_exec.
      }
      {
        exact Henv.
      }
      {
        exact Hwatched_scheduled.
      }
      {
        exact Hhonest.
      }
      {
        exact Hsource_event.
      }
      {
        exact Hsource_output.
      }
    }
    {
      apply Nat.eq_le_incl.
      exact Htime.
    }
  Qed.

  Lemma cadence_public_projected_no_early_open
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_event :
        @timed_event
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot))
      (v : Validator) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    In watched_slot watched_slots ->
    @cadence_liveness_slot_eligible
      Validator network_delta GST ell watched_slot ->
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    node_is_honest v = true ->
    In target_event target_trace ->
    mcp_event_outputs v (MOutputOpened watched_slot) target_event ->
    slot_start network_delta watched_slot <= te_time target_event.
  Proof.
    intros Hsource_exec Henv Hwatched _Heligible Hobservations
      Hhonest Htarget_event Htarget_output.
    eapply cadence_public_projected_no_early_open_scheduled; eauto.
    exact
      (cadence_public_liveness_watched_slots_scheduled
         Henv watched_slot Hwatched).
  Qed.

  (**
    The projected one-slot trace cannot both open and skip one honest slot
    number.  Both opening witnesses would have to be [watched_slot], while the
    definition of skipping requires the latter opening to have a strictly
    larger slot number.
  *)
  Lemma cadence_public_projected_no_honest_open_skip_conflict
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot))) :
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    forall v_open v_skip t_open t_skip slot_no,
      node_is_honest v_open = true ->
      node_is_honest v_skip = true ->
      mcp_slot_number_opened_by_time
        target_trace t_open v_open slot_no ->
      mcp_slot_skipped_by_time
        target_trace t_skip v_skip slot_no ->
      False.
  Proof.
    intros Hobservations v_open v_skip t_open t_skip slot_no
      Hopen_honest Hskip_honest Hopened Hskipped.
    destruct Hopened as [opened [Hopened_number Hopened]].
    assert (Hopened_eq : opened = watched_slot).
    {
      exact
        (cadence_public_projected_opened_slot_eq
           (source_trace:=source_trace) (watched_slot:=watched_slot)
           (target_trace:=target_trace) (deadline:=t_open)
           (v:=v_open) (opened:=opened)
           Hobservations Hopen_honest Hopened).
    }
    destruct Hskipped as
      [higher [target_event [Hlower
        [Htarget_event [_Htarget_time [Hhigher_output _Hrest]]]]]].
    assert
      (Hhigher_opened :
        mcp_slot_opened_by_time
          target_trace (te_time target_event) v_skip higher).
    {
      exists target_event.
      repeat split; try assumption.
      reflexivity.
    }
    assert (Hhigher_eq : higher = watched_slot).
    {
      exact
        (cadence_public_projected_opened_slot_eq
           (source_trace:=source_trace) (watched_slot:=watched_slot)
           (target_trace:=target_trace)
           (deadline:=te_time target_event)
           (v:=v_skip) (opened:=higher)
           Hobservations Hskip_honest Hhigher_opened).
    }
    subst opened higher.
    lia.
  Qed.

  (**
    Opening the watched slot resolves every positive lower number in the
    projected execution.  A lower number completed before the deadline is
    already resolved.  Otherwise the watched opening is a valid skip witness:
    projection rules out an earlier opening of a different slot, and the
    completion case was excluded explicitly.
  *)
  Lemma cadence_public_projected_resolves_prefix_from_opening
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (deadline : GlobalTime) (v : Validator) :
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    node_is_honest v = true ->
    mcp_slot_opened_by_time target_trace deadline v watched_slot ->
    forall slot_no,
      0 < slot_no ->
      slot_no < slot_number watched_slot ->
      mcp_slot_resolved_by_time target_trace deadline v slot_no.
  Proof.
    intros Hobservations Hhonest Hopened slot_no Hpositive Hlower.
    destruct
      (classic
         (mcp_slot_completed_by_time
            target_trace deadline v slot_no))
      as [Hcompleted | Hnot_completed].
    {
      left.
      exact Hcompleted.
    }
    right.
    destruct Hopened as
      [target_event
        [Htarget_event [Htarget_time Htarget_output]]].
    exists watched_slot, target_event.
    repeat split; try assumption.
    {
      intros
        [opened [earlier
          [Hopened_number [Hearlier
            [Hearlier_time Hearlier_output]]]]].
      assert
        (Hopened_by_time :
          mcp_slot_opened_by_time
            target_trace (te_time earlier) v opened).
      {
        exists earlier.
        repeat split; try assumption.
        reflexivity.
      }
      assert (Hopened_eq : opened = watched_slot).
      {
        eapply cadence_public_projected_opened_slot_eq; eauto.
      }
      subst opened.
      lia.
    }
    {
      intros
        [earlier
          [Hearlier [Hearlier_time Hearlier_output]]].
      apply Hnot_completed.
      exists earlier.
      repeat split; try assumption.
      lia.
    }
  Qed.

  (**
    Per-slot composition adapter.  Once the executable source Conductor has
    opened [watched_slot] for every honest validator, projection supplies the
    complete standalone Chorus liveness environment for that slot.

    The projected MVBA contract is derived from the source distributed-MVBA
    boundary contract and the safety environment's agreement clause.  No vote,
    certificate, completion, finalization, or log event is assumed here.
  *)
  Lemma cadence_public_projected_liveness_environment_from_opening
      (GST source_ell target_ell
       conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot)) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    cadence_network_projects
      (source_trace:=source_trace) (watched_slot:=watched_slot)
      [] source_net target_net ->
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    List.Forall2
      (cadence_event_deliveries_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST source_ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    cadence_slot_in_schedule conductor_config watched_slot ->
    (exists proposer,
      In proposer (slot_proposers watched_slot)) ->
    mcp_liveness_observation_deadline
      network_delta phase_gap conductor_open_lag mvba_latency
      watched_slot <= tn_time target_net ->
    (forall v,
      node_is_honest v = true ->
      cadence_slot_opened_by_time
        source_trace
        (slot_start network_delta watched_slot + conductor_open_lag)
        v watched_slot) ->
    McpLivenessEnvironment
      (acs_slot_at conductor_config)
      GST target_ell conductor_open_lag timer_lag mvba_latency
      1
      (S
         (mcp_liveness_sender_packet_budget validators 1 *
          (network_delta + 1)))
      [watched_slot] target_trace target_net.
  Proof.
    intros Hsource_exec Htarget_exec Hfinal_projects
      Hobservations Hsteps Hdeliveries Hsafety Henv
      Hscheduled Hproposer Htarget_deadline Hsource_opened.
    refine
      {|
        mcp_liveness_slot_schedule := _;
        mcp_liveness_watched_slots_scheduled := _;
        mcp_liveness_watched_slots_have_proposers := _;
        mcp_liveness_conductor_honest_openings_scheduled := _;
        mcp_liveness_mvba_latency_lower := _;
        mcp_liveness_phase_gap_sufficient := _;
        mcp_liveness_open_lag_within_phase := _;
        mcp_liveness_open_lag_within_network_delta := _;
        mcp_liveness_clock_skew_within_gst_grace := _;
        mcp_liveness_fast_clock_votes_after_open := _;
        mcp_liveness_honest_quorum := _;
        mcp_liveness_honest_votes_verify := _;
        mcp_liveness_honest_commit_votes_verify := _;
        mcp_liveness_honest_fallback_packets_verify := _;
        mcp_liveness_fast_metablock_mvba_valid := _;
        mcp_liveness_valid_fast_metablock_fast_qc_shape := _;
        mcp_liveness_valid_fast_metablock_merge_usable := _;
        mcp_liveness_fallback_aggregation_harvests := _;
        mcp_liveness_fallback_harvested_mvba_valid := _;
        mcp_liveness_trace_reaches_deadline := _;
        mcp_liveness_honest_startup := _;
        mcp_liveness_timer_clock := _;
        mcp_liveness_conductor_bounded_active_slots := _;
        mcp_liveness_queue_capacity_bound := _;
        mcp_liveness_reliable_delivery := _;
        mcp_liveness_conductor_opens_watched_slots := _;
        mcp_liveness_conductor_no_early_open := _;
        mcp_liveness_conductor_no_honest_open_skip_conflict := _;
        mcp_liveness_conductor_resolves_prefix := _;
        mcp_liveness_da_recovery_available := _;
        mcp_liveness_da_recovery_wf := _;
        mcp_liveness_mvba_decisions := _
      |}.
    {
      pose proof
        (cadence_public_liveness_slot_schedule Henv)
        as Hschedule.
      constructor.
      {
        exact (cadence_public_slot_schedule_wf Hschedule).
      }
      {
        exact
          (cadence_public_slot_schedule_proposers_subset Hschedule).
      }
      {
        exact
          (cadence_public_slot_schedule_first_deadline Hschedule).
      }
    }
    {
      intros s Hin.
      simpl in Hin.
      destruct Hin as [Hs | Hin].
      {
        subst s.
        exact Hscheduled.
      }
      {
        contradiction.
      }
    }
    {
      intros s Hin.
      simpl in Hin.
      destruct Hin as [Hs | Hin].
      {
        subst s.
        exact Hproposer.
      }
      {
        contradiction.
      }
    }
    {
      eapply
        cadence_public_projected_openings_scheduled_from_schedule;
        eauto.
    }
    {
      exact
        (cadence_public_mvba_latency_lower
           (cadence_public_liveness_recovery_timing Henv)).
    }
    {
      exact (cadence_public_liveness_phase_gap_sufficient Henv).
    }
    {
      exact (cadence_public_liveness_open_lag_within_phase Henv).
    }
    {
      pose proof
        (cadence_public_liveness_fast_clock_votes_after_open Henv).
      lia.
    }
    {
      pose proof
        (cadence_public_liveness_fast_clock_votes_after_open Henv).
      lia.
    }
    {
      exact
        (cadence_public_liveness_fast_clock_votes_after_open Henv).
    }
    {
      exact (cadence_public_liveness_chorus_honest_quorum Henv).
    }
    {
      exact (cadence_public_liveness_honest_votes_verify Henv).
    }
    {
      exact (cadence_public_liveness_honest_commit_votes_verify Henv).
    }
    {
      eapply cadence_projected_initialized_honest_fallback_packets_verify.
      {
        exact
          (cadence_public_liveness_fallback_decode_authentic Henv).
      }
      {
        exact Htarget_exec.
      }
    }
    {
      exact cadence_concrete_fast_metablock_mvba_valid.
    }
    {
      exact cadence_concrete_fast_metablock_shape.
    }
    {
      exact cadence_concrete_fast_metablock_merge_usable.
    }
    {
      intros s votes _Hquorum.
      reflexivity.
    }
    {
      intros s votes Hquorum.
      unfold cadence_valid_mvba_input.
      eapply fallback_metablock_from_vote_quorum_mvba_valid.
      {
        exact validators_nodup.
      }
      {
        exact Hquorum.
      }
    }
    {
      intros s Hin _Heligible.
      simpl in Hin.
      destruct Hin as [Hs | Hin].
      {
        subst s.
        exact Htarget_deadline.
      }
      {
        contradiction.
      }
    }
    {
      eapply cadence_public_projected_startup.
      {
        exact Hsteps.
      }
      {
        exact (cadence_public_liveness_honest_startup Henv).
      }
    }
    {
      eapply cadence_projected_timer_clock_environment; eauto.
    }
    {
      exact
        (cadence_public_projected_active_slot_bound_one Hobservations).
    }
    {
      lia.
    }
    {
      eapply cadence_reliable_delivery_projects_to_chorus; eauto.
      unfold reliable_delivery_across_gst.
      intros p Hsent Hreliable Hdeadline.
      eapply
        (cadence_public_liveness_network_delivery Henv);
        try eassumption.
      eapply Nat.le_trans.
      {
        exact Hdeadline.
      }
      {
        exact
          (Nat.eq_le_incl
             _ _
             (eq_sym
                (cadence_projected_time Hfinal_projects))).
      }
    }
    {
      intros s v Hin _Heligible Hhonest.
      simpl in Hin.
      destruct Hin as [Hs | Hin].
      2: {
        contradiction.
      }
      subst s.
      destruct
        (cadence_public_projected_opens_watched_slot
           (source_trace:=source_trace) (watched_slot:=watched_slot)
           (target_trace:=target_trace) (target_net:=target_net)
           (deadline:=
              slot_start network_delta watched_slot +
              conductor_open_lag)
           (v:=v)
           Htarget_exec Hsteps Hhonest
           (Hsource_opened v Hhonest))
        as [target_event
          [Htarget_event [Htarget_input
            [Htarget_output Htarget_time]]]].
      exists target_event.
      repeat split; assumption.
    }
    {
      intros s v target_event Hin Hslot_eligible Hhonest
        Htarget_event Htarget_output.
      simpl in Hin.
      destruct Hin as [Hs | Hin].
      2: {
        contradiction.
      }
      subst s.
      eapply cadence_public_projected_no_early_open_scheduled; eauto.
    }
    {
      exact
        (cadence_public_projected_no_honest_open_skip_conflict
           Hobservations).
    }
    {
      intros s v slot_no Hin _Hslot_eligible Hhonest
        Hpositive Hlower.
      simpl in Hin.
      destruct Hin as [Hs | Hin].
      2: {
        contradiction.
      }
      subst s.
      assert
        (Hopened :
          mcp_slot_opened_by_time
            target_trace
            (slot_start network_delta watched_slot +
             conductor_open_lag)
            v watched_slot).
      {
        destruct
          (cadence_public_projected_opens_watched_slot
             (source_trace:=source_trace) (watched_slot:=watched_slot)
             (target_trace:=target_trace) (target_net:=target_net)
             (deadline:=
                slot_start network_delta watched_slot +
                conductor_open_lag)
             (v:=v)
             Htarget_exec Hsteps Hhonest
             (Hsource_opened v Hhonest))
          as [target_event
            [Htarget_event [_Htarget_input
              [Htarget_output Htarget_time]]]].
        exists target_event.
        repeat split; assumption.
      }
      eapply cadence_public_projected_resolves_prefix_from_opening.
      {
        exact Hobservations.
      }
      {
        exact Hhonest.
      }
      {
        eapply mcp_slot_opened_by_time_monotone.
        2: {
          exact Hopened.
        }
        unfold mcp_liveness_observation_deadline.
        lia.
      }
      {
        exact Hpositive.
      }
      {
        exact Hlower.
      }
    }
    {
      exact (cadence_public_liveness_da_recovery_available Henv).
    }
    {
      exact (cadence_public_liveness_da_recovery_wf Henv).
    }
    {
      eapply
        cadence_public_projected_mvba_contract_with_target_ell;
        eauto.
    }
  Qed.

  Lemma cadence_public_projected_liveness_environment
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot)) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    cadence_network_projects
      (source_trace:=source_trace) (watched_slot:=watched_slot)
      [] source_net target_net ->
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    List.Forall2
      (cadence_event_deliveries_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    In watched_slot watched_slots ->
    @cadence_liveness_slot_eligible
      Validator network_delta GST ell watched_slot ->
    (forall v,
      node_is_honest v = true ->
      cadence_slot_opened_by_time
        source_trace
        (slot_start network_delta watched_slot + conductor_open_lag)
        v watched_slot) ->
    McpLivenessEnvironment
      (acs_slot_at conductor_config)
      GST ell conductor_open_lag timer_lag mvba_latency
      1
      (S
         (mcp_liveness_sender_packet_budget validators 1 *
          (network_delta + 1)))
      [watched_slot] target_trace target_net.
  Proof.
    intros Hsource_exec Htarget_exec Hfinal_projects
      Hobservations Hsteps Hdeliveries Hsafety Henv Hwatched Heligible
      Hsource_opened.
    eapply
      cadence_public_projected_liveness_environment_from_opening
        with (source_ell:=ell) (target_ell:=ell);
      eauto.
    {
      exact
        (cadence_public_liveness_watched_slots_scheduled
           Henv watched_slot Hwatched).
    }
    {
      exact
        (cadence_public_liveness_watched_slots_have_proposers
           Henv watched_slot Hwatched).
    }
    {
      pose proof
        (cadence_public_liveness_trace_reaches_deadlines
           Henv Hwatched Heligible)
        as Hdeadline.
      pose proof
        (cadence_projected_time Hfinal_projects)
        as Htime.
      unfold
        cadence_liveness_observation_deadline
        in Hdeadline.
      unfold mcp_liveness_observation_deadline.
      eapply Nat.le_trans.
      {
        exact Hdeadline.
      }
      {
        exact (Nat.eq_le_incl _ _ Htime).
      }
    }
  Qed.

  (**
    The projected execution completes the watched Chorus slot by the same
    deadline used by standalone Chorus liveness.  This exposes the completion
    fact proved internally by [mcp_liveness_property_from_watched_fast_block_causality],
    so the composition proof can transfer the corresponding finalization and
    completion callback back to the executable Cadence trace.
  *)
  Lemma cadence_public_projected_slot_completed_by_deadline_with_target_ell
      (GST source_ell target_ell
       conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot))
      (v : Validator) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST source_ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    McpLivenessEnvironment
      (acs_slot_at conductor_config)
      GST target_ell conductor_open_lag timer_lag mvba_latency
      1
      (S
         (mcp_liveness_sender_packet_budget validators 1 *
          (network_delta + 1)))
      [watched_slot] target_trace target_net ->
    @cadence_liveness_slot_eligible
      Validator network_delta GST target_ell watched_slot ->
    node_is_honest v = true ->
    mcp_slot_completed_by_time
      target_trace
      (mcp_liveness_observation_deadline
         network_delta phase_gap conductor_open_lag mvba_latency
         watched_slot)
      v (slot_number watched_slot).
  Proof using Type EqDecision1.
    intros Hsource_exec Htarget_exec Hsafety Henv Hsteps Htarget_env
      Heligible Hhonest.
    assert
      (Hcausal :
        mcp_fast_block_honest_vote_causality_for_slot
          target_trace watched_slot).
    {
      eapply cadence_projected_fast_block_honest_vote_causality.
      {
        exact Hsource_exec.
      }
      {
        exact Hsafety.
      }
      {
        exact (cadence_public_liveness_mvba_proposal_source Henv).
      }
      {
        exact Hsteps.
      }
    }
    destruct
      (mcp_slot_completed_by_time_decision
         target_trace
         (mcp_liveness_observation_deadline
            network_delta phase_gap conductor_open_lag mvba_latency
            watched_slot)
         v (slot_number watched_slot))
      as [Hcompleted | Hnot_completed].
    {
      exact Hcompleted.
    }
    destruct
      (mcp_liveness_common_mvba_decision_by_callback_deadline
         cadence_concrete_fast_metablock_merge_usable
         (s:=watched_slot) (receiver:=v)
         Htarget_exec Htarget_env Hcausal
         (or_introl eq_refl) Heligible Hhonest
         (validators_all v) Hnot_completed)
      as [mb Hcommon].
    eapply
      (mcp_liveness_common_decision_completes_receiver
         cadence_concrete_fast_metablock_merge_usable
         (s:=watched_slot) (receiver:=v) (mb:=mb));
      eauto using validators_all.
    simpl.
    auto.
  Qed.

  Lemma cadence_public_projected_slot_completed_by_deadline
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot))
      (v : Validator) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    McpLivenessEnvironment
      (acs_slot_at conductor_config)
      GST ell conductor_open_lag timer_lag mvba_latency
      1
      (S
         (mcp_liveness_sender_packet_budget validators 1 *
          (network_delta + 1)))
      [watched_slot] target_trace target_net ->
    @cadence_liveness_slot_eligible
      Validator network_delta GST ell watched_slot ->
    node_is_honest v = true ->
    mcp_slot_completed_by_time
      target_trace
      (mcp_liveness_observation_deadline
         network_delta phase_gap conductor_open_lag mvba_latency
         watched_slot)
      v (slot_number watched_slot).
  Proof using Type EqDecision1.
    eapply
      cadence_public_projected_slot_completed_by_deadline_with_target_ell.
  Qed.

  (**
    The one-shot Chorus recovery cutoffs fit inside Cadence's public
    observation deadline.

    The proof accounts separately for the vote, fallback, MVBA, and final
    certificate-delivery stages.  It uses only the public phase-gap
    inequalities and the fact that the slot starts after GST; no event or
    protocol-progress premise occurs here.
  *)
  Lemma cadence_public_stale_cutoffs_fit_observation
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (s : SlotT) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    GST <= slot_start network_delta s ->
    let open_cutoff :=
      slot_start network_delta s + conductor_open_lag in
    let proposal_cutoff :=
      mcp_stale_proposal_cutoff
        network_delta phase_gap clock_epsilon
        GST timer_lag open_cutoff s in
    let callback_deadline :=
      Nat.max proposal_cutoff GST + mvba_latency in
    let delivery_cutoff :=
      reliable_delivery_deadline
        GST network_delta callback_deadline in
    proposal_cutoff <= callback_deadline /\
    callback_deadline <= delivery_cutoff /\
    delivery_cutoff <=
      cadence_liveness_observation_deadline
        network_delta phase_gap
        conductor_open_lag mvba_latency s.
  Proof using CadencePublicTimedParamsT.
    intros Henv Hpost_gst.
    cbn zeta.
    pose proof
      (cadence_public_liveness_phase_gap_sufficient Henv)
      as Hphase.
    pose proof
      (cadence_public_liveness_open_lag_within_phase Henv)
      as Hopen_phase.
    unfold cadence_timer_reaction_lag in Hphase, Hopen_phase.
    assert
      (Hdeadline :
        slot_deadline s <=
          slot_start network_delta s + network_delta).
    {
      unfold slot_start.
      lia.
    }
    assert
      (Hvote_send :
        mcp_stale_vote_send_cutoff
          network_delta phase_gap clock_epsilon
          timer_lag
          (slot_start network_delta s + conductor_open_lag) s <=
        slot_start network_delta s + phase_gap).
    {
      unfold mcp_stale_vote_send_cutoff, mcp_timer_deadline.
      cbn.
      destruct
        (Nat.max_spec
           (slot_start network_delta s + conductor_open_lag)
           (slot_deadline s + clock_epsilon + clock_epsilon))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        lia.
    }
    assert
      (Hvote_processing :
        mcp_stale_vote_processing_cutoff
          network_delta phase_gap clock_epsilon
          GST timer_lag
          (slot_start network_delta s + conductor_open_lag) s <=
        slot_start network_delta s + 2 * phase_gap).
    {
      unfold mcp_stale_vote_processing_cutoff,
        reliable_delivery_deadline.
      destruct
        (Nat.max_spec
           GST
           (mcp_stale_vote_send_cutoff
              network_delta phase_gap clock_epsilon
              timer_lag
              (slot_start network_delta s + conductor_open_lag) s))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        lia.
    }
    assert
      (Hfallback_send :
        mcp_stale_fallback_send_cutoff
          network_delta phase_gap clock_epsilon
          timer_lag
          (slot_start network_delta s + conductor_open_lag) s <=
        slot_start network_delta s + 2 * phase_gap).
    {
      unfold mcp_stale_fallback_send_cutoff, mcp_timer_deadline.
      cbn.
      destruct
        (Nat.max_spec
           (slot_start network_delta s + conductor_open_lag)
           (slot_deadline s + phase_gap +
              clock_epsilon + clock_epsilon))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        lia.
    }
    assert
      (Hpath_source :
        mcp_stale_path_source_cutoff
          network_delta phase_gap clock_epsilon
          GST timer_lag
          (slot_start network_delta s + conductor_open_lag) s <=
        slot_start network_delta s + 2 * phase_gap).
    {
      unfold mcp_stale_path_source_cutoff.
      destruct
        (Nat.max_spec
           (mcp_stale_vote_processing_cutoff
              network_delta phase_gap clock_epsilon
              GST timer_lag
              (slot_start network_delta s + conductor_open_lag) s)
           (mcp_stale_fallback_send_cutoff
              network_delta phase_gap clock_epsilon
              timer_lag
              (slot_start network_delta s + conductor_open_lag) s))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        assumption.
    }
    assert
      (Hpath_processing :
        mcp_stale_path_processing_cutoff
          network_delta phase_gap clock_epsilon
          GST timer_lag
          (slot_start network_delta s + conductor_open_lag) s <=
        slot_start network_delta s + 3 * phase_gap).
    {
      unfold mcp_stale_path_processing_cutoff,
        reliable_delivery_deadline.
      destruct
        (Nat.max_spec
           GST
           (mcp_stale_path_source_cutoff
              network_delta phase_gap clock_epsilon
              GST timer_lag
              (slot_start network_delta s + conductor_open_lag) s))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        lia.
    }
    assert
      (Hmvba_timer :
        mcp_stale_mvba_timer_cutoff
          network_delta phase_gap clock_epsilon
          timer_lag
          (slot_start network_delta s + conductor_open_lag) s <=
        slot_start network_delta s + 3 * phase_gap).
    {
      unfold mcp_stale_mvba_timer_cutoff, mcp_timer_deadline.
      destruct
        (Nat.max_spec
           (slot_start network_delta s + conductor_open_lag)
           (slot_deadline s + 2 * phase_gap +
              clock_epsilon + clock_epsilon))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        lia.
    }
    assert
      (Hproposal :
        mcp_stale_proposal_cutoff
          network_delta phase_gap clock_epsilon
          GST timer_lag
          (slot_start network_delta s + conductor_open_lag) s <=
        slot_start network_delta s + 3 * phase_gap).
    {
      unfold mcp_stale_proposal_cutoff.
      destruct
        (Nat.max_spec
           (mcp_stale_path_processing_cutoff
              network_delta phase_gap clock_epsilon
              GST timer_lag
              (slot_start network_delta s + conductor_open_lag) s)
           (mcp_stale_mvba_timer_cutoff
              network_delta phase_gap clock_epsilon
              timer_lag
              (slot_start network_delta s + conductor_open_lag) s))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        assumption.
    }
    repeat split.
    {
      eapply Nat.le_trans.
      {
        apply Nat.le_max_l.
      }
      {
        apply Nat.le_add_r.
      }
    }
    {
      unfold reliable_delivery_deadline.
      eapply Nat.le_trans.
      {
        apply Nat.le_max_r.
      }
      {
        apply Nat.le_add_r.
      }
    }
    {
      unfold reliable_delivery_deadline.
      assert
        (Hcallback_base :
          Nat.max
            (mcp_stale_proposal_cutoff
               network_delta phase_gap clock_epsilon
               GST timer_lag
               (slot_start network_delta s + conductor_open_lag) s)
            GST <=
          slot_start network_delta s + 3 * phase_gap).
      {
        apply Nat.max_lub.
        {
          exact Hproposal.
        }
        {
          lia.
        }
      }
      assert
        (Hdelivery_base :
          Nat.max
            GST
            (Nat.max
               (mcp_stale_proposal_cutoff
                  network_delta phase_gap clock_epsilon
                  GST timer_lag
                  (slot_start network_delta s + conductor_open_lag) s)
               GST +
             mvba_latency) <=
          slot_start network_delta s + 3 * phase_gap + mvba_latency).
      {
        apply Nat.max_lub.
        {
          lia.
        }
        {
          lia.
        }
      }
      unfold cadence_liveness_observation_deadline.
      lia.
    }
  Qed.

  Definition cadence_public_one_shot_completion_deadline
      (GST timer_lag mvba_latency open_cutoff : nat)
      (s : SlotT) : GlobalTime :=
    reliable_delivery_deadline
      GST network_delta
      (Nat.max
         (mcp_stale_proposal_cutoff
            network_delta phase_gap clock_epsilon
            GST timer_lag open_cutoff s)
         GST +
       mvba_latency).

  Definition cadence_public_initial_slot_open_cutoff
      (GST timer_lag slot_no : nat) : GlobalTime :=
    Nat.max GST
      (acs_conductor_schedule_time conductor_config 0 slot_no) +
      clock_epsilon + timer_lag.

  Lemma cadence_public_open_cutoff_before_one_shot_completion
      (GST timer_lag mvba_latency open_cutoff : nat)
      (s : SlotT) :
    open_cutoff <=
      cadence_public_one_shot_completion_deadline
        GST timer_lag mvba_latency open_cutoff s.
  Proof using Type.
    pose proof
      (@mcp_stale_open_cutoff_le_proposal_cutoff
         Validator network_delta phase_gap clock_epsilon
         GST timer_lag open_cutoff s) as Hproposal.
    unfold cadence_public_one_shot_completion_deadline.
    unfold reliable_delivery_deadline.
    lia.
  Qed.

  (**
    Executable stale one-shot Chorus completion in the projected Cadence trace.

    Every premise is either a source/target projection fact, a public external
    environment, or an actual opening produced by the composed executable
    handler.  In particular, the proof does not construct the former
    standalone [McpLivenessEnvironment] and does not assume votes,
    certificates, MVBA proposals, or completion events.  Unlike the
    post-GST corollary below, [open_cutoff] may follow an opening whose
    configured slot start is before GST.
  *)
  Lemma cadence_public_projected_one_shot_slot_completed_by_cutoff
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (open_cutoff : GlobalTime)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot))
      (receiver : Validator) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    cadence_network_projects
      (source_trace:=source_trace) (watched_slot:=watched_slot)
      [] source_net target_net ->
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    List.Forall2
      (cadence_event_deliveries_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    cadence_slot_in_schedule conductor_config watched_slot ->
    cadence_public_one_shot_completion_deadline
      GST timer_lag mvba_latency open_cutoff watched_slot <=
      tn_time target_net ->
    (forall v,
      node_is_honest v = true ->
      cadence_slot_opened_by_time
        source_trace open_cutoff v watched_slot) ->
    node_is_honest receiver = true ->
    mcp_slot_completed_by_time
      target_trace
      (cadence_public_one_shot_completion_deadline
         GST timer_lag mvba_latency open_cutoff watched_slot)
      receiver (slot_number watched_slot).
  Proof using Type EqDecision1.
    intros Hsource_exec Htarget_exec Hfinal_projects Hobservations
      Hsteps Hdeliveries Hsafety Henv Hscheduled
      Htarget_horizon Hsource_opened Hreceiver_honest.
    set
      (proposal_cutoff :=
        mcp_stale_proposal_cutoff
          network_delta phase_gap clock_epsilon
          GST timer_lag open_cutoff watched_slot).
    set
      (callback_deadline :=
        Nat.max proposal_cutoff GST + mvba_latency).
    set
      (delivery_cutoff :=
        reliable_delivery_deadline
          GST network_delta callback_deadline).
    assert (Hproposal_callback : proposal_cutoff <= callback_deadline).
    {
      subst callback_deadline.
      eapply Nat.le_trans.
      {
        apply Nat.le_max_l.
      }
      {
        apply Nat.le_add_r.
      }
    }
    assert (Hcallback_delivery : callback_deadline <= delivery_cutoff).
    {
      subst delivery_cutoff.
      unfold reliable_delivery_deadline.
      eapply Nat.le_trans.
      {
        apply Nat.le_max_r.
      }
      {
        apply Nat.le_add_r.
      }
    }
    assert
      (Htarget_delivery_end :
        delivery_cutoff <= tn_time target_net).
    {
      change
        (cadence_public_one_shot_completion_deadline
           GST timer_lag mvba_latency open_cutoff watched_slot <=
         tn_time target_net).
      exact Htarget_horizon.
    }
    assert
      (Htarget_opened :
        forall v,
          In v validators ->
          node_is_honest v = true ->
          exists ev_open,
            In ev_open target_trace /\
            mcp_open_slot_input_event v watched_slot ev_open /\
            mcp_event_outputs v (MOutputOpened watched_slot) ev_open /\
            te_time ev_open <= open_cutoff).
    {
      intros v _Hin Hhonest.
      eapply cadence_public_projected_opens_watched_slot; eauto.
    }
    assert
      (Htarget_openings_scheduled :
        forall v opened,
          node_is_honest v = true ->
          mcp_slot_opened_by_time
            target_trace (tn_time target_net) v opened ->
          mcp_slot_in_schedule
            (acs_slot_at conductor_config) opened).
    {
      intros v opened Hhonest Hopened.
      unfold mcp_slot_in_schedule.
      unfold cadence_slot_in_schedule in Hscheduled.
      exact
        (cadence_public_projected_openings_scheduled_from_schedule
           (source_trace:=source_trace) (watched_slot:=watched_slot)
           (target_trace:=target_trace)
           Hscheduled Hobservations
           (v:=v) (t:=tn_time target_net) (s:=opened)
           Hhonest Hopened).
    }
    assert
      (Htarget_reliable :
        @same_contents_reliable_delivery_across_gst
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot)
          GST network_delta
          (fun packet =>
            mcp_reliable_packet packet /\
            In (mcp_message_slot (tp_body packet)) [watched_slot])
          target_trace (tn_time target_net)).
    {
      eapply cadence_reliable_delivery_projects_to_chorus; eauto.
      pose proof
        (cadence_public_liveness_network_delivery Henv)
        as Hsource_reliable.
      replace
        (tn_time target_net)
        with (tn_time source_net).
      {
        exact Hsource_reliable.
      }
      {
        exact (cadence_projected_time Hfinal_projects).
      }
    }
    assert
      (Htarget_not_skipped :
        ~ mcp_slot_skipped_by_time
            target_trace delivery_cutoff receiver
            (slot_number watched_slot)).
    {
      intros Hskipped.
      eapply
        (cadence_public_projected_no_honest_open_skip_conflict
           (source_trace:=source_trace) (watched_slot:=watched_slot)
           (target_trace:=target_trace)
           Hobservations
           (v_open:=receiver) (v_skip:=receiver)
           (t_open:=open_cutoff) (t_skip:=delivery_cutoff)
           (slot_no:=slot_number watched_slot)
           Hreceiver_honest Hreceiver_honest).
      {
        exists watched_slot.
        split.
        {
          reflexivity.
        }
        destruct
          (Htarget_opened
             receiver (validators_all receiver) Hreceiver_honest)
          as [ev_open
            [Hin_open [_Hinput [Houtput Htime]]]].
        exists ev_open.
        repeat split; assumption.
      }
      {
        exact Hskipped.
      }
    }
    eapply
      (mcp_reactive_completion_or_unresolved_progress
         (GST:=GST) (open_cutoff:=open_cutoff)
         (callback_cutoff:=callback_deadline)
         (delivery_cutoff:=delivery_cutoff)
         [watched_slot]
         (tr:=target_trace) (net:=target_net)
         (s:=watched_slot) (receiver:=receiver)).
    {
      exact Htarget_exec.
    }
    {
      exact Htarget_reliable.
    }
    {
      exact Hscheduled.
    }
    {
      simpl.
      auto.
    }
    {
      exact Hreceiver_honest.
    }
    {
      exact (validators_all receiver).
    }
    {
      exact Htarget_opened.
    }
    {
      eapply Nat.le_trans.
      {
        subst proposal_cutoff.
        apply
          (@mcp_stale_open_cutoff_le_proposal_cutoff Validator).
      }
      {
        exact
          (Nat.le_trans _ _ _
             Hproposal_callback Hcallback_delivery).
      }
    }
    {
      exact Htarget_openings_scheduled.
    }
    {
      exact Htarget_not_skipped.
    }
    {
      subst delivery_cutoff.
      apply Nat.le_refl.
    }
    {
      exact Htarget_delivery_end.
    }
    {
      intros Hnone_completed.
      eapply
        (mcp_stale_opened_unresolved_slot_completes_receiver
           cadence_concrete_fast_metablock_merge_usable
           cadence_concrete_fast_metablock_mvba_valid
           cadence_concrete_fallback_aggregation_complete).
      {
        exact Htarget_exec.
      }
      {
        eapply cadence_projected_timer_clock_environment; eauto.
      }
      {
        exact Htarget_reliable.
      }
      {
        exact
          (cadence_public_liveness_chorus_honest_quorum Henv).
      }
      {
        exact Hreceiver_honest.
      }
      {
        exact (validators_all receiver).
      }
      {
        simpl.
        auto.
      }
      {
        exact Htarget_opened.
      }
      {
        exact Htarget_openings_scheduled.
      }
      {
        intros v t Hhonest Htime Hcompleted.
        apply (Hnone_completed v Hhonest).
        eapply mcp_slot_completed_by_time_monotone; eauto.
      }
      {
        intros v t Hhonest _Htime Hskipped.
        eapply
          (cadence_public_projected_no_honest_open_skip_conflict
             (source_trace:=source_trace) (watched_slot:=watched_slot)
             (target_trace:=target_trace)
             Hobservations
             (v_open:=v) (v_skip:=v)
             (t_open:=open_cutoff) (t_skip:=t)
             (slot_no:=slot_number watched_slot)
             Hhonest Hhonest).
        {
          exists watched_slot.
          split.
          {
            reflexivity.
          }
          destruct
            (Htarget_opened v (validators_all v) Hhonest)
            as [ev_open
              [Hin_open [_Hinput [Houtput Hopen_time]]]].
          exists ev_open.
          repeat split; assumption.
        }
        {
          exact Hskipped.
        }
      }
      {
        exact Htarget_not_skipped.
      }
      {
        exact (cadence_public_liveness_honest_votes_verify Henv).
      }
      {
        eapply
          cadence_projected_initialized_honest_fallback_packets_verify;
          eauto.
        exact
          (cadence_public_liveness_fallback_decode_authentic Henv).
      }
      {
        subst proposal_cutoff.
        exact Hproposal_callback.
      }
      {
        eapply Nat.le_trans.
        {
          exact Hcallback_delivery.
        }
        {
          exact Htarget_delivery_end.
        }
      }
      {
        intros phase_slot cutoff deadline
          Hparticipant Hproposed Hdeadline.
        assert (Hphase_slot : phase_slot = watched_slot).
        {
          destruct Hparticipant as
            [participant [Hhonest [Hopened _Hunresolved]]].
          eapply cadence_public_projected_opened_slot_eq; eauto.
        }
        subst phase_slot.
        eapply
          (cadence_public_projected_mvba_contract_unrestricted
             (GST:=GST) (source_ell:=ell)
             (conductor_open_lag:=conductor_open_lag)
             (timer_lag:=timer_lag)
             (mvba_latency:=mvba_latency)
             (watched_slots:=watched_slots)
             (source_trace:=source_trace) (source_net:=source_net)
             (watched_slot:=watched_slot)
             (target_trace:=target_trace) (target_net:=target_net));
          eauto.
        {
          simpl.
          auto.
        }
      }
      {
        subst callback_deadline proposal_cutoff.
        apply Nat.le_refl.
      }
      {
        subst delivery_cutoff.
        apply Nat.le_refl.
      }
      {
        exact Htarget_delivery_end.
      }
    }
  Qed.

  (**
    Executable one-shot Chorus completion for a canonical post-GST slot.

    This is the public-deadline specialization of
    [cadence_public_projected_one_shot_slot_completed_by_cutoff].
  *)
  Lemma cadence_public_projected_one_shot_slot_completed
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot))
      (receiver : Validator) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    cadence_network_projects
      (source_trace:=source_trace) (watched_slot:=watched_slot)
      [] source_net target_net ->
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    List.Forall2
      (cadence_event_deliveries_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    cadence_slot_in_schedule conductor_config watched_slot ->
    GST <= slot_start network_delta watched_slot ->
    mcp_liveness_observation_deadline
      network_delta phase_gap conductor_open_lag mvba_latency
      watched_slot <= tn_time target_net ->
    (forall v,
      node_is_honest v = true ->
      cadence_slot_opened_by_time
        source_trace
        (slot_start network_delta watched_slot + conductor_open_lag)
        v watched_slot) ->
    node_is_honest receiver = true ->
    mcp_slot_completed_by_time
      target_trace
      (mcp_liveness_observation_deadline
         network_delta phase_gap conductor_open_lag mvba_latency
         watched_slot)
      receiver (slot_number watched_slot).
  Proof using Type EqDecision1.
    intros Hsource_exec Htarget_exec Hfinal_projects Hobservations
      Hsteps Hdeliveries Hsafety Henv Hscheduled Hpost_gst
      Htarget_horizon Hsource_opened Hreceiver_honest.
    destruct
      (cadence_public_stale_cutoffs_fit_observation
         (GST:=GST) (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (watched_slots:=watched_slots)
         (tr:=source_trace) (net:=source_net)
         watched_slot Henv Hpost_gst)
      as [_Hproposal_callback
        [_Hcallback_delivery Hdelivery_observation]].
    eapply mcp_slot_completed_by_time_monotone.
    {
      exact Hdelivery_observation.
    }
    eapply
      cadence_public_projected_one_shot_slot_completed_by_cutoff;
      eauto.
    eapply Nat.le_trans.
    {
      exact Hdelivery_observation.
    }
    {
      exact Htarget_horizon.
    }
  Qed.

  (**
    Opening one canonical slot at every honest composed node by an arbitrary
    cutoff is enough to derive its stale one-shot Chorus completion.  The proof
    constructs the executable
    one-slot projection, instantiates standalone Chorus liveness with zero
    additional GST grace, and transfers the resulting completion event back to
    the source trace.

    This is the reusable Chorus component of the Conductor window induction:
    [Hsource_opened] is supplied by the executable Conductor proof, while all
    message, timer, MVBA, verifier, and data-availability facts come from the
    public external environments.
  *)
  Lemma cadence_public_source_slot_completed_from_opening_by_cutoff
      (GST source_ell conductor_open_lag timer_lag mvba_latency : nat)
      (open_cutoff : GlobalTime)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (v : Validator) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST source_ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    cadence_slot_in_schedule conductor_config watched_slot ->
    cadence_public_one_shot_completion_deadline
      GST timer_lag mvba_latency open_cutoff watched_slot <=
      tn_time source_net ->
    (forall honest_v,
      node_is_honest honest_v = true ->
      cadence_slot_opened_by_time
        source_trace open_cutoff honest_v watched_slot) ->
    node_is_honest v = true ->
    cadence_slot_completed_by_time
      source_trace
      (cadence_public_one_shot_completion_deadline
         GST timer_lag mvba_latency open_cutoff watched_slot)
      v (slot_number watched_slot).
  Proof using Type EqDecision1.
    intros Hsource_exec Hsafety Henv Hscheduled
      Hsource_horizon Hsource_opened Hhonest.
    destruct Hscheduled as [Hslot_positive Hslot_canonical].
    destruct
      (cadence_initialized_execution_projects_from_final_schedule
         (source_trace:=source_trace) (watched_slot:=watched_slot)
         (final_source:=source_net)
         (watched_slot_no:=slot_number watched_slot)
         Hsource_exec
         (cadence_public_liveness_conductor_safety_environment Henv)
         (eq_sym Hslot_canonical) eq_refl)
      as [target_net [target_trace
        [Htarget_exec [Hfinal_projects
          [Hobservations [Hsteps Hdeliveries]]]]]].
    {
      intros honest_v final_local Hhonest_v Hstarted Hstate.
      eapply cadence_public_liveness_opened_slot_in_final_schedule.
      {
        exact Hsource_exec.
      }
      {
        exact Henv.
      }
      {
        exact Hhonest_v.
      }
      {
        exact (Hsource_opened honest_v Hhonest_v).
      }
      {
        exact Hstate.
      }
    }
    assert
      (Htarget_horizon :
        cadence_public_one_shot_completion_deadline
          GST timer_lag mvba_latency open_cutoff watched_slot <=
          tn_time target_net).
    {
      eapply Nat.le_trans.
      {
        exact Hsource_horizon.
      }
      {
        exact
          (Nat.eq_le_incl
             _ _ (cadence_projected_time Hfinal_projects)).
      }
    }
    assert
      (Htarget_completed :
        mcp_slot_completed_by_time
          target_trace
          (cadence_public_one_shot_completion_deadline
             GST timer_lag mvba_latency open_cutoff watched_slot)
          v (slot_number watched_slot)).
    {
      eapply
        cadence_public_projected_one_shot_slot_completed_by_cutoff;
        eauto.
      split; assumption.
    }
    eapply cadence_completed_by_time_from_projected_trace; eauto.
  Qed.

  (**
    Startup and bounded timer fairness open every canonical slot in Conductor's
    initial window.  The stale one-shot Chorus theorem then completes that slot
    at every honest validator, even when its public slot start precedes GST.
  *)
  Lemma cadence_public_initial_window_slot_completed
      (GST source_ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (slot_no : nat)
      (receiver : Validator) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST source_ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    In slot_no
      (acs_conductor_initial_window_slots conductor_config) ->
    cadence_public_one_shot_completion_deadline
      GST timer_lag mvba_latency
      (cadence_public_initial_slot_open_cutoff GST timer_lag slot_no)
      (acs_slot_at conductor_config slot_no) <=
      tn_time source_net ->
    node_is_honest receiver = true ->
    cadence_slot_completed_by_time
      source_trace
      (cadence_public_one_shot_completion_deadline
         GST timer_lag mvba_latency
         (cadence_public_initial_slot_open_cutoff GST timer_lag slot_no)
         (acs_slot_at conductor_config slot_no))
      receiver slot_no.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hinitial Hhorizon Hreceiver.
    assert (Hpositive : 0 < slot_no).
    {
      eapply acs_conductor_window_slots_positive
        with (first:=1).
      {
        lia.
      }
      {
        exact Hinitial.
      }
    }
    assert
      (Hscheduled :
        cadence_slot_in_schedule
          conductor_config (acs_slot_at conductor_config slot_no)).
    {
      unfold cadence_slot_in_schedule, slot_in_schedule.
      split.
      {
        exact Hpositive.
      }
      {
        reflexivity.
      }
    }
    eapply
      cadence_public_source_slot_completed_from_opening_by_cutoff;
      eauto.
    intros honest_v Hhonest_v.
    eapply
      (cadence_initial_window_slot_opened_by_time
         (tr:=source_trace) (net:=source_net)
         (GST:=GST) (clock_skew:=clock_epsilon)
         (timer_lag:=timer_lag)
         (observation_time:=
            cadence_public_initial_slot_open_cutoff GST timer_lag slot_no)
         honest_v
         (slot_no:=slot_no)).
    {
      exact Hexec.
    }
    {
      exact (cadence_public_liveness_conductor_safety_environment Henv).
    }
    {
      exact (cadence_public_liveness_bounded_clock_skew Henv).
    }
    {
      exact (cadence_public_liveness_timer_fairness Henv).
    }
    {
      exact (cadence_public_liveness_honest_startup Henv).
    }
    {
      exact Hhonest_v.
    }
    {
      exact Hpositive.
    }
    {
      exact Hinitial.
    }
    {
      unfold cadence_public_initial_slot_open_cutoff.
      reflexivity.
    }
    {
      eapply Nat.le_trans.
      {
        apply cadence_public_open_cutoff_before_one_shot_completion.
      }
      {
        exact Hhorizon.
      }
    }
  Qed.

  (**
    Opening one canonical post-GST slot at every honest composed node is enough
    to derive its Chorus completion by the public observation deadline.
  *)
  Lemma cadence_public_source_slot_completed_from_opening
      (GST source_ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (v : Validator) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST source_ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    cadence_slot_in_schedule conductor_config watched_slot ->
    (exists proposer,
      In proposer (slot_proposers watched_slot)) ->
    GST <= slot_start network_delta watched_slot ->
    mcp_liveness_observation_deadline
      network_delta phase_gap conductor_open_lag mvba_latency
      watched_slot <= tn_time source_net ->
    (forall honest_v,
      node_is_honest honest_v = true ->
      cadence_slot_opened_by_time
        source_trace
        (slot_start network_delta watched_slot + conductor_open_lag)
        honest_v watched_slot) ->
    node_is_honest v = true ->
    cadence_slot_completed_by_time
      source_trace
      (mcp_liveness_observation_deadline
         network_delta phase_gap conductor_open_lag mvba_latency
         watched_slot)
      v (slot_number watched_slot).
  Proof using Type EqDecision1.
    intros Hsource_exec Hsafety Henv Hscheduled _Hproposer
      Hpost_gst Hsource_horizon Hsource_opened Hhonest.
    destruct
      (cadence_public_stale_cutoffs_fit_observation
         (GST:=GST) (ell:=source_ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
         (watched_slots:=watched_slots)
         (tr:=source_trace) (net:=source_net)
         watched_slot Henv Hpost_gst)
      as [_Hproposal_callback
        [_Hcallback_delivery Hdelivery_observation]].
    assert
      (Hcompleted :
        cadence_slot_completed_by_time
          source_trace
          (cadence_public_one_shot_completion_deadline
             GST timer_lag mvba_latency
             (slot_start network_delta watched_slot +
              conductor_open_lag)
             watched_slot)
          v (slot_number watched_slot)).
    {
      eapply
        cadence_public_source_slot_completed_from_opening_by_cutoff;
        eauto.
      eapply Nat.le_trans.
      {
        exact Hdelivery_observation.
      }
      {
        exact Hsource_horizon.
      }
    }
    destruct Hcompleted as [ev [Hin [Htime Houtput]]].
    exists ev.
    repeat split; try assumption.
    eapply Nat.le_trans; eauto.
  Qed.

  (**
    The standalone Chorus liveness theorem applies to the watched projection.
    Fast-block causality is not assumed at the target boundary: it is derived
    from the executable source trace and the source MVBA proposal-source
    contract.
  *)
  Lemma cadence_public_projected_slot_liveness
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (source_trace : list CadencePublicEventT)
      (source_net : CadencePublicNetworkT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (target_net :
        @timed_network
          (CadencePublicProjectedMcpTimedParams
             source_trace watched_slot)) :
    @initialized_timed_execution
      CadencePublicTimedParamsT source_trace source_net ->
    @initialized_timed_execution
      (CadencePublicProjectedMcpTimedParams source_trace watched_slot)
      target_trace target_net ->
    CadenceSafetyEnvironment
      registered_signer source_trace source_net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots source_trace source_net ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    McpLivenessEnvironment
      (acs_slot_at conductor_config)
      GST ell conductor_open_lag timer_lag mvba_latency
      1
      (S
         (mcp_liveness_sender_packet_budget validators 1 *
          (network_delta + 1)))
      [watched_slot] target_trace target_net ->
    mcp_liveness_property
      GST ell conductor_open_lag mvba_latency
      [watched_slot] target_trace.
  Proof using Type EqDecision1.
    intros Hsource_exec Htarget_exec Hsafety Henv Hsteps Htarget_env.
    eapply
      (mcp_liveness_property_from_watched_fast_block_causality
         cadence_concrete_fast_metablock_merge_usable).
    {
      exact Htarget_exec.
    }
    {
      exact Htarget_env.
    }
    {
      intros s Hin.
      simpl in Hin.
      destruct Hin as [Hs | Hin].
      2: {
        contradiction.
      }
      subst s.
      eapply cadence_projected_fast_block_honest_vote_causality.
      {
        exact Hsource_exec.
      }
      {
        exact Hsafety.
      }
      {
        exact (cadence_public_liveness_mvba_proposal_source Henv).
      }
      {
        exact Hsteps.
      }
    }
  Qed.

  (**
    A watched-slot finalization output in the projected Chorus trace is the
    image of a finalization output in the paired executable Cadence event.
    Event projection preserves global physical time.
  *)
  Lemma cadence_public_projected_finalized_to_source_by_time
      (source_trace : list CadencePublicEventT)
      (watched_slot : SlotT)
      (target_trace :
        list
          (@timed_event
             (CadencePublicProjectedMcpTimedParams
                source_trace watched_slot)))
      (deadline : GlobalTime) (v : Validator)
      (pv : ProposalVector Validator Payload) :
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_trace) (watched_slot:=watched_slot))
      source_trace target_trace ->
    mcp_finalized_by_time target_trace deadline v pv ->
    cadence_finalized_by_time source_trace deadline v pv.
  Proof.
    intros Hobservations Htarget_finalized.
    destruct Htarget_finalized as
      [target_event
        [Htarget_event [Htarget_time Htarget_output]]].
    destruct
      (cadence_forall2_projected_event_in_target
         target_event Hobservations Htarget_event)
      as [source_event [Hsource_event Hobservation]].
    destruct Hobservation as
      [Htime [Hfinalizations _Hopenings]].
    exists source_event.
    split.
    {
      exact Hsource_event.
    }
    split.
    {
      eapply Nat.le_trans.
      {
        exact (Nat.eq_le_incl _ _ Htime).
      }
      {
        exact Htarget_time.
      }
    }
    {
      exact (Hfinalizations v pv Htarget_output).
    }
  Qed.

  Lemma cadence_public_positive_slot_deadline_covers_network_delta
      (schedule :
        @CadencePublicSlotScheduleEnvironment
          Validator validators network_delta clock_epsilon conductor_config)
      (slot_no : nat) :
    0 < slot_no ->
    network_delta <=
      slot_deadline (acs_slot_at conductor_config slot_no).
  Proof.
    intros Hpositive.
    destruct (Nat.eq_dec slot_no 1) as [Heq | Hneq].
    {
      subst slot_no.
      exact (cadence_public_slot_schedule_first_deadline schedule).
    }
    pose proof (cadence_public_slot_schedule_wf schedule)
      as [_Hnumbers [_Hproposers Hdeadlines]].
    eapply Nat.le_trans.
    {
      exact (cadence_public_slot_schedule_first_deadline schedule).
    }
    {
      apply Hdeadlines;
        lia.
    }
  Qed.

  Lemma cadence_public_one_shot_completion_deadline_from_base
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (open_cutoff base : GlobalTime) (s : SlotT) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    network_delta <= slot_deadline s ->
    GST <= base ->
    slot_start network_delta s <= base ->
    open_cutoff <= base + conductor_open_lag ->
    cadence_public_one_shot_completion_deadline
      GST timer_lag mvba_latency open_cutoff s <=
    base +
      cadence_open_to_complete_bound
        phase_gap conductor_open_lag mvba_latency.
  Proof.
    intros Henv Hdelta_deadline HGST_base Hstart_base Hopen.
    pose proof
      (cadence_public_liveness_phase_gap_sufficient Henv)
      as Hphase.
    pose proof
      (cadence_public_liveness_open_lag_within_phase Henv)
      as Hopen_phase.
    unfold cadence_timer_reaction_lag in Hphase, Hopen_phase.
    assert
      (Hdeadline :
        slot_deadline s =
          slot_start network_delta s + network_delta).
    {
      unfold slot_start.
      symmetry.
      apply Nat.sub_add.
      exact Hdelta_deadline.
    }
    assert
      (Hvote_send :
        mcp_stale_vote_send_cutoff
          network_delta phase_gap clock_epsilon
          timer_lag open_cutoff s <=
        base + phase_gap).
    {
      unfold mcp_stale_vote_send_cutoff, mcp_timer_deadline.
      cbn.
      destruct
        (Nat.max_spec
           open_cutoff
           (slot_deadline s + clock_epsilon + clock_epsilon))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        try rewrite Hdeadline;
        lia.
    }
    assert
      (Hvote_processing :
        mcp_stale_vote_processing_cutoff
          network_delta phase_gap clock_epsilon
          GST timer_lag open_cutoff s <=
        base + 2 * phase_gap).
    {
      unfold mcp_stale_vote_processing_cutoff,
        reliable_delivery_deadline.
      destruct
        (Nat.max_spec
           GST
           (mcp_stale_vote_send_cutoff
              network_delta phase_gap clock_epsilon
              timer_lag open_cutoff s))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        lia.
    }
    assert
      (Hfallback_send :
        mcp_stale_fallback_send_cutoff
          network_delta phase_gap clock_epsilon
          timer_lag open_cutoff s <=
        base + 2 * phase_gap).
    {
      unfold mcp_stale_fallback_send_cutoff, mcp_timer_deadline.
      cbn.
      destruct
        (Nat.max_spec
           open_cutoff
           (slot_deadline s + phase_gap +
              clock_epsilon + clock_epsilon))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        try rewrite Hdeadline;
        lia.
    }
    assert
      (Hpath_source :
        mcp_stale_path_source_cutoff
          network_delta phase_gap clock_epsilon
          GST timer_lag open_cutoff s <=
        base + 2 * phase_gap).
    {
      unfold mcp_stale_path_source_cutoff.
      destruct
        (Nat.max_spec
           (mcp_stale_vote_processing_cutoff
              network_delta phase_gap clock_epsilon
              GST timer_lag open_cutoff s)
           (mcp_stale_fallback_send_cutoff
              network_delta phase_gap clock_epsilon
              timer_lag open_cutoff s))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        assumption.
    }
    assert
      (Hpath_processing :
        mcp_stale_path_processing_cutoff
          network_delta phase_gap clock_epsilon
          GST timer_lag open_cutoff s <=
        base + 3 * phase_gap).
    {
      unfold mcp_stale_path_processing_cutoff,
        reliable_delivery_deadline.
      destruct
        (Nat.max_spec
           GST
           (mcp_stale_path_source_cutoff
              network_delta phase_gap clock_epsilon
              GST timer_lag open_cutoff s))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        lia.
    }
    assert
      (Hmvba_timer :
        mcp_stale_mvba_timer_cutoff
          network_delta phase_gap clock_epsilon
          timer_lag open_cutoff s <=
        base + 3 * phase_gap).
    {
      unfold mcp_stale_mvba_timer_cutoff, mcp_timer_deadline.
      destruct
        (Nat.max_spec
           open_cutoff
           (slot_deadline s + 2 * phase_gap +
              clock_epsilon + clock_epsilon))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        try rewrite Hdeadline;
        lia.
    }
    assert
      (Hproposal :
        mcp_stale_proposal_cutoff
          network_delta phase_gap clock_epsilon
          GST timer_lag open_cutoff s <=
        base + 3 * phase_gap).
    {
      unfold mcp_stale_proposal_cutoff.
      destruct
        (Nat.max_spec
           (mcp_stale_path_processing_cutoff
              network_delta phase_gap clock_epsilon
              GST timer_lag open_cutoff s)
           (mcp_stale_mvba_timer_cutoff
              network_delta phase_gap clock_epsilon
              timer_lag open_cutoff s))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        assumption.
    }
    unfold cadence_public_one_shot_completion_deadline.
    unfold reliable_delivery_deadline.
    assert
      (Hcallback :
        Nat.max
          (mcp_stale_proposal_cutoff
             network_delta phase_gap clock_epsilon
             GST timer_lag open_cutoff s)
          GST +
        mvba_latency <=
        base + 3 * phase_gap + mvba_latency).
    {
      apply Nat.add_le_mono_r.
      apply Nat.max_lub;
        lia.
    }
    assert
      (Hdelivery_base :
        Nat.max
          GST
          (Nat.max
             (mcp_stale_proposal_cutoff
                network_delta phase_gap clock_epsilon
                GST timer_lag open_cutoff s)
             GST +
           mvba_latency) <=
        base + 3 * phase_gap + mvba_latency).
    {
      apply Nat.max_lub;
        lia.
    }
    unfold cadence_open_to_complete_bound.
    lia.
  Qed.

  Lemma cadence_public_readiness_threshold_positive
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    0 < acs_conductor_readiness_threshold conductor_config.
  Proof.
    intros Henv.
    pose proof
      (cadence_public_liveness_recovery_timing Henv)
      as Htiming.
    pose proof
      (cadence_public_network_delta_positive Htiming)
      as Hdelta_positive.
    pose proof
      (cadence_public_readiness_absorbs_totality_and_acs Htiming)
      as Hreadiness.
    destruct
      (acs_conductor_readiness_threshold conductor_config);
      simpl in Hreadiness;
      lia.
  Qed.

  Lemma cadence_public_initial_slot_open_cutoff_from_base
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (slot_no : nat) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    cadence_public_initial_slot_open_cutoff GST timer_lag slot_no <=
    Nat.max
      GST
      (slot_start network_delta
         (acs_slot_at conductor_config slot_no)) +
      conductor_open_lag.
  Proof.
    intros Henv.
    pose proof
      (cadence_public_liveness_slot_schedule Henv)
      as Hschedule.
    pose proof
      (cadence_public_liveness_recovery_timing Henv)
      as Htiming.
    pose proof
      (cadence_public_timer_open_bound Htiming)
      as Htimer_open.
    unfold cadence_timer_reaction_lag in Htimer_open.
    unfold cadence_public_initial_slot_open_cutoff.
    unfold acs_conductor_schedule_time, acs_conductor_slot_start.
    rewrite
      (cadence_public_slot_schedule_network_delta_matches Hschedule).
    rewrite
      (cadence_public_slot_schedule_clock_epsilon_matches Hschedule).
    rewrite Nat.max_0_l.
    destruct
      (Nat.max_spec
         GST
         (slot_start network_delta
            (acs_slot_at conductor_config slot_no) +
          clock_epsilon))
      as [[_ Hleft] | [_ Hleft]];
      rewrite Hleft.
    all:
      destruct
        (Nat.max_spec
           GST
           (slot_start network_delta
              (acs_slot_at conductor_config slot_no)))
        as [[_ Hright] | [_ Hright]];
      rewrite Hright;
      lia.
  Qed.

  Lemma cadence_public_initial_slot_completion_before_recovery
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (slot_no : nat) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    In slot_no
      (acs_conductor_range_from
         1 (acs_conductor_readiness_threshold conductor_config)) ->
    cadence_public_one_shot_completion_deadline
      GST timer_lag mvba_latency
      (cadence_public_initial_slot_open_cutoff GST timer_lag slot_no)
      (acs_slot_at conductor_config slot_no) <=
    GST +
      acs_conductor_window_size conductor_config * slot_period.
  Proof.
    intros Henv Hin.
    pose proof
      (cadence_public_liveness_slot_schedule Henv)
      as Hschedule.
    pose proof
      (cadence_public_liveness_recovery_timing Henv)
      as Htiming.
    pose proof
      (acs_conductor_range_from_in_bounds
         1
         (acs_conductor_readiness_threshold conductor_config)
         slot_no Hin)
      as [Hslot_positive Hslot_upper].
    assert
      (Hperiodic :
        slot_start network_delta
          (acs_slot_at conductor_config slot_no) =
        (slot_no - 1) * slot_period).
    {
      exact
        (cadence_public_periodic_slot_starts
           Htiming Hslot_positive).
    }
    set
      (base :=
        Nat.max
          GST
          (slot_start network_delta
             (acs_slot_at conductor_config slot_no))).
    assert
      (Hcompletion_base :
        cadence_public_one_shot_completion_deadline
          GST timer_lag mvba_latency
          (cadence_public_initial_slot_open_cutoff
             GST timer_lag slot_no)
          (acs_slot_at conductor_config slot_no) <=
        base +
          cadence_open_to_complete_bound
            phase_gap conductor_open_lag mvba_latency).
    {
      eapply cadence_public_one_shot_completion_deadline_from_base.
      {
        exact Henv.
      }
      {
        eapply cadence_public_positive_slot_deadline_covers_network_delta.
        {
          exact Hschedule.
        }
        {
          lia.
        }
      }
      {
        subst base.
        apply Nat.le_max_l.
      }
      {
        subst base.
        apply Nat.le_max_r.
      }
      {
        subst base.
        exact
          (cadence_public_initial_slot_open_cutoff_from_base
             slot_no Henv).
      }
    }
    pose proof
      (cadence_public_window_pipeline_fits Htiming)
      as Hpipeline.
    assert
      (Hbase :
        base <= GST + (slot_no - 1) * slot_period).
    {
      subst base.
      rewrite Hperiodic.
      apply Nat.max_lub;
        lia.
    }
    unfold cadence_open_to_complete_bound in Hcompletion_base, Hpipeline.
    nia.
  Qed.

  Lemma cadence_public_initial_window_all_honest_propose_before_recovery
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    GST + acs_conductor_window_size conductor_config * slot_period <=
      tn_time net ->
    cadence_acs_all_honest_proposed_by_time
      tr
      (GST + acs_conductor_window_size conductor_config * slot_period)
      2.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hhorizon.
    pose proof
      (cadence_public_liveness_slot_schedule Henv)
      as Hschedule.
    pose proof
      (cadence_public_slot_schedule_config_wf Hschedule)
      as Hconfig_wf.
    destruct Hconfig_wf
      as [Hwindow_positive [Hthreshold_below_window _]].
    eapply cadence_initial_completion_prefix_all_honest_propose_by_time.
    {
      exact (cadence_public_readiness_threshold_positive Henv).
    }
    {
      exact Hthreshold_below_window.
    }
    {
      exact Hexec.
    }
    intros v slot_no Hhonest Hin.
    pose proof
      (acs_conductor_range_from_in_bounds
         1
         (acs_conductor_readiness_threshold conductor_config)
         slot_no Hin)
      as [Hslot_positive Hslot_upper].
    assert
      (Hinitial :
        In slot_no
          (acs_conductor_initial_window_slots conductor_config)).
    {
      unfold
        acs_conductor_initial_window_slots,
        acs_conductor_window_slots.
      apply acs_conductor_range_from_in_bounds_complete;
        lia.
    }
    set
      (completion_deadline :=
        cadence_public_one_shot_completion_deadline
          GST timer_lag mvba_latency
          (cadence_public_initial_slot_open_cutoff
             GST timer_lag slot_no)
          (acs_slot_at conductor_config slot_no)).
    assert
      (Hdeadline :
        completion_deadline <=
        GST + acs_conductor_window_size conductor_config * slot_period).
    {
      subst completion_deadline.
      eapply cadence_public_initial_slot_completion_before_recovery;
        eauto.
    }
    assert (Hdeadline_horizon : completion_deadline <= tn_time net).
    {
      lia.
    }
    assert
      (Hcompleted :
        cadence_slot_completed_by_time
          tr completion_deadline v slot_no).
    {
      eapply cadence_public_initial_window_slot_completed;
        eauto.
    }
    destruct Hcompleted as [ev [Hin_ev [Hev_time Hout]]].
    exists ev.
    repeat split; try assumption.
    lia.
  Qed.

  Lemma cadence_public_acs_participant_from_all_honest
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (t : GlobalTime) (window : nat) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    cadence_acs_all_honest_proposed_by_time tr t window ->
    cadence_acs_honest_participant_by_time tr t window.
  Proof.
    intros Henv Hall.
    pose proof
      (cadence_public_liveness_chorus_honest_quorum Henv)
      as Hquorum.
    destruct
      (List.filter node_is_honest validators)
      as [| v honest_validators] eqn:Hhonest_validators.
    {
      simpl in Hquorum.
      unfold mcp_quorum_size in Hquorum.
      lia.
    }
    exists v.
    assert
      (Hin_filter :
        In v (List.filter node_is_honest validators)).
    {
      rewrite Hhonest_validators.
      simpl.
      auto.
    }
    apply List.filter_In in Hin_filter.
    destruct Hin_filter as [_ Hhonest].
    split.
    {
      exact Hhonest.
    }
    {
      apply Hall.
      exact Hhonest.
    }
  Qed.

  (**
    An exact Conductor schedule emitted by time [schedule_cutoff] has a bounded
    global timer horizon.  The bound accounts once for converting the
    scheduling event's global time to its local-clock reading and once for
    converting the local deadline back to global time.
  *)
  Lemma cadence_public_exact_schedule_timer_bound
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (schedule_cutoff : GlobalTime)
      (v : Validator) (slot_no : nat) (deadline : LocalTime)
      (ev_sched : CadencePublicEventT) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    node_is_honest v = true ->
    te_time ev_sched <= schedule_cutoff ->
    deadline =
      acs_conductor_schedule_time
        conductor_config
        (local_clock v (te_time ev_sched))
        slot_no ->
    Nat.max (te_time ev_sched) deadline +
      clock_epsilon + timer_lag <=
    Nat.max
      schedule_cutoff
      (slot_start network_delta
         (acs_slot_at conductor_config slot_no)) +
      cadence_timer_reaction_lag clock_epsilon timer_lag.
  Proof.
    intros Henv Hhonest Hschedule_time Hdeadline.
    pose proof
      (cadence_public_liveness_bounded_clock_skew Henv
         (h:=v) (te_time ev_sched) Hhonest)
      as [Hclock_fast _Hclock_slow].
    pose proof
      (cadence_public_liveness_slot_schedule Henv)
      as Hschedule.
    unfold cadence_timer_reaction_lag.
    rewrite Hdeadline.
    unfold acs_conductor_schedule_time, acs_conductor_slot_start.
    rewrite
      (cadence_public_slot_schedule_network_delta_matches Hschedule).
    rewrite
      (cadence_public_slot_schedule_clock_epsilon_matches Hschedule).
    change
      (local_clock v (te_time ev_sched) <=
       te_time ev_sched + clock_epsilon)
      in Hclock_fast.
    set
      (base :=
        Nat.max
          schedule_cutoff
          (slot_start network_delta
             (acs_slot_at conductor_config slot_no))).
    assert (Htime_base : te_time ev_sched <= base).
    {
      subst base.
      eapply Nat.le_trans.
      {
        exact Hschedule_time.
      }
      apply Nat.le_max_l.
    }
    assert
      (Hstart_base :
        slot_start network_delta
          (acs_slot_at conductor_config slot_no) <= base).
    {
      subst base.
      apply Nat.le_max_r.
    }
    assert
      (Hdeadline_base :
        Nat.max
          (local_clock v (te_time ev_sched))
          (slot_start network_delta
             (acs_slot_at conductor_config slot_no) +
           clock_epsilon) <=
        base + clock_epsilon).
    {
      apply Nat.max_lub;
        lia.
    }
    assert
      (Htimer_base :
        Nat.max
          (te_time ev_sched)
          (Nat.max
             (local_clock v (te_time ev_sched))
             (slot_start network_delta
                (acs_slot_at conductor_config slot_no) +
              clock_epsilon)) <=
        base + clock_epsilon).
    {
      apply Nat.max_lub;
        lia.
    }
    subst base.
    lia.
  Qed.

  (**
    A concrete Conductor schedule output opens its canonical Chorus slot by the
    bounded-skew timer horizon.  The timer invariant can also report that the
    slot had already completed; completion provenance then supplies the earlier
    opening.  Thus callers of the window induction do not need to distinguish
    those two executable histories.
  *)
  Lemma cadence_public_scheduled_slot_opened_by_time
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (observation_time : GlobalTime)
      (v : Validator) (slot_no : nat) (deadline : LocalTime)
      (ev_sched : CadencePublicEventT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    node_is_honest v = true ->
    0 < slot_no ->
    In ev_sched tr ->
    @event_outputs CadencePublicTimedParamsT
      v
      (COutputConductor
         (AcsCOutputScheduleOpen
            (acs_slot_at conductor_config slot_no) deadline))
      ev_sched ->
    Nat.max (te_time ev_sched) deadline +
      clock_epsilon + timer_lag <= observation_time ->
    observation_time <= tn_time net ->
    cadence_slot_opened_by_time
      tr observation_time v (acs_slot_at conductor_config slot_no).
  Proof using
    byzantine_handlers cadence_public_byzantine_initial_keys
    readiness_threshold sign slot_proposers_at window_size.
    intros Hexec Henv Hhonest Hpositive Hin_sched Hschedule
      Htimer_bound Hhorizon.
    destruct
      (cadence_scheduled_slot_opened_or_completed_by_time
         (tr:=tr) (net:=net)
         (clock_skew:=clock_epsilon) (timer_lag:=timer_lag)
         (observation_time:=observation_time)
         (slot_no:=slot_no) v deadline ev_sched
         Hexec
         (cadence_public_liveness_conductor_safety_environment Henv)
         (cadence_public_liveness_bounded_clock_skew Henv)
         (cadence_public_liveness_timer_fairness Henv)
         Hhonest Hpositive Hin_sched Hschedule Htimer_bound Hhorizon)
      as [Hopened | Hcompleted].
    {
      eapply cadence_slot_number_opened_as_canonical_by_time; eauto.
      exact
        (cadence_public_liveness_conductor_safety_environment Henv).
    }
    {
      eapply cadence_slot_number_opened_as_canonical_by_time; eauto.
      {
        exact
          (cadence_public_liveness_conductor_safety_environment Henv).
      }
      {
        eapply cadence_completed_observation_implies_opened_by_time; eauto.
      }
    }
  Qed.

  (**
    A selected slot whose exact Conductor schedule has been emitted opens by
    [conductor_open_lag] after the later of the schedule cutoff and the public
    slot start.  This derives opening from the executable schedule output,
    bounded clock skew, and generic timer fairness.
  *)
  Lemma cadence_public_exact_scheduled_slot_opened_by_time
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (schedule_cutoff : GlobalTime)
      (v : Validator) (slot_no : nat) (deadline : LocalTime)
      (ev_sched : CadencePublicEventT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    node_is_honest v = true ->
    0 < slot_no ->
    In ev_sched tr ->
    @event_outputs CadencePublicTimedParamsT
      v
      (COutputConductor
         (AcsCOutputScheduleOpen
            (acs_slot_at conductor_config slot_no) deadline))
      ev_sched ->
    te_time ev_sched <= schedule_cutoff ->
    deadline =
      acs_conductor_schedule_time
        conductor_config
        (local_clock v (te_time ev_sched))
        slot_no ->
    Nat.max
      schedule_cutoff
      (slot_start network_delta
         (acs_slot_at conductor_config slot_no)) +
      conductor_open_lag <= tn_time net ->
    cadence_slot_opened_by_time
      tr
      (Nat.max
         schedule_cutoff
         (slot_start network_delta
            (acs_slot_at conductor_config slot_no)) +
       conductor_open_lag)
      v (acs_slot_at conductor_config slot_no).
  Proof using
    byzantine_handlers cadence_public_byzantine_initial_keys
    readiness_threshold sign slot_proposers_at window_size.
    intros Hexec Henv Hhonest Hpositive Hin_sched Hschedule
      Hschedule_time Hdeadline Hhorizon.
    eapply cadence_public_scheduled_slot_opened_by_time; eauto.
    eapply Nat.le_trans.
    {
      eapply cadence_public_exact_schedule_timer_bound; eauto.
    }
    pose proof
      (cadence_public_timer_open_bound
         (cadence_public_liveness_recovery_timing Henv))
      as Hopen_bound.
    lia.
  Qed.

  Lemma cadence_initialized_prior_decision_pending_entry
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (v : Validator)
      (st : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (window : nat) (pairs : list (Validator * nat))
      (decision_event : CadencePublicEventT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    node_is_honest v = true ->
    tn_state net v = CadenceHonestNodeState st ->
    In decision_event tr ->
    @event_outputs CadencePublicTimedParamsT v
      (COutputAcs (CAcsOutputDecided window pairs))
      decision_event ->
    In (window, pairs)
      (acs_pending_decisions (cls_conductor st)).
  Proof.
    intros Hexec Hhonest Hstate Hin_decision Hdecision.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadencePublicTimedParamsT
         (@timed_init_network CadencePublicTimedParamsT)
         net tr decision_event Hexec Hin_decision)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    destruct
      (@cadence_initial_honest_node_state_shape
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT CadenceByzantineDataT
         node_is_honest cadence_public_byzantine_init v Hhonest)
      as [initial_state Hinitial_state].
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadencePublicTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=initial_state) v Hprefix Hinitial_state)
      as [st_before Hstate_before].
    destruct
      (cadence_timed_step_acs_decision_records_pending_for_node
         (net:=net_before) (net':=net_after)
         (ev:=decision_event) v (st:=st_before) window pairs
         Hstep Hstate_before Hdecision)
      as [st_after [Hstate_after Hentry_after]].
    assert (Hstarted_after : In v (tn_started net_after)).
    {
      eapply cadence_timed_step_event_outputs_started_after;
        eauto.
    }
    eapply
      cadence_timed_step_star_pending_entries_preserved_for_started_node;
      eauto.
  Qed.

  Lemma cadence_public_acs_common_decision_from_all_honest_proposals
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (window : nat) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    0 < window ->
    cadence_acs_all_honest_proposed_by_time
      tr proposal_cutoff window ->
    Nat.max proposal_cutoff GST + acs_decision_delay <= decision_cutoff ->
    exists pairs,
      cadence_acs_common_decision_by
        tr proposal_cutoff decision_cutoff window pairs.
  Proof.
    intros Henv Hwindow Hall Hdeadline.
    pose proof
      (cadence_public_acs_participant_from_all_honest
         (t:=proposal_cutoff) (window:=window) Henv Hall)
      as Hparticipant.
    pose proof
      (cadence_public_liveness_acs_liveness Henv)
      as Hacs.
    unfold cadence_acs_boundary_liveness_contract in Hacs.
    eapply Hacs;
      eauto.
  Qed.

  (**
    ACS totality upgrades one honest callback to a common callback bound.
    Validity and agreement are the separate ACS safety contracts; this lemma
    merely packages the three third-party guarantees in the form consumed by
    the executable Conductor proofs.
  *)
  Lemma cadence_public_acs_common_decision_from_one
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (source : Validator) (source_ev : CadencePublicEventT)
      (window : nat) (pairs : list (Validator * nat))
      (deadline : GlobalTime) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    (forall source0 source_ev0 window0 source_pairs0 deadline0,
      node_is_honest source0 = true ->
      In source_ev0 tr ->
      @event_outputs CadencePublicTimedParamsT
        source0
        (COutputAcs (CAcsOutputDecided window0 source_pairs0))
        source_ev0 ->
      reliable_delivery_deadline
        GST network_delta (te_time source_ev0) <= deadline0 ->
      forall v,
        node_is_honest v = true ->
        exists pairs0,
          cadence_acs_decision_output_by
            tr deadline0 v window0 pairs0) ->
    node_is_honest source = true ->
    In source_ev tr ->
    @event_outputs CadencePublicTimedParamsT
      source (COutputAcs (CAcsOutputDecided window pairs)) source_ev ->
    reliable_delivery_deadline
      GST network_delta (te_time source_ev) <= deadline ->
    cadence_acs_common_decision_by
      tr (te_time source_ev) deadline window pairs.
  Proof.
    intros Henv Htotality Hsource_honest Hin_source Hsource_output Hdeadline.
    pose proof
      (cadence_public_liveness_acs_decision_sets_agree Henv)
      as Hagree.
    unfold cadence_acs_decision_sets_agree in Hagree.
    split.
    {
      eapply cadence_public_liveness_acs_decisions_valid;
        eauto.
    }
    split.
    {
      intros v Hhonest.
      destruct
        (Htotality
           source source_ev window pairs deadline
           Hsource_honest Hin_source Hsource_output Hdeadline
           v Hhonest)
        as [pairs_v Hdecision_v].
      exists pairs_v.
      split.
      {
        exact Hdecision_v.
      }
      destruct Hdecision_v as
        [ev_v [Hin_v [_Htime_v Houtput_v]]].
      pose proof
        (Hagree
           source v source_ev ev_v window pairs pairs_v
           Hsource_honest Hhonest Hin_source Hin_v
           Hsource_output Houtput_v)
        as Hpermutation.
      exact (Permutation.Permutation_sym Hpermutation).
    }
    {
      intros v pairs' Hhonest Hdecision.
      destruct Hdecision as
        [ev_v [Hin_v [_Htime_v Houtput_v]]].
      pose proof
        (Hagree
           source v source_ev ev_v window pairs pairs'
           Hsource_honest Hhonest Hin_source Hin_v
           Hsource_output Houtput_v)
        as Hpermutation.
      exact (Permutation.Permutation_sym Hpermutation).
    }
  Qed.

  Lemma cadence_public_initial_acs_common_decision
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    GST +
      acs_conductor_window_size conductor_config * slot_period +
      acs_decision_delay <=
      tn_time net ->
    exists pairs,
      cadence_acs_common_decision_by
        tr
        (GST +
          acs_conductor_window_size conductor_config * slot_period)
        (GST +
          acs_conductor_window_size conductor_config * slot_period +
          acs_decision_delay)
        2 pairs.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hhorizon.
    set
      (proposal_cutoff :=
        GST +
          acs_conductor_window_size conductor_config * slot_period).
    assert
      (Hall :
        cadence_acs_all_honest_proposed_by_time
          tr proposal_cutoff 2).
    {
      subst proposal_cutoff.
      eapply
        cadence_public_initial_window_all_honest_propose_before_recovery;
        eauto.
      lia.
    }
    assert
      (Hparticipant :
        cadence_acs_honest_participant_by_time
          tr proposal_cutoff 2).
    {
      eapply cadence_public_acs_participant_from_all_honest;
        eauto.
    }
    pose proof
      (cadence_public_liveness_acs_liveness Henv)
      as Hacs.
    unfold cadence_acs_boundary_liveness_contract in Hacs.
    specialize
      (Hacs
         2 proposal_cutoff
         (proposal_cutoff + acs_decision_delay)
         ltac:(lia) Hparticipant Hall).
    rewrite Nat.max_l in Hacs by (subst proposal_cutoff; lia).
    specialize (Hacs ltac:(lia)).
    subst proposal_cutoff.
    exact Hacs.
  Qed.

  Lemma cadence_public_prior_proposal_then_decision_schedules_window_exact
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    forall
        (v : Validator) (window : nat)
        (pairs : list (Validator * nat))
        (ev_decision : CadencePublicEventT),
      2 <= window ->
      node_is_honest v = true ->
      In ev_decision tr ->
      cadence_event_outputs
        v (COutputAcs (CAcsOutputDecided window pairs)) ev_decision ->
      (exists first_slot ev_proposal,
        In ev_proposal tr /\
        te_time ev_proposal < te_time ev_decision /\
        cadence_event_outputs
          v
          (COutputConductor
             (AcsCOutputAcsPropose window first_slot))
          ev_proposal) ->
      forall slot_no : nat,
        In slot_no
          (acs_conductor_window_slots
             conductor_config
             (acs_conductor_decision_first_slot
                conductor_config pairs)) ->
        exists ev_sched deadline,
          In ev_sched tr /\
          te_time ev_sched <= te_time ev_decision /\
          deadline =
            acs_conductor_schedule_time
              conductor_config
              (local_clock v (te_time ev_sched))
              slot_no /\
          cadence_event_outputs
            v
            (COutputConductor
               (AcsCOutputScheduleOpen
                  (acs_slot_at conductor_config slot_no) deadline))
            ev_sched.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv
      v window pairs ev_decision
      Hwindow_min Hhonest Hin_decision Hdecision_output
      Hprior slot_no Hin_slot.
    destruct Hprior as
      [first_slot
        [proposal_event
          [Hin_proposal [Hproposal_before Hproposal]]]].
    pose proof Hhonest as Hhonest_bool.
    destruct
      (cadence_initialized_event_acs_decision_feeds_conductor
         (tr:=tr) (net:=net) ev_decision v window pairs
         Hexec Hin_decision Hhonest_bool Hdecision_output)
      as
        (pre & post & net_before & net_after & st_before
         & now & outputs & st_after & sent & timers & conductor_outputs
         & Htr & Hprefix & Hstep & Hsuffix & Hstate_before
         & _Hstate_after & Hnow & Hhandler & Hdecision_in_outputs & Hconductor
         & Houtput_source).
    assert
      (Htimer :
        @event_timer CadencePublicTimedParamsT
          v (CTimerAcsDecide window) ev_decision).
    {
      eapply
        (cadence_initialized_event_acs_decision_output_is_timer
           (tr:=tr) (net:=net) ev_decision v window pairs);
        eauto.
    }
    assert (Hstarted_before : In v (tn_started net_before)).
    {
      exact
        (@timed_step_timer_started_before
           CadencePublicTimedParamsT
           net_before net_after ev_decision v (CTimerAcsDecide window)
           Hstep Htimer).
    }
    pose proof
      (cadence_public_liveness_slot_schedule Henv)
      as Hschedule.
    pose proof
      (cadence_public_slot_schedule_config_wf Hschedule)
      as Hconfig_wf.
    destruct Hconfig_wf
      as [_Hwindow_positive [_Hthreshold_below_window _Hschedule_wf]].
    assert
      (Hproposed :
        acs_conductor_member
          window
          (acs_proposed_windows (cls_conductor st_before)) = true).
    {
      assert (Hin_proposal_prefix : In proposal_event pre).
      {
        eapply cadence_event_strictly_before_split_in_prefix;
          eauto.
      }
      eapply cadence_timed_step_star_prior_proposal_recorded;
        eauto.
    }
    pose proof
      (cadence_initialized_network_proposal_frontier Hprefix)
      as Hnetwork_frontier.
    pose proof
      (Hnetwork_frontier
         v st_before Hhonest Hstarted_before Hstate_before)
      as Hfrontier.
    destruct Hfrontier as [Hfrontier [Hnext_ready _Hscheduled_nodup]].
    pose proof (Hfrontier window Hproposed) as Hwindow_bound.
    destruct
      (Nat.eq_dec
         window (S (acs_current_window (cls_conductor st_before))))
      as [Hnext | Hentered].
    {
      subst window.
      destruct
        (acs_conductor_ready_next_decision_schedules_slot_exact
           now (window:=S (acs_current_window (cls_conductor st_before))) pairs
           (cls_conductor st_before)
           (conductor':=cls_conductor st_after)
           (outputs:=conductor_outputs) slot_no
           eq_refl
           (Hnext_ready Hproposed)
           Hin_slot Hconductor)
        as [deadline [Hdeadline Hschedule_output]].
      exists ev_decision, deadline.
      repeat split.
      {
        exact Hin_decision.
      }
      {
        reflexivity.
      }
      {
        subst now.
        exact Hdeadline.
      }
      apply Houtput_source.
      eapply cadence_honest_acs_decision_handler_routes_schedule;
        eauto.
    }
    {
      assert
        (Hcurrent_entered :
          window <= acs_current_window (cls_conductor st_before)).
      {
        lia.
      }
      pose proof
        (cadence_initialized_network_entered_windows_have_pending
           Hprefix)
        as Hnetwork_pending.
      pose proof
        (Hnetwork_pending
           v st_before Hhonest Hstarted_before Hstate_before)
        as Hentered_pending.
      destruct
        (Hentered_pending window Hwindow_min Hcurrent_entered)
        as [prior_pairs Hprior_entry].
      destruct
        (acs_conductor_pending_entry_has_lookup
           window prior_pairs
           (acs_pending_decisions (cls_conductor st_before))
           Hprior_entry)
        as [lookup_pairs Hlookup].
      assert
        (Hinitial_state :
          tn_state (@timed_init_network CadencePublicTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
      {
        change
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCertT CadenceByzantineDataT
             node_is_honest cadence_public_byzantine_init v =
           CadenceHonestNodeState cadence_initial_local_state).
        unfold cadence_initial_node_state.
        rewrite Hhonest_bool.
        reflexivity.
      }
      destruct
        (cadence_timed_step_star_conductor_pending_lookup_source_for_node
           (net:=@timed_init_network CadencePublicTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) (st':=st_before)
           (pairs:=lookup_pairs) v window
           Hprefix Hinitial_state Hstate_before Hlookup)
        as [Hinitial_lookup |
            [prior_decision [Hin_prior Hprior_output]]].
      {
        cbn
          [cadence_initial_local_state
           acs_conductor_init
           acs_conductor_lookup_decision]
          in Hinitial_lookup.
        discriminate.
      }
      assert
        (Hin_prior_full : In prior_decision tr).
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_prior.
      }
      pose proof
        (cadence_public_liveness_acs_decisions_once Henv
           (v := v) prior_decision ev_decision window lookup_pairs pairs
           Hhonest Hin_prior_full Hin_decision
           Hprior_output Hdecision_output)
        as Hevents_equal.
      pose proof
        (@event_time_in_timed_step_star_bounds
           CadencePublicTimedParamsT
           (@timed_init_network CadencePublicTimedParamsT)
           net_before pre prior_decision Hprefix Hin_prior)
        as [_Hinitial_time Hprior_time].
      pose proof (timed_step_time Hstep) as [Hdecision_time _Hafter].
      subst prior_decision.
      exfalso.
      assert (Hcontra : tn_time net_before < tn_time net_before).
      {
        eapply Nat.lt_le_trans;
          eauto.
      }
      exact (Nat.lt_irrefl _ Hcontra).
    }
  Qed.

  Lemma cadence_public_prior_proposal_then_decision_enters_window
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    forall
        (v : Validator) (window : nat)
        (pairs : list (Validator * nat))
        (ev_decision : CadencePublicEventT),
      2 <= window ->
      node_is_honest v = true ->
      In ev_decision tr ->
      cadence_event_outputs
        v (COutputAcs (CAcsOutputDecided window pairs)) ev_decision ->
      (exists first_slot ev_proposal,
        In ev_proposal tr /\
        te_time ev_proposal < te_time ev_decision /\
        cadence_event_outputs
          v
          (COutputConductor
             (AcsCOutputAcsPropose window first_slot))
          ev_proposal) ->
      exists st_final,
        tn_state net v = CadenceHonestNodeState st_final /\
        window <=
          acs_current_window (cls_conductor st_final).
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv
      v window pairs ev_decision
      Hwindow_min Hhonest Hin_decision Hdecision_output
      Hprior.
    destruct Hprior as
      [first_slot
        [proposal_event
          [Hin_proposal [Hproposal_before Hproposal]]]].
    pose proof Hhonest as Hhonest_bool.
    destruct
      (cadence_initialized_event_acs_decision_feeds_conductor
         (tr:=tr) (net:=net) ev_decision v window pairs
         Hexec Hin_decision Hhonest_bool Hdecision_output)
      as
        (pre & post & net_before & net_after & st_before
         & now & outputs & st_after & sent & timers & conductor_outputs
         & Htr & Hprefix & Hstep & Hsuffix & Hstate_before
         & Hstate_after & Hnow & Hhandler & Hdecision_in_outputs & Hconductor
         & Houtput_source).
    assert
      (Htimer :
        @event_timer CadencePublicTimedParamsT
          v (CTimerAcsDecide window) ev_decision).
    {
      eapply
        (cadence_initialized_event_acs_decision_output_is_timer
           (tr:=tr) (net:=net) ev_decision v window pairs);
        eauto.
    }
    assert (Hstarted_before : In v (tn_started net_before)).
    {
      exact
        (@timed_step_timer_started_before
           CadencePublicTimedParamsT
           net_before net_after ev_decision v (CTimerAcsDecide window)
           Hstep Htimer).
    }
    assert
      (Hproposed :
        acs_conductor_member
          window
          (acs_proposed_windows (cls_conductor st_before)) = true).
    {
      assert (Hin_proposal_prefix : In proposal_event pre).
      {
        eapply cadence_event_strictly_before_split_in_prefix;
          eauto.
      }
      eapply cadence_timed_step_star_prior_proposal_recorded;
        eauto.
    }
    pose proof
      (cadence_initialized_network_proposal_frontier Hprefix)
      as Hnetwork_frontier.
    pose proof
      (Hnetwork_frontier
         v st_before Hhonest Hstarted_before Hstate_before)
      as Hfrontier.
    destruct Hfrontier as [Hfrontier [Hnext_ready _Hscheduled_nodup]].
    pose proof (Hfrontier window Hproposed) as Hwindow_bound.
    destruct
      (Nat.eq_dec
         window (S (acs_current_window (cls_conductor st_before))))
      as [Hnext | Hentered].
    {
      assert
        (Hproposed_next :
          acs_conductor_member
            (S (acs_current_window (cls_conductor st_before)))
            (acs_proposed_windows (cls_conductor st_before)) = true).
      {
        rewrite <- Hnext.
        exact Hproposed.
      }
      pose proof
        (@acs_conductor_ready_next_decision_enters_window
           Validator conductor_config now window pairs
           (cls_conductor st_before)
           (cls_conductor st_after) conductor_outputs
           Hnext (Hnext_ready Hproposed_next) Hconductor)
        as Hentered_after.
      assert (Hstarted_after : In v (tn_started net_after)).
      {
        eapply cadence_timed_step_event_outputs_started_after;
          eauto.
      }
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
           (net:=net_after) (net':=net) (tr:=post)
           (st:=st_after) v Hsuffix Hstate_after)
        as [st_final Hstate_final].
      pose proof
        (cadence_timed_step_star_current_window_monotone_for_started_node
           (net:=net_after) (net':=net) (tr:=post)
           v (st:=st_after) (st':=st_final)
           Hsuffix Hstarted_after Hstate_after Hstate_final)
        as Hmonotone.
      exists st_final.
      split.
      {
        exact Hstate_final.
      }
      {
        lia.
      }
    }
    assert
      (Hcurrent_entered :
        window <= acs_current_window (cls_conductor st_before)).
    {
      lia.
    }
    pose proof
      (cadence_initialized_network_entered_windows_have_pending
         Hprefix)
      as Hnetwork_pending.
    pose proof
      (Hnetwork_pending
         v st_before Hhonest Hstarted_before Hstate_before)
      as Hentered_pending.
    destruct
      (Hentered_pending window Hwindow_min Hcurrent_entered)
      as [prior_pairs Hprior_entry].
    destruct
      (acs_conductor_pending_entry_has_lookup
         window prior_pairs
         (acs_pending_decisions (cls_conductor st_before))
         Hprior_entry)
      as [lookup_pairs Hlookup].
    assert
      (Hinitial_state :
        tn_state (@timed_init_network CadencePublicTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      change
        (@cadence_initial_node_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT CadenceByzantineDataT
           node_is_honest cadence_public_byzantine_init v =
         CadenceHonestNodeState cadence_initial_local_state).
      unfold cadence_initial_node_state.
      rewrite Hhonest_bool.
      reflexivity.
    }
    destruct
      (cadence_timed_step_star_conductor_pending_lookup_source_for_node
         (net:=@timed_init_network CadencePublicTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=cadence_initial_local_state) (st':=st_before)
         (pairs:=lookup_pairs) v window
         Hprefix Hinitial_state Hstate_before Hlookup)
      as [Hinitial_lookup |
          [prior_decision [Hin_prior Hprior_output]]].
    {
      cbn
        [cadence_initial_local_state
         acs_conductor_init
         acs_conductor_lookup_decision]
        in Hinitial_lookup.
      discriminate.
    }
    assert (Hin_prior_full : In prior_decision tr).
    {
      rewrite Htr.
      apply in_app_iff.
      left.
      exact Hin_prior.
    }
    pose proof
      (cadence_public_liveness_acs_decisions_once Henv
         (v := v) prior_decision ev_decision window lookup_pairs pairs
         Hhonest Hin_prior_full Hin_decision
         Hprior_output Hdecision_output)
      as Hevents_equal.
    pose proof
      (@event_time_in_timed_step_star_bounds
         CadencePublicTimedParamsT
         (@timed_init_network CadencePublicTimedParamsT)
         net_before pre prior_decision Hprefix Hin_prior)
      as [_Hinitial_time Hprior_time].
    pose proof (timed_step_time Hstep) as [Hdecision_time _Hafter].
    subst prior_decision.
    exfalso.
    assert (Hcontra : tn_time net_before < tn_time net_before).
    {
      eapply Nat.lt_le_trans;
        eauto.
    }
    exact (Nat.lt_irrefl _ Hcontra).
  Qed.

  Lemma cadence_public_prior_proposal_then_decision_schedules_window
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    forall
        (v : Validator) (window : nat)
        (pairs : list (Validator * nat))
        (ev_decision : CadencePublicEventT),
      2 <= window ->
      node_is_honest v = true ->
      In ev_decision tr ->
      cadence_event_outputs
        v (COutputAcs (CAcsOutputDecided window pairs)) ev_decision ->
      (exists first_slot ev_proposal,
        In ev_proposal tr /\
        te_time ev_proposal < te_time ev_decision /\
        cadence_event_outputs
          v
          (COutputConductor
             (AcsCOutputAcsPropose window first_slot))
          ev_proposal) ->
      forall slot_no : nat,
        In slot_no
          (acs_conductor_window_slots
             conductor_config
             (acs_conductor_decision_first_slot
                conductor_config pairs)) ->
        exists ev_sched deadline,
          In ev_sched tr /\
          te_time ev_sched <= te_time ev_decision /\
          cadence_event_outputs
            v
            (COutputConductor
               (AcsCOutputScheduleOpen
                  (acs_slot_at conductor_config slot_no) deadline))
            ev_sched.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv
      v window pairs ev_decision
      Hwindow_min Hhonest Hin_decision Hdecision_output
      Hprior slot_no Hin_slot.
    destruct
      (cadence_public_prior_proposal_then_decision_schedules_window_exact
         (tr:=tr) (net:=net)
         Hexec Hsafety Henv
         (v:=v) (window:=window) pairs ev_decision
         Hwindow_min Hhonest Hin_decision Hdecision_output
         Hprior slot_no Hin_slot)
      as [ev_sched [deadline
        [Hin_sched [Hschedule_time [_Hdeadline Hschedule_output]]]]].
    exists ev_sched, deadline.
    repeat split; assumption.
  Qed.

  Lemma cadence_public_proposal_and_decision_schedule_selected_window_exact
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    forall
        (proposal_cutoff decision_cutoff : GlobalTime)
        (v : Validator) (window first_slot : nat)
        (pairs : list (Validator * nat)),
      2 <= window ->
      node_is_honest v = true ->
      cadence_acs_proposed_by_time
        tr proposal_cutoff v window first_slot ->
      cadence_acs_decision_output_by
        tr decision_cutoff v window pairs ->
      forall slot_no : nat,
        In slot_no
          (acs_conductor_window_slots
             conductor_config
             (acs_conductor_decision_first_slot
                conductor_config pairs)) ->
        exists ev_sched deadline,
          In ev_sched tr /\
          te_time ev_sched <= Nat.max proposal_cutoff decision_cutoff /\
          deadline =
            acs_conductor_schedule_time
              conductor_config
              (local_clock v (te_time ev_sched))
              slot_no /\
          cadence_event_outputs
            v
            (COutputConductor
               (AcsCOutputScheduleOpen
                  (acs_slot_at conductor_config slot_no) deadline))
            ev_sched.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv
      proposal_cutoff decision_cutoff
      v window first_slot pairs
      Hwindow_min Hhonest Hproposal Hdecision slot_no Hin_slot.
    destruct Hproposal as
      [ev_proposal
        [Hin_proposal [Hproposal_cutoff Hproposal_output]]].
    destruct Hdecision as
      [ev_decision
        [Hin_decision [Hdecision_cutoff Hdecision_output]]].
    destruct
      (Nat.lt_ge_cases
         (te_time ev_proposal) (te_time ev_decision))
      as [Hproposal_first | Hdecision_first].
    {
      destruct
        (cadence_public_prior_proposal_then_decision_schedules_window_exact
           (tr:=tr) (net:=net)
           Hexec Hsafety Henv
           (v:=v) (window:=window) pairs ev_decision
           Hwindow_min Hhonest Hin_decision Hdecision_output
           (ex_intro _ first_slot
              (ex_intro _ ev_proposal
                 (conj Hin_proposal
                    (conj Hproposal_first Hproposal_output))))
           slot_no Hin_slot)
        as [ev_sched [deadline
          [Hin_sched
            [Hschedule_time [Hdeadline Hschedule_output]]]]].
      exists ev_sched, deadline.
      repeat split; try assumption.
      eapply Nat.le_trans.
      {
        exact Hschedule_time.
      }
      eapply Nat.le_trans.
      {
        exact Hdecision_cutoff.
      }
      apply Nat.le_max_r.
    }
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadencePublicTimedParamsT
         (@timed_init_network CadencePublicTimedParamsT)
         net tr ev_proposal Hexec Hin_proposal)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    assert
      (Hinitial_state :
        tn_state (@timed_init_network CadencePublicTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      change
        (@cadence_initial_node_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT CadenceByzantineDataT
           node_is_honest cadence_public_byzantine_init v =
         CadenceHonestNodeState cadence_initial_local_state).
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadencePublicTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=cadence_initial_local_state) v
         Hprefix Hinitial_state)
      as [st_before Hstate_before].
    assert (Hevents_distinct : ev_decision <> ev_proposal).
    {
      intros Heq.
      subst ev_decision.
      eapply
        (cadence_timed_step_acs_decision_no_proposal_for_node
           (net:=net_before) (net':=net_after)
           (ev:=ev_proposal) v (st:=st_before)
           window pairs
           Hstep Hstate_before Hdecision_output first_slot).
      exact Hproposal_output.
    }
    assert (Hin_decision_prefix : In ev_decision pre).
    {
      eapply
        (@timed_step_star_bounded_distinct_event_in_prefix
           CadencePublicTimedParamsT
           (@timed_init_network CadencePublicTimedParamsT)
           net pre post ev_decision ev_proposal).
      {
        rewrite <- Htr.
        exact Hexec.
      }
      {
        rewrite <- Htr.
        exact Hin_decision.
      }
      {
        exact Hdecision_first.
      }
      {
        exact Hevents_distinct.
      }
    }
    assert
      (Hpending_entry :
        In (window, pairs)
          (acs_pending_decisions (cls_conductor st_before))).
    {
      eapply
        (cadence_initialized_prior_decision_pending_entry
           (tr:=pre) (net:=net_before)
           (v:=v) (st:=st_before)
           window pairs ev_decision).
      {
        exact Hprefix.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hin_decision_prefix.
      }
      {
        exact Hdecision_output.
      }
    }
    destruct
      (acs_conductor_pending_entry_has_lookup
         window pairs
         (acs_pending_decisions (cls_conductor st_before))
         Hpending_entry)
      as [lookup_pairs Hlookup].
    destruct
      (cadence_timed_step_star_conductor_pending_lookup_source_for_node
         (net:=@timed_init_network CadencePublicTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=cadence_initial_local_state) (st':=st_before)
         (pairs:=lookup_pairs) v window
         Hprefix Hinitial_state Hstate_before Hlookup)
      as [Hinitial_lookup |
          [lookup_decision [Hin_lookup Hlookup_output]]].
    {
      cbn
        [cadence_initial_local_state
         acs_conductor_init
         acs_conductor_lookup_decision]
        in Hinitial_lookup.
      discriminate.
    }
    assert
      (Hdecision_seen :
        cadence_public_acs_decision_seen tr window pairs).
    {
      exists v, ev_decision.
      repeat split; assumption.
    }
    assert
      (Hlookup_seen :
        cadence_public_acs_decision_seen tr window lookup_pairs).
    {
      exists v, lookup_decision.
      repeat split.
      {
        exact Hhonest.
      }
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_lookup.
      }
      {
        exact Hlookup_output.
      }
    }
    pose proof
      (cadence_public_acs_decision_seen_agree
         (cadence_public_liveness_conductor_safety_environment Henv)
         Hdecision_seen Hlookup_seen)
      as Hfirst_slot_agree.
    assert
      (Hin_lookup_slot :
        In slot_no
          (acs_conductor_window_slots
             conductor_config
             (acs_conductor_decision_first_slot
                conductor_config lookup_pairs))).
    {
      rewrite <- Hfirst_slot_agree.
      exact Hin_slot.
    }
    destruct
      (cadence_timed_step_proposal_schedules_pending_window_for_node_exact
         (net:=net_before) (net':=net_after)
         (ev:=ev_proposal)
         (st:=st_before) (pairs:=lookup_pairs)
         v window first_slot slot_no
         Hstep Hstate_before Hproposal_output
         Hlookup Hin_lookup_slot)
      as [schedule_now [deadline
        [Hdeadline [Hschedule_output Hschedule_source]]]].
    assert
      (Hschedule_now :
        schedule_now = local_clock v (te_time ev_proposal)).
    {
      destruct Hschedule_source as
        [Hlocal
        | [s [mb [cert Hcallback]]]].
      {
        exact Hlocal.
      }
      {
        eapply cadence_public_liveness_mvba_callback_clock;
          eauto.
      }
    }
    exists ev_proposal, deadline.
    repeat split; try assumption.
    {
      eapply Nat.le_trans.
      {
        exact Hproposal_cutoff.
      }
      apply Nat.le_max_l.
    }
    {
      rewrite Hdeadline, Hschedule_now.
      reflexivity.
    }
  Qed.

  Lemma cadence_public_proposal_and_decision_schedule_selected_window
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    forall
        (proposal_cutoff decision_cutoff : GlobalTime)
        (v : Validator) (window first_slot : nat)
        (pairs : list (Validator * nat)),
      2 <= window ->
      node_is_honest v = true ->
      cadence_acs_proposed_by_time
        tr proposal_cutoff v window first_slot ->
      cadence_acs_decision_output_by
        tr decision_cutoff v window pairs ->
      forall slot_no : nat,
        In slot_no
          (acs_conductor_window_slots
             conductor_config
             (acs_conductor_decision_first_slot
                conductor_config pairs)) ->
        exists ev_sched deadline,
          In ev_sched tr /\
          te_time ev_sched <= Nat.max proposal_cutoff decision_cutoff /\
          cadence_event_outputs
            v
            (COutputConductor
               (AcsCOutputScheduleOpen
                  (acs_slot_at conductor_config slot_no) deadline))
            ev_sched.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv
      proposal_cutoff decision_cutoff
      v window first_slot pairs
      Hwindow_min Hhonest Hproposal Hdecision slot_no Hin_slot.
    destruct
      (cadence_public_proposal_and_decision_schedule_selected_window_exact
         (tr:=tr) (net:=net)
         Hexec Hsafety Henv
         (proposal_cutoff:=proposal_cutoff)
         (decision_cutoff:=decision_cutoff)
         (v:=v) (window:=window) (first_slot:=first_slot)
         (pairs:=pairs)
         Hwindow_min Hhonest Hproposal Hdecision slot_no Hin_slot)
      as [ev_sched [deadline
        [Hin_sched
          [Hschedule_time [_Hdeadline Hschedule_output]]]]].
    exists ev_sched, deadline.
    repeat split; assumption.
  Qed.

  Lemma cadence_public_proposal_and_decision_reaches_selected_window
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    forall
        (proposal_cutoff decision_cutoff : GlobalTime)
        (v : Validator) (window first_slot : nat)
        (pairs : list (Validator * nat)),
      2 <= window ->
      node_is_honest v = true ->
      cadence_acs_proposed_by_time
        tr proposal_cutoff v window first_slot ->
      cadence_acs_decision_output_by
        tr decision_cutoff v window pairs ->
      exists st_final,
        tn_state net v = CadenceHonestNodeState st_final /\
        window <= acs_current_window (cls_conductor st_final).
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv
      proposal_cutoff decision_cutoff
      v window first_slot pairs
      Hwindow_min Hhonest Hproposal Hdecision.
    destruct Hproposal as
      [ev_proposal
        [Hin_proposal [_Hproposal_cutoff Hproposal_output]]].
    destruct Hdecision as
      [ev_decision
        [Hin_decision [_Hdecision_cutoff Hdecision_output]]].
    destruct
      (Nat.lt_ge_cases
         (te_time ev_proposal) (te_time ev_decision))
      as [Hproposal_first | Hdecision_first].
    {
      eapply
        (cadence_public_prior_proposal_then_decision_enters_window
           (tr:=tr) (net:=net)
           Hexec Hsafety Henv
           (v:=v) (window:=window) pairs ev_decision
           Hwindow_min Hhonest Hin_decision Hdecision_output).
      exists first_slot, ev_proposal.
      repeat split; assumption.
    }
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadencePublicTimedParamsT
         (@timed_init_network CadencePublicTimedParamsT)
         net tr ev_proposal Hexec Hin_proposal)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    assert
      (Hinitial_state :
        tn_state (@timed_init_network CadencePublicTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      change
        (@cadence_initial_node_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT CadenceByzantineDataT
           node_is_honest cadence_public_byzantine_init v =
         CadenceHonestNodeState cadence_initial_local_state).
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadencePublicTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=cadence_initial_local_state) v
         Hprefix Hinitial_state)
      as [st_before Hstate_before].
    assert (Hevents_distinct : ev_decision <> ev_proposal).
    {
      intros Heq.
      subst ev_decision.
      eapply
        (cadence_timed_step_acs_decision_no_proposal_for_node
           (net:=net_before) (net':=net_after)
           (ev:=ev_proposal) v (st:=st_before)
           window pairs
           Hstep Hstate_before Hdecision_output first_slot).
      exact Hproposal_output.
    }
    assert (Hin_decision_prefix : In ev_decision pre).
    {
      eapply
        (@timed_step_star_bounded_distinct_event_in_prefix
           CadencePublicTimedParamsT
           (@timed_init_network CadencePublicTimedParamsT)
           net pre post ev_decision ev_proposal).
      {
        rewrite <- Htr.
        exact Hexec.
      }
      {
        rewrite <- Htr.
        exact Hin_decision.
      }
      {
        exact Hdecision_first.
      }
      {
        exact Hevents_distinct.
      }
    }
    assert
      (Hpending_entry :
        In (window, pairs)
          (acs_pending_decisions (cls_conductor st_before))).
    {
      eapply
        (cadence_initialized_prior_decision_pending_entry
           (tr:=pre) (net:=net_before)
           (v:=v) (st:=st_before)
           window pairs ev_decision).
      {
        exact Hprefix.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hin_decision_prefix.
      }
      {
        exact Hdecision_output.
      }
    }
    destruct
      (acs_conductor_pending_entry_has_lookup
         window pairs
         (acs_pending_decisions (cls_conductor st_before))
         Hpending_entry)
      as [lookup_pairs Hlookup].
    destruct
      (cadence_timed_step_preserves_honest_state_shape_for_node
         (net:=net_before) (net':=net_after)
         (ev:=ev_proposal) (st:=st_before)
         v Hstep Hstate_before)
      as [st_after Hstate_after].
    pose proof
      (cadence_timed_step_proposal_enters_pending_window_for_node
         (net:=net_before) (net':=net_after)
         (ev:=ev_proposal)
         v (st:=st_before) (st':=st_after)
         window first_slot (pairs:=lookup_pairs)
         Hstep Hstate_before Hstate_after
         Hproposal_output Hlookup)
      as Hentered_after.
    assert (Hstarted_after : In v (tn_started net_after)).
    {
      eapply cadence_timed_step_event_outputs_started_after;
        eauto.
    }
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=net_after) (net':=net) (tr:=post)
         (st:=st_after) v Hsuffix Hstate_after)
      as [st_final Hstate_final].
    pose proof
      (cadence_timed_step_star_current_window_monotone_for_started_node
         (net:=net_after) (net':=net) (tr:=post)
         v (st:=st_after) (st':=st_final)
         Hsuffix Hstarted_after Hstate_after Hstate_final)
      as Hmonotone.
    exists st_final.
    split.
    {
      exact Hstate_final.
    }
    {
      lia.
    }
  Qed.

  Lemma cadence_public_initial_acs_decision_schedules_selected_window_exact
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    GST +
      acs_conductor_window_size conductor_config * slot_period +
      acs_decision_delay <=
      tn_time net ->
    forall (v : Validator) (pairs : list (Validator * nat)),
      node_is_honest v = true ->
      cadence_acs_decision_output_by
        tr
        (GST +
          acs_conductor_window_size conductor_config * slot_period +
          acs_decision_delay)
        v 2 pairs ->
      forall slot_no : nat,
        In slot_no
          (acs_conductor_window_slots
             conductor_config
             (acs_conductor_decision_first_slot
                conductor_config pairs)) ->
        exists ev_sched deadline,
          In ev_sched tr /\
          te_time ev_sched <=
            GST +
              acs_conductor_window_size conductor_config * slot_period +
              acs_decision_delay /\
          deadline =
            acs_conductor_schedule_time
              conductor_config
              (local_clock v (te_time ev_sched))
              slot_no /\
          cadence_event_outputs
            v
            (COutputConductor
               (AcsCOutputScheduleOpen
                  (acs_slot_at conductor_config slot_no) deadline))
            ev_sched.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hhorizon
      v pairs Hhonest Hdecision slot_no Hin_slot.
    assert
      (Hall :
        cadence_acs_all_honest_proposed_by_time
          tr
          (GST +
            acs_conductor_window_size conductor_config * slot_period)
          2).
    {
      eapply
        cadence_public_initial_window_all_honest_propose_before_recovery;
        eauto.
      lia.
    }
    destruct (Hall v Hhonest)
      as [first_slot [_Hpositive Hproposal]].
    destruct
      (cadence_public_proposal_and_decision_schedule_selected_window_exact
         (tr:=tr) (net:=net)
         Hexec Hsafety Henv
         (proposal_cutoff:=
            GST +
              acs_conductor_window_size conductor_config * slot_period)
         (decision_cutoff:=
            GST +
              acs_conductor_window_size conductor_config * slot_period +
              acs_decision_delay)
         (v:=v) (window:=2) (first_slot:=first_slot)
         (pairs:=pairs)
         (ltac:(lia)) Hhonest Hproposal Hdecision
         slot_no Hin_slot)
      as [ev_sched [deadline
        [Hin_sched
          [Hschedule_time [Hdeadline Hschedule_output]]]]].
    exists ev_sched, deadline.
    repeat split; try assumption.
    rewrite Nat.max_r in Hschedule_time by lia.
    exact Hschedule_time.
  Qed.

  (**
    A common ACS decision opens every slot in its selected window at every
    honest validator.  ACS may return different list orders to different
    validators; permutation invariance of the concrete median identifies the
    same selected window before the executable schedule/timer argument runs.
  *)
  Lemma cadence_public_selected_window_all_honest_opened
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (window : nat) (pairs : list (Validator * nat))
      (slot_no : nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    2 <= window ->
    cadence_acs_all_honest_proposed_by_time
      tr proposal_cutoff window ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff window pairs ->
    In slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    Nat.max
      (Nat.max proposal_cutoff decision_cutoff)
      (slot_start network_delta
         (acs_slot_at conductor_config slot_no)) +
      conductor_open_lag <= tn_time net ->
    forall v,
      node_is_honest v = true ->
      cadence_slot_opened_by_time
        tr
        (Nat.max
           (Nat.max proposal_cutoff decision_cutoff)
           (slot_start network_delta
              (acs_slot_at conductor_config slot_no)) +
         conductor_open_lag)
        v (acs_slot_at conductor_config slot_no).
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hwindow Hproposals Hcommon
      Hin_slot Hhorizon v Hhonest.
    destruct Hcommon as [Hvalid [Hall _Hagreement]].
    pose proof
      (cadence_acs_valid_decision_median_positive Hvalid)
      as Hmedian_positive.
    assert (Hslot_positive : 0 < slot_no).
    {
      eapply acs_conductor_window_slots_positive;
        eauto.
    }
    destruct (Hproposals v Hhonest)
      as [first_slot [_Hfirst_positive Hproposal]].
    destruct (Hall v Hhonest)
      as [pairs_v [Hdecision Hpermutation]].
    assert
      (Hfirst_slot :
        acs_conductor_decision_first_slot conductor_config pairs_v =
        acs_conductor_decision_first_slot conductor_config pairs).
    {
      unfold acs_conductor_decision_first_slot.
      apply acs_median_slot_number_permutation.
      apply Permutation.Permutation_map.
      exact Hpermutation.
    }
    assert
      (Hin_slot_v :
        In slot_no
          (acs_conductor_window_slots
             conductor_config
             (acs_conductor_decision_first_slot
                conductor_config pairs_v))).
    {
      rewrite Hfirst_slot.
      exact Hin_slot.
    }
    destruct
      (cadence_public_proposal_and_decision_schedule_selected_window_exact
         (tr:=tr) (net:=net)
         Hexec Hsafety Henv
         (proposal_cutoff:=proposal_cutoff)
         (decision_cutoff:=decision_cutoff)
         (v:=v) (window:=window) (first_slot:=first_slot)
         (pairs:=pairs_v)
         Hwindow Hhonest Hproposal Hdecision slot_no Hin_slot_v)
      as [ev_sched [deadline
        [Hin_sched
          [Hschedule_time [Hdeadline Hschedule_output]]]]].
    eapply
      (cadence_public_exact_scheduled_slot_opened_by_time
         (tr:=tr) (net:=net)
         (schedule_cutoff:=Nat.max proposal_cutoff decision_cutoff)
         (v:=v) (slot_no:=slot_no)
         (deadline:=deadline) ev_sched);
      eauto.
  Qed.

  (**
    Every slot selected by a common ACS decision completes at every honest
    validator.  The proof composes the preceding executable opening theorem
    with the existing one-shot Chorus projection theorem.
  *)
  Lemma cadence_public_selected_window_all_honest_completed
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (window : nat) (pairs : list (Validator * nat))
      (slot_no : nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    2 <= window ->
    cadence_acs_all_honest_proposed_by_time
      tr proposal_cutoff window ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff window pairs ->
    In slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    cadence_public_one_shot_completion_deadline
      GST timer_lag mvba_latency
      (Nat.max
         (Nat.max proposal_cutoff decision_cutoff)
         (slot_start network_delta
            (acs_slot_at conductor_config slot_no)) +
       conductor_open_lag)
      (acs_slot_at conductor_config slot_no) <=
      tn_time net ->
    forall v,
      node_is_honest v = true ->
      cadence_slot_completed_by_time
        tr
        (cadence_public_one_shot_completion_deadline
           GST timer_lag mvba_latency
           (Nat.max
              (Nat.max proposal_cutoff decision_cutoff)
              (slot_start network_delta
                 (acs_slot_at conductor_config slot_no)) +
            conductor_open_lag)
           (acs_slot_at conductor_config slot_no))
        v slot_no.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hwindow Hproposals Hcommon
      Hin_slot Hhorizon v Hhonest.
    pose proof Hcommon as Hcommon_open.
    destruct Hcommon as [Hvalid _].
    pose proof
      (cadence_acs_valid_decision_median_positive Hvalid)
      as Hmedian_positive.
    assert (Hslot_positive : 0 < slot_no).
    {
      eapply acs_conductor_window_slots_positive;
        eauto.
    }
    assert
      (Hscheduled :
        cadence_slot_in_schedule
          conductor_config (acs_slot_at conductor_config slot_no)).
    {
      unfold cadence_slot_in_schedule, slot_in_schedule.
      split.
      {
        exact Hslot_positive.
      }
      {
        reflexivity.
      }
    }
    eapply cadence_public_source_slot_completed_from_opening_by_cutoff;
      eauto.
    intros honest_v Hhonest_v.
    eapply cadence_public_selected_window_all_honest_opened;
      eauto.
    eapply Nat.le_trans.
    {
      apply cadence_public_open_cutoff_before_one_shot_completion.
    }
    exact Hhorizon.
  Qed.

  Lemma cadence_public_initial_acs_decision_schedules_selected_window
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    GST +
      acs_conductor_window_size conductor_config * slot_period +
      acs_decision_delay <=
      tn_time net ->
    forall (v : Validator) (pairs : list (Validator * nat)),
      node_is_honest v = true ->
      cadence_acs_decision_output_by
        tr
        (GST +
          acs_conductor_window_size conductor_config * slot_period +
          acs_decision_delay)
        v 2 pairs ->
      forall slot_no : nat,
        In slot_no
          (acs_conductor_window_slots
             conductor_config
             (acs_conductor_decision_first_slot
                conductor_config pairs)) ->
        exists ev_sched deadline,
          In ev_sched tr /\
          te_time ev_sched <=
            GST +
              acs_conductor_window_size conductor_config * slot_period +
              acs_decision_delay /\
          cadence_event_outputs
            v
            (COutputConductor
               (AcsCOutputScheduleOpen
                  (acs_slot_at conductor_config slot_no) deadline))
            ev_sched.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hhorizon
      v pairs Hhonest Hdecision slot_no Hin_slot.
    destruct
      (cadence_public_initial_acs_decision_schedules_selected_window_exact
         (tr:=tr) (net:=net)
         Hexec Hsafety Henv Hhorizon
         (v:=v) (pairs:=pairs) Hhonest Hdecision slot_no Hin_slot)
      as [ev_sched [deadline
        [Hin_sched
          [Hschedule_time [_Hdeadline Hschedule_output]]]]].
    exists ev_sched, deadline.
    repeat split; assumption.
  Qed.

  Lemma cadence_public_schedule_only_outputs_no_acs_decide_timer
      (outputs : list (@AcsConductorOutput Validator))
      (deadline : LocalTime) (window : nat) :
    ~ In
        (ScheduleTimerAt deadline (CTimerAcsDecide window))
        (snd
           (@cadence_route_conductor_schedule_outputs
              Validator Payload Root Sig outputs)).
  Proof.
    induction outputs as [|output rest IH].
    {
      simpl.
      tauto.
    }
    destruct output as
      [scheduled_slot scheduled_not_before
      | proposed_window proposed_first_slot].
    {
      cbn [cadence_route_conductor_schedule_outputs
           cadence_route_schedule_open].
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig rest)
        as [rest_outputs rest_timers].
      simpl.
      intros [Heq | Hin].
      {
        discriminate Heq.
      }
      {
        apply IH.
        exact Hin.
      }
    }
    {
      cbn [cadence_route_conductor_schedule_outputs
           cadence_route_schedule_open].
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig rest)
        as [rest_outputs rest_timers].
      simpl.
      exact IH.
    }
  Qed.

  Lemma cadence_public_feed_acs_decisions_no_acs_decide_timer
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list CadenceOutputT)
      (timers : list (timer_command
        (@CadenceTimer Validator)))
      (deadline : LocalTime) (window : nat) :
    @cadence_feed_acs_decisions
      Validator Payload Root Sig
      conductor_config now acs_outputs conductor =
      (outputs, conductor', timers) ->
    ~ In (ScheduleTimerAt deadline (CTimerAcsDecide window)) timers.
  Proof.
    revert conductor conductor' outputs timers.
    induction acs_outputs as [|acs_output rest IH];
      intros conductor conductor' outputs timers Hfeed.
    {
      simpl in Hfeed.
      inversion Hfeed; subst.
      tauto.
    }
    destruct acs_output as [decision_window pairs].
    cbn [cadence_feed_acs_decisions] in Hfeed.
    destruct
      (acs_conductor_handle_input
         conductor_config
         (AcsCInputAcsDecided decision_window pairs now)
         conductor)
      as [conductor_outputs conductor1] eqn:Hconductor.
    destruct
      (@cadence_route_conductor_schedule_outputs
         Validator Payload Root Sig conductor_outputs)
      as [scheduled_outputs scheduled_timers] eqn:Hschedules.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now rest conductor1)
      as [[rest_outputs conductor2] rest_timers] eqn:Hrest.
    inversion Hfeed; subst conductor' outputs timers; clear Hfeed.
    intros Hin.
    apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    {
      eapply cadence_public_schedule_only_outputs_no_acs_decide_timer.
      rewrite Hschedules.
      exact Hin.
    }
    {
      eapply IH.
      {
        exact Hrest.
      }
      {
        exact Hin.
      }
    }
  Qed.

  (**
    An ACS-decision timer can only be created by routing a concrete Conductor
    proposal.  The same routing result exposes that proposal as an external
    Conductor output; neither decision replay nor slot-opening routing can
    manufacture such a timer.
  *)
  Lemma cadence_public_routed_acs_decide_timer_source
      (me : Validator) (now : LocalTime)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (routed : @CadenceRoutingState
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert)
      (deadline : LocalTime) (window : nat) :
    @cadence_route_conductor_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _
      validators conductor_config acs_decision_delay me now
      conductor_outputs conductor acs = routed ->
    In (ScheduleTimerAt deadline (CTimerAcsDecide window))
      (cr_timer_commands routed) ->
    exists first_slot,
      deadline = now + acs_decision_delay /\
      In
        (COutputConductor
           (AcsCOutputAcsPropose window first_slot))
        (cr_outputs routed).
  Proof.
    revert conductor acs routed.
    induction conductor_outputs as [|output rest IH];
      intros conductor acs routed Hroute Hin.
    {
      simpl in Hroute.
      subst routed.
      simpl in Hin.
      contradiction.
    }
    destruct output as
      [scheduled_slot scheduled_not_before
      | proposed_window proposed_first_slot].
    {
      cbn [cadence_route_conductor_outputs] in Hroute.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest conductor acs)
        as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        discriminate Heq.
      }
      destruct
        (IH conductor acs routed_rest (eq_sym Hrouted_rest) Hin)
        as [first_slot [Hdeadline Hproposal]].
      exists first_slot.
      split.
      {
        exact Hdeadline.
      }
      {
        simpl.
        right.
        exact Hproposal.
      }
    }
    {
      cbn [cadence_route_conductor_outputs] in Hroute.
      destruct
        (cadence_acs_handle_input
           validators me
           (CAcsInputPropose proposed_window proposed_first_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig
           conductor_config now acs_outputs conductor)
        as [[decision_outputs conductor'] decision_timers]
        eqn:Hdecisions.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest conductor' acs')
        as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        inversion Heq; subst deadline proposed_window.
        exists proposed_first_slot.
        split.
        {
          reflexivity.
        }
        {
          simpl.
          left.
          reflexivity.
        }
      }
      apply in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        exfalso.
        eapply cadence_public_feed_acs_decisions_no_acs_decide_timer.
        {
          exact Hdecisions.
        }
        {
          exact Hin.
        }
      }
      destruct
        (IH conductor' acs' routed_rest (eq_sym Hrouted_rest) Hin)
        as [first_slot [Hdeadline Hproposal]].
      exists first_slot.
      split.
      {
        exact Hdeadline.
      }
      {
        simpl.
        right.
        apply in_or_app.
        right.
        exact Hproposal.
      }
    }
  Qed.

  Definition cadence_public_acs_decide_timer_output_source
      (outputs : list CadenceOutputT)
      (timers : list (timer_command (@CadenceTimer Validator))) : Prop :=
    forall deadline window,
      In (ScheduleTimerAt deadline (CTimerAcsDecide window)) timers ->
      exists first_slot,
        In
          (COutputConductor
             (AcsCOutputAcsPropose window first_slot))
          outputs.

  Lemma cadence_public_feed_chorus_completions_acs_timer_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    cadence_public_acs_decide_timer_output_source
      (cr_outputs
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert _
            validators conductor_config acs_decision_delay me now
            mcp_outputs conductor acs))
      (cr_timer_commands
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert _
            validators conductor_config acs_decision_delay me now
            mcp_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs deadline window Hin.
    {
      simpl in Hin.
      contradiction.
    }
    destruct mcp_output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions] in Hin |- *;
      try (eapply IH; exact Hin).
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    cbn [acs_conductor_handle_input] in Hin |- *.
    rewrite Hcompletion in Hin |- *.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         conductor_outputs conductor_after acs)
      as routed_conductor eqn:Hrouted.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         rest
         (cr_conductor routed_conductor)
         (cr_acs routed_conductor))
      as routed_rest eqn:Hrest.
    apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    {
      destruct
        (cadence_public_routed_acs_decide_timer_source
           me now conductor_outputs conductor_after acs
           (routed:=routed_conductor)
           deadline window
           (eq_sym Hrouted) Hin)
        as [first_slot [_Hdeadline Hproposal]].
      exists first_slot.
      apply in_or_app.
      left.
      exact Hproposal.
    }
    {
      destruct
        (IH
           (cr_conductor routed_conductor)
           (cr_acs routed_conductor)
           deadline window)
        as [first_slot Hproposal].
      {
        rewrite <- Hrest.
        exact Hin.
      }
      exists first_slot.
      apply in_or_app.
      right.
      rewrite <- Hrest in Hproposal.
      exact Hproposal.
    }
  Qed.

  Lemma cadence_public_finish_chorus_step_acs_timer_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (chorus : @McpLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator))) :
    @cadence_finish_chorus_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    cadence_public_acs_decide_timer_output_source outputs timers.
  Proof.
    intros Hfinish deadline window Hin.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    destruct
      (cadence_public_feed_chorus_completions_acs_timer_source
         me now mcp_outputs conductor acs deadline window)
      as [first_slot Hproposal].
    {
      rewrite <- Hrouted.
      exact Hin.
    }
    exists first_slot.
    apply in_or_app.
    right.
    rewrite <- Hrouted in Hproposal.
    exact Hproposal.
  Qed.

  Lemma cadence_public_finish_acs_step_no_acs_decide_timer
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : @McpLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (timers : list (timer_command (@CadenceTimer Validator)))
      (deadline : LocalTime) (window : nat) :
    @cadence_finish_acs_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    ~ In (ScheduleTimerAt deadline (CTimerAcsDecide window)) timers.
  Proof.
    intros Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers]
      eqn:Hdecisions.
    inversion Hfinish; subst outputs st' timers; clear Hfinish.
    eapply cadence_public_feed_acs_decisions_no_acs_decide_timer.
    exact Hdecisions.
  Qed.

  Lemma cadence_public_wrapped_mcp_timers_no_acs_decide
      (mcp_timers : list (timer_command (@McpTimer Validator)))
      (deadline : LocalTime) (window : nat) :
    ~ In
        (ScheduleTimerAt deadline (CTimerAcsDecide window))
        (@wrap_mcp_timer_commands Validator mcp_timers).
  Proof.
    intros Hin.
    apply in_map_iff in Hin.
    destruct Hin as [command [Heq _Hin]].
    destruct command as [inner_deadline inner_timer].
    discriminate Heq.
  Qed.

  Lemma cadence_public_honest_net_handler_full_acs_timer_source
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (st' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator))) :
    @cadence_honest_net_handler_full
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st =
      (outputs, st', sent, timers) ->
    cadence_public_acs_decide_timer_output_source outputs timers.
  Proof.
    intros Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler_full in Hhandler.
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 state0] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply cadence_public_finish_chorus_step_acs_timer_source.
      exact Hfinish.
    }
    {
      destruct
        (@cadence_acs_handle_message
           Validator _ validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (@cadence_finish_acs_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[outputs0 state0] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      intros deadline window Hin.
      exfalso.
      eapply cadence_public_finish_acs_step_no_acs_decide_timer.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_public_honest_input_handler_full_acs_timer_source
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (st' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator))) :
    @cadence_honest_input_handler_full
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _ _ _
      validators recover_proposals
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate cadence_valid_mvba_input
      valid_mvba_certificate conductor_config acs_decision_delay
      me inp st =
      (outputs, st', sent, timers) ->
    cadence_public_acs_decide_timer_output_source outputs timers.
  Proof.
    intros Hhandler.
    destruct inp as [proposal | now s mb cert];
      unfold cadence_honest_input_handler_full in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate cadence_valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      intros deadline window Hin.
      contradiction.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate cadence_valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 state0] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply cadence_public_finish_chorus_step_acs_timer_source.
      exact Hfinish.
    }
  Qed.

  Lemma cadence_public_honest_startup_handler_acs_timer_source
      (me : Validator)
      (st : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (st' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator))) :
    @cadence_honest_startup_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_public_acs_decide_timer_output_source outputs timers.
  Proof.
    intros Hhandler deadline window Hin.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'] eqn:Hstartup.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
    destruct
      (cadence_public_routed_acs_decide_timer_source
         me 0 conductor_outputs conductor' (cls_acs st)
         (routed:=
           {|
             cr_outputs := routed_outputs;
             cr_conductor := routed_conductor;
             cr_acs := routed_acs;
             cr_sent := routed_sent;
             cr_timer_commands := routed_timers;
           |})
         deadline window (eq_sym Hrouted) Hin)
      as [first_slot [_Hdeadline Hproposal]].
    exists first_slot.
    exact Hproposal.
  Qed.

  Lemma cadence_public_honest_timer_handler_acs_timer_source
      (now : LocalTime) (me : Validator)
      (tm : @CadenceTimer Validator)
      (st : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (outputs : list CadenceOutputT)
      (st' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator))) :
    @cadence_honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _ _ _
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st =
      (outputs, st', sent, timers) ->
    cadence_public_acs_decide_timer_output_source outputs timers.
  Proof.
    intros Hhandler.
    destruct tm as [chorus_timer | open_slot | decision_window].
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timers] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 state0] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      intros deadline window Hin.
      apply in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        exfalso.
        eapply cadence_public_wrapped_mcp_timers_no_acs_decide.
        exact Hin.
      }
      {
        eapply cadence_public_finish_chorus_step_acs_timer_source;
          eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate conductor_config
           me (slot_number open_slot)
           (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timers] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 state0] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      intros deadline window Hin.
      apply in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        exfalso.
        eapply cadence_public_wrapped_mcp_timers_no_acs_decide.
        exact Hin.
      }
      {
        eapply cadence_public_finish_chorus_step_acs_timer_source;
          eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (@cadence_acs_handle_decide_timer
           Validator validators decision_window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (@cadence_finish_acs_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[outputs0 state0] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      intros deadline window Hin.
      exfalso.
      eapply cadence_public_finish_acs_step_no_acs_decide_timer.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_public_timed_step_honest_acs_timer_source
      (net net' : CadencePublicNetworkT)
      (ev : CadencePublicEventT)
      (v : Validator)
      (st : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (deadline : LocalTime) (window : nat) :
    @timed_step CadencePublicTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_schedules_timer CadencePublicTimedParamsT
      v deadline (CTimerAcsDecide window) ev ->
    exists first_slot,
      @event_outputs CadencePublicTimedParamsT
        v
        (COutputConductor
           (AcsCOutputAcsPropose window first_slot))
        ev.
  Proof.
    intros Hstep Hstate Hscheduled.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline
        Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      cbn
        [net_handlers input_handlers input_timer_commands startup_handler
         handle_timer local_time environment_local_time
         timed_protocol_params timed_environment_params
         CadencePublicTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *;
      autorewrite with timed_network_state in *;
      simpl in Hscheduled.
    {
      match type of Hscheduled with
      | context[match ?computed_commands with [] => _ | _ :: _ => _ end] =>
          destruct computed_commands as [| timer_command0 timer_commands0]
            eqn:Hnet_timer_commands
      end.
      {
        destruct Hscheduled as [commands [Hcommands _]].
        unfold event_timer_commands in Hcommands.
        simpl in Hcommands.
        contradiction.
      }
      destruct Hscheduled as [commands [[Hdst Hcommands] Hin]].
      subst v commands.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      cbn in Hnet_timer_commands.
      unfold
        cadence_honest_net_handler,
        cadence_net_timer_commands,
        cadence_honest_net_timer_commands
        in Hhandler, Hnet_timer_commands.
      rewrite Hstate in Hnet_timer_commands.
      cbn in Hnet_timer_commands.
      remember
        (@cadence_honest_net_handler_full
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _ _ _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           conductor_config acs_decision_delay
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st)
        as full_result eqn:Hfull_result.
      destruct full_result as [[[outputs_h state_h] sent_h] timers_h].
      cbn in Hhandler, Hnet_timer_commands.
      subst timers_h.
      inversion Hhandler; subst outputs d sent; clear Hhandler.
      destruct
        (cadence_public_honest_net_handler_full_acs_timer_source
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st
           (outputs:=outputs_h) (st':=state_h) (sent:=sent_h)
           (timers:=timer_command0 :: timer_commands0)
           (eq_sym Hfull_result)
           deadline window Hin)
        as [first_slot Hproposal].
      exists first_slot.
      simpl.
      split.
      {
        reflexivity.
      }
      {
        exact Hproposal.
      }
    }
    {
      destruct Hscheduled as [commands [[Heq Hcommands] Hin]].
      subst h.
      rewrite <- Hcommands in Hin.
      simpl in Hin.
      contradiction.
    }
    {
      destruct Hscheduled as [commands [[Heq Hcommands] Hin]].
      subst h commands.
      rewrite Hstate in Htimer_commands, Hhandler.
      change
        (@cadence_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert CadenceByzantineDataT _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate cadence_valid_mvba_input
           valid_mvba_certificate conductor_config acs_decision_delay
           cadence_public_byzantine_input_handler
           v inp (CadenceHonestNodeState st) = (outputs, d, sent))
        in Hhandler.
      change
        (@cadence_input_timer_commands
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert CadenceByzantineDataT _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate cadence_valid_mvba_input
           valid_mvba_certificate conductor_config acs_decision_delay
           v inp (CadenceHonestNodeState st) = timer_commands)
        in Htimer_commands.
      destruct inp as [proposal | now decided_slot mb cert].
      {
        cbn
          [input_handlers input_timer_commands timed_protocol_params
           CadencePublicTimedParamsT CadenceTimedProtocolParams
           cadence_input_handler cadence_input_timer_commands
           cadence_honest_input_handler
           cadence_honest_input_timer_commands
           cadence_honest_input_handler_full]
          in Hhandler, Hin.
        destruct
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCertT MvbaCert _ _ _
             validators recover_proposals
             cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries
             cadence_valid_fast_commit_certificate cadence_valid_mvba_input
             valid_mvba_certificate v
             (MInputProposal proposal) (cls_chorus st))
          as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
        unfold
          cadence_input_timer_commands,
          cadence_honest_input_timer_commands,
          cadence_honest_input_handler_full
          in Htimer_commands.
        rewrite Hmcp in Htimer_commands.
        cbn in Htimer_commands.
        subst timer_commands.
        cbn in Hhandler.
        inversion Hhandler; subst outputs d sent; clear Hhandler.
        contradiction.
      }
      {
        cbn
          [input_handlers input_timer_commands timed_protocol_params
           CadencePublicTimedParamsT CadenceTimedProtocolParams
           cadence_input_handler cadence_input_timer_commands
           cadence_honest_input_handler
           cadence_honest_input_timer_commands
           cadence_honest_input_handler_full]
          in Hhandler, Hin.
        destruct
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCertT MvbaCert _ _ _
             validators recover_proposals
             cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries
             cadence_valid_fast_commit_certificate cadence_valid_mvba_input
             valid_mvba_certificate v
             (MInputMvbaDecision decided_slot mb cert) (cls_chorus st))
          as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
        destruct
          (@cadence_finish_chorus_step
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCertT MvbaCert _
             validators conductor_config acs_decision_delay v now
             mcp_outputs chorus'
             (cls_conductor st) (cls_acs st))
          as [[[outputs_h state_h] routed_sent] routed_timers]
          eqn:Hfinish.
        unfold
          cadence_input_timer_commands,
          cadence_honest_input_timer_commands,
          cadence_honest_input_handler_full
          in Htimer_commands.
        rewrite Hmcp, Hfinish in Htimer_commands.
        cbn in Htimer_commands.
        subst timer_commands.
        cbn in Hhandler.
        inversion Hhandler; subst outputs d sent; clear Hhandler.
        destruct
          (cadence_public_finish_chorus_step_acs_timer_source
             (me:=v) (now:=now) (mcp_outputs:=mcp_outputs)
             (chorus:=chorus') (conductor:=cls_conductor st)
             (acs:=cls_acs st)
             (outputs:=outputs_h) (st':=state_h)
             (sent:=routed_sent) (timers:=routed_timers)
             Hfinish deadline window Hin)
          as [first_slot Hproposal].
        exists first_slot.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          exact Hproposal.
        }
      }
    }
    {
      destruct Hscheduled as [commands [[Heq Hcommands] Hin]].
      subst h commands.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@cadence_honest_startup_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay v st)
        as [[[outputs_h state_h] sent_h] timers_h]
        eqn:Hstartup.
      inversion Hhandler; subst outputs d sent timer_commands; clear Hhandler.
      pose proof Hstartup as Hstartup_projection.
      cbn [cadence_honest_startup_handler] in Hstartup_projection.
      inversion Hstartup_projection; subst; clear Hstartup_projection.
      destruct
        (cadence_public_honest_startup_handler_acs_timer_source
           (me:=v) (st:=st)
           Hstartup
           deadline window Hin)
        as [first_slot Hproposal].
      exists first_slot.
      simpl.
      split.
      {
        reflexivity.
      }
      {
        exact Hproposal.
      }
    }
    {
      destruct Hscheduled as [commands [[Howner Hcommands] Hin]].
      subst commands v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@cadence_honest_timer_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           cadence_valid_fast_metablock
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input cadence_try_fallback_metablock
           conductor_config acs_decision_delay
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st)
        as [[[outputs_h state_h] sent_h] timers_h]
        eqn:Hhonest.
      inversion Hhandler; subst outputs d sent timer_commands; clear Hhandler.
      destruct
        (cadence_public_honest_timer_handler_acs_timer_source
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st
           (outputs:=outputs_h) (st':=state_h) (sent:=sent_h)
           (timers:=timers_h) Hhonest
           deadline window Hin)
        as [first_slot Hproposal].
      exists first_slot.
      simpl.
      split.
      {
        reflexivity.
      }
      {
        exact Hproposal.
      }
    }
    {
      destruct Hscheduled as [commands [Hcommands _]].
      unfold event_timer_commands in Hcommands.
      simpl in Hcommands.
      contradiction.
    }
    {
      destruct Hscheduled as [commands [Hcommands _]].
      unfold event_timer_commands in Hcommands.
      simpl in Hcommands.
      contradiction.
    }
  Qed.

  Lemma cadence_public_acs_decision_has_prior_local_proposal
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (ev_decision : CadencePublicEventT)
      (v : Validator) (window : nat)
      (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    node_is_honest v = true ->
    In ev_decision tr ->
    @event_outputs CadencePublicTimedParamsT
      v
      (COutputAcs (CAcsOutputDecided window pairs))
      ev_decision ->
    exists first_slot ev_proposal,
      In ev_proposal tr /\
      te_time ev_proposal < te_time ev_decision /\
      @event_outputs CadencePublicTimedParamsT
        v
        (COutputConductor
           (AcsCOutputAcsPropose window first_slot))
        ev_proposal.
  Proof.
    intros Hexec Hhonest Hin_decision Hdecision.
    pose proof
      (cadence_initialized_event_acs_decision_output_is_timer
         (tr:=tr) (net:=net) ev_decision v window pairs
         Hexec Hin_decision Hhonest Hdecision)
      as Htimer.
    destruct
      (@initialized_timer_event_scheduled_before
         CadencePublicTimedParamsT
         tr net ev_decision v (CTimerAcsDecide window)
         Hexec Hin_decision Htimer)
      as [deadline [ev_proposal
        [Hin_proposal [Hscheduled Hbefore]]]].
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) ev_proposal v
         Hexec Hin_proposal Hhonest)
      as [pre [post [net_before [net_after [st_before
        [_Htrace [_Hprefix [Hstep [_Hsuffix Hstate_before]]]]]]]]].
    destruct
      (cadence_public_timed_step_honest_acs_timer_source
         (net:=net_before) (net':=net_after) (ev:=ev_proposal)
         (v:=v) (st:=st_before) (deadline:=deadline) (window:=window)
         Hstep Hstate_before Hscheduled)
      as [first_slot Hproposal].
    exists first_slot, ev_proposal.
    repeat split.
    {
      exact Hin_proposal.
    }
    {
      exact Hbefore.
    }
    {
      exact Hproposal.
    }
  Qed.

  (**
    Reaching a Conductor window is executable evidence that the same node
    previously proposed to that window's ACS instance.  The proof obtains the
    decision that caused the window entry from the concrete Conductor history,
    then follows the one-shot ACS decision timer back to the proposal event
    that scheduled it.
  *)
  Lemma cadence_public_entered_window_has_prior_local_proposal
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (v : Validator)
      (st : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT)
      (window : nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    node_is_honest v = true ->
    In v (tn_started net) ->
    tn_state net v = CadenceHonestNodeState st ->
    2 <= window ->
    window <= acs_current_window (cls_conductor st) ->
    exists first_slot,
      cadence_acs_proposed_by_time
        tr (tn_time net) v window first_slot.
  Proof using Type EqDecision1.
    intros Hexec Hhonest Hstarted Hstate Hwindow Hentered.
    pose proof
      (cadence_initialized_network_entered_windows_have_pending Hexec)
      as Hnetwork_pending.
    pose proof
      (Hnetwork_pending v st Hhonest Hstarted Hstate)
      as Hentered_pending.
    destruct
      (Hentered_pending window Hwindow Hentered)
      as [pairs Hpending_entry].
    destruct
      (acs_conductor_pending_entry_has_lookup
         window pairs
         (acs_pending_decisions (cls_conductor st))
         Hpending_entry)
      as [lookup_pairs Hlookup].
    assert
      (Hinitial_state :
        tn_state (@timed_init_network CadencePublicTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      change
        (@cadence_initial_node_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT CadenceByzantineDataT
           node_is_honest cadence_public_byzantine_init v =
         CadenceHonestNodeState cadence_initial_local_state).
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (cadence_timed_step_star_conductor_pending_lookup_source_for_node
         (net:=@timed_init_network CadencePublicTimedParamsT)
         (net':=net) (tr:=tr)
         (st:=cadence_initial_local_state) (st':=st)
         (pairs:=lookup_pairs) v window
         Hexec Hinitial_state Hstate Hlookup)
      as [Hinitial_lookup |
          [ev_decision [Hin_decision Hdecision_output]]].
    {
      cbn
        [cadence_initial_local_state
         acs_conductor_init
         acs_conductor_lookup_decision]
        in Hinitial_lookup.
      discriminate.
    }
    destruct
      (cadence_public_acs_decision_has_prior_local_proposal
         (tr:=tr) (net:=net)
         ev_decision (v:=v) window lookup_pairs
         Hexec Hhonest Hin_decision Hdecision_output)
      as [first_slot [ev_proposal
        [Hin_proposal [_Hbefore Hproposal_output]]]].
    exists first_slot, ev_proposal.
    repeat split.
    {
      exact Hin_proposal.
    }
    {
      exact
        (proj2
           (@event_time_in_timed_step_star_bounds
              CadencePublicTimedParamsT
              (@timed_init_network CadencePublicTimedParamsT)
              net tr ev_proposal Hexec Hin_proposal)).
    }
    {
      exact Hproposal_output.
    }
  Qed.

  (**
    Every ACS proposal emitted by an honest Conductor lies strictly after the
    initial window.  This is an executable invariant, not an ACS assumption:
    [acs_conductor_maybe_propose] chooses a slot after [current_last], while
    public Conductor history shows that [current_last] is at least the last
    slot of the initial window.
  *)
  Lemma cadence_public_feed_chorus_completions_proposal_after_initial_window
      (tr : list CadencePublicEventT)
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (window first_slot : nat) :
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr conductor ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        (cr_outputs
           (@cadence_feed_chorus_completions
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCertT MvbaCert _
              validators conductor_config acs_decision_delay me now
              mcp_outputs conductor acs)) ->
      cadence_public_acs_decision_seen tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      (cr_outputs
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert _
            validators conductor_config acs_decision_delay me now
            mcp_outputs conductor acs)) ->
    2 <= window /\
    acs_conductor_window_size conductor_config < first_slot.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Henv Hhistory Hseen Hproposal.
    {
      contradiction.
    }
    destruct mcp_output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions] in Hproposal |- *;
      try (eapply IH; eauto; fail).
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    cbn [acs_conductor_handle_input] in Hproposal |- *.
    rewrite Hcompletion in Hproposal.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         conductor_outputs conductor_after acs)
      as routed_conductor eqn:Hrouted.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         rest
         (cr_conductor routed_conductor)
         (cr_acs routed_conductor))
      as routed_rest eqn:Hrest.
    change
      (In
         (COutputConductor
            (AcsCOutputAcsPropose window first_slot))
         (cr_outputs routed_conductor ++ cr_outputs routed_rest))
      in Hproposal.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hproposal | Hproposal].
    {
      assert
        (Hconductor_proposal :
          In
            (AcsCOutputAcsPropose window first_slot)
            conductor_outputs).
      {
        rewrite Hrouted in Hproposal.
        eapply cadence_route_conductor_outputs_acs_propose_source.
        exact Hproposal.
      }
      pose proof
        (acs_conductor_after_completion_output_next_window
           conductor_config completed_slot now conductor
           (conductor':=conductor_after)
           (outputs:=conductor_outputs)
           window first_slot Hcompletion Hconductor_proposal)
        as Hnext_window.
      pose proof
        (cadence_public_history_current_window_positive Hhistory)
        as Hcurrent_positive.
      pose proof
        (acs_conductor_after_completion_proposal_after_current_last
           (outputs:=conductor_outputs) (st':=conductor_after)
           conductor_config completed_slot now conductor
           window first_slot Hcompletion Hconductor_proposal)
        as Hafter_last.
      split.
      {
        lia.
      }
      destruct
        (cadence_public_history_current_last Hhistory)
        as [[_Hinitial_window Hinitial_last] |
            [current_pairs
              [_Hcurrent_window
                [Hcurrent_seen Hcurrent_last]]]].
      {
        lia.
      }
      destruct Hcurrent_seen as
        [decision_validator
          [decision_event
            [Hdecision_honest
              [Hdecision_in Hdecision_output]]]].
      pose proof
        ((cadence_conductor_safety_acs_decisions_positive Henv)
           decision_validator decision_event
           (acs_current_window conductor) current_pairs
           Hdecision_honest Hdecision_in Hdecision_output)
        as Hfirst_positive.
      lia.
    }
    {
      eapply
        (IH
           (cr_conductor routed_conductor)
           (cr_acs routed_conductor));
        try eassumption.
      {
        rewrite Hrouted.
        eapply cadence_route_conductor_outputs_public_history.
        {
          exact Henv.
        }
        {
          eapply acs_conductor_public_history_after_completion.
          {
            exact Henv.
          }
          {
            exact Hhistory.
          }
          {
            exact Hcompletion.
          }
        }
        {
          intros decision_window pairs Hin.
          apply Hseen.
          cbn
            [cadence_feed_chorus_completions
             acs_conductor_handle_input].
          rewrite Hcompletion.
          apply in_or_app.
          left.
          exact Hin.
        }
      }
      {
        intros decision_window pairs Hin.
        apply Hseen.
        cbn
          [cadence_feed_chorus_completions
           acs_conductor_handle_input].
        rewrite Hcompletion.
        apply in_or_app.
        right.
        rewrite <- Hrouted.
        exact Hin.
      }
      {
        rewrite Hrest in Hproposal.
        exact Hproposal.
      }
    }
  Qed.

  Lemma cadence_public_finish_chorus_step_proposal_after_initial_window
      (tr : list CadencePublicEventT)
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (chorus :
        @McpLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (window first_slot : nat) :
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr conductor ->
    @cadence_finish_chorus_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    2 <= window /\
    acs_conductor_window_size conductor_config < first_slot.
  Proof.
    intros Henv Hhistory Hfinish Hseen Hproposal.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hchorus | Hconductor].
    {
      apply in_map_iff in Hchorus.
      destruct Hchorus as [chorus_output [Heq _Hin]].
      discriminate Heq.
    }
    eapply
      cadence_public_feed_chorus_completions_proposal_after_initial_window;
      try eassumption.
    {
      intros decision_window pairs Hin.
      apply Hseen.
      apply in_or_app.
      right.
      rewrite <- Hrouted in Hin.
      simpl in Hin.
      exact Hin.
    }
    {
      rewrite <- Hrouted.
      simpl.
      exact Hconductor.
    }
  Qed.

  Lemma cadence_public_honest_net_handler_proposal_after_initial_window
      (tr : list CadencePublicEventT)
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat) :
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    2 <= window /\
    acs_conductor_window_size conductor_config < first_slot.
  Proof.
    intros Henv Hhistory Hhandler Hseen Hproposal.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply
        cadence_public_finish_chorus_step_proposal_after_initial_window;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message
           validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_input_handler_proposal_after_initial_window
      (tr : list CadencePublicEventT)
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat) :
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    cadence_honest_input_handler
      validators recover_proposals
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    2 <= window /\
    acs_conductor_window_size conductor_config < first_slot.
  Proof.
    intros Henv Hhistory Hhandler Hseen Hproposal.
    destruct inp as [proposal | input_now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      apply in_map_iff in Hproposal.
      destruct Hproposal as [chorus_output [Heq _Hin]].
      discriminate Heq.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me input_now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply
        cadence_public_finish_chorus_step_proposal_after_initial_window;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_timer_handler_proposal_after_initial_window
      (tr : list CadencePublicEventT)
      (now : LocalTime) (me : Validator)
      (tm : @CadenceTimer Validator)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (window first_slot : nat) :
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    2 <= window /\
    acs_conductor_window_size conductor_config < first_slot.
  Proof.
    intros Henv Hhistory Hhandler Hseen Hproposal.
    destruct tm as [chorus_timer | open_slot | decision_window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply
        cadence_public_finish_chorus_step_proposal_after_initial_window;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate conductor_config
           me (slot_number open_slot)
           (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply
        cadence_public_finish_chorus_step_proposal_after_initial_window;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators decision_window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  (**
    The executable schedule-search rule cannot jump beyond a positive target
    slot whose start has not yet passed.  If the target is after the current
    window, either the rule returns the immediate successor of that window or
    its configured least not-yet-started slot; oracle minimality bounds both
    cases by [target_slot].
  *)
  Lemma cadence_public_next_estimate_at_most_target
      (st : @AcsConductorState Validator)
      (now : LocalTime) (target_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    0 < target_slot ->
    acs_conductor_current_last st < target_slot ->
    now <= acs_conductor_slot_start conductor_config target_slot ->
    acs_conductor_next_estimate conductor_config st now <= target_slot.
  Proof.
    intros Horacle Htarget_positive Hcurrent_before Htime.
    pose proof (Horacle now)
      as [Hcandidate_positive
        [Hcandidate_start Hcandidate_minimal]].
    unfold acs_conductor_next_estimate.
    case_bool_decide as Hcandidate_before.
    {
      lia.
    }
    {
      assert
        (Hcandidate_target :
          acs_first_slot_starting_at_or_after conductor_config now <=
            target_slot).
      {
        apply Nat.nlt_ge.
        intros Htarget_before_candidate.
        pose proof
          (Hcandidate_minimal
             target_slot Htarget_positive Htarget_before_candidate)
          as Htarget_start.
        lia.
      }
      exact Hcandidate_target.
    }
  Qed.

  Lemma cadence_public_maybe_propose_at_most_target
      (now : LocalTime) (st st' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator))
      (window first_slot target_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    0 < target_slot ->
    acs_conductor_current_last st < target_slot ->
    now <= acs_conductor_slot_start conductor_config target_slot ->
    acs_conductor_maybe_propose conductor_config now st = (outputs, st') ->
    In (AcsCOutputAcsPropose window first_slot) outputs ->
    first_slot <= target_slot.
  Proof.
    intros Horacle Htarget_positive Hcurrent_before Htime Hpropose Hout.
    unfold acs_conductor_maybe_propose in Hpropose.
    destruct
      (acs_conductor_ready conductor_config st &&
       negb
         (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st))).
    {
      inversion Hpropose; subst outputs st'; clear Hpropose.
      simpl in Hout.
      destruct Hout as [Hout | []].
      inversion Hout; subst window first_slot.
      eapply cadence_public_next_estimate_at_most_target;
        eassumption.
    }
    {
      inversion Hpropose; subst outputs st'; clear Hpropose.
      contradiction.
    }
  Qed.

  Lemma cadence_public_after_completion_proposal_at_most_target
      (completed_slot now : nat)
      (st st' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator))
      (window first_slot target_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    0 < target_slot ->
    acs_conductor_current_last st < target_slot ->
    now <= acs_conductor_slot_start conductor_config target_slot ->
    acs_conductor_after_completion
      conductor_config completed_slot now st = (outputs, st') ->
    In (AcsCOutputAcsPropose window first_slot) outputs ->
    first_slot <= target_slot.
  Proof.
    intros Horacle Htarget_positive Hcurrent_before Htime Hcompletion Hout.
    unfold acs_conductor_after_completion in Hcompletion.
    set
      (marked :=
        {|
          acs_current_window := acs_current_window st;
          acs_scheduled_slots := acs_scheduled_slots st;
          acs_completed_slots :=
            acs_conductor_add_slot completed_slot (acs_completed_slots st);
          acs_last_slots := acs_last_slots st;
          acs_proposed_windows := acs_proposed_windows st;
          acs_pending_decisions := acs_pending_decisions st;
        |})
      in *.
    destruct
      (acs_conductor_maybe_propose conductor_config now marked)
      as [proposal_outputs proposed] eqn:Hpropose.
    destruct
      (acs_conductor_maybe_enter_pending conductor_config now proposed)
      as [entry_outputs entered] eqn:Henter.
    inversion Hcompletion; subst outputs st'; clear Hcompletion.
    apply in_app_or in Hout.
    destruct Hout as [Hout | Hout].
    {
      eapply
        (cadence_public_maybe_propose_at_most_target
           marked window first_slot).
      {
        exact Horacle.
      }
      {
        exact Htarget_positive.
      }
      {
        change (acs_conductor_current_last st < target_slot).
        exact Hcurrent_before.
      }
      {
        exact Htime.
      }
      {
        exact Hpropose.
      }
      {
        exact Hout.
      }
    }
    {
      exfalso.
      eapply acs_conductor_maybe_enter_pending_no_propose;
        eauto.
    }
  Qed.

  (**
    The initial recovery proposal may skip slots that became stale before GST,
    but it cannot skip a positive target slot whose start is still in the
    future.  At the event that emits the window-two proposal, public Conductor
    history identifies the current last slot with the end of the initial
    window.  The configured least-not-yet-started-slot oracle then bounds the
    emitted estimate by [target_slot].
  *)
  Lemma cadence_public_feed_chorus_completions_window_two_at_most
      (tr : list CadencePublicEventT)
      (me : Validator) (now : LocalTime)
      (mcp_outputs :
        list (@McpOutput Validator Payload Root Sig))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (first_slot target_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr conductor ->
    acs_conductor_window_size conductor_config < target_slot ->
    now <= acs_conductor_slot_start conductor_config target_slot ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        (cr_outputs
           (@cadence_feed_chorus_completions
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCertT MvbaCert _
              validators conductor_config acs_decision_delay me now
              mcp_outputs conductor acs)) ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose 2 first_slot))
      (cr_outputs
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert _
            validators conductor_config acs_decision_delay me now
            mcp_outputs conductor acs)) ->
    first_slot <= target_slot.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Horacle Henv Hhistory Htarget_after
        Htarget_time Hseen Hproposal.
    {
      contradiction.
    }
    destruct mcp_output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions] in Hproposal |- *;
      try (eapply IH; eauto; fail).
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    cbn [acs_conductor_handle_input] in Hproposal |- *.
    rewrite Hcompletion in Hproposal.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         conductor_outputs conductor_after acs)
      as routed_conductor eqn:Hrouted.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         rest
         (cr_conductor routed_conductor)
         (cr_acs routed_conductor))
      as routed_rest eqn:Hrest.
    change
      (In
         (COutputConductor (AcsCOutputAcsPropose 2 first_slot))
         (cr_outputs routed_conductor ++ cr_outputs routed_rest))
      in Hproposal.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hproposal | Hproposal].
    {
      assert
        (Hconductor_proposal :
          In
            (AcsCOutputAcsPropose 2 first_slot)
            conductor_outputs).
      {
        rewrite Hrouted in Hproposal.
        eapply cadence_route_conductor_outputs_acs_propose_source.
        exact Hproposal.
      }
      pose proof
        (acs_conductor_after_completion_output_next_window
           conductor_config completed_slot now conductor
           (conductor':=conductor_after)
           (outputs:=conductor_outputs)
           2 first_slot Hcompletion Hconductor_proposal)
        as Hnext_window.
      destruct
        (cadence_public_history_current_last Hhistory)
        as [[Hinitial_window Hinitial_last] |
            [current_pairs
              [Hcurrent_window [Hcurrent_seen Hcurrent_last]]]].
      {
        eapply
          (cadence_public_after_completion_proposal_at_most_target
             completed_slot conductor 2 first_slot).
        {
          exact Horacle.
        }
        {
          lia.
        }
        {
          rewrite Hinitial_last.
          exact Htarget_after.
        }
        {
          exact Htarget_time.
        }
        {
          exact Hcompletion.
        }
        {
          exact Hconductor_proposal.
        }
      }
      {
        lia.
      }
    }
    {
      eapply
        (IH
           (cr_conductor routed_conductor)
           (cr_acs routed_conductor));
        try eassumption.
      {
        rewrite Hrouted.
        eapply cadence_route_conductor_outputs_public_history.
        {
          exact Henv.
        }
        {
          eapply acs_conductor_public_history_after_completion.
          {
            exact Henv.
          }
          {
            exact Hhistory.
          }
          {
            exact Hcompletion.
          }
        }
        {
          intros decision_window pairs Hin.
          apply Hseen.
          cbn
            [cadence_feed_chorus_completions
             acs_conductor_handle_input].
          rewrite Hcompletion.
          apply in_or_app.
          left.
          exact Hin.
        }
      }
      {
        intros decision_window pairs Hin.
        apply Hseen.
        cbn
          [cadence_feed_chorus_completions
           acs_conductor_handle_input].
        rewrite Hcompletion.
        apply in_or_app.
        right.
        rewrite <- Hrouted.
        exact Hin.
      }
      {
        rewrite Hrest in Hproposal.
        exact Hproposal.
      }
    }
  Qed.

  (**
    Bounded successor form of the completion-routing theorem.  The current
    selected window ends before [target_slot], and the proposal event's local
    time is no later than that target's start.  The executable estimate may
    skip a stale tail, but the least-not-yet-started-slot rule cannot skip the
    target itself.
  *)
  Lemma cadence_public_feed_chorus_completions_successor_at_most
      (tr : list CadencePublicEventT)
      (me : Validator) (now : LocalTime)
      (mcp_outputs :
        list (@McpOutput Validator Payload Root Sig))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (window first_slot target_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr conductor ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    acs_conductor_decision_first_slot conductor_config previous_pairs +
      acs_conductor_window_size conductor_config <= target_slot ->
    now <= acs_conductor_slot_start conductor_config target_slot ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        (cr_outputs
           (@cadence_feed_chorus_completions
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCertT MvbaCert _
              validators conductor_config acs_decision_delay me now
              mcp_outputs conductor acs)) ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      (cr_outputs
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert _
            validators conductor_config acs_decision_delay me now
            mcp_outputs conductor acs)) ->
    first_slot <= target_slot.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Horacle Henv Hhistory Hprevious Hwindow
        Htarget_after Htarget_time Hseen Hproposal.
    {
      contradiction.
    }
    destruct mcp_output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions] in Hproposal |- *;
      try (eapply IH; eauto; fail).
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    cbn [acs_conductor_handle_input] in Hproposal |- *.
    rewrite Hcompletion in Hproposal.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         conductor_outputs conductor_after acs)
      as routed_conductor eqn:Hrouted.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         rest
         (cr_conductor routed_conductor)
         (cr_acs routed_conductor))
      as routed_rest eqn:Hrest.
    change
      (In
         (COutputConductor
            (AcsCOutputAcsPropose window first_slot))
         (cr_outputs routed_conductor ++ cr_outputs routed_rest))
      in Hproposal.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hproposal | Hproposal].
    {
      assert
        (Hconductor_proposal :
          In
            (AcsCOutputAcsPropose window first_slot)
            conductor_outputs).
      {
        rewrite Hrouted in Hproposal.
        eapply cadence_route_conductor_outputs_acs_propose_source.
        exact Hproposal.
      }
      pose proof
        (acs_conductor_after_completion_output_next_window
           conductor_config completed_slot now conductor
           (conductor':=conductor_after)
           (outputs:=conductor_outputs)
           window first_slot Hcompletion Hconductor_proposal)
        as Hnext_window.
      destruct
        (cadence_public_history_current_last Hhistory)
        as [[Hinitial_window Hinitial_last] |
            [current_pairs
              [Hcurrent_window [Hcurrent_seen Hcurrent_last]]]].
      {
        lia.
      }
      assert
        (Hprevious_window :
          Nat.pred window = acs_current_window conductor)
        by lia.
      rewrite Hprevious_window in Hprevious.
      pose proof
        (cadence_public_acs_decision_seen_agree
           Henv Hcurrent_seen Hprevious)
        as Hfirst_slots_agree.
      pose proof
        (cadence_conductor_safety_schedule_config_wf Henv)
        as Hconfig_wf.
      destruct Hconfig_wf as [Hwindow_size_positive _Hconfig_rest].
      eapply
        (cadence_public_after_completion_proposal_at_most_target
           completed_slot conductor window first_slot).
      {
        exact Horacle.
      }
      {
        lia.
      }
      {
        rewrite Hcurrent_last.
        rewrite Hfirst_slots_agree.
        lia.
      }
      {
        exact Htarget_time.
      }
      {
        exact Hcompletion.
      }
      {
        exact Hconductor_proposal.
      }
    }
    {
      eapply
        (IH
           (cr_conductor routed_conductor)
           (cr_acs routed_conductor));
        try eassumption.
      {
        rewrite Hrouted.
        eapply cadence_route_conductor_outputs_public_history.
        {
          exact Henv.
        }
        {
          eapply acs_conductor_public_history_after_completion.
          {
            exact Henv.
          }
          {
            exact Hhistory.
          }
          {
            exact Hcompletion.
          }
        }
        {
          intros decision_window pairs Hin.
          apply Hseen.
          cbn
            [cadence_feed_chorus_completions
             acs_conductor_handle_input].
          rewrite Hcompletion.
          apply in_or_app.
          left.
          exact Hin.
        }
      }
      {
        intros decision_window pairs Hin.
        apply Hseen.
        cbn
          [cadence_feed_chorus_completions
           acs_conductor_handle_input].
        rewrite Hcompletion.
        apply in_or_app.
        right.
        rewrite <- Hrouted.
        exact Hin.
      }
      {
        rewrite Hrest in Hproposal.
        exact Hproposal.
      }
    }
  Qed.

  (**
    Before the last slot of the preceding window starts, the executable
    Conductor cannot jump over a slot when proposing the successor window.
    The recursion follows the concrete list of Chorus completion outputs:
    each completion may make Conductor ready, emit the proposal, and route an
    already-buffered ACS decision.  The public-history invariant identifies
    the current window's last slot, while ACS agreement identifies it with
    [previous_pairs].
  *)
  Lemma cadence_public_feed_chorus_completions_target_proposal_contiguous
      (tr : list CadencePublicEventT)
      (me : Validator) (now : LocalTime)
      (mcp_outputs :
        list (@McpOutput Validator Payload Root Sig))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr conductor ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    now <=
      acs_conductor_slot_start
        conductor_config
        (acs_conductor_decision_first_slot
           conductor_config previous_pairs +
         acs_conductor_window_size conductor_config - 1) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        (cr_outputs
           (@cadence_feed_chorus_completions
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCertT MvbaCert _
              validators conductor_config acs_decision_delay me now
              mcp_outputs conductor acs)) ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      (cr_outputs
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert _
            validators conductor_config acs_decision_delay me now
            mcp_outputs conductor acs)) ->
    first_slot =
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_window_size conductor_config.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Horacle Henv Hhistory Hprevious Hwindow
        Hbefore_last Hseen Hproposal.
    {
      contradiction.
    }
    destruct mcp_output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions] in Hproposal |- *;
      try (eapply IH; eauto; fail).
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    cbn [acs_conductor_handle_input] in Hproposal |- *.
    rewrite Hcompletion in Hproposal.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         conductor_outputs conductor_after acs)
      as routed_conductor eqn:Hrouted.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         rest
         (cr_conductor routed_conductor)
         (cr_acs routed_conductor))
      as routed_rest eqn:Hrest.
    change
      (In
         (COutputConductor
            (AcsCOutputAcsPropose window first_slot))
         (cr_outputs routed_conductor ++ cr_outputs routed_rest))
      in Hproposal.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hproposal | Hproposal].
    {
      assert
        (Hconductor_proposal :
          In
            (AcsCOutputAcsPropose window first_slot)
            conductor_outputs).
      {
        rewrite Hrouted in Hproposal.
        eapply cadence_route_conductor_outputs_acs_propose_source.
        exact Hproposal.
      }
      pose proof
        (acs_conductor_after_completion_output_next_window
           conductor_config completed_slot now conductor
           (conductor':=conductor_after)
           (outputs:=conductor_outputs)
           window first_slot Hcompletion Hconductor_proposal)
        as Hnext_window.
      destruct
        (cadence_public_history_current_last Hhistory)
        as [[Hinitial_window Hinitial_last] |
            [current_pairs
              [Hcurrent_window
                [Hcurrent_seen Hcurrent_last]]]].
      {
        lia.
      }
      assert
        (Hprevious_window :
          Nat.pred window = acs_current_window conductor)
        by lia.
      rewrite Hprevious_window in Hprevious.
      pose proof
        (cadence_public_acs_decision_seen_agree
           Henv Hcurrent_seen Hprevious)
        as Hfirst_slots_agree.
      pose proof
        (cadence_conductor_safety_acs_decisions_positive Henv)
        as Hpositive_decisions.
      destruct Hcurrent_seen as
        [decision_validator
          [decision_event
            [Hdecision_honest
              [Hdecision_in Hdecision_output]]]].
      pose proof
        (Hpositive_decisions
           decision_validator decision_event
           (acs_current_window conductor) current_pairs
           Hdecision_honest Hdecision_in Hdecision_output)
        as Hfirst_positive.
      pose proof
        (cadence_conductor_safety_schedule_config_wf Henv)
        as Hconfig_wf.
      destruct Hconfig_wf
        as [Hwindow_size_positive _Hconfig_rest].
      assert
        (Hcurrent_last_positive :
          0 < acs_conductor_current_last conductor)
        by lia.
      assert
        (Hbefore_current_last :
          now <=
            acs_conductor_slot_start
              conductor_config
              (acs_conductor_current_last conductor)).
      {
        rewrite Hcurrent_last.
        rewrite Hfirst_slots_agree.
        exact Hbefore_last.
      }
      pose proof
        (acs_conductor_after_completion_proposal_contiguous
           (cfg:=conductor_config)
           completed_slot (now:=now) conductor
           (outputs:=conductor_outputs)
           (st':=conductor_after)
           window first_slot
           Horacle Hcurrent_last_positive Hbefore_current_last
           Hcompletion Hconductor_proposal)
        as Hcontiguous.
      lia.
    }
    {
      eapply
        (IH
           (cr_conductor routed_conductor)
           (cr_acs routed_conductor));
        try eassumption.
      {
        rewrite Hrouted.
        eapply cadence_route_conductor_outputs_public_history.
        {
          exact Henv.
        }
        {
          eapply acs_conductor_public_history_after_completion.
          {
            exact Henv.
          }
          {
            exact Hhistory.
          }
          {
            exact Hcompletion.
          }
        }
        {
          intros decision_window pairs Hin.
          apply Hseen.
          cbn
            [cadence_feed_chorus_completions
             acs_conductor_handle_input].
          rewrite Hcompletion.
          apply in_or_app.
          left.
          exact Hin.
        }
      }
      {
        intros decision_window pairs Hin.
        apply Hseen.
        cbn
          [cadence_feed_chorus_completions
           acs_conductor_handle_input].
        rewrite Hcompletion.
        apply in_or_app.
        right.
        rewrite <- Hrouted.
        exact Hin.
      }
      {
        rewrite Hrest in Hproposal.
        exact Hproposal.
      }
    }
  Qed.

  (**
    The same contiguity fact at the composed Chorus-handler boundary.
    [cadence_finish_chorus_step] merely exposes the Chorus outputs and appends
    the outputs produced while feeding completion callbacks to Conductor.
    Therefore a Conductor proposal in its result must come from the latter
    list, where the preceding lemma applies.
  *)
  Lemma cadence_public_finish_chorus_step_target_proposal_contiguous
      (tr : list CadencePublicEventT)
      (me : Validator) (now : LocalTime)
      (mcp_outputs :
        list (@McpOutput Validator Payload Root Sig))
      (chorus :
        @McpLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr conductor ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    now <=
      acs_conductor_slot_start
        conductor_config
        (acs_conductor_decision_first_slot
           conductor_config previous_pairs +
         acs_conductor_window_size conductor_config - 1) ->
    @cadence_finish_chorus_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    first_slot =
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_window_size conductor_config.
  Proof.
    intros Horacle Henv Hhistory Hprevious Hwindow Hbefore_last
      Hfinish Hseen Hproposal.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hchorus | Hconductor].
    {
      apply in_map_iff in Hchorus.
      destruct Hchorus as [chorus_output [Heq _Hin]].
      discriminate Heq.
    }
    eapply
      cadence_public_feed_chorus_completions_target_proposal_contiguous;
      try eassumption.
    {
      intros decision_window pairs Hin.
      apply Hseen.
      apply in_or_app.
      right.
      rewrite <- Hrouted in Hin.
      simpl in Hin.
      exact Hin.
    }
    {
      rewrite <- Hrouted.
      simpl.
      exact Hconductor.
    }
  Qed.

  Lemma cadence_public_finish_chorus_step_window_two_at_most
      (tr : list CadencePublicEventT)
      (me : Validator) (now : LocalTime)
      (mcp_outputs :
        list (@McpOutput Validator Payload Root Sig))
      (chorus :
        @McpLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (first_slot target_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr conductor ->
    acs_conductor_window_size conductor_config < target_slot ->
    now <= acs_conductor_slot_start conductor_config target_slot ->
    @cadence_finish_chorus_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor (AcsCOutputAcsPropose 2 first_slot))
      outputs ->
    first_slot <= target_slot.
  Proof using CadencePublicTimedParamsT.
    intros Horacle Henv Hhistory Htarget_after Htarget_time
      Hfinish Hseen Hproposal.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hchorus | Hconductor].
    {
      apply in_map_iff in Hchorus.
      destruct Hchorus as [chorus_output [Heq _Hin]].
      discriminate Heq.
    }
    eapply cadence_public_feed_chorus_completions_window_two_at_most;
      try eassumption.
    {
      intros decision_window pairs Hin.
      apply Hseen.
      apply in_or_app.
      right.
      rewrite <- Hrouted in Hin.
      simpl in Hin.
      exact Hin.
    }
    {
      rewrite <- Hrouted.
      simpl.
      exact Hconductor.
    }
  Qed.

  Lemma cadence_public_finish_chorus_step_successor_at_most
      (tr : list CadencePublicEventT)
      (me : Validator) (now : LocalTime)
      (mcp_outputs :
        list (@McpOutput Validator Payload Root Sig))
      (chorus :
        @McpLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (window first_slot target_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr conductor ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    acs_conductor_decision_first_slot conductor_config previous_pairs +
      acs_conductor_window_size conductor_config <= target_slot ->
    now <= acs_conductor_slot_start conductor_config target_slot ->
    @cadence_finish_chorus_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    first_slot <= target_slot.
  Proof using CadencePublicTimedParamsT.
    intros Horacle Henv Hhistory Hprevious Hwindow Htarget_after
      Htarget_time Hfinish Hseen Hproposal.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hchorus | Hconductor].
    {
      apply in_map_iff in Hchorus.
      destruct Hchorus as [chorus_output [Heq _Hin]].
      discriminate Heq.
    }
    eapply cadence_public_feed_chorus_completions_successor_at_most;
      try eassumption.
    {
      intros decision_window pairs Hin.
      apply Hseen.
      apply in_or_app.
      right.
      rewrite <- Hrouted in Hin.
      simpl in Hin.
      exact Hin.
    }
    {
      rewrite <- Hrouted.
      simpl.
      exact Hconductor.
    }
  Qed.

  Lemma cadence_public_honest_net_handler_target_proposal_contiguous
      (tr : list CadencePublicEventT)
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    now <=
      acs_conductor_slot_start
        conductor_config
        (acs_conductor_decision_first_slot
           conductor_config previous_pairs +
         acs_conductor_window_size conductor_config - 1) ->
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    first_slot =
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_window_size conductor_config.
  Proof.
    intros Horacle Henv Hhistory Hprevious Hwindow Hbefore_last
      Hhandler Hseen Hproposal.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply
        cadence_public_finish_chorus_step_target_proposal_contiguous;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message
           validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_net_handler_window_two_at_most
      (tr : list CadencePublicEventT)
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (first_slot target_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    acs_conductor_window_size conductor_config < target_slot ->
    now <= acs_conductor_slot_start conductor_config target_slot ->
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor (AcsCOutputAcsPropose 2 first_slot))
      outputs ->
    first_slot <= target_slot.
  Proof using CadencePublicNetworkT CadencePublicPacketT
    CadencePublicProjectedMcpTimedParams.
    intros Horacle Henv Hhistory Htarget_after Htarget_time
      Hhandler Hseen Hproposal.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_public_finish_chorus_step_window_two_at_most;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message
           validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_net_handler_successor_at_most
      (tr : list CadencePublicEventT)
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot target_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    acs_conductor_decision_first_slot conductor_config previous_pairs +
      acs_conductor_window_size conductor_config <= target_slot ->
    now <= acs_conductor_slot_start conductor_config target_slot ->
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    first_slot <= target_slot.
  Proof using CadencePublicNetworkT CadencePublicPacketT
    CadencePublicProjectedMcpTimedParams.
    intros Horacle Henv Hhistory Hprevious Hwindow Htarget_after
      Htarget_time Hhandler Hseen Hproposal.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_public_finish_chorus_step_successor_at_most;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message
           validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_input_handler_target_proposal_contiguous
      (tr : list CadencePublicEventT)
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    (match inp with
     | CInputProposal _ => True
     | CInputMvbaDecision input_now _ _ _ =>
         input_now <=
           acs_conductor_slot_start
             conductor_config
             (acs_conductor_decision_first_slot
                conductor_config previous_pairs +
              acs_conductor_window_size conductor_config - 1)
     end) ->
    cadence_honest_input_handler
      validators recover_proposals
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    first_slot =
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_window_size conductor_config.
  Proof.
    intros Horacle Henv Hhistory Hprevious Hwindow Hbefore_last
      Hhandler Hseen Hproposal.
    destruct inp as [proposal | input_now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      apply in_map_iff in Hproposal.
      destruct Hproposal as [chorus_output [Heq _Hin]].
      discriminate Heq.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me input_now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply
        cadence_public_finish_chorus_step_target_proposal_contiguous;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_input_handler_window_two_at_most
      (tr : list CadencePublicEventT)
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (first_slot target_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    acs_conductor_window_size conductor_config < target_slot ->
    (match inp with
     | CInputProposal _ => True
     | CInputMvbaDecision input_now _ _ _ =>
         input_now <=
           acs_conductor_slot_start conductor_config target_slot
     end) ->
    cadence_honest_input_handler
      validators recover_proposals
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor (AcsCOutputAcsPropose 2 first_slot))
      outputs ->
    first_slot <= target_slot.
  Proof using CadencePublicNetworkT CadencePublicPacketT
    CadencePublicProjectedMcpTimedParams.
    intros Horacle Henv Hhistory Htarget_after Htarget_time
      Hhandler Hseen Hproposal.
    destruct inp as [proposal | input_now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      apply in_map_iff in Hproposal.
      destruct Hproposal as [chorus_output [Heq _Hin]].
      discriminate Heq.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me input_now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_public_finish_chorus_step_window_two_at_most;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_input_handler_successor_at_most
      (tr : list CadencePublicEventT)
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot target_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    acs_conductor_decision_first_slot conductor_config previous_pairs +
      acs_conductor_window_size conductor_config <= target_slot ->
    (match inp with
     | CInputProposal _ => True
     | CInputMvbaDecision input_now _ _ _ =>
         input_now <=
           acs_conductor_slot_start conductor_config target_slot
     end) ->
    cadence_honest_input_handler
      validators recover_proposals
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    first_slot <= target_slot.
  Proof using CadencePublicNetworkT CadencePublicPacketT
    CadencePublicProjectedMcpTimedParams.
    intros Horacle Henv Hhistory Hprevious Hwindow Htarget_after
      Htarget_time Hhandler Hseen Hproposal.
    destruct inp as [proposal | input_now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      apply in_map_iff in Hproposal.
      destruct Hproposal as [chorus_output [Heq _Hin]].
      discriminate Heq.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me input_now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_public_finish_chorus_step_successor_at_most;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_timer_handler_target_proposal_contiguous
      (tr : list CadencePublicEventT)
      (now : LocalTime) (me : Validator)
      (tm : @CadenceTimer Validator)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    now <=
      acs_conductor_slot_start
        conductor_config
        (acs_conductor_decision_first_slot
           conductor_config previous_pairs +
         acs_conductor_window_size conductor_config - 1) ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    first_slot =
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_window_size conductor_config.
  Proof.
    intros Horacle Henv Hhistory Hprevious Hwindow Hbefore_last
      Hhandler Hseen Hproposal.
    destruct tm as [chorus_timer | open_slot | decision_window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply
        cadence_public_finish_chorus_step_target_proposal_contiguous;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate conductor_config
           me (slot_number open_slot)
           (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply
        cadence_public_finish_chorus_step_target_proposal_contiguous;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators decision_window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_timer_handler_window_two_at_most
      (tr : list CadencePublicEventT)
      (now : LocalTime) (me : Validator)
      (tm : @CadenceTimer Validator)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (first_slot target_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    acs_conductor_window_size conductor_config < target_slot ->
    now <= acs_conductor_slot_start conductor_config target_slot ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor (AcsCOutputAcsPropose 2 first_slot))
      outputs ->
    first_slot <= target_slot.
  Proof using CadencePublicNetworkT CadencePublicPacketT
    CadencePublicProjectedMcpTimedParams.
    intros Horacle Henv Hhistory Htarget_after Htarget_time
      Hhandler Hseen Hproposal.
    destruct tm as [chorus_timer | open_slot | decision_window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply cadence_public_finish_chorus_step_window_two_at_most;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate conductor_config
           me (slot_number open_slot)
           (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply cadence_public_finish_chorus_step_window_two_at_most;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators decision_window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_timer_handler_successor_at_most
      (tr : list CadencePublicEventT)
      (now : LocalTime) (me : Validator)
      (tm : @CadenceTimer Validator)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (window first_slot target_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    acs_conductor_decision_first_slot conductor_config previous_pairs +
      acs_conductor_window_size conductor_config <= target_slot ->
    now <= acs_conductor_slot_start conductor_config target_slot ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen
        tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    first_slot <= target_slot.
  Proof using CadencePublicNetworkT CadencePublicPacketT
    CadencePublicProjectedMcpTimedParams.
    intros Horacle Henv Hhistory Hprevious Hwindow Htarget_after
      Htarget_time Hhandler Hseen Hproposal.
    destruct tm as [chorus_timer | open_slot | decision_window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply cadence_public_finish_chorus_step_successor_at_most;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate conductor_config
           me (slot_number open_slot)
           (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply cadence_public_finish_chorus_step_successor_at_most;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators decision_window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  (**
    Generic handler-elimination principle for a public Cadence output.  Besides
    exposing the honest pre-state and handler equation, it supplies the
    embedding of every handler output into the enclosing timed event.  The
    input case also exposes the matching [event_input] observation, which is
    needed to relate an MVBA callback's carried timestamp to the local clock.
  *)
  Lemma cadence_public_timed_step_output_matches_pre_state
      (P :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT -> Prop)
      (out : CadenceOutputT)
      (net net' : CadencePublicNetworkT) (ev : CadencePublicEventT)
      (v : Validator)
      (st :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT) :
    (forall me src msg st0 st1 outputs sent,
      @cadence_honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        cadence_validator_sign_entry cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_validator_sign_commit_entries
        valid_chunk_message valid_vote_message cadence_valid_fast_metablock
        cadence_valid_commit_vote cadence_valid_fast_commit_certificate
        cadence_valid_fallback_vote cadence_valid_mvba_input
        cadence_try_fast_metablock cadence_try_fast_commit_certificate
        cadence_try_fallback_metablock
        conductor_config acs_decision_delay
        (local_clock me (te_time ev)) me src msg st0 =
        (outputs, st1, sent) ->
      In out outputs ->
      (forall candidate,
        In candidate outputs ->
        @event_outputs CadencePublicTimedParamsT me candidate ev) ->
      P st0) ->
    (forall me inp st0 st1 outputs sent,
      @cadence_honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert _ _ _
        validators recover_proposals
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_commit_entries
        cadence_valid_fast_commit_certificate
        cadence_valid_mvba_input valid_mvba_certificate
        conductor_config acs_decision_delay me inp st0 =
        (outputs, st1, sent) ->
      In out outputs ->
      @event_input CadencePublicTimedParamsT me inp ev ->
      (forall candidate,
        In candidate outputs ->
        @event_outputs CadencePublicTimedParamsT me candidate ev) ->
      P st0) ->
    (forall me st0 st1 outputs sent timers,
      @cadence_honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert _
        validators conductor_config acs_decision_delay me st0 =
        (outputs, st1, sent, timers) ->
      In out outputs ->
      (forall candidate,
        In candidate outputs ->
        @event_outputs CadencePublicTimedParamsT me candidate ev) ->
      P st0) ->
    (forall me tm st0 st1 outputs sent timers,
      @cadence_honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert _ _ _
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        cadence_validator_sign_proposal_root cadence_validator_sign_entry
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_validator_sign_commit_entries
        cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
        cadence_valid_mvba_input cadence_try_fallback_metablock
        conductor_config acs_decision_delay
        (local_clock me (te_time ev)) me tm st0 =
        (outputs, st1, sent, timers) ->
      In out outputs ->
      (forall candidate,
        In candidate outputs ->
        @event_outputs CadencePublicTimedParamsT me candidate ev) ->
      P st0) ->
    @timed_step CadencePublicTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadencePublicTimedParamsT v out ev ->
    P st.
  Proof.
    intros Hnet Hinput Hstartup Htimer Hstep Hstate Hout.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      destruct net0 as
        [net_time net_state net_packets net_timers net_started net_next_id];
      simpl in *;
      cbn
        [net_handlers input_handlers input_timer_commands startup_handler
         handle_timer local_time environment_local_time
         timed_protocol_params timed_environment_params
         CadencePublicTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *;
      autorewrite with timed_network_state in *;
      simpl in Hout.
    {
      match type of Hout with
      | context[match ?commands with [] => _ | _ :: _ => _ end] =>
          destruct commands
      end.
      all: simpl in Hout.
      all: destruct Hout as [Hdst Hin].
      all: subst v.
      all: cbn [cadence_net_handler] in Hhandler.
      all: rewrite Hstate in Hhandler.
      all: cbn in Hhandler.
      all: destruct
        (cadence_honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           conductor_config acs_decision_delay
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      all: inversion Hhandler; subst; clear Hhandler.
      all: eapply Hnet.
      all: try exact Hhonest.
      all: try exact Hin.
      all: intros candidate Hcandidate.
      all: simpl.
      all: split; [reflexivity | exact Hcandidate].
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      cbn [cadence_input_handler] in Hhandler.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           h inp st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      eapply Hinput.
      {
        exact Hhonest.
      }
      {
        exact Hin.
      }
      {
        simpl.
        split; reflexivity.
      }
      {
        intros candidate Hcandidate.
        simpl.
        split; [reflexivity | exact Hcandidate].
      }
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      cbn [cadence_input_handler] in Hhandler.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           h inp st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      eapply Hinput.
      {
        exact Hhonest.
      }
      {
        exact Hin.
      }
      {
        simpl.
        split; reflexivity.
      }
      {
        intros candidate Hcandidate.
        simpl.
        split; [reflexivity | exact Hcandidate].
      }
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      cbn [cadence_startup_handler] in Hhandler.
      rewrite Hstate in Hhandler.
      cbn [cadence_startup_handler] in Hhandler.
      destruct
        (@cadence_honest_startup_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay h st)
        as [[[outs_h st_h] sent_h] timers_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      eapply Hstartup.
      {
        exact Hhonest.
      }
      {
        exact Hin.
      }
      {
        intros candidate Hcandidate.
        simpl.
        split; [reflexivity | exact Hcandidate].
      }
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      cbn [cadence_timer_handler] in Hhandler.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_timer_handler
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input cadence_try_fallback_metablock
           conductor_config acs_decision_delay
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st)
        as [[[outs_h st_h] sent_h] timers_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      eapply Htimer.
      {
        exact Hhonest.
      }
      {
        exact Hin.
      }
      {
        intros candidate Hcandidate.
        simpl.
        split; [reflexivity | exact Hcandidate].
      }
    }
    all:
      contradiction.
  Qed.

  Lemma cadence_public_timed_step_output_matches_post_state
      (P : CadenceLocalStateT -> CadenceLocalStateT -> Prop)
      (out : CadenceOutputT)
      (net net' : CadencePublicNetworkT) (ev : CadencePublicEventT)
      (v : Validator) (st : CadenceLocalStateT) :
    (forall me src msg st0 st1 outputs sent,
      @cadence_honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        cadence_validator_sign_entry cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_validator_sign_commit_entries
        valid_chunk_message valid_vote_message cadence_valid_fast_metablock
        cadence_valid_commit_vote cadence_valid_fast_commit_certificate
        cadence_valid_fallback_vote cadence_valid_mvba_input
        cadence_try_fast_metablock cadence_try_fast_commit_certificate
        cadence_try_fallback_metablock
        conductor_config acs_decision_delay
        (local_clock me (te_time ev)) me src msg st0 =
        (outputs, st1, sent) ->
      In out outputs ->
      (forall candidate,
        In candidate outputs ->
        @event_outputs CadencePublicTimedParamsT me candidate ev) ->
      P st0 st1) ->
    (forall me inp st0 st1 outputs sent,
      @cadence_honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert _ _ _
        validators recover_proposals
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_commit_entries
        cadence_valid_fast_commit_certificate
        cadence_valid_mvba_input valid_mvba_certificate
        conductor_config acs_decision_delay me inp st0 =
        (outputs, st1, sent) ->
      In out outputs ->
      @event_input CadencePublicTimedParamsT me inp ev ->
      (forall candidate,
        In candidate outputs ->
        @event_outputs CadencePublicTimedParamsT me candidate ev) ->
      P st0 st1) ->
    (forall me st0 st1 outputs sent timers,
      @cadence_honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert _
        validators conductor_config acs_decision_delay me st0 =
        (outputs, st1, sent, timers) ->
      In out outputs ->
      (forall candidate,
        In candidate outputs ->
        @event_outputs CadencePublicTimedParamsT me candidate ev) ->
      P st0 st1) ->
    (forall me tm st0 st1 outputs sent timers,
      @cadence_honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert _ _ _
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        cadence_validator_sign_proposal_root cadence_validator_sign_entry
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_validator_sign_commit_entries
        cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
        cadence_valid_mvba_input cadence_try_fallback_metablock
        conductor_config acs_decision_delay
        (local_clock me (te_time ev)) me tm st0 =
        (outputs, st1, sent, timers) ->
      In out outputs ->
      (forall candidate,
        In candidate outputs ->
        @event_outputs CadencePublicTimedParamsT me candidate ev) ->
      P st0 st1) ->
    @timed_step CadencePublicTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadencePublicTimedParamsT v out ev ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      P st st'.
  Proof.
    intros Hnet Hinput Hstartup Htimer Hstep Hstate Hout.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      destruct net0 as
        [net_time net_state net_packets net_timers net_started net_next_id];
      simpl in *;
      cbn
        [net_handlers input_handlers input_timer_commands startup_handler
         handle_timer local_time environment_local_time
         timed_protocol_params timed_environment_params
         CadencePublicTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *;
      autorewrite with timed_network_state in *;
      simpl in Hout.
    {
      match type of Hout with
      | context[match ?commands with [] => _ | _ :: _ => _ end] =>
          destruct commands
      end.
      all: simpl in Hout.
      all: destruct Hout as [Hdst Hin].
      all: subst v.
      all: cbn [cadence_net_handler] in Hhandler.
      all: rewrite Hstate in Hhandler.
      all: cbn in Hhandler.
      all: destruct
        (cadence_honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           conductor_config acs_decision_delay
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      all: inversion Hhandler; subst; clear Hhandler.
      all: exists st_h.
      all: split.
      all: try (rewrite update_node_state_eq; reflexivity).
      all: eapply Hnet.
      all: try exact Hhonest.
      all: try exact Hin.
      all: intros candidate Hcandidate.
      all: simpl.
      all: split; [reflexivity | exact Hcandidate].
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      cbn [cadence_input_handler] in Hhandler.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay h inp st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exists st_h.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      eapply Hinput.
      {
        exact Hhonest.
      }
      {
        exact Hin.
      }
      {
        simpl.
        split; reflexivity.
      }
      {
        intros candidate Hcandidate.
        simpl.
        split; [reflexivity | exact Hcandidate].
      }
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      cbn [cadence_input_handler] in Hhandler.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay h inp st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exists st_h.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      eapply Hinput.
      {
        exact Hhonest.
      }
      {
        exact Hin.
      }
      {
        simpl.
        split; reflexivity.
      }
      {
        intros candidate Hcandidate.
        simpl.
        split; [reflexivity | exact Hcandidate].
      }
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      cbn [cadence_startup_handler] in Hhandler.
      rewrite Hstate in Hhandler.
      cbn [cadence_startup_handler] in Hhandler.
      destruct
        (@cadence_honest_startup_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay h st)
        as [[[outs_h st_h] sent_h] timers_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exists st_h.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      eapply Hstartup.
      {
        exact Hhonest.
      }
      {
        exact Hin.
      }
      {
        intros candidate Hcandidate.
        simpl.
        split; [reflexivity | exact Hcandidate].
      }
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      cbn [cadence_timer_handler] in Hhandler.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_timer_handler
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input cadence_try_fallback_metablock
           conductor_config acs_decision_delay
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st)
        as [[[outs_h st_h] sent_h] timers_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exists st_h.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      eapply Htimer.
      {
        exact Hhonest.
      }
      {
        exact Hin.
      }
      {
        intros candidate Hcandidate.
        simpl.
        split; [reflexivity | exact Hcandidate].
      }
    }
    all:
      contradiction.
  Qed.

  (**
    Minimal executable window-entry lemma used on a trace prefix.  A proposal
    to [window] is already recorded when the corresponding ACS decision fires.
    The proposal-frontier invariant therefore says that [window] is either the
    next window, in which case the decision handler enters it, or a window the
    node has already reached.
  *)
  Lemma cadence_public_prior_proposal_then_decision_enters_window_minimal
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (v : Validator) (window : nat)
      (pairs : list (Validator * nat))
      (ev_decision : CadencePublicEventT) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    2 <= window ->
    node_is_honest v = true ->
    In ev_decision tr ->
    cadence_event_outputs
      v (COutputAcs (CAcsOutputDecided window pairs)) ev_decision ->
    (exists first_slot ev_proposal,
      In ev_proposal tr /\
      te_time ev_proposal < te_time ev_decision /\
      cadence_event_outputs
        v
        (COutputConductor
           (AcsCOutputAcsPropose window first_slot))
        ev_proposal) ->
    exists st_final,
      tn_state net v = CadenceHonestNodeState st_final /\
      window <= acs_current_window (cls_conductor st_final).
  Proof using Type EqDecision1.
    intros Hexec Hwindow_min Hhonest Hin_decision Hdecision_output Hprior.
    destruct Hprior as
      [first_slot
        [proposal_event
          [Hin_proposal [Hproposal_before Hproposal]]]].
    destruct
      (cadence_initialized_event_acs_decision_feeds_conductor
         (tr:=tr) (net:=net) ev_decision v window pairs
         Hexec Hin_decision Hhonest Hdecision_output)
      as
        (pre & post & net_before & net_after & st_before
         & now & outputs & st_after & sent & timers & conductor_outputs
         & Htr & Hprefix & Hstep & Hsuffix & Hstate_before
         & Hstate_after & Hnow & Hhandler & Hdecision_in_outputs & Hconductor
         & Houtput_source).
    assert
      (Htimer :
        @event_timer CadencePublicTimedParamsT
          v (CTimerAcsDecide window) ev_decision).
    {
      eapply
        (cadence_initialized_event_acs_decision_output_is_timer
           (tr:=tr) (net:=net) ev_decision v window pairs);
        eauto.
    }
    assert (Hstarted_before : In v (tn_started net_before)).
    {
      exact
        (@timed_step_timer_started_before
           CadencePublicTimedParamsT
           net_before net_after ev_decision v (CTimerAcsDecide window)
           Hstep Htimer).
    }
    assert
      (Hproposed :
        acs_conductor_member
          window
          (acs_proposed_windows (cls_conductor st_before)) = true).
    {
      assert (Hin_proposal_prefix : In proposal_event pre).
      {
        eapply cadence_event_strictly_before_split_in_prefix;
          eauto.
      }
      eapply cadence_timed_step_star_prior_proposal_recorded;
        eauto.
    }
    pose proof
      (cadence_initialized_network_proposal_frontier Hprefix)
      as Hnetwork_frontier.
    pose proof
      (Hnetwork_frontier
         v st_before Hhonest Hstarted_before Hstate_before)
      as Hfrontier.
    destruct Hfrontier as [Hfrontier [Hnext_ready _Hscheduled_nodup]].
    pose proof (Hfrontier window Hproposed) as Hwindow_bound.
    assert (Hstarted_after : In v (tn_started net_after)).
    {
      eapply cadence_timed_step_event_outputs_started_after;
        eauto.
    }
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=net_after) (net':=net) (tr:=post)
         (st:=st_after) v Hsuffix Hstate_after)
      as [st_final Hstate_final].
    pose proof
      (cadence_timed_step_star_current_window_monotone_for_started_node
         (net:=net_after) (net':=net) (tr:=post)
         v (st:=st_after) (st':=st_final)
         Hsuffix Hstarted_after Hstate_after Hstate_final)
      as Hsuffix_monotone.
    exists st_final.
    split.
    {
      exact Hstate_final.
    }
    destruct
      (Nat.eq_dec
         window (S (acs_current_window (cls_conductor st_before))))
      as [Hnext | Halready].
    {
      assert
        (Hproposed_next :
          acs_conductor_member
            (S (acs_current_window (cls_conductor st_before)))
            (acs_proposed_windows (cls_conductor st_before)) = true).
      {
        rewrite <- Hnext.
        exact Hproposed.
      }
      pose proof
        (@acs_conductor_ready_next_decision_enters_window
           Validator conductor_config now window pairs
           (cls_conductor st_before)
           (cls_conductor st_after) conductor_outputs
           Hnext (Hnext_ready Hproposed_next) Hconductor)
        as Hentered_after.
      lia.
    }
    {
      pose proof
        (cadence_timed_step_current_window_monotone_for_started_node
           (net:=net_before) (net':=net_after) (ev:=ev_decision)
           v (st:=st_before) (st':=st_after)
           Hstep Hstarted_before Hstate_before Hstate_after)
        as Hstep_monotone.
      lia.
    }
  Qed.

  Lemma cadence_public_event_output_owner_unique
      (ev : CadencePublicEventT)
      (v me : Validator)
      (out out' : CadenceOutputT) :
    @event_outputs CadencePublicTimedParamsT v out ev ->
    @event_outputs CadencePublicTimedParamsT me out' ev ->
    me = v.
  Proof.
    destruct ev as [event_time event_kind].
    unfold event_outputs.
    destruct event_kind;
      cbn;
      intuition congruence.
  Qed.

  Lemma cadence_public_timed_step_acs_proposal_after_initial_window
      (tr : list CadencePublicEventT)
      (net net' : CadencePublicNetworkT)
      (ev : CadencePublicEventT)
      (v : Validator)
      (st :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (window first_slot : nat) :
    CadenceConductorSafetyEnvironment tr ->
    node_is_honest v = true ->
    In ev tr ->
    @timed_step CadencePublicTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    @event_outputs CadencePublicTimedParamsT
      v
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      ev ->
    2 <= window /\
    acs_conductor_window_size conductor_config < first_slot.
  Proof.
    intros Henv Hhonest Hin_ev Hstep Hstate Hhistory Hproposal.
    assert
      (Hresult :
        CadenceConductorPublicHistory tr (cls_conductor st) ->
        2 <= window /\
        acs_conductor_window_size conductor_config < first_slot).
    {
      eapply
        (cadence_public_timed_step_output_matches_pre_state
           (fun st0 =>
             CadenceConductorPublicHistory tr (cls_conductor st0) ->
             2 <= window /\
             acs_conductor_window_size conductor_config < first_slot)
           (COutputConductor
              (AcsCOutputAcsPropose window first_slot))
           (net:=net) (net':=net') (ev:=ev) v (st:=st)).
      {
        intros me src msg st0 st1 outputs sent
          Hhandler Hout Hembed Hhistory0.
        assert (Hme : me = v).
        {
          pose proof (Hembed _ Hout) as Hout_me.
          exact
            (cadence_public_event_output_owner_unique
               ev v me _ _ Hproposal Hout_me).
        }
        subst me.
        eapply
          cadence_public_honest_net_handler_proposal_after_initial_window;
          try eassumption.
        intros decision_window pairs Hdecision.
        exists v, ev.
        repeat split.
        {
          exact Hhonest.
        }
        {
          exact Hin_ev.
        }
        {
          exact (Hembed _ Hdecision).
        }
      }
      {
        intros me inp st0 st1 outputs sent
          Hhandler Hout _Hevent_input Hembed Hhistory0.
        assert (Hme : me = v).
        {
          pose proof (Hembed _ Hout) as Hout_me.
          exact
            (cadence_public_event_output_owner_unique
               ev v me _ _ Hproposal Hout_me).
        }
        subst me.
        eapply
          cadence_public_honest_input_handler_proposal_after_initial_window;
          try eassumption.
        intros decision_window pairs Hdecision.
        exists v, ev.
        repeat split.
        {
          exact Hhonest.
        }
        {
          exact Hin_ev.
        }
        {
          exact (Hembed _ Hdecision).
        }
      }
      {
        intros me st0 st1 outputs sent timers
          Hhandler Hout _Hembed _Hhistory0.
        exfalso.
        eapply cadence_honest_startup_handler_no_acs_proposal;
          eauto.
      }
      {
        intros me tm st0 st1 outputs sent timers
          Hhandler Hout Hembed Hhistory0.
        assert (Hme : me = v).
        {
          pose proof (Hembed _ Hout) as Hout_me.
          exact
            (cadence_public_event_output_owner_unique
               ev v me _ _ Hproposal Hout_me).
        }
        subst me.
        eapply
          cadence_public_honest_timer_handler_proposal_after_initial_window;
          try eassumption.
        intros decision_window pairs Hdecision.
        exists v, ev.
        repeat split.
        {
          exact Hhonest.
        }
        {
          exact Hin_ev.
        }
        {
          exact (Hembed _ Hdecision).
        }
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hproposal.
      }
    }
    exact (Hresult Hhistory).
  Qed.

  Lemma cadence_public_honest_acs_proposal_after_initial_window
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (v : Validator) (ev : CadencePublicEventT)
      (window first_slot : nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    node_is_honest v = true ->
    In ev tr ->
    @event_outputs CadencePublicTimedParamsT
      v
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      ev ->
    2 <= window /\
    acs_conductor_window_size conductor_config < first_slot.
  Proof.
    intros Hexec Henv Hhonest Hin_ev Hproposal.
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) ev v Hexec Hin_ev Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htrace [Hprefix [Hstep [_Hsuffix Hstate_before]]]]]]]]].
    assert
      (Hnetwork_history : cadence_network_public_history tr net_before).
    {
      eapply cadence_timed_step_star_network_public_history.
      {
        exact Henv.
      }
      {
        intros ev0 Hin0.
        rewrite Htrace.
        apply in_app_iff.
        left.
        exact Hin0.
      }
      {
        exact Hprefix.
      }
      {
        intros v0 st0 _Hhonest0 Hstarted0 _Hstate0.
        simpl in Hstarted0.
        contradiction.
      }
    }
    assert (Hstarted_before : In v (tn_started net_before)).
    {
      eapply cadence_timed_step_acs_proposal_output_started_before;
        eauto.
    }
    pose proof
      (Hnetwork_history
         v st_before Hhonest Hstarted_before Hstate_before)
      as Hhistory.
    eapply cadence_public_timed_step_acs_proposal_after_initial_window;
      eauto.
  Qed.

  Lemma cadence_public_acs_decision_after_initial_window
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (window : nat) (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    cadence_public_acs_decision_seen tr window pairs ->
    acs_conductor_window_size conductor_config <
      acs_conductor_decision_first_slot conductor_config pairs.
  Proof.
    intros Hexec Henv Hseen.
    destruct Hseen as
      [decision_validator
        [decision_event
          [Hdecision_honest
            [Hdecision_in Hdecision_output]]]].
    pose proof
      ((cadence_conductor_safety_acs_decisions_range_valid Henv)
         decision_validator decision_event window pairs
         Hdecision_honest Hdecision_in Hdecision_output)
      as Hrange.
    destruct Hrange as
      [low_validator [low_slot [high_validator [high_slot
        [Hlow_in [Hlow_honest
          [_Hhigh_in [_Hhigh_honest [Hlow_bound _Hhigh_bound]]]]]]]]].
    pose proof
      ((cadence_conductor_safety_acs_decisions_valid Henv)
         decision_validator decision_event window pairs
         Hdecision_honest Hdecision_in Hdecision_output)
      as Hvalid.
    unfold cadence_acs_decision_valid_by_time in Hvalid.
    destruct Hvalid as [_Hnodup [_Hquorum Hpair_proposed]].
    destruct (Hpair_proposed low_validator low_slot Hlow_in)
      as [_Hlow_positive Hproposed_if_honest].
    pose proof (Hproposed_if_honest Hlow_honest) as Hproposed.
    unfold cadence_acs_proposed_by_time in Hproposed.
    destruct Hproposed as
      [proposal_event
        [Hin_proposal [_Hproposal_time Hproposal_output]]].
    change (node_is_honest low_validator = true) in Hlow_honest.
    pose proof
      (cadence_public_honest_acs_proposal_after_initial_window
         (tr:=tr) (net:=net) (v:=low_validator)
         proposal_event window low_slot Hexec Henv Hlow_honest
         Hin_proposal Hproposal_output)
      as [_Hwindow_two Hafter_initial].
    lia.
  Qed.

  Lemma cadence_public_acs_decision_seen_has_previous
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (window : nat) (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    cadence_public_acs_decision_seen tr window pairs ->
    3 <= window ->
    exists previous_pairs,
      cadence_public_acs_decision_seen
        tr (Nat.pred window) previous_pairs /\
      acs_conductor_decision_first_slot
          conductor_config previous_pairs +
        acs_conductor_window_size conductor_config <=
      acs_conductor_decision_first_slot conductor_config pairs.
  Proof.
    intros Hexec Henv Hseen Hwindow.
    destruct Hseen as
      [decision_validator
        [decision_event
          [Hdecision_honest
            [Hdecision_in Hdecision_output]]]].
    pose proof
      ((cadence_conductor_safety_acs_decisions_range_valid Henv)
         decision_validator decision_event window pairs
         Hdecision_honest Hdecision_in Hdecision_output)
      as Hrange.
    destruct Hrange as
      [low_validator [low_slot [high_validator [high_slot
        [Hlow_in [Hlow_honest
          [_Hhigh_in [_Hhigh_honest [Hlow_bound _Hhigh_bound]]]]]]]]].
    pose proof
      ((cadence_conductor_safety_acs_decisions_valid Henv)
         decision_validator decision_event window pairs
         Hdecision_honest Hdecision_in Hdecision_output)
      as Hvalid.
    unfold cadence_acs_decision_valid_by_time in Hvalid.
    destruct Hvalid as [_Hnodup [_Hquorum Hpair_proposed]].
    destruct (Hpair_proposed low_validator low_slot Hlow_in)
      as [_Hlow_positive Hproposed_if_honest].
    pose proof (Hproposed_if_honest Hlow_honest) as Hproposed.
    unfold cadence_acs_proposed_by_time in Hproposed.
    destruct Hproposed as
      [proposal_event
        [Hin_proposal [_Hproposal_time Hproposal_output]]].
    destruct
      (cadence_public_honest_acs_proposal_follows_previous_window
         (tr:=tr) (net:=net) (v:=low_validator)
         (window:=window) proposal_event low_slot
         Hexec Henv Hlow_honest Hin_proposal Hproposal_output Hwindow)
      as [previous_pairs [Hprevious_seen Hprevious_bound]].
    exists previous_pairs.
    split.
    {
      exact Hprevious_seen.
    }
    {
      lia.
    }
  Qed.

  (** A witnessed ACS decision entails witnessed decisions for every earlier
      noninitial window.  Each predecessor is recovered from the executable
      proposal/decision history rather than assumed as an ACS progress fact. *)
  Lemma cadence_public_acs_decision_seen_has_earlier
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (current_window target_window : nat)
      (current_pairs : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    2 <= target_window <= current_window ->
    cadence_public_acs_decision_seen
      tr current_window current_pairs ->
    exists target_pairs,
      cadence_public_acs_decision_seen
        tr target_window target_pairs.
  Proof using Type EqDecision1.
    intros Hexec Henv.
    revert target_window current_pairs.
    induction current_window as [current_window IH] using lt_wf_ind.
    intros target_window current_pairs Htarget Hcurrent_seen.
    destruct (decide (target_window = current_window)) as [Heq | Hneq].
    {
      subst target_window.
      exists current_pairs.
      exact Hcurrent_seen.
    }
    assert (Htarget_before : target_window < current_window) by lia.
    assert (Hcurrent_three : 3 <= current_window) by lia.
    destruct
      (cadence_public_acs_decision_seen_has_previous
         (tr:=tr) (net:=net)
         (window:=current_window) (pairs:=current_pairs)
         Hexec Henv Hcurrent_seen Hcurrent_three)
      as [previous_pairs [Hprevious_seen _Hprevious_bound]].
    eapply IH with (m:=Nat.pred current_window)
      (target_window:=target_window) (current_pairs:=previous_pairs).
    - lia.
    - lia.
    - exact Hprevious_seen.
  Qed.

  Lemma cadence_public_acs_decision_first_slots_ordered_seen
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (window1 window2 : nat)
      (pairs1 pairs2 : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    2 <= window1 ->
    window1 < window2 ->
    cadence_public_acs_decision_seen tr window1 pairs1 ->
    cadence_public_acs_decision_seen tr window2 pairs2 ->
    acs_conductor_decision_first_slot conductor_config pairs1 +
      acs_conductor_window_size conductor_config <=
    acs_conductor_decision_first_slot conductor_config pairs2.
  Proof.
    intros Hexec Henv Hwindow1_two.
    pose proof
      (cadence_public_acs_decisions_nonoverlap_holds Hexec Henv)
      as Hnonoverlap.
    revert pairs2.
    induction window2 as [window2 IH] using lt_wf_ind.
    intros pairs2 Hwindow_lt Hseen1 Hseen2.
    destruct (decide (S window1 = window2)) as [Hnext | Hlater].
    {
      eapply cadence_public_acs_decision_seen_nonoverlap;
        eauto.
    }
    {
      assert (Hpred_lt : window1 < Nat.pred window2) by lia.
      assert (Hpred_window : Nat.pred window2 < window2) by lia.
      destruct
        (cadence_public_acs_decision_seen_has_previous
           (tr:=tr) (net:=net) (window:=window2) (pairs:=pairs2)
           Hexec Henv Hseen2 ltac:(lia))
        as [pred_pairs [Hpred_seen Hpred_bound]].
      pose proof
        (IH (Nat.pred window2) Hpred_window pred_pairs
           Hpred_lt Hseen1 Hpred_seen)
        as Hfirst_pred.
      lia.
    }
  Qed.

  (**
    Trace-level form of successor-window contiguity.  An honest proposal event
    before the preceding window's final slot starts must carry the immediately
    following slot.  The MVBA-input case uses only the public callback-clock
    contract to identify the timestamp carried by that external callback.
  *)
  Lemma cadence_public_timed_step_target_proposal_contiguous
      (tr : list CadencePublicEventT)
      (net net' : CadencePublicNetworkT)
      (ev : CadencePublicEventT)
      (v : Validator)
      (st :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    cadence_mvba_callbacks_use_local_clock tr ->
    node_is_honest v = true ->
    In ev tr ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    local_clock v (te_time ev) <=
      acs_conductor_slot_start
        conductor_config
        (acs_conductor_decision_first_slot
           conductor_config previous_pairs +
         acs_conductor_window_size conductor_config - 1) ->
    @timed_step CadencePublicTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    @event_outputs CadencePublicTimedParamsT
      v
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      ev ->
    first_slot =
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_window_size conductor_config.
  Proof.
    intros Horacle Henv Hcallback_clock Hhonest Hin_ev Hprevious Hwindow
      Hbefore_last Hstep Hstate Hhistory Hproposal.
    assert
      (Hresult :
        CadenceConductorPublicHistory tr (cls_conductor st) ->
        first_slot =
          acs_conductor_decision_first_slot
            conductor_config previous_pairs +
          acs_conductor_window_size conductor_config).
    {
      eapply
        (cadence_public_timed_step_output_matches_pre_state
           (fun st0 =>
             CadenceConductorPublicHistory tr (cls_conductor st0) ->
             first_slot =
               acs_conductor_decision_first_slot
                 conductor_config previous_pairs +
               acs_conductor_window_size conductor_config)
           (COutputConductor
              (AcsCOutputAcsPropose window first_slot))
           (net:=net) (net':=net') (ev:=ev) v (st:=st)).
      {
        intros me src msg st0 st1 outputs sent
          Hhandler Hout Hembed Hhistory0.
        assert (Hme : me = v).
        {
          pose proof (Hembed _ Hout) as Hout_me.
          exact
            (cadence_public_event_output_owner_unique
               ev v me _ _ Hproposal Hout_me).
        }
        subst me.
        eapply
          cadence_public_honest_net_handler_target_proposal_contiguous;
          try eassumption.
        {
          intros decision_window pairs Hdecision.
          exists v, ev.
          repeat split.
          {
            exact Hhonest.
          }
          {
            exact Hin_ev.
          }
          {
            exact (Hembed _ Hdecision).
          }
        }
      }
      {
        intros me inp st0 st1 outputs sent
          Hhandler Hout Hevent_input Hembed Hhistory0.
        assert (Hme : me = v).
        {
          pose proof (Hembed _ Hout) as Hout_me.
          exact
            (cadence_public_event_output_owner_unique
               ev v me _ _ Hproposal Hout_me).
        }
        subst me.
        eapply
          cadence_public_honest_input_handler_target_proposal_contiguous;
          try eassumption.
        {
          destruct inp as [proposal | callback_now s mb cert].
          {
            exact I.
          }
          pose proof
            (Hcallback_clock
               v ev callback_now s mb cert
               Hhonest Hin_ev Hevent_input)
            as Hcallback_now.
          rewrite Hcallback_now.
          exact Hbefore_last.
        }
        {
          intros decision_window pairs Hdecision.
          exists v, ev.
          repeat split.
          {
            exact Hhonest.
          }
          {
            exact Hin_ev.
          }
          {
            exact (Hembed _ Hdecision).
          }
        }
      }
      {
        intros me st0 st1 outputs sent timers
          Hhandler Hout _Hembed _Hhistory0.
        exfalso.
        eapply cadence_honest_startup_handler_no_acs_proposal;
          eauto.
      }
      {
        intros me tm st0 st1 outputs sent timers
          Hhandler Hout Hembed Hhistory0.
        assert (Hme : me = v).
        {
          pose proof (Hembed _ Hout) as Hout_me.
          exact
            (cadence_public_event_output_owner_unique
               ev v me _ _ Hproposal Hout_me).
        }
        subst me.
        eapply
          cadence_public_honest_timer_handler_target_proposal_contiguous;
          try eassumption.
        {
          intros decision_window pairs Hdecision.
          exists v, ev.
          repeat split.
          {
            exact Hhonest.
          }
          {
            exact Hin_ev.
          }
          {
            exact (Hembed _ Hdecision).
          }
        }
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hproposal.
      }
    }
    exact (Hresult Hhistory).
  Qed.

  Lemma cadence_public_timed_step_window_two_proposal_at_most
      (tr : list CadencePublicEventT)
      (net net' : CadencePublicNetworkT)
      (ev : CadencePublicEventT)
      (v : Validator)
      (st :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (first_slot target_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    cadence_mvba_callbacks_use_local_clock tr ->
    node_is_honest v = true ->
    In ev tr ->
    acs_conductor_window_size conductor_config < target_slot ->
    local_clock v (te_time ev) <=
      acs_conductor_slot_start conductor_config target_slot ->
    @timed_step CadencePublicTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    @event_outputs CadencePublicTimedParamsT
      v
      (COutputConductor (AcsCOutputAcsPropose 2 first_slot))
      ev ->
    first_slot <= target_slot.
  Proof using CadencePublicPacketT CadencePublicProjectedMcpTimedParams.
    intros Horacle Henv Hcallback_clock Hhonest Hin_ev Htarget_after
      Htarget_time Hstep Hstate Hhistory Hproposal.
    assert
      (Hresult :
        CadenceConductorPublicHistory tr (cls_conductor st) ->
        first_slot <= target_slot).
    {
      eapply
        (cadence_public_timed_step_output_matches_pre_state
           (fun st0 =>
             CadenceConductorPublicHistory tr (cls_conductor st0) ->
             first_slot <= target_slot)
           (COutputConductor (AcsCOutputAcsPropose 2 first_slot))
           (net:=net) (net':=net') (ev:=ev) v (st:=st)).
      {
        intros me src msg st0 st1 outputs sent
          Hhandler Hout Hembed Hhistory0.
        assert (Hme : me = v).
        {
          pose proof (Hembed _ Hout) as Hout_me.
          exact
            (cadence_public_event_output_owner_unique
               ev v me _ _ Hproposal Hout_me).
        }
        subst me.
        eapply cadence_public_honest_net_handler_window_two_at_most;
          try eassumption.
        {
          intros decision_window pairs Hdecision.
          exists v, ev.
          repeat split.
          {
            exact Hhonest.
          }
          {
            exact Hin_ev.
          }
          {
            exact (Hembed _ Hdecision).
          }
        }
      }
      {
        intros me inp st0 st1 outputs sent
          Hhandler Hout Hevent_input Hembed Hhistory0.
        assert (Hme : me = v).
        {
          pose proof (Hembed _ Hout) as Hout_me.
          exact
            (cadence_public_event_output_owner_unique
               ev v me _ _ Hproposal Hout_me).
        }
        subst me.
        eapply cadence_public_honest_input_handler_window_two_at_most;
          try eassumption.
        {
          destruct inp as [proposal | callback_now s mb cert].
          {
            exact I.
          }
          pose proof
            (Hcallback_clock
               v ev callback_now s mb cert
               Hhonest Hin_ev Hevent_input)
            as Hcallback_now.
          rewrite Hcallback_now.
          exact Htarget_time.
        }
        {
          intros decision_window pairs Hdecision.
          exists v, ev.
          repeat split.
          {
            exact Hhonest.
          }
          {
            exact Hin_ev.
          }
          {
            exact (Hembed _ Hdecision).
          }
        }
      }
      {
        intros me st0 st1 outputs sent timers
          Hhandler Hout _Hembed _Hhistory0.
        exfalso.
        eapply cadence_honest_startup_handler_no_acs_proposal;
          eauto.
      }
      {
        intros me tm st0 st1 outputs sent timers
          Hhandler Hout Hembed Hhistory0.
        assert (Hme : me = v).
        {
          pose proof (Hembed _ Hout) as Hout_me.
          exact
            (cadence_public_event_output_owner_unique
               ev v me _ _ Hproposal Hout_me).
        }
        subst me.
        eapply cadence_public_honest_timer_handler_window_two_at_most;
          try eassumption.
        {
          intros decision_window pairs Hdecision.
          exists v, ev.
          repeat split.
          {
            exact Hhonest.
          }
          {
            exact Hin_ev.
          }
          {
            exact (Hembed _ Hdecision).
          }
        }
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hproposal.
      }
    }
    exact (Hresult Hhistory).
  Qed.

  Lemma cadence_public_timed_step_successor_proposal_at_most
      (tr : list CadencePublicEventT)
      (net net' : CadencePublicNetworkT)
      (ev : CadencePublicEventT)
      (v : Validator)
      (st :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (window first_slot target_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceConductorSafetyEnvironment tr ->
    cadence_mvba_callbacks_use_local_clock tr ->
    node_is_honest v = true ->
    In ev tr ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    acs_conductor_decision_first_slot conductor_config previous_pairs +
      acs_conductor_window_size conductor_config <= target_slot ->
    local_clock v (te_time ev) <=
      acs_conductor_slot_start conductor_config target_slot ->
    @timed_step CadencePublicTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    @event_outputs CadencePublicTimedParamsT
      v
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      ev ->
    first_slot <= target_slot.
  Proof using CadencePublicPacketT CadencePublicProjectedMcpTimedParams.
    intros Horacle Henv Hcallback_clock Hhonest Hin_ev Hprevious Hwindow
      Htarget_after Htarget_time Hstep Hstate Hhistory Hproposal.
    assert
      (Hresult :
        CadenceConductorPublicHistory tr (cls_conductor st) ->
        first_slot <= target_slot).
    {
      eapply
        (cadence_public_timed_step_output_matches_pre_state
           (fun st0 =>
             CadenceConductorPublicHistory tr (cls_conductor st0) ->
             first_slot <= target_slot)
           (COutputConductor
              (AcsCOutputAcsPropose window first_slot))
           (net:=net) (net':=net') (ev:=ev) v (st:=st)).
      {
        intros me src msg st0 st1 outputs sent
          Hhandler Hout Hembed Hhistory0.
        assert (Hme : me = v).
        {
          pose proof (Hembed _ Hout) as Hout_me.
          exact
            (cadence_public_event_output_owner_unique
               ev v me _ _ Hproposal Hout_me).
        }
        subst me.
        eapply cadence_public_honest_net_handler_successor_at_most;
          try eassumption.
        {
          intros decision_window pairs Hdecision.
          exists v, ev.
          repeat split.
          {
            exact Hhonest.
          }
          {
            exact Hin_ev.
          }
          {
            exact (Hembed _ Hdecision).
          }
        }
      }
      {
        intros me inp st0 st1 outputs sent
          Hhandler Hout Hevent_input Hembed Hhistory0.
        assert (Hme : me = v).
        {
          pose proof (Hembed _ Hout) as Hout_me.
          exact
            (cadence_public_event_output_owner_unique
               ev v me _ _ Hproposal Hout_me).
        }
        subst me.
        eapply cadence_public_honest_input_handler_successor_at_most;
          try eassumption.
        {
          destruct inp as [proposal | callback_now s mb cert].
          {
            exact I.
          }
          pose proof
            (Hcallback_clock
               v ev callback_now s mb cert
               Hhonest Hin_ev Hevent_input)
            as Hcallback_now.
          rewrite Hcallback_now.
          exact Htarget_time.
        }
        {
          intros decision_window pairs Hdecision.
          exists v, ev.
          repeat split.
          {
            exact Hhonest.
          }
          {
            exact Hin_ev.
          }
          {
            exact (Hembed _ Hdecision).
          }
        }
      }
      {
        intros me st0 st1 outputs sent timers
          Hhandler Hout _Hembed _Hhistory0.
        exfalso.
        eapply cadence_honest_startup_handler_no_acs_proposal;
          eauto.
      }
      {
        intros me tm st0 st1 outputs sent timers
          Hhandler Hout Hembed Hhistory0.
        assert (Hme : me = v).
        {
          pose proof (Hembed _ Hout) as Hout_me.
          exact
            (cadence_public_event_output_owner_unique
               ev v me _ _ Hproposal Hout_me).
        }
        subst me.
        eapply cadence_public_honest_timer_handler_successor_at_most;
          try eassumption.
        {
          intros decision_window pairs Hdecision.
          exists v, ev.
          repeat split.
          {
            exact Hhonest.
          }
          {
            exact Hin_ev.
          }
          {
            exact (Hembed _ Hdecision).
          }
        }
      }
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hproposal.
      }
    }
    exact (Hresult Hhistory).
  Qed.

  (**
    Any honest successor-window estimate emitted by a cutoff is bounded by a
    target slot whose start remains at least one clock-skew allowance beyond
    that cutoff.  This quantifies over arbitrary proposal events, which is the
    form needed to bound the honest entries of a valid ACS decision.
  *)
  Lemma cadence_public_honest_successor_proposal_at_most
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff : GlobalTime)
      (v : Validator) (window first_slot target_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    node_is_honest v = true ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    acs_conductor_decision_first_slot conductor_config previous_pairs +
      acs_conductor_window_size conductor_config <= target_slot ->
    proposal_cutoff + clock_epsilon <=
      slot_start network_delta
        (acs_slot_at conductor_config target_slot) ->
    cadence_acs_proposed_by_time
      tr proposal_cutoff v window first_slot ->
    first_slot <= target_slot.
  Proof using Type EqDecision1.
    intros Hexec Henv Hhonest Hprevious Hwindow Htarget_after
      Htarget_time Hproposal.
    destruct Hproposal as
      [proposal_ev
        [Hin_proposal [Hproposal_time Hproposal_output]]].
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) proposal_ev v
         Hexec Hin_proposal Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htrace [Hprefix [Hstep [_Hsuffix Hstate_before]]]]]]]]].
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor_env.
    assert
      (Hnetwork_history : cadence_network_public_history tr net_before).
    {
      eapply cadence_timed_step_star_network_public_history.
      {
        exact Hconductor_env.
      }
      {
        intros ev0 Hin0.
        rewrite Htrace.
        apply in_app_iff.
        left.
        exact Hin0.
      }
      {
        exact Hprefix.
      }
      {
        intros v0 st0 _Hhonest0 Hstarted0 _Hstate0.
        simpl in Hstarted0.
        contradiction.
      }
    }
    assert (Hstarted_before : In v (tn_started net_before)).
    {
      eapply cadence_timed_step_acs_proposal_output_started_before;
        eauto.
    }
    pose proof
      (Hnetwork_history v st_before Hhonest Hstarted_before Hstate_before)
      as Hhistory.
    pose proof
      (cadence_public_liveness_bounded_clock_skew Henv
         (h:=v) (te_time proposal_ev) Hhonest)
      as [Hclock_fast _Hclock_slow].
    assert
      (Hlocal_before_target :
        local_clock v (te_time proposal_ev) <=
          acs_conductor_slot_start conductor_config target_slot).
    {
      unfold acs_conductor_slot_start.
      rewrite
        (cadence_public_slot_schedule_network_delta_matches
           (cadence_public_liveness_slot_schedule Henv)).
      change
        (local_clock v (te_time proposal_ev) <=
         te_time proposal_ev + clock_epsilon)
        in Hclock_fast.
      lia.
    }
    eapply cadence_public_timed_step_successor_proposal_at_most.
    {
      apply periodic_conductor_config_first_slot_oracle_correct.
      exact
        (cadence_public_slot_period_positive
           (cadence_public_liveness_recovery_timing Henv)).
    }
    {
      exact Hconductor_env.
    }
    {
      exact (cadence_public_liveness_mvba_callback_clock Henv).
    }
    {
      exact Hhonest.
    }
    {
      exact Hin_proposal.
    }
    {
      exact Hprevious.
    }
    {
      exact Hwindow.
    }
    {
      exact Htarget_after.
    }
    {
      exact Hlocal_before_target.
    }
    {
      exact Hstep.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hhistory.
    }
    {
      exact Hproposal_output.
    }
  Qed.

  (**
    Completion witnesses with enough provenance to identify the slot attached
    to a latest witness.  The older witness lemma records only that its chosen
    events occur in the trace; the successor-window argument also needs to know
    that an arbitrary event in the finite witness list is one of the requested
    slot completions.
  *)
  Lemma cadence_public_completed_slots_event_witnesses_with_sources
      (tr : list CadencePublicEventT) (t : GlobalTime)
      (v : Validator) (slots : list nat) :
    (forall slot_no,
      In slot_no slots ->
      cadence_slot_completed_by_time tr t v slot_no) ->
    exists events,
      (forall slot_no,
        In slot_no slots ->
        exists ev,
          In ev events /\
          cadence_chorus_event_outputs
            v (MOutputCompleted slot_no) ev) /\
      (forall ev,
        In ev events ->
        exists slot_no,
          In slot_no slots /\
          cadence_chorus_event_outputs
            v (MOutputCompleted slot_no) ev) /\
      (forall ev,
        In ev events ->
        In ev tr /\ te_time ev <= t).
  Proof using CadencePublicTimedParamsT.
    induction slots as [|slot_no rest IH].
    {
      intros _.
      exists [].
      repeat split;
        intros;
        contradiction.
    }
    intros Hcompleted.
    destruct
      (Hcompleted slot_no (or_introl eq_refl))
      as [ev [Hin_trace [Htime Hout]]].
    destruct IH as
      [events [Hevents_witness [Hevents_source Hevents_trace]]].
    {
      intros lower Hin_lower.
      apply Hcompleted.
      simpl.
      right.
      exact Hin_lower.
    }
    exists (ev :: events).
    split.
    {
      intros lower Hin_lower.
      simpl in Hin_lower.
      destruct Hin_lower as [Heq | Hin_lower].
      {
        subst lower.
        exists ev.
        split.
        {
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hout.
        }
      }
      {
        destruct (Hevents_witness lower Hin_lower)
          as [ev_lower [Hin_event Hout_lower]].
        exists ev_lower.
        split.
        {
          simpl.
          right.
          exact Hin_event.
        }
        {
          exact Hout_lower.
        }
      }
    }
    split.
    {
      intros ev' Hin.
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst ev'.
        exists slot_no.
        split.
        {
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hout.
        }
      }
      {
        destruct (Hevents_source ev' Hin)
          as [source_slot [Hin_source Hout_source]].
        exists source_slot.
        split.
        {
          simpl.
          right.
          exact Hin_source.
        }
        {
          exact Hout_source.
        }
      }
    }
    {
      intros ev' Hin.
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst ev'.
        split; assumption.
      }
      {
        apply Hevents_trace.
        exact Hin.
      }
    }
  Qed.

  (**
    If every honest estimate for an ACS window is the same slot, validity of
    the decided set forces its median to be that slot.  Byzantine estimates
    may be arbitrary: quorum size and the Byzantine bound place an honest
    estimate on each side of the median.
  *)
  Lemma cadence_public_unanimous_honest_estimate_fixes_median
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff : GlobalTime)
      (window first_slot : nat)
      (pairs : list (Validator * nat)) :
    CadenceSafetyEnvironment registered_signer tr net ->
    cadence_acs_decision_valid_by_time
      tr proposal_cutoff window pairs ->
    (forall v proposed_slot,
      node_is_honest v = true ->
      cadence_acs_proposed_by_time
        tr proposal_cutoff v window proposed_slot ->
      proposed_slot = first_slot) ->
    acs_conductor_decision_first_slot conductor_config pairs =
      first_slot.
  Proof.
    intros Hsafety Hvalid Hunanimous.
    pose proof Hvalid as Hvalid_pairs.
    pose proof
      (cadence_acs_valid_decision_median_range
         (cadence_public_byzantine_bound Hsafety)
         Hvalid)
      as Hrange.
    destruct Hrange as
      [low_validator [low_slot
        [high_validator [high_slot
          [Hlow_in [Hlow_honest
            [Hhigh_in [Hhigh_honest
              [Hlow_bound Hhigh_bound]]]]]]]]].
    destruct Hvalid_pairs as [_Hnodup [_Hquorum Hpair_valid]].
    destruct
      (Hpair_valid low_validator low_slot Hlow_in)
      as [_Hlow_positive Hlow_source].
    destruct
      (Hpair_valid high_validator high_slot Hhigh_in)
      as [_Hhigh_positive Hhigh_source].
    pose proof
      (Hunanimous
         low_validator low_slot Hlow_honest
         (Hlow_source Hlow_honest))
      as Hlow.
    pose proof
      (Hunanimous
         high_validator high_slot Hhigh_honest
         (Hhigh_source Hhigh_honest))
      as Hhigh.
    lia.
  Qed.

  (**
    A one-sided form of the preceding median argument.  If every honest ACS
    estimate is at most [target_slot], the decided median is at most that slot
    as well.  Byzantine estimates may exceed the target: the ACS quorum and
    fault bound still place an honest estimate on the upper side of the
    median.
  *)
  Lemma cadence_public_honest_estimates_bound_median
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff : GlobalTime)
      (window target_slot : nat)
      (pairs : list (Validator * nat)) :
    CadenceSafetyEnvironment registered_signer tr net ->
    cadence_acs_decision_valid_by_time
      tr proposal_cutoff window pairs ->
    (forall v proposed_slot,
      node_is_honest v = true ->
      cadence_acs_proposed_by_time
        tr proposal_cutoff v window proposed_slot ->
      proposed_slot <= target_slot) ->
    acs_conductor_decision_first_slot conductor_config pairs <=
      target_slot.
  Proof.
    intros Hsafety Hvalid Hbounded.
    pose proof Hvalid as Hvalid_pairs.
    pose proof
      (cadence_acs_valid_decision_median_range
         (cadence_public_byzantine_bound Hsafety)
         Hvalid)
      as Hrange.
    destruct Hrange as
      [low_validator [low_slot
        [high_validator [high_slot
          [_Hlow_in [_Hlow_honest
            [Hhigh_in [Hhigh_honest
              [_Hlow_bound Hhigh_bound]]]]]]]]].
    destruct Hvalid_pairs as [_Hnodup [_Hquorum Hpair_valid]].
    destruct
      (Hpair_valid high_validator high_slot Hhigh_in)
      as [_Hhigh_positive Hhigh_source].
    pose proof
      (Hbounded
         high_validator high_slot Hhigh_honest
         (Hhigh_source Hhigh_honest))
      as Hhigh.
    lia.
  Qed.

  (**
    Trace-level bound for an honest initial recovery estimate.  The proposal
    event occurs by [proposal_cutoff]; bounded clock skew therefore keeps the
    handler's local time before any target whose global start is at least
    [proposal_cutoff + clock_epsilon].  The preceding handler theorem then
    prevents the window-two estimate from jumping over that target.
  *)
  Lemma cadence_public_honest_window_two_proposal_at_most
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff : GlobalTime)
      (v : Validator) (first_slot target_slot : nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    node_is_honest v = true ->
    acs_conductor_window_size conductor_config < target_slot ->
    proposal_cutoff + clock_epsilon <=
      slot_start network_delta
        (acs_slot_at conductor_config target_slot) ->
    cadence_acs_proposed_by_time
      tr proposal_cutoff v 2 first_slot ->
    first_slot <= target_slot.
  Proof using Type EqDecision1.
    intros Hexec Henv Hhonest Htarget_after Htarget_time Hproposal.
    destruct Hproposal as
      [proposal_ev
        [Hin_proposal [Hproposal_time Hproposal_output]]].
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) proposal_ev v
         Hexec Hin_proposal Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htrace [Hprefix [Hstep [_Hsuffix Hstate_before]]]]]]]]].
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor_env.
    assert
      (Hnetwork_history : cadence_network_public_history tr net_before).
    {
      eapply cadence_timed_step_star_network_public_history.
      {
        exact Hconductor_env.
      }
      {
        intros ev0 Hin0.
        rewrite Htrace.
        apply in_app_iff.
        left.
        exact Hin0.
      }
      {
        exact Hprefix.
      }
      {
        intros v0 st0 _Hhonest0 Hstarted0 _Hstate0.
        simpl in Hstarted0.
        contradiction.
      }
    }
    assert (Hstarted_before : In v (tn_started net_before)).
    {
      eapply cadence_timed_step_acs_proposal_output_started_before;
        eauto.
    }
    pose proof
      (Hnetwork_history v st_before Hhonest Hstarted_before Hstate_before)
      as Hhistory.
    pose proof
      (cadence_public_liveness_bounded_clock_skew Henv
         (h:=v) (te_time proposal_ev) Hhonest)
      as [Hclock_fast _Hclock_slow].
    assert
      (Hlocal_before_target :
        local_clock v (te_time proposal_ev) <=
          acs_conductor_slot_start conductor_config target_slot).
    {
      unfold acs_conductor_slot_start.
      rewrite
        (cadence_public_slot_schedule_network_delta_matches
           (cadence_public_liveness_slot_schedule Henv)).
      change
        (local_clock v (te_time proposal_ev) <=
         te_time proposal_ev + clock_epsilon)
        in Hclock_fast.
      lia.
    }
    eapply cadence_public_timed_step_window_two_proposal_at_most.
    {
      apply periodic_conductor_config_first_slot_oracle_correct.
      exact
        (cadence_public_slot_period_positive
           (cadence_public_liveness_recovery_timing Henv)).
    }
    {
      exact Hconductor_env.
    }
    {
      exact (cadence_public_liveness_mvba_callback_clock Henv).
    }
    {
      exact Hhonest.
    }
    {
      exact Hin_proposal.
    }
    {
      exact Htarget_after.
    }
    {
      exact Hlocal_before_target.
    }
    {
      exact Hstep.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hhistory.
    }
    {
      exact Hproposal_output.
    }
  Qed.

  Lemma cadence_public_window_two_decision_at_most_target
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (pairs : list (Validator * nat))
      (target_slot : nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    acs_conductor_window_size conductor_config < target_slot ->
    proposal_cutoff + clock_epsilon <=
      slot_start network_delta
        (acs_slot_at conductor_config target_slot) ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff 2 pairs ->
    acs_conductor_decision_first_slot conductor_config pairs <=
      target_slot.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Htarget_after Htarget_time Hcommon.
    destruct Hcommon as [Hvalid [_Hdecisions _Hagreement]].
    eapply cadence_public_honest_estimates_bound_median.
    {
      exact Hsafety.
    }
    {
      exact Hvalid.
    }
    {
      intros v proposed_slot Hhonest Hproposal.
      eapply cadence_public_honest_window_two_proposal_at_most;
        eauto.
    }
  Qed.

  (**
    A valid common successor decision inherits the target bound of its honest
    estimates.  The prior decision supplies the executable lower boundary for
    successor estimates; ACS quorum validity and the Byzantine bound then put
    an honest bounded estimate on the upper side of the median.
  *)
  Lemma cadence_public_successor_decision_at_most_target
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (window target_slot : nat)
      (previous_pairs pairs : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    acs_conductor_decision_first_slot conductor_config previous_pairs +
      acs_conductor_window_size conductor_config <= target_slot ->
    proposal_cutoff + clock_epsilon <=
      slot_start network_delta
        (acs_slot_at conductor_config target_slot) ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff window pairs ->
    acs_conductor_decision_first_slot conductor_config pairs <=
      target_slot.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hprevious Hwindow Htarget_after
      Htarget_time Hcommon.
    destruct Hcommon as [Hvalid [_Hdecisions _Hagreement]].
    eapply cadence_public_honest_estimates_bound_median.
    {
      exact Hsafety.
    }
    {
      exact Hvalid.
    }
    {
      intros v proposed_slot Hhonest Hproposal.
      eapply cadence_public_honest_successor_proposal_at_most;
        eauto.
    }
  Qed.

  (**
    A slot in an ACS-selected window cannot be opened before the local ACS
    decision that selected that window.  The schedule output is traced back
    to either startup or an ACS decision.  Startup is excluded because every
    honest ACS estimate is after the initial window; a different ACS window is
    excluded by handler-derived nonoverlap.  The one-shot ACS contract then
    identifies the scheduling decision event with [ev_decision].
  *)
  Lemma cadence_public_selected_window_decision_precedes_open
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (v : Validator) (window : nat)
      (pairs : list (Validator * nat))
      (ev_decision : CadencePublicEventT)
      (slot_no : nat) (open_cutoff : GlobalTime) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    node_is_honest v = true ->
    In ev_decision tr ->
    @event_outputs CadencePublicTimedParamsT
      v (COutputAcs (CAcsOutputDecided window pairs)) ev_decision ->
    2 <= window ->
    In slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    cadence_slot_number_opened_by_time
      tr open_cutoff v slot_no ->
    te_time ev_decision < open_cutoff.
  Proof using Type EqDecision1.
    intros Hexec Henv Hhonest Hin_decision Hdecision_output
      Hwindow Hslot_in_target Hopened.
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor_env.
    assert
      (Htarget_seen :
        cadence_public_acs_decision_seen tr window pairs).
    {
      exists v, ev_decision.
      repeat split.
      {
        exact Hhonest.
      }
      {
        exact Hin_decision.
      }
      {
        exact Hdecision_output.
      }
    }
    destruct
      (cadence_public_opened_observation_exact_schedule_source
         (tr:=tr) (net:=net) (v:=v)
         (t:=open_cutoff) (slot_no:=slot_no)
         Hexec Hhonest Hopened)
      as [opened [ev_fire [deadline [ev_sched
        [Hopened_slot
          [Hin_fire [Hfire_time [Hfire_output
            [Hin_sched [Hschedule_output Hschedule_before_fire]]]]]]]]]].
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadencePublicTimedParamsT
         (@timed_init_network CadencePublicTimedParamsT)
         net tr ev_sched Hexec Hin_sched)
      as [sched_pre [sched_post
        [sched_net_before [sched_net_after
          [Hsched_trace
            [Hsched_prefix [Hsched_step Hsched_suffix]]]]]]].
    assert
      (Hsched_execution :
        @initialized_timed_execution
          CadencePublicTimedParamsT
          (sched_pre ++ [ev_sched]) sched_net_after).
    {
      unfold initialized_timed_execution.
      eapply cadence_timed_step_star_snoc;
        eauto.
    }
    assert (Hin_sched_prefix : In ev_sched (sched_pre ++ [ev_sched])).
    {
      apply in_app_iff.
      right.
      simpl.
      left.
      reflexivity.
    }
    pose proof
      (cadence_public_schedule_output_trace_source
         (tr:=sched_pre ++ [ev_sched]) (net:=sched_net_after)
         (v:=v) ev_sched opened deadline
         Hsched_execution Hhonest Hin_sched_prefix Hschedule_output)
      as Hschedule_source.
    pose proof
      (cadence_conductor_safety_schedule_config_wf Hconductor_env)
      as Hschedule_wf.
    destruct Hschedule_wf as
      [_Hwindow_size_positive
        [_Hreadiness_below_window Hslot_schedule_wf]].
    destruct Hslot_schedule_wf as
      [Hslot_numbers [_Hproposers_nodup _Hdeadlines_monotone]].
    pose proof
      (cadence_public_acs_decision_after_initial_window
         (tr:=tr) (net:=net) (window:=window) (pairs:=pairs)
         Hexec Hconductor_env Htarget_seen)
      as Htarget_after_initial.
    pose proof
      (acs_conductor_range_from_in_bounds
         (acs_conductor_decision_first_slot conductor_config pairs)
         (acs_conductor_window_size conductor_config)
         slot_no Hslot_in_target)
      as [Htarget_lower Htarget_upper].
    destruct Hschedule_source as
      [source_slot_no Hsource_initial Hopened_eq
      | source_decision source_window source_pairs source_slot_no
          Hin_source_prefix Hsource_output Hsource_slot Hopened_eq].
    {
      unfold
        acs_conductor_initial_window_slots,
        acs_conductor_window_slots
        in Hsource_initial.
      pose proof
        (acs_conductor_range_from_in_bounds
           1 (acs_conductor_window_size conductor_config)
           source_slot_no Hsource_initial)
        as [Hsource_positive Hsource_upper].
      subst opened.
      rewrite Hslot_numbers in Hopened_slot by exact Hsource_positive.
      subst source_slot_no.
      lia.
    }
    assert (Hin_source_full : In source_decision tr).
    {
      rewrite Hsched_trace.
      apply in_app_iff in Hin_source_prefix.
      destruct Hin_source_prefix as [Hin_source_pre | Hin_source_sched].
      {
        apply in_app_iff.
        left.
        exact Hin_source_pre.
      }
      {
        simpl in Hin_source_sched.
        destruct Hin_source_sched as [Heq | Hfalse].
        {
          subst source_decision.
          apply in_app_iff.
          right.
          simpl.
          left.
          reflexivity.
        }
        {
          contradiction.
        }
      }
    }
    assert
      (Hsource_seen :
        cadence_public_acs_decision_seen
          tr source_window source_pairs).
    {
      exists v, source_decision.
      repeat split.
      {
        exact Hhonest.
      }
      {
        exact Hin_source_full.
      }
      {
        exact Hsource_output.
      }
    }
    destruct
      (cadence_public_acs_decision_has_prior_local_proposal
         (tr:=tr) (net:=net)
         source_decision (v:=v) source_window source_pairs
         Hexec Hhonest Hin_source_full Hsource_output)
      as [source_proposal_slot [source_proposal_event
        [Hin_source_proposal
          [_Hsource_proposal_before Hsource_proposal_output]]]].
    pose proof
      (cadence_public_honest_acs_proposal_after_initial_window
         (tr:=tr) (net:=net) (v:=v)
         source_proposal_event source_window source_proposal_slot
         Hexec Hconductor_env Hhonest
         Hin_source_proposal Hsource_proposal_output)
      as [Hsource_window Hsource_after_initial].
    pose proof
      (cadence_public_acs_decision_after_initial_window
         (tr:=tr) (net:=net)
         (window:=source_window) (pairs:=source_pairs)
         Hexec Hconductor_env Hsource_seen)
      as Hsource_decision_after_initial.
    pose proof
      (acs_conductor_range_from_in_bounds
         (acs_conductor_decision_first_slot
            conductor_config source_pairs)
         (acs_conductor_window_size conductor_config)
         source_slot_no Hsource_slot)
      as [Hsource_lower Hsource_upper].
    assert (Hsource_slot_positive : 0 < source_slot_no) by lia.
    subst opened.
    rewrite Hslot_numbers in Hopened_slot by exact Hsource_slot_positive.
    subst source_slot_no.
    assert (Hsame_window : source_window = window).
    {
      destruct (Nat.lt_trichotomy source_window window)
        as [Hsource_before | [Hsame | Htarget_before]].
      {
        pose proof
          (cadence_public_acs_decision_first_slots_ordered_seen
             (tr:=tr) (net:=net)
             (window1:=source_window) (window2:=window)
             (pairs1:=source_pairs) (pairs2:=pairs)
             Hexec Hconductor_env Hsource_window Hsource_before
             Hsource_seen Htarget_seen)
          as Hordered.
        lia.
      }
      {
        exact Hsame.
      }
      {
        pose proof
          (cadence_public_acs_decision_first_slots_ordered_seen
             (tr:=tr) (net:=net)
             (window1:=window) (window2:=source_window)
             (pairs1:=pairs) (pairs2:=source_pairs)
             Hexec Hconductor_env Hwindow Htarget_before
             Htarget_seen Hsource_seen)
          as Hordered.
        lia.
      }
    }
    subst source_window.
    pose proof
      (cadence_public_liveness_acs_decisions_once Henv
         (v:=v) source_decision ev_decision window source_pairs pairs
         Hhonest Hin_source_full Hin_decision
         Hsource_output Hdecision_output)
      as Hsame_decision_event.
    pose proof
      (@event_time_in_timed_step_star_bounds
         CadencePublicTimedParamsT
         (@timed_init_network CadencePublicTimedParamsT)
         sched_net_after (sched_pre ++ [ev_sched]) source_decision
         Hsched_execution Hin_source_prefix)
      as [_Hsource_time_lower Hsource_time_upper].
    pose proof (timed_step_time Hsched_step)
      as [_Hsched_time_lower Hsched_time_after].
    subst source_decision.
    rewrite <- Hsched_time_after in Hsource_time_upper.
    eapply Nat.lt_le_trans.
    {
      eapply Nat.le_lt_trans.
      {
        exact Hsource_time_upper.
      }
      {
        exact Hschedule_before_fire.
      }
    }
    {
      exact Hfire_time.
    }
  Qed.

  (** Opening a slot selected by an ACS decision exposes the callback that
      scheduled that opening at the same honest node.  The callback may carry a
      permutation of [pairs], but agreement makes its median-selected window
      identical. *)
  Lemma cadence_public_selected_window_open_has_local_decision
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (v : Validator) (window : nat)
      (pairs : list (Validator * nat))
      (slot_no : nat) (open_cutoff : GlobalTime) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    node_is_honest v = true ->
    cadence_public_acs_decision_seen tr window pairs ->
    2 <= window ->
    In slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    cadence_slot_number_opened_by_time
      tr open_cutoff v slot_no ->
    exists local_pairs ev_decision,
      In ev_decision tr /\
      @event_outputs CadencePublicTimedParamsT
        v (COutputAcs (CAcsOutputDecided window local_pairs)) ev_decision /\
      acs_conductor_decision_first_slot conductor_config local_pairs =
        acs_conductor_decision_first_slot conductor_config pairs /\
      te_time ev_decision < open_cutoff.
  Proof using Type EqDecision1.
    intros Hexec Henv Hhonest Htarget_seen Hwindow Hslot_in_target Hopened.
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor_env.
    destruct
      (cadence_public_opened_observation_exact_schedule_source
         (tr:=tr) (net:=net) (v:=v)
         (t:=open_cutoff) (slot_no:=slot_no)
         Hexec Hhonest Hopened)
      as [opened [ev_fire [deadline [ev_sched
        [Hopened_slot
          [Hin_fire [Hfire_time [Hfire_output
            [Hin_sched [Hschedule_output Hschedule_before_fire]]]]]]]]]].
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadencePublicTimedParamsT
         (@timed_init_network CadencePublicTimedParamsT)
         net tr ev_sched Hexec Hin_sched)
      as [sched_pre [sched_post
        [sched_net_before [sched_net_after
          [Hsched_trace
            [Hsched_prefix [Hsched_step Hsched_suffix]]]]]]].
    assert
      (Hsched_execution :
        @initialized_timed_execution
          CadencePublicTimedParamsT
          (sched_pre ++ [ev_sched]) sched_net_after).
    {
      unfold initialized_timed_execution.
      eapply cadence_timed_step_star_snoc; eauto.
    }
    assert (Hin_sched_prefix : In ev_sched (sched_pre ++ [ev_sched])).
    {
      apply in_app_iff.
      right.
      simpl.
      auto.
    }
    pose proof
      (cadence_public_schedule_output_trace_source
         (tr:=sched_pre ++ [ev_sched]) (net:=sched_net_after)
         (v:=v) ev_sched opened deadline
         Hsched_execution Hhonest Hin_sched_prefix Hschedule_output)
      as Hschedule_source.
    pose proof
      (cadence_conductor_safety_schedule_config_wf Hconductor_env)
      as Hschedule_wf.
    destruct Hschedule_wf as
      [_Hwindow_size_positive
        [_Hreadiness_below_window
          [Hslot_numbers [_Hproposers_nodup _Hdeadlines_monotone]]]].
    pose proof
      (cadence_public_acs_decision_after_initial_window
         (tr:=tr) (net:=net) (window:=window) (pairs:=pairs)
         Hexec Hconductor_env Htarget_seen)
      as Htarget_after_initial.
    pose proof
      (acs_conductor_range_from_in_bounds
         (acs_conductor_decision_first_slot conductor_config pairs)
         (acs_conductor_window_size conductor_config)
         slot_no Hslot_in_target)
      as [Htarget_lower Htarget_upper].
    destruct Hschedule_source as
      [source_slot_no Hsource_initial Hopened_eq
      | source_decision source_window source_pairs source_slot_no
          Hin_source_prefix Hsource_output Hsource_slot Hopened_eq].
    {
      unfold
        acs_conductor_initial_window_slots,
        acs_conductor_window_slots
        in Hsource_initial.
      pose proof
        (acs_conductor_range_from_in_bounds
           1 (acs_conductor_window_size conductor_config)
           source_slot_no Hsource_initial)
        as [Hsource_positive Hsource_upper].
      subst opened.
      rewrite Hslot_numbers in Hopened_slot by exact Hsource_positive.
      subst source_slot_no.
      lia.
    }
    assert (Hin_source_full : In source_decision tr).
    {
      rewrite Hsched_trace.
      apply in_app_iff in Hin_source_prefix.
      apply in_app_iff.
      destruct Hin_source_prefix as [Hin_source_pre | Hin_source_sched].
      - left. exact Hin_source_pre.
      - right.
        simpl in Hin_source_sched |- *.
        destruct Hin_source_sched as [Heq | Hfalse].
        + left. exact Heq.
        + contradiction.
    }
    assert
      (Hsource_seen :
        cadence_public_acs_decision_seen
          tr source_window source_pairs).
    {
      exists v, source_decision.
      repeat split; assumption.
    }
    destruct
      (cadence_public_acs_decision_has_prior_local_proposal
         (tr:=tr) (net:=net)
         source_decision (v:=v) source_window source_pairs
         Hexec Hhonest Hin_source_full Hsource_output)
      as [source_proposal_slot [source_proposal_event
        [Hin_source_proposal
          [_Hsource_proposal_before Hsource_proposal_output]]]].
    pose proof
      (cadence_public_honest_acs_proposal_after_initial_window
         (tr:=tr) (net:=net) (v:=v)
         source_proposal_event source_window source_proposal_slot
         Hexec Hconductor_env Hhonest
         Hin_source_proposal Hsource_proposal_output)
      as [Hsource_window Hsource_after_initial].
    pose proof
      (cadence_public_acs_decision_after_initial_window
         (tr:=tr) (net:=net)
         (window:=source_window) (pairs:=source_pairs)
         Hexec Hconductor_env Hsource_seen)
      as Hsource_decision_after_initial.
    pose proof
      (acs_conductor_range_from_in_bounds
         (acs_conductor_decision_first_slot
            conductor_config source_pairs)
         (acs_conductor_window_size conductor_config)
         source_slot_no Hsource_slot)
      as [Hsource_lower Hsource_upper].
    assert (Hsource_slot_positive : 0 < source_slot_no) by lia.
    subst opened.
    rewrite Hslot_numbers in Hopened_slot by exact Hsource_slot_positive.
    subst source_slot_no.
    assert (Hsame_window : source_window = window).
    {
      destruct (Nat.lt_trichotomy source_window window)
        as [Hsource_before | [Hsame | Htarget_before]].
      - pose proof
          (cadence_public_acs_decision_first_slots_ordered_seen
             (tr:=tr) (net:=net)
             (window1:=source_window) (window2:=window)
             (pairs1:=source_pairs) (pairs2:=pairs)
             Hexec Hconductor_env Hsource_window Hsource_before
             Hsource_seen Htarget_seen).
        lia.
      - exact Hsame.
      - pose proof
          (cadence_public_acs_decision_first_slots_ordered_seen
             (tr:=tr) (net:=net)
             (window1:=window) (window2:=source_window)
             (pairs1:=pairs) (pairs2:=source_pairs)
             Hexec Hconductor_env Hwindow Htarget_before
             Htarget_seen Hsource_seen).
        lia.
    }
    subst source_window.
    assert
      (Hfirst :
        acs_conductor_decision_first_slot conductor_config source_pairs =
          acs_conductor_decision_first_slot conductor_config pairs).
    {
      eapply cadence_public_acs_decision_seen_agree; eauto.
    }
    exists source_pairs, source_decision.
    repeat split; try assumption.
    eapply
      (cadence_public_selected_window_decision_precedes_open
         (tr:=tr) (net:=net) (v:=v) (window:=window)
         source_pairs source_decision
         (slot_no:=slot_no) (open_cutoff:=open_cutoff));
      eauto.
  Qed.

  (** One ACS window already constructed by the finite recovery induction. *)
  Record CadencePublicRecoveryStage : Type := {
    cprs_window : nat;
    cprs_proposal_cutoff : GlobalTime;
    cprs_decision_cutoff : GlobalTime;
    cprs_pairs : list (Validator * nat);
  }.

  (**
    Slots whose completion may be needed while advancing [current_window].
    Earlier selected windows contribute all their slots; the current selected
    window contributes only its readiness prefix.  This is exactly the finite
    scheduled cover used by Conductor's [acs_conductor_ready] test.
  *)
  Definition cadence_public_recovery_stage_completion_slots
      (current_window : nat) (stage : CadencePublicRecoveryStage)
      : list nat :=
    if bool_decide (cprs_window stage = current_window) then
      acs_conductor_range_from
        (acs_conductor_decision_first_slot
           conductor_config (cprs_pairs stage))
        (acs_conductor_readiness_threshold conductor_config)
    else
      acs_conductor_window_slots
        conductor_config
        (acs_conductor_decision_first_slot
           conductor_config (cprs_pairs stage)).

  Definition cadence_public_recovery_completion_slots
      (current_window : nat)
      (stages : list CadencePublicRecoveryStage) : list nat :=
    acs_conductor_initial_window_slots conductor_config ++
    List.flat_map
      (cadence_public_recovery_stage_completion_slots current_window)
      stages.

  Definition cadence_public_recovery_stages_cover_through
      (current_window : nat)
      (stages : list CadencePublicRecoveryStage) : Prop :=
    forall window,
      2 <= window <= current_window ->
      exists stage,
        In stage stages /\ cprs_window stage = window.

  Definition cadence_public_recovery_stages_seen
      (tr : list CadencePublicEventT)
      (stages : list CadencePublicRecoveryStage) : Prop :=
    forall stage,
      In stage stages ->
      cadence_public_acs_decision_seen
        tr (cprs_window stage) (cprs_pairs stage).

  Definition cadence_public_recovery_stage_live
      (tr : list CadencePublicEventT)
      (stage : CadencePublicRecoveryStage) : Prop :=
    cadence_acs_all_honest_proposed_by_time
      tr (cprs_proposal_cutoff stage) (cprs_window stage) /\
    cadence_acs_common_decision_by
      tr (cprs_proposal_cutoff stage) (cprs_decision_cutoff stage)
      (cprs_window stage) (cprs_pairs stage).

  Definition cadence_public_recovery_stages_live
      (tr : list CadencePublicEventT)
      (stages : list CadencePublicRecoveryStage) : Prop :=
    forall stage,
      In stage stages ->
      cadence_public_recovery_stage_live tr stage.

  Definition cadence_public_recovery_stages_bounded_by
      (proposal_cutoff decision_cutoff : GlobalTime)
      (stages : list CadencePublicRecoveryStage) : Prop :=
    forall stage,
      In stage stages ->
      cprs_proposal_cutoff stage <= proposal_cutoff /\
      cprs_decision_cutoff stage <= decision_cutoff.

  Definition cadence_public_recovery_stages_no_later_than
      (current_window : nat)
      (stages : list CadencePublicRecoveryStage) : Prop :=
    forall stage,
      In stage stages ->
      2 <= cprs_window stage <= current_window.

  (**
    Trace-derived provenance for slots scheduled no later than [max_window].
    The initial window is fixed by configuration; every later source carries
    the ACS decision that selected its contiguous window.
  *)
  Definition cadence_public_slot_selected_through
      (tr : list CadencePublicEventT)
      (max_window candidate : nat) : Prop :=
    In candidate
      (acs_conductor_initial_window_slots conductor_config) \/
    exists source_window source_pairs,
      2 <= source_window /\
      source_window <= max_window /\
      cadence_public_acs_decision_seen tr source_window source_pairs /\
      In candidate
        (acs_conductor_window_slots
           conductor_config
           (acs_conductor_decision_first_slot
              conductor_config source_pairs)).

  Lemma cadence_public_seen_prefix_has_recovery_stages
      (tr : list CadencePublicEventT)
      (current_window : nat) :
    (forall window,
      2 <= window <= current_window ->
      exists pairs,
        cadence_public_acs_decision_seen tr window pairs) ->
    exists stages,
      cadence_public_recovery_stages_cover_through
        current_window stages /\
      cadence_public_recovery_stages_seen tr stages /\
      cadence_public_recovery_stages_no_later_than
        current_window stages.
  Proof using Type.
    induction current_window as [|current_window IH]; intros Hseen.
    {
      exists [].
      split.
      - intros window Hwindow. lia.
      - split.
        + intros stage Hstage. contradiction.
        + intros stage Hstage. contradiction.
    }
    destruct (decide (2 <= S current_window)) as [Hcurrent | Hbefore_two].
    2: {
      exists [].
      split.
      - intros window Hwindow. lia.
      - split.
        + intros stage Hstage. contradiction.
        + intros stage Hstage. contradiction.
    }
    destruct
      (IH
         (fun window Hwindow =>
           Hseen window ltac:(lia)))
      as [stages [Hcovers [Hstages_seen Hstages_bounded]]].
    destruct (Hseen (S current_window) ltac:(lia))
      as [pairs Hpairs_seen].
    set
      (stage :=
        {| cprs_window := S current_window;
           cprs_proposal_cutoff := 0;
           cprs_decision_cutoff := 0;
           cprs_pairs := pairs |}).
    exists (stage :: stages).
    split.
    - intros window Hwindow.
      destruct (decide (window = S current_window)) as [Heq | Hneq].
      + subst window.
        exists stage.
        split; simpl; auto.
      + destruct (Hcovers window ltac:(lia)) as [old [Hin Hold]].
        exists old.
        split; simpl; auto.
    - split.
      + intros candidate Hcandidate.
        simpl in Hcandidate.
        destruct Hcandidate as [Heq | Hin].
        * subst candidate.
          exact Hpairs_seen.
        * exact (Hstages_seen candidate Hin).
      + intros candidate Hcandidate.
        simpl in Hcandidate.
        destruct Hcandidate as [Heq | Hin].
        * subst candidate. subst stage. simpl. lia.
        * pose proof (Hstages_bounded candidate Hin). lia.
  Qed.

  (** The executable Conductor history supplies one witnessed ACS decision for
      every window that the local state has entered.  The cutoffs are irrelevant
      for this structural use of recovery stages, so they are set to zero. *)
  Lemma cadence_public_history_has_recovery_stages
      (tr : list CadencePublicEventT)
      (conductor : AcsConductorState) :
    CadenceConductorPublicHistory tr conductor ->
    exists stages,
      cadence_public_recovery_stages_cover_through
        (acs_current_window conductor) stages /\
      cadence_public_recovery_stages_seen tr stages /\
      cadence_public_recovery_stages_no_later_than
        (acs_current_window conductor) stages.
  Proof using Type.
    intros Hhistory.
    assert
      (Hbuild :
        forall current_window,
          (forall window,
            2 <= window <= current_window ->
            exists pairs,
              cadence_public_acs_decision_seen tr window pairs) ->
          exists stages,
            cadence_public_recovery_stages_cover_through
              current_window stages /\
            cadence_public_recovery_stages_seen tr stages /\
            cadence_public_recovery_stages_no_later_than
              current_window stages).
    {
      induction current_window as [|current_window IH]; intros Hseen.
      {
        exists [].
        split.
        - intros window Hwindow. lia.
        - split.
          + intros stage Hstage. contradiction.
          + intros stage Hstage. contradiction.
      }
      destruct (decide (2 <= S current_window)) as [Hcurrent | Hbefore_two].
      2: {
        exists [].
        split.
        - intros window Hwindow. lia.
        - split.
          + intros stage Hstage. contradiction.
          + intros stage Hstage. contradiction.
      }
      destruct
        (IH
           (fun window Hwindow =>
             Hseen window ltac:(lia)))
        as [stages [Hcovers [Hstages_seen Hstages_bounded]]].
      destruct (Hseen (S current_window) ltac:(lia))
        as [pairs Hpairs_seen].
      set
        (stage :=
          {| cprs_window := S current_window;
             cprs_proposal_cutoff := 0;
             cprs_decision_cutoff := 0;
             cprs_pairs := pairs |}).
      exists (stage :: stages).
      split.
      - intros window Hwindow.
        destruct (decide (window = S current_window)) as [Heq | Hneq].
        + subst window.
          exists stage.
          split; simpl; auto.
        + destruct (Hcovers window ltac:(lia)) as [old [Hin Hold]].
          exists old.
          split; simpl; auto.
      - split.
        + intros candidate Hcandidate.
          simpl in Hcandidate.
          destruct Hcandidate as [Heq | Hin].
          * subst candidate.
            exact Hpairs_seen.
          * exact (Hstages_seen candidate Hin).
        + intros candidate Hcandidate.
          simpl in Hcandidate.
          destruct Hcandidate as [Heq | Hin].
          * subst candidate. subst stage. simpl. lia.
          * pose proof (Hstages_bounded candidate Hin). lia.
    }
    apply Hbuild.
    intros window Hwindow.
    destruct
      (cadence_public_history_entered_windows_scheduled
         Hhistory (window:=window) (proj1 Hwindow) (proj2 Hwindow))
      as [pairs [Hseen _Hscheduled]].
    exists pairs.
    exact Hseen.
  Qed.

  Definition cadence_public_recovery_completion_base
      (proposal_cutoff decision_cutoff : GlobalTime)
      (pairs : list (Validator * nat)) : GlobalTime :=
    Nat.max
      (Nat.max proposal_cutoff decision_cutoff)
      (slot_start network_delta
         (acs_slot_at conductor_config
            (acs_conductor_decision_first_slot conductor_config pairs +
             acs_conductor_readiness_threshold conductor_config - 1))).

  Definition cadence_public_recovery_completion_cutoff
      (conductor_open_lag mvba_latency : nat)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (pairs : list (Validator * nat)) : GlobalTime :=
    cadence_public_recovery_completion_base
      proposal_cutoff decision_cutoff pairs +
    cadence_open_to_complete_bound
      phase_gap conductor_open_lag mvba_latency.

  Lemma cadence_public_recovery_stage_slot_in_completion_cover
      (current_window : nat)
      (stages : list CadencePublicRecoveryStage)
      (stage : CadencePublicRecoveryStage) (slot_no : nat) :
    In stage stages ->
    In slot_no
      (cadence_public_recovery_stage_completion_slots
         current_window stage) ->
    In slot_no
      (cadence_public_recovery_completion_slots
         current_window stages).
  Proof using Type.
    intros Hstage Hslot.
    unfold cadence_public_recovery_completion_slots.
    apply in_app_iff.
    right.
    apply in_flat_map.
    exists stage.
    split; assumption.
  Qed.

  (**
    The stage list covers every scheduled slot that can contribute to the
    current readiness test.  A scheduled slot is sourced either from the
    initial window or from an ACS decision no later than the current window.
    Decision agreement identifies that source with the corresponding stage.
  *)
  Lemma cadence_public_recovery_completion_slots_cover_history
      (tr : list CadencePublicEventT)
      (current_window : nat)
      (current_pairs : list (Validator * nat))
      (stages : list CadencePublicRecoveryStage)
      (conductor : AcsConductorState) (slot_no : nat) :
    CadenceConductorSafetyEnvironment tr ->
    2 <= current_window ->
    0 < acs_conductor_readiness_threshold conductor_config ->
    cadence_public_acs_decision_seen
      tr current_window current_pairs ->
    cadence_public_recovery_stages_cover_through
      current_window stages ->
    cadence_public_recovery_stages_seen tr stages ->
    CadenceConductorPublicHistory tr conductor ->
    acs_current_window conductor = current_window ->
    acs_conductor_member
      slot_no (acs_scheduled_slots conductor) = true ->
    slot_no <=
      acs_conductor_decision_first_slot conductor_config current_pairs +
      acs_conductor_readiness_threshold conductor_config - 1 ->
    In slot_no
      (cadence_public_recovery_completion_slots
         current_window stages).
  Proof using Type.
    intros Henv Hwindow Hthreshold_positive Hcurrent_seen Hcovers Hseen
      Hhistory Hcurrent Hscheduled Hbefore_readiness.
    destruct
      (cadence_public_history_scheduled_slots_sourced
         Hhistory slot_no Hscheduled)
      as [Hinitial | [source_window [source_pairs
        [Hsource_two [Hsource_current [Hsource_seen Hsource_slot]]]]]].
    {
      unfold cadence_public_recovery_completion_slots.
      apply in_app_iff.
      left.
      exact Hinitial.
    }
    rewrite Hcurrent in Hsource_current.
    destruct (Hcovers source_window)
      as [stage [Hstage Hstage_window]].
    {
      lia.
    }
    pose proof (Hseen stage Hstage) as Hstage_seen.
    rewrite Hstage_window in Hstage_seen.
    assert
      (Hsource_first :
        acs_conductor_decision_first_slot conductor_config source_pairs =
        acs_conductor_decision_first_slot
          conductor_config (cprs_pairs stage)).
    {
      eapply cadence_public_acs_decision_seen_agree;
        eauto.
    }
    eapply cadence_public_recovery_stage_slot_in_completion_cover.
    {
      exact Hstage.
    }
    unfold cadence_public_recovery_stage_completion_slots.
    destruct (bool_decide (cprs_window stage = current_window)) eqn:Heq.
    {
      apply bool_decide_eq_true in Heq.
      rewrite Hstage_window in Heq.
      subst source_window.
      assert
        (Hcurrent_first :
          acs_conductor_decision_first_slot conductor_config current_pairs =
          acs_conductor_decision_first_slot
            conductor_config (cprs_pairs stage)).
      {
        eapply cadence_public_acs_decision_seen_agree.
        {
          exact Henv.
        }
        {
          exact Hcurrent_seen.
        }
        {
          rewrite <- Heq.
          exact Hstage_seen.
        }
      }
      apply acs_conductor_range_from_in_bounds_complete.
      {
        unfold acs_conductor_window_slots in Hsource_slot.
        pose proof
          (acs_conductor_range_from_in_bounds
             (acs_conductor_decision_first_slot
                conductor_config source_pairs)
             (acs_conductor_window_size conductor_config)
             slot_no Hsource_slot)
          as [Hlower _Hupper].
        rewrite Hsource_first in Hlower.
        exact Hlower.
      }
      {
        rewrite <- Hcurrent_first.
        lia.
      }
    }
    {
      apply bool_decide_eq_false in Heq.
      unfold acs_conductor_window_slots.
      rewrite <- Hsource_first.
      exact Hsource_slot.
    }
  Qed.

  Lemma cadence_public_recovery_stage_completion_slot_bounds
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (current_window : nat)
      (current_pairs : list (Validator * nat))
      (stage : CadencePublicRecoveryStage) (slot_no : nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    0 < acs_conductor_readiness_threshold conductor_config ->
    cadence_public_acs_decision_seen
      tr current_window current_pairs ->
    cadence_public_acs_decision_seen
      tr (cprs_window stage) (cprs_pairs stage) ->
    2 <= cprs_window stage <= current_window ->
    In slot_no
      (cadence_public_recovery_stage_completion_slots
         current_window stage) ->
    0 < slot_no /\
    slot_no <=
      acs_conductor_decision_first_slot conductor_config current_pairs +
      acs_conductor_readiness_threshold conductor_config - 1.
  Proof using Type EqDecision1.
    intros Hexec Henv Hthreshold_positive Hcurrent_seen Hstage_seen
      Hstage_window Hslot.
    unfold cadence_public_recovery_stage_completion_slots in Hslot.
    destruct (bool_decide (cprs_window stage = current_window)) eqn:Heq.
    {
      apply bool_decide_eq_true in Heq.
      subst current_window.
      pose proof
        (cadence_public_acs_decision_seen_agree
           Henv Hstage_seen Hcurrent_seen)
        as Hfirst.
      pose proof
        (acs_conductor_range_from_in_bounds
           (acs_conductor_decision_first_slot
              conductor_config (cprs_pairs stage))
           (acs_conductor_readiness_threshold conductor_config)
           slot_no Hslot)
        as [Hlower Hupper].
      assert
        (Hfirst_positive :
          0 < acs_conductor_decision_first_slot
                conductor_config (cprs_pairs stage)).
      {
        destruct Hstage_seen as
          [v [ev [Hhonest [Hin_ev Hdecision]]]].
        eapply cadence_conductor_safety_acs_decisions_positive;
          eauto.
      }
      split;
        lia.
    }
    {
      apply bool_decide_eq_false in Heq.
      assert (Hstage_before : cprs_window stage < current_window) by lia.
      pose proof
        (cadence_public_acs_decision_first_slots_ordered_seen
           (tr:=tr) (net:=net)
           (window1:=cprs_window stage) (window2:=current_window)
           (pairs1:=cprs_pairs stage) (pairs2:=current_pairs)
           Hexec Henv (proj1 Hstage_window) Hstage_before
           Hstage_seen Hcurrent_seen)
        as Hfirst_ordered.
      unfold acs_conductor_window_slots in Hslot.
      pose proof
        (acs_conductor_range_from_in_bounds
           (acs_conductor_decision_first_slot
              conductor_config (cprs_pairs stage))
           (acs_conductor_window_size conductor_config)
           slot_no Hslot)
        as [Hlower Hupper].
      assert
        (Hfirst_positive :
          0 < acs_conductor_decision_first_slot
                conductor_config (cprs_pairs stage)).
      {
        destruct Hstage_seen as
          [v [ev [Hhonest [Hin_ev Hdecision]]]].
        eapply cadence_conductor_safety_acs_decisions_positive;
          eauto.
      }
      split;
        lia.
    }
  Qed.

  Lemma cadence_public_recovery_completion_slot_bounds
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (current_window : nat)
      (current_pairs : list (Validator * nat))
      (stages : list CadencePublicRecoveryStage)
      (slot_no : nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    0 < acs_conductor_readiness_threshold conductor_config ->
    cadence_public_acs_decision_seen
      tr current_window current_pairs ->
    cadence_public_recovery_stages_seen tr stages ->
    cadence_public_recovery_stages_no_later_than
      current_window stages ->
    In slot_no
      (cadence_public_recovery_completion_slots
         current_window stages) ->
    0 < slot_no /\
    slot_no <=
      acs_conductor_decision_first_slot conductor_config current_pairs +
      acs_conductor_readiness_threshold conductor_config - 1.
  Proof using Type EqDecision1.
    intros Hexec Henv Hthreshold Hcurrent_seen Hstages_seen
      Hstages_bounded Hslot.
    unfold cadence_public_recovery_completion_slots in Hslot.
    apply in_app_iff in Hslot.
    destruct Hslot as [Hinitial | Hstage_slot].
    {
      unfold
        acs_conductor_initial_window_slots,
        acs_conductor_window_slots
        in Hinitial.
      pose proof
        (acs_conductor_range_from_in_bounds
           1 (acs_conductor_window_size conductor_config)
           slot_no Hinitial)
        as [Hlower Hupper].
      pose proof
        (cadence_public_acs_decision_after_initial_window
           (tr:=tr) (net:=net)
           (window:=current_window) (pairs:=current_pairs)
           Hexec Henv Hcurrent_seen)
        as Hcurrent_after_initial.
      split; lia.
    }
    apply in_flat_map in Hstage_slot.
    destruct Hstage_slot as [stage [Hstage Hslot]].
    eapply cadence_public_recovery_stage_completion_slot_bounds;
      eauto.
  Qed.

  (**
    Every slot in the exact recovery cover completes by one common cutoff.
    The proof invokes one-shot Chorus liveness separately for each slot.  Its
    opening and completion deadlines are bounded by the current ACS cutoffs
    and the current readiness slot; prior stages contribute no later cutoffs
    and no numerically later slots.
  *)
  Lemma cadence_public_recovery_completion_slots_completed_by_cutoff
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (current_window : nat)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (current_pairs : list (Validator * nat))
      (stages : list CadencePublicRecoveryStage) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    2 <= current_window ->
    cadence_public_acs_decision_seen
      tr current_window current_pairs ->
    cadence_public_recovery_stages_seen tr stages ->
    cadence_public_recovery_stages_live tr stages ->
    cadence_public_recovery_stages_bounded_by
      proposal_cutoff decision_cutoff stages ->
    cadence_public_recovery_stages_no_later_than
      current_window stages ->
    GST <=
      cadence_public_recovery_completion_base
        proposal_cutoff decision_cutoff current_pairs ->
    cadence_public_recovery_completion_cutoff
      conductor_open_lag mvba_latency
      proposal_cutoff decision_cutoff current_pairs <= tn_time net ->
    forall v slot_no,
      node_is_honest v = true ->
      In slot_no
        (cadence_public_recovery_completion_slots
           current_window stages) ->
      cadence_slot_completed_by_time
        tr
        (cadence_public_recovery_completion_cutoff
           conductor_open_lag mvba_latency
           proposal_cutoff decision_cutoff current_pairs)
        v slot_no.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hwindow Hcurrent_seen Hstages_seen
      Hstages_live Hstages_bounded Hstages_windows HGST_base
      Hhorizon v slot_no Hhonest Hin_cover.
    pose proof
      (cadence_public_readiness_threshold_positive Henv)
      as Hthreshold_positive.
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor_env.
    set
      (readiness_slot :=
        acs_conductor_decision_first_slot
          conductor_config current_pairs +
        acs_conductor_readiness_threshold conductor_config - 1).
    set
      (base :=
        cadence_public_recovery_completion_base
          proposal_cutoff decision_cutoff current_pairs).
    change (GST <= base) in HGST_base.
    set
      (completion_cutoff :=
        cadence_public_recovery_completion_cutoff
          conductor_open_lag mvba_latency
          proposal_cutoff decision_cutoff current_pairs).
    change (completion_cutoff <= tn_time net) in Hhorizon.
    assert (Hreadiness_positive : 0 < readiness_slot).
    {
      pose proof
        (cadence_public_acs_decision_after_initial_window
           (tr:=tr) (net:=net) (window:=current_window)
           (pairs:=current_pairs) Hexec Hconductor_env Hcurrent_seen)
        as Hcurrent_after_initial.
      subst readiness_slot.
      lia.
    }
    assert
      (Hslot_start_before_base :
        forall candidate,
          0 < candidate ->
          candidate <= readiness_slot ->
          slot_start network_delta
            (acs_slot_at conductor_config candidate) <= base).
    {
      intros candidate Hcandidate_positive Hcandidate_before.
      pose proof
        (cadence_public_liveness_recovery_timing Henv)
        as Htiming.
      subst base.
      unfold cadence_public_recovery_completion_base.
      fold readiness_slot.
      rewrite
        (cadence_public_periodic_slot_starts
           Htiming Hcandidate_positive).
      rewrite
        (cadence_public_periodic_slot_starts
           Htiming Hreadiness_positive).
      eapply Nat.le_trans with
        (m := (readiness_slot - 1) * slot_period).
      {
        nia.
      }
      apply Nat.le_max_r.
    }
    apply in_app_iff in Hin_cover.
    destruct Hin_cover as [Hinitial | Hselected].
    {
      assert (Hslot_positive : 0 < slot_no).
      {
        eapply acs_conductor_window_slots_positive
          with (first:=1).
        {
          lia.
        }
        {
          exact Hinitial.
        }
      }
      assert (Hslot_before_readiness : slot_no <= readiness_slot).
      {
        unfold acs_conductor_initial_window_slots,
          acs_conductor_window_slots in Hinitial.
        pose proof
          (acs_conductor_range_from_in_bounds
             1 (acs_conductor_window_size conductor_config)
             slot_no Hinitial)
          as [_Hlower Hupper].
        pose proof
          (cadence_public_acs_decision_after_initial_window
             (tr:=tr) (net:=net) (window:=current_window)
             (pairs:=current_pairs) Hexec Hconductor_env Hcurrent_seen)
          as Hcurrent_after_initial.
        subst readiness_slot.
        lia.
      }
      set
        (deadline :=
          cadence_public_one_shot_completion_deadline
            GST timer_lag mvba_latency
            (cadence_public_initial_slot_open_cutoff
               GST timer_lag slot_no)
            (acs_slot_at conductor_config slot_no)).
      assert (Hdeadline : deadline <= completion_cutoff).
      {
        subst deadline completion_cutoff.
        unfold cadence_public_recovery_completion_cutoff.
        eapply Nat.le_trans.
        {
          eapply cadence_public_one_shot_completion_deadline_from_base.
          {
            exact Henv.
          }
          {
            eapply cadence_public_positive_slot_deadline_covers_network_delta.
            {
              exact (cadence_public_liveness_slot_schedule Henv).
            }
            {
              exact Hslot_positive.
            }
          }
          {
            subst base.
            exact HGST_base.
          }
          {
            eapply Hslot_start_before_base;
              eauto.
          }
          {
            eapply Nat.le_trans.
            {
              eapply cadence_public_initial_slot_open_cutoff_from_base.
              exact Henv.
            }
            apply Nat.add_le_mono_r.
            apply Nat.max_lub.
            {
              exact HGST_base.
            }
            {
              eapply Hslot_start_before_base;
                eauto.
            }
          }
        }
        unfold cadence_public_recovery_completion_base.
        reflexivity.
      }
      assert (Hdeadline_horizon : deadline <= tn_time net) by lia.
      pose proof
        (cadence_public_initial_window_slot_completed
           (source_trace:=tr) (source_net:=net)
           slot_no (receiver:=v)
           Hexec Hsafety Henv Hinitial Hdeadline_horizon Hhonest)
        as Hcompleted.
      destruct Hcompleted as [ev [Hin_ev [Htime Hout]]].
      exists ev.
      repeat split; try assumption.
      lia.
    }
    apply in_flat_map in Hselected.
    destruct Hselected as [stage [Hstage Hslot]].
    pose proof (Hstages_seen stage Hstage) as Hstage_seen.
    pose proof (Hstages_live stage Hstage) as Hstage_live.
    destruct Hstage_live as [Hstage_proposals Hstage_common].
    pose proof (Hstages_bounded stage Hstage)
      as [Hstage_proposal_bound Hstage_decision_bound].
    pose proof (Hstages_windows stage Hstage) as Hstage_window.
    pose proof
      (cadence_public_recovery_stage_completion_slot_bounds
         (tr:=tr) (net:=net)
         (current_window:=current_window)
         (current_pairs:=current_pairs)
         stage slot_no
         Hexec Hconductor_env Hthreshold_positive Hcurrent_seen
         Hstage_seen Hstage_window Hslot)
      as [Hslot_positive Hslot_before_readiness].
    assert
      (Hin_stage_window :
        In slot_no
          (acs_conductor_window_slots
             conductor_config
             (acs_conductor_decision_first_slot
                conductor_config (cprs_pairs stage)))).
    {
      unfold cadence_public_recovery_stage_completion_slots in Hslot.
      destruct
        (bool_decide (cprs_window stage = current_window)) eqn:Heq.
      {
        apply bool_decide_eq_true in Heq.
        unfold acs_conductor_window_slots.
        pose proof
          (cadence_public_slot_schedule_config_wf
             (cadence_public_liveness_slot_schedule Henv))
          as [_Hwindow_positive [Hthreshold_below _Hschedule_wf]].
        pose proof
          (acs_conductor_range_from_in_bounds
             (acs_conductor_decision_first_slot
                conductor_config (cprs_pairs stage))
             (acs_conductor_readiness_threshold conductor_config)
             slot_no Hslot)
          as [Hlower Hupper].
        apply acs_conductor_range_from_in_bounds_complete;
          lia.
      }
      {
        exact Hslot.
      }
    }
    set
      (stage_open_cutoff :=
        Nat.max
          (Nat.max
             (cprs_proposal_cutoff stage)
             (cprs_decision_cutoff stage))
          (slot_start network_delta
             (acs_slot_at conductor_config slot_no)) +
        conductor_open_lag).
    set
      (stage_deadline :=
        cadence_public_one_shot_completion_deadline
          GST timer_lag mvba_latency stage_open_cutoff
          (acs_slot_at conductor_config slot_no)).
    assert (Hstage_deadline : stage_deadline <= completion_cutoff).
    {
      subst stage_deadline completion_cutoff.
      unfold cadence_public_recovery_completion_cutoff.
      eapply Nat.le_trans.
      {
        eapply cadence_public_one_shot_completion_deadline_from_base.
        {
          exact Henv.
        }
        {
          eapply cadence_public_positive_slot_deadline_covers_network_delta.
          {
            exact (cadence_public_liveness_slot_schedule Henv).
          }
          {
            exact Hslot_positive.
          }
        }
        {
          subst base.
          exact HGST_base.
        }
        {
          eapply Hslot_start_before_base;
            eauto.
        }
        {
          subst stage_open_cutoff.
          apply Nat.add_le_mono_r.
          apply Nat.max_lub.
          {
            eapply Nat.le_trans.
            {
              apply Nat.max_le_compat;
                eassumption.
            }
            unfold base, cadence_public_recovery_completion_base.
            apply Nat.le_max_l.
          }
          {
            eapply Hslot_start_before_base;
              eauto.
          }
        }
      }
      reflexivity.
    }
    assert (Hstage_deadline_horizon : stage_deadline <= tn_time net)
      by lia.
    pose proof
      (cadence_public_selected_window_all_honest_completed
         (tr:=tr) (net:=net)
         (proposal_cutoff:=cprs_proposal_cutoff stage)
         (decision_cutoff:=cprs_decision_cutoff stage)
         (window:=cprs_window stage) (pairs:=cprs_pairs stage)
         slot_no
         Hexec Hsafety Henv (proj1 Hstage_window)
         Hstage_proposals Hstage_common Hin_stage_window
         Hstage_deadline_horizon (v:=v) Hhonest)
      as Hcompleted.
    change
      (cadence_slot_completed_by_time
         tr stage_deadline v slot_no)
      in Hcompleted.
    destruct Hcompleted as [ev [Hin_ev [Htime Hout]]].
    exists ev.
    repeat split; try assumption.
    lia.
  Qed.

  (**
    Executable successor-window progress for one honest validator.  Once the
    validator has received the current ACS decision and every scheduled slot
    through the next readiness point has completed, the completion handler
    either emits the next ACS proposal or the validator has already entered a
    later window.  In both cases the proposal is recovered from the trace.
  *)
  Lemma cadence_public_completed_cover_proposes_successor_by_time
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (decision_cutoff completion_cutoff : GlobalTime)
      (v : Validator) (window : nat)
      (pairs : list (Validator * nat))
      (completion_slots : list nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    2 <= window ->
    node_is_honest v = true ->
    cadence_acs_decision_output_by
      tr decision_cutoff v window pairs ->
    In
      (acs_conductor_decision_first_slot conductor_config pairs +
       acs_conductor_readiness_threshold conductor_config - 1)
      completion_slots ->
    (forall slot_no,
      In slot_no completion_slots ->
      cadence_slot_completed_by_time
        tr completion_cutoff v slot_no) ->
    (forall conductor scheduled_slot,
      CadenceConductorPublicHistory tr conductor ->
      acs_current_window conductor = window ->
      acs_conductor_member
        scheduled_slot (acs_scheduled_slots conductor) = true ->
      scheduled_slot <=
        acs_conductor_decision_first_slot conductor_config pairs +
        acs_conductor_readiness_threshold conductor_config - 1 ->
      In scheduled_slot completion_slots) ->
    exists next_first_slot,
      cadence_acs_proposed_by_time
        tr completion_cutoff v (S window) next_first_slot.
  Proof using Type EqDecision1.
    intros Hexec Henv Hwindow Hhonest Hdecision
      Hreadiness_slot_in Hcompleted Hcompletion_cover.
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor_env.
    pose proof
      (cadence_public_liveness_slot_schedule Henv)
      as Hschedule.
    pose proof
      (cadence_public_slot_schedule_config_wf Hschedule)
      as Hconfig_wf.
    destruct Hconfig_wf
      as [Hwindow_positive [Hthreshold_below_window Hschedule_wf]].
    pose proof
      (cadence_public_readiness_threshold_positive Henv)
      as Hthreshold_positive.
    set
      (first_slot :=
        acs_conductor_decision_first_slot conductor_config pairs).
    set
      (readiness_slot :=
        first_slot +
          acs_conductor_readiness_threshold conductor_config - 1).
    set
      (last_slot :=
        first_slot +
          acs_conductor_window_size conductor_config - 1).
    destruct Hdecision as
      [ev_decision
        [Hin_decision [Hdecision_time Hdecision_output]]].
    assert
      (Hseen :
        cadence_public_acs_decision_seen tr window pairs).
    {
      exists v, ev_decision.
      repeat split; assumption.
    }
    pose proof
      (cadence_conductor_safety_acs_decisions_positive
         Hconductor_env
         (v:=v) ev_decision window pairs
         Hhonest Hin_decision Hdecision_output)
      as Hfirst_slot_positive.
    change (0 < first_slot) in Hfirst_slot_positive.
    assert (Hreadiness_slot_positive : 0 < readiness_slot).
    {
      subst readiness_slot.
      lia.
    }
    assert (Hlast_slot_positive : 0 < last_slot).
    {
      subst last_slot.
      lia.
    }
    assert
      (Hcompletion_slots :
        forall slot_no,
          In slot_no completion_slots ->
          cadence_slot_completed_by_time
            tr completion_cutoff v slot_no).
    {
      intros slot_no Hin_slot.
      exact (Hcompleted slot_no Hin_slot).
    }
    destruct
      (cadence_public_completed_slots_event_witnesses_with_sources
         (tr:=tr) (t:=completion_cutoff) (v:=v) completion_slots
         Hcompletion_slots)
      as [completion_events
        [Hevent_for_slot [Hevent_source Hevents_trace]]].
    assert (Hcompletion_slots_nonempty : completion_slots <> []).
    {
      intros Hempty.
      rewrite Hempty in Hreadiness_slot_in.
      contradiction.
    }
    assert (Hcompletion_events_nonempty : completion_events <> []).
    {
      intros Hevents_empty.
      destruct completion_slots as [|slot_no rest].
      {
        contradiction.
      }
      destruct
        (Hevent_for_slot slot_no (or_introl eq_refl))
        as [ev [Hin_event _Hout]].
      rewrite Hevents_empty in Hin_event.
      contradiction.
    }
    destruct
      (timed_event_list_latest
         (events:=completion_events) Hcompletion_events_nonempty)
      as [latest [Hlatest_in Hlatest_max]].
    destruct (Hevents_trace latest Hlatest_in)
      as [Hlatest_trace Hlatest_time].
    destruct (Hevent_source latest Hlatest_in)
      as [latest_slot [Hlatest_slot_in Hlatest_output]].
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadencePublicTimedParamsT
         (@timed_init_network CadencePublicTimedParamsT)
         net tr latest Hexec Hlatest_trace)
      as (pre & post & net_before & net_after
        & Htr & Hprefix & Hstep & Hsuffix).
    assert
      (Hprefix_execution :
        @initialized_timed_execution
          CadencePublicTimedParamsT (pre ++ [latest]) net_after).
    {
      unfold initialized_timed_execution.
      eapply cadence_timed_step_star_snoc;
        eauto.
    }
    assert
      (Hprefix_completions :
        forall slot_no,
          In slot_no completion_slots ->
          cadence_slot_completed_by_time
            (pre ++ [latest]) (te_time latest) v slot_no).
    {
      intros slot_no Hin_slot.
      destruct (Hevent_for_slot slot_no Hin_slot)
        as [ev [Hin_events Hout]].
      destruct (Hevents_trace ev Hin_events)
        as [Hin_trace _Htime].
      assert (Hev_before : te_time ev <= te_time latest).
      {
        apply Hlatest_max.
        exact Hin_events.
      }
      destruct
        (cadence_event_before_or_same_split_in_prefix
           (tr:=tr) pre (post:=post)
           (ev_middle:=latest) ev
           (net_before_middle:=net_before)
           (net_after_middle:=net_after) (net_final:=net)
           Htr Hstep Hsuffix Hin_trace Hev_before)
        as [Hin_pre | Heq].
      {
        exists ev.
        split.
        {
          apply in_app_iff.
          left.
          exact Hin_pre.
        }
        split; assumption.
      }
      {
        subst ev.
        exists latest.
        split.
        {
          apply in_app_iff.
          right.
          simpl.
          left.
          reflexivity.
        }
        split; [lia | exact Hout].
      }
    }
    assert
      (Hreadiness_completed :
        cadence_slot_completed_by_time
          tr (te_time latest) v readiness_slot).
    {
      destruct
        (Hprefix_completions readiness_slot Hreadiness_slot_in)
        as [ev [Hin_ev [Htime_ev Hout_ev]]].
      exists ev.
      split.
      {
        rewrite Htr.
        apply in_app_iff in Hin_ev.
        apply in_app_iff.
        destruct Hin_ev as [Hin_ev | Hin_ev].
        {
          left.
          exact Hin_ev.
        }
        {
          right.
          simpl in Hin_ev |- *.
          destruct Hin_ev as [Heq | Hin_empty].
          {
            left.
            exact Heq.
          }
          {
            contradiction.
          }
        }
      }
      split; assumption.
    }
    assert
      (Hreadiness_opened :
        cadence_slot_opened_by_time
          tr (te_time latest) v
          (acs_slot_at conductor_config readiness_slot)).
    {
      eapply cadence_slot_number_opened_as_canonical_by_time.
      {
        exact Hexec.
      }
      {
        exact Hconductor_env.
      }
      {
        exact Hhonest.
      }
      {
        eapply cadence_completed_observation_implies_opened_by_time;
          eauto.
      }
    }
    assert
      (Hreadiness_in_target :
        In readiness_slot
          (acs_conductor_window_slots conductor_config first_slot)).
    {
      unfold acs_conductor_window_slots.
      apply acs_conductor_range_from_in_bounds_complete;
        lia.
    }
    assert
      (Hreadiness_number_opened :
        cadence_slot_number_opened_by_time
          tr (te_time latest) v readiness_slot).
    {
      exists (acs_slot_at conductor_config readiness_slot).
      split.
      {
        destruct Hschedule_wf as
          [Hslot_numbers [_Hproposers_nodup _Hdeadlines_monotone]].
        apply Hslot_numbers.
        exact Hreadiness_slot_positive.
      }
      {
        exact Hreadiness_opened.
      }
    }
    assert
      (Hdecision_before_latest :
        te_time ev_decision < te_time latest).
    {
      eapply
        (cadence_public_selected_window_decision_precedes_open
           (tr:=tr) (net:=net) (v:=v)
           (window:=window)
           pairs ev_decision
           (slot_no:=readiness_slot)
           (open_cutoff:=te_time latest));
        eauto.
    }
    assert (Hin_decision_pre : In ev_decision pre).
    {
      eapply cadence_event_strictly_before_split_in_prefix;
        eauto.
    }
    destruct
      (cadence_public_acs_decision_has_prior_local_proposal
         (tr:=pre) (net:=net_before)
         ev_decision (v:=v) window pairs
         Hprefix Hhonest Hin_decision_pre Hdecision_output)
      as [prior_first_slot [ev_prior_proposal
        [Hin_prior_proposal
          [Hprior_proposal_time Hprior_proposal_output]]]].
    destruct
      (cadence_public_prior_proposal_then_decision_enters_window_minimal
         (tr:=pre) (net:=net_before)
         (v:=v) (window:=window) pairs ev_decision
         Hprefix Hwindow Hhonest Hin_decision_pre Hdecision_output
         (ex_intro _ prior_first_slot
            (ex_intro _ ev_prior_proposal
               (conj Hin_prior_proposal
                  (conj Hprior_proposal_time
                     Hprior_proposal_output)))))
      as [st_before [Hstate_before Hcurrent_before]].
    destruct
      (cadence_timed_step_completed_same_current_ready_next_member
         (net:=net_before) (net':=net_after) (ev:=latest)
         v (st:=st_before) latest_slot
         Hstep Hstate_before Hlatest_output)
      as [st_after [Hstate_after Hnext_member_if_ready]].
    assert (Hstarted_after : In v (tn_started net_after)).
    {
      eapply cadence_timed_step_event_outputs_started_after;
        eauto.
    }
    assert
      (Hnetwork_history_after :
        cadence_network_public_history tr net_after).
    {
      eapply
        (cadence_timed_step_star_network_public_history
           (step_tr:=pre ++ [latest]) (full_tr:=tr)
           (net:=@timed_init_network CadencePublicTimedParamsT)
           (net':=net_after)).
      {
        exact Hconductor_env.
      }
      {
        intros ev Hin_ev.
        rewrite Htr.
        apply in_app_iff in Hin_ev.
        apply in_app_iff.
        destruct Hin_ev as [Hin_ev | Hin_ev].
        {
          left.
          exact Hin_ev.
        }
        {
          right.
          simpl in Hin_ev |- *.
          destruct Hin_ev as [Heq | Hin_empty].
          {
            left.
            exact Heq.
          }
          {
            contradiction.
          }
        }
      }
      {
        exact Hprefix_execution.
      }
      {
        intros v0 st0 _Hhonest0 Hstarted0 _Hstate0.
        simpl in Hstarted0.
        contradiction.
      }
    }
    pose proof
      (Hnetwork_history_after
         v st_after Hhonest Hstarted_after Hstate_after)
      as Hhistory_after.
    pose proof
      (cadence_public_acs_decisions_nonoverlap_holds
         Hexec Hconductor_env)
      as Hnonoverlap.
    assert (Hstarted_before : In v (tn_started net_before)).
    {
      destruct
        (@timed_step_star_event_step
           CadencePublicTimedParamsT
           (@timed_init_network CadencePublicTimedParamsT)
           net_before pre ev_decision Hprefix Hin_decision_pre)
        as [pre_decision [post_decision
          [net_before_decision [net_after_decision
            [Hpre_decision
              [Hprefix_decision
                [Hstep_decision Hsuffix_decision]]]]]]].
      assert
        (Hstarted_after_decision :
          In v (tn_started net_after_decision)).
      {
        eapply cadence_timed_step_event_outputs_started_after;
          eauto.
      }
      eapply cadence_timed_step_star_started_preserved;
        eauto.
    }
    pose proof
      (cadence_timed_step_current_window_monotone_for_started_node
         (net:=net_before) (net':=net_after) (ev:=latest)
         v (st:=st_before) (st':=st_after)
         Hstep Hstarted_before
         Hstate_before Hstate_after)
      as Hcurrent_step.
    assert
      (Hsuccessor_proposed_prefix :
        exists proposed_first_slot,
          cadence_acs_proposed_by_time
            (pre ++ [latest]) (te_time latest)
            v (S window) proposed_first_slot).
    {
      destruct
        (Nat.eq_dec
           (acs_current_window (cls_conductor st_after)) window)
        as [Hcurrent_after | Hlater_after].
      {
        assert
          (Hcurrent_before_eq :
            acs_current_window (cls_conductor st_before) = window)
          by lia.
        assert
          (Hreadiness_member :
            acs_conductor_member
              readiness_slot
              (acs_scheduled_slots (cls_conductor st_after)) = true).
        {
          destruct
            (cadence_public_history_entered_windows_scheduled
               Hhistory_after (window:=window) Hwindow ltac:(lia))
            as [entered_pairs [Hentered_seen Hentered_scheduled]].
          pose proof
            (cadence_public_acs_decision_seen_agree
               Hconductor_env Hentered_seen Hseen)
            as Hentered_first.
          apply Hentered_scheduled.
          unfold acs_conductor_window_slots.
          apply acs_conductor_range_from_in_bounds_complete.
          {
            subst readiness_slot first_slot.
            lia.
          }
          {
            subst readiness_slot first_slot.
            rewrite Hentered_first.
            lia.
          }
        }
        pose proof
          (cadence_initialized_network_proposal_frontier
             Hprefix_execution)
          as Hnetwork_frontier.
        pose proof
          (Hnetwork_frontier
             v st_after Hhonest Hstarted_after Hstate_after)
          as [_Hfrontier [_Hnext_ready Hscheduled_nodup]].
        assert
          (Hreadiness_reached :
            scheduled_prefix_reaches_slot
              readiness_slot
              (acs_scheduled_slots (cls_conductor st_after))).
        {
          eapply cadence_public_history_scheduled_slots_reached;
            eauto.
        }
        assert
          (Hall_scheduled_reached :
            forall scheduled_slot,
              acs_conductor_member
                scheduled_slot
                (acs_scheduled_slots (cls_conductor st_after)) = true ->
              scheduled_prefix_reaches_slot
                scheduled_slot
                (acs_scheduled_slots (cls_conductor st_after))).
        {
          intros scheduled_slot Hscheduled.
          eapply cadence_public_history_scheduled_slots_reached;
            eauto.
        }
        assert
          (Hscheduled_upper :
            forall scheduled_slot,
              acs_conductor_member
                scheduled_slot
                (acs_scheduled_slots (cls_conductor st_after)) = true ->
              scheduled_slot <
                S readiness_slot +
                (acs_conductor_window_size conductor_config -
                 acs_conductor_readiness_threshold conductor_config)).
        {
          destruct
            (cadence_public_history_current_window_bounds
               Hhistory_after Hnonoverlap)
            as [[Hinitial _Hinitial_bounds] |
                [current_pairs
                  [Hcurrent_positive
                    [Hcurrent_seen Hcurrent_bounds]]]].
          {
            lia.
          }
          rewrite Hcurrent_after in Hcurrent_seen.
          pose proof
            (cadence_public_acs_decision_seen_agree
               Hconductor_env Hcurrent_seen Hseen)
            as Hcurrent_first.
          intros scheduled_slot Hscheduled.
          pose proof (Hcurrent_bounds scheduled_slot Hscheduled)
            as Hupper.
          subst readiness_slot first_slot.
          rewrite Hcurrent_first in Hupper.
          lia.
        }
        assert
          (Hscheduled_completed :
            forall scheduled_slot,
              acs_conductor_member
                scheduled_slot
                (acs_scheduled_slots (cls_conductor st_after)) = true ->
              scheduled_slot <= readiness_slot ->
              acs_conductor_member
                scheduled_slot
                (acs_completed_slots (cls_conductor st_after)) = true).
        {
          intros scheduled_slot Hscheduled Hle.
          assert (Hin_completion_slots :
            In scheduled_slot completion_slots).
          {
            eapply Hcompletion_cover.
            {
              exact Hhistory_after.
            }
            {
              exact Hcurrent_after.
            }
            {
              exact Hscheduled.
            }
            subst readiness_slot first_slot.
            exact Hle.
          }
          destruct
            (cadence_completed_by_time_final_conductor_member
               (tr:=pre ++ [latest]) (net:=net_after)
               (v:=v) (t:=te_time latest) (slot_no:=scheduled_slot)
               Hprefix_execution Hhonest
               (Hprefix_completions scheduled_slot Hin_completion_slots))
            as [st_final [_Hstarted_final
              [Hstate_final Hcompleted_final]]].
          rewrite Hstate_after in Hstate_final.
          inversion Hstate_final; subst st_final.
          exact Hcompleted_final.
        }
        assert
          (Hready_after :
            acs_conductor_ready
              conductor_config (cls_conductor st_after) = true).
        {
          eapply acs_conductor_ready_from_completed_through_slot
            with
              (slot_no:=readiness_slot)
              (tail_budget:=
                acs_conductor_window_size conductor_config -
                acs_conductor_readiness_threshold conductor_config);
            eauto.
        }
        assert
          (Hsuccessor_member :
            acs_conductor_member
              (S window)
              (acs_proposed_windows (cls_conductor st_after)) = true).
        {
          rewrite <- Hcurrent_before_eq.
          eapply Hnext_member_if_ready.
          {
            congruence.
          }
          {
            exact Hready_after.
          }
        }
        assert
          (Hinitial_state :
            tn_state
              (@timed_init_network CadencePublicTimedParamsT) v =
            CadenceHonestNodeState cadence_initial_local_state).
        {
          change
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCertT CadenceByzantineDataT
               node_is_honest cadence_public_byzantine_init v =
             CadenceHonestNodeState cadence_initial_local_state).
          unfold cadence_initial_node_state.
          rewrite Hhonest.
          reflexivity.
        }
        destruct
          (cadence_timed_step_star_proposed_member_source_for_node
             (net:=@timed_init_network CadencePublicTimedParamsT)
             (net':=net_after) (tr:=pre ++ [latest])
             v Hprefix_execution Hinitial_state Hstate_after
             (S window) Hsuccessor_member)
          as [Hinitial_member |
              [ev_proposed [proposed_first_slot
                [Hproposed_positive
                  [Hin_proposed Hproposed_output]]]]].
        {
          cbn
            [cadence_initial_local_state
             acs_conductor_init
             acs_conductor_member]
            in Hinitial_member.
          discriminate.
        }
        exists proposed_first_slot, ev_proposed.
        repeat split.
        {
          exact Hin_proposed.
        }
        {
          pose proof (proj2 (timed_step_time Hstep)) as Hlatest_net_after.
          eapply Nat.le_trans with (m:=tn_time net_after).
          {
            exact
              (proj2
                 (@event_time_in_timed_step_star_bounds
                    CadencePublicTimedParamsT
                    (@timed_init_network CadencePublicTimedParamsT)
                    net_after (pre ++ [latest]) ev_proposed
                    Hprefix_execution Hin_proposed)).
          }
          {
            apply Nat.eq_le_incl.
            symmetry.
            exact Hlatest_net_after.
          }
        }
        {
          exact Hproposed_output.
        }
      }
      {
        assert
          (Hsuccessor_entered :
            S window <=
              acs_current_window (cls_conductor st_after))
          by lia.
        pose proof (proj2 (timed_step_time Hstep)) as Hlatest_net_after.
        replace (te_time latest) with (tn_time net_after)
          by (symmetry; exact Hlatest_net_after).
        eapply cadence_public_entered_window_has_prior_local_proposal;
          eauto;
          lia.
      }
    }
    destruct Hsuccessor_proposed_prefix as
      [proposed_first_slot [ev_proposed
        [Hin_proposed_prefix
          [Hproposed_time Hproposed_output]]]].
    assert (Hin_proposed : In ev_proposed tr).
    {
      rewrite Htr.
      apply in_app_iff in Hin_proposed_prefix.
      apply in_app_iff.
      destruct Hin_proposed_prefix as [Hin_pre | Hin_latest].
      {
        left.
        exact Hin_pre.
      }
      {
        right.
        simpl in Hin_latest.
        destruct Hin_latest as [Heq | Hfalse].
        {
          subst ev_proposed.
          simpl.
          left.
          reflexivity.
        }
        {
          contradiction.
        }
      }
    }
    exists proposed_first_slot.
    unfold cadence_acs_proposed_by_time.
    exists ev_proposed.
    split.
    {
      exact Hin_proposed.
    }
    split.
    {
      eapply Nat.le_trans.
      {
        exact Hproposed_time.
      }
      {
        exact Hlatest_time.
      }
    }
    exact Hproposed_output.
  Qed.

  (**
    All-honest form of executable successor progress.  The completion list is
    shared, while ACS may deliver a different permutation of the current
    decision to each validator; permutation invariance of the median rewrites
    each local readiness boundary to the canonical one in the premises.
  *)
  Lemma cadence_public_completed_cover_all_honest_propose_successor_by_time
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff decision_cutoff completion_cutoff : GlobalTime)
      (window : nat) (pairs : list (Validator * nat))
      (completion_slots : list nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    2 <= window ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff window pairs ->
    In
      (acs_conductor_decision_first_slot conductor_config pairs +
       acs_conductor_readiness_threshold conductor_config - 1)
      completion_slots ->
    (forall v slot_no,
      node_is_honest v = true ->
      In slot_no completion_slots ->
      cadence_slot_completed_by_time
        tr completion_cutoff v slot_no) ->
    (forall conductor scheduled_slot,
      CadenceConductorPublicHistory tr conductor ->
      acs_current_window conductor = window ->
      acs_conductor_member
        scheduled_slot (acs_scheduled_slots conductor) = true ->
      scheduled_slot <=
        acs_conductor_decision_first_slot conductor_config pairs +
        acs_conductor_readiness_threshold conductor_config - 1 ->
      In scheduled_slot completion_slots) ->
    cadence_acs_all_honest_proposed_by_time
      tr completion_cutoff (S window).
  Proof using Type EqDecision1.
    intros Hexec Henv Hwindow Hcommon Hreadiness_slot_in
      Hcompleted Hcompletion_cover v Hhonest.
    destruct Hcommon as [Hvalid [Hdecisions Hagreement]].
    destruct (Hdecisions v Hhonest)
      as [pairs_v [Hdecision_v Hpermutation_v]].
    assert
      (Hfirst_v :
        acs_conductor_decision_first_slot conductor_config pairs_v =
        acs_conductor_decision_first_slot conductor_config pairs).
    {
      unfold acs_conductor_decision_first_slot.
      apply acs_median_slot_number_permutation.
      apply Permutation.Permutation_map.
      exact Hpermutation_v.
    }
    destruct
      (cadence_public_completed_cover_proposes_successor_by_time
         (tr:=tr) (net:=net)
         (decision_cutoff:=decision_cutoff)
         (completion_cutoff:=completion_cutoff)
         (v:=v) (window:=window) (pairs:=pairs_v) completion_slots
         Hexec Henv Hwindow Hhonest Hdecision_v)
      as [first_slot Hproposal].
    {
      rewrite Hfirst_v.
      exact Hreadiness_slot_in.
    }
    {
      intros slot_no Hin_slot.
      exact (Hcompleted v slot_no Hhonest Hin_slot).
    }
    {
      intros conductor scheduled_slot Hhistory Hcurrent
        Hmember Hbefore_readiness.
      apply Hcompletion_cover with conductor.
      {
        exact Hhistory.
      }
      {
        exact Hcurrent.
      }
      {
        exact Hmember.
      }
      {
        rewrite <- Hfirst_v.
        exact Hbefore_readiness.
      }
    }
    exists first_slot.
    split.
    {
      destruct Hproposal as
        [proposal_ev
          [Hin_proposal [_Hproposal_time Hproposal_output]]].
      pose proof
        (cadence_public_honest_acs_proposal_after_initial_window
           (tr:=tr) (net:=net) (v:=v) proposal_ev
           (S window) first_slot Hexec
           (cadence_public_liveness_conductor_safety_environment Henv)
           Hhonest Hin_proposal Hproposal_output)
        as [_Hsuccessor Hafter_initial].
      pose proof
        (cadence_public_slot_schedule_config_wf
           (cadence_public_liveness_slot_schedule Henv))
        as [Hwindow_positive _Hconfig].
      lia.
    }
    exact Hproposal.
  Qed.

  (** ACS validity is insensitive to the order of the decided set. *)
  Lemma cadence_public_acs_decision_valid_permutation
      (tr : list CadencePublicEventT)
      (proposal_cutoff : GlobalTime) (window : nat)
      (pairs pairs' : list (Validator * nat)) :
    Permutation.Permutation pairs' pairs ->
    cadence_acs_decision_valid_by_time
      tr proposal_cutoff window pairs ->
    cadence_acs_decision_valid_by_time
      tr proposal_cutoff window pairs'.
  Proof.
    intros Hpermutation [Hnodup [Hquorum Hsource]].
    split.
    {
      eapply Permutation.Permutation_NoDup.
      {
        apply Permutation.Permutation_map.
        apply Permutation.Permutation_sym.
        exact Hpermutation.
      }
      exact Hnodup.
    }
    split.
    {
      rewrite (Permutation.Permutation_length Hpermutation).
      exact Hquorum.
    }
    intros origin first_slot Hin.
    apply Hsource.
    eapply Permutation.Permutation_in.
    {
      exact Hpermutation.
    }
    exact Hin.
  Qed.

  (** The representative of a common decision may be reordered. *)
  Lemma cadence_public_acs_common_decision_permutation
      (tr : list CadencePublicEventT)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (window : nat) (pairs pairs' : list (Validator * nat)) :
    Permutation.Permutation pairs' pairs ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff window pairs ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff window pairs'.
  Proof.
    intros Hpermutation [Hvalid [Hdecisions Hagreement]].
    split.
    {
      eapply cadence_public_acs_decision_valid_permutation;
        eauto.
    }
    split.
    {
      intros v Hhonest.
      destruct (Hdecisions v Hhonest)
        as [pairs_v [Hdecision Hpermutation_v]].
      exists pairs_v.
      split.
      {
        exact Hdecision.
      }
      eapply Permutation.Permutation_trans.
      {
        exact Hpermutation_v.
      }
      apply Permutation.Permutation_sym.
      exact Hpermutation.
    }
    intros v pairs_v Hhonest Hdecision.
    eapply Permutation.Permutation_trans.
    {
      eapply Hagreement;
        eauto.
    }
    apply Permutation.Permutation_sym.
    exact Hpermutation.
  Qed.

  (**
    One finite recovery stage produces all honest proposals for its successor.
    The exact completion cover is discharged by one-shot Chorus liveness; the
    remaining readiness premise is derived from Conductor schedule provenance.
  *)
  Lemma cadence_public_recovery_all_honest_propose_successor
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (current_window : nat)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (current_pairs : list (Validator * nat))
      (stages : list CadencePublicRecoveryStage) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    2 <= current_window ->
    cadence_public_acs_decision_seen
      tr current_window current_pairs ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff current_window current_pairs ->
    cadence_public_recovery_stages_cover_through
      current_window stages ->
    cadence_public_recovery_stages_seen tr stages ->
    cadence_public_recovery_stages_live tr stages ->
    cadence_public_recovery_stages_bounded_by
      proposal_cutoff decision_cutoff stages ->
    cadence_public_recovery_stages_no_later_than
      current_window stages ->
    GST <=
      cadence_public_recovery_completion_base
        proposal_cutoff decision_cutoff current_pairs ->
    cadence_public_recovery_completion_cutoff
      conductor_open_lag mvba_latency
      proposal_cutoff decision_cutoff current_pairs <= tn_time net ->
    cadence_acs_all_honest_proposed_by_time
      tr
      (cadence_public_recovery_completion_cutoff
         conductor_open_lag mvba_latency
         proposal_cutoff decision_cutoff current_pairs)
      (S current_window).
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hwindow Hcurrent_seen Hcommon Hcovers Hseen Hlive
      Hbounded Hstages_windows HGST_base Hhorizon.
    set
      (completion_slots :=
        cadence_public_recovery_completion_slots
          current_window stages).
    set
      (completion_cutoff :=
        cadence_public_recovery_completion_cutoff
          conductor_open_lag mvba_latency
          proposal_cutoff decision_cutoff current_pairs).
    assert
      (Hreadiness_in :
        In
          (acs_conductor_decision_first_slot
             conductor_config current_pairs +
           acs_conductor_readiness_threshold conductor_config - 1)
          completion_slots).
    {
      destruct (Hcovers current_window) as [stage [Hstage Hstage_window]].
      {
        lia.
      }
      pose proof (Hseen stage Hstage) as Hstage_seen.
      assert
        (Hfirst :
          acs_conductor_decision_first_slot
            conductor_config (cprs_pairs stage) =
          acs_conductor_decision_first_slot
            conductor_config current_pairs).
      {
        rewrite Hstage_window in Hstage_seen.
        eapply cadence_public_acs_decision_seen_agree.
        {
          exact
            (cadence_public_liveness_conductor_safety_environment Henv).
        }
        {
          exact Hstage_seen.
        }
        {
          exact Hcurrent_seen.
        }
      }
      subst completion_slots.
      eapply cadence_public_recovery_stage_slot_in_completion_cover.
      {
        exact Hstage.
      }
      unfold cadence_public_recovery_stage_completion_slots.
      rewrite bool_decide_eq_true_2 by exact Hstage_window.
      rewrite Hfirst.
      pose proof
        (cadence_public_readiness_threshold_positive Henv)
        as Hthreshold_positive.
      apply acs_conductor_range_from_in_bounds_complete.
      {
        lia.
      }
      {
        lia.
      }
    }
    assert
      (Hcompleted :
        forall v slot_no,
          node_is_honest v = true ->
          In slot_no completion_slots ->
          cadence_slot_completed_by_time
            tr completion_cutoff v slot_no).
    {
      intros v slot_no Hhonest Hin_slot.
      subst completion_slots completion_cutoff.
      eapply cadence_public_recovery_completion_slots_completed_by_cutoff;
        eauto.
    }
    assert
      (Hcompletion_cover :
        forall conductor scheduled_slot,
          CadenceConductorPublicHistory tr conductor ->
          acs_current_window conductor = current_window ->
          acs_conductor_member
            scheduled_slot (acs_scheduled_slots conductor) = true ->
          scheduled_slot <=
            acs_conductor_decision_first_slot
              conductor_config current_pairs +
            acs_conductor_readiness_threshold conductor_config - 1 ->
          In scheduled_slot completion_slots).
    {
      intros conductor scheduled_slot Hhistory Hcurrent Hmember Hbefore.
      subst completion_slots.
      eapply cadence_public_recovery_completion_slots_cover_history.
      {
        exact
          (cadence_public_liveness_conductor_safety_environment Henv).
      }
      {
        exact Hwindow.
      }
      {
        exact (cadence_public_readiness_threshold_positive Henv).
      }
      {
        exact Hcurrent_seen.
      }
      {
        exact Hcovers.
      }
      {
        exact Hseen.
      }
      {
        exact Hhistory.
      }
      {
        exact Hcurrent.
      }
      {
        exact Hmember.
      }
      {
        exact Hbefore.
      }
    }
    subst completion_cutoff.
    eapply cadence_public_completed_cover_all_honest_propose_successor_by_time;
      eauto.
  Qed.

  (** A common ACS decision has an exact list representation seen by a node. *)
  Lemma cadence_public_common_decision_seen_representative
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (window : nat) (pairs : list (Validator * nat)) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff window pairs ->
    exists pairs_seen,
      cadence_public_acs_decision_seen tr window pairs_seen /\
      Permutation.Permutation pairs_seen pairs /\
      cadence_acs_common_decision_by
        tr proposal_cutoff decision_cutoff window pairs_seen.
  Proof.
    intros Henv Hcommon.
    destruct Hcommon as [Hvalid [Hdecisions Hagreement]].
    pose proof
      (cadence_public_liveness_chorus_honest_quorum Henv)
      as Hquorum.
    destruct
      (List.filter node_is_honest validators)
      as [| v honest_validators] eqn:Hhonest_validators.
    {
      simpl in Hquorum.
      unfold mcp_quorum_size in Hquorum.
      lia.
    }
    assert (Hhonest : node_is_honest v = true).
    {
      assert
        (Hin_filter :
          In v (List.filter node_is_honest validators)).
      {
        rewrite Hhonest_validators.
        simpl.
        auto.
      }
      apply List.filter_In in Hin_filter.
      exact (proj2 Hin_filter).
    }
    destruct (Hdecisions v Hhonest)
      as [pairs_seen [Hdecision Hpermutation]].
    destruct Hdecision as [ev [Hin_ev [Htime Houtput]]].
    exists pairs_seen.
    split.
    {
      exists v, ev.
      repeat split; assumption.
    }
    split.
    {
      exact Hpermutation.
    }
    eapply cadence_public_acs_common_decision_permutation.
    {
      exact Hpermutation.
    }
    exact (conj Hvalid (conj Hdecisions Hagreement)).
  Qed.

  (** Every honest callback represented by a common ACS decision has an
      earlier local proposal to that same distributed ACS instance. *)
  Lemma cadence_public_common_decision_all_honest_proposed
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (window : nat) (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff window pairs ->
    cadence_acs_all_honest_proposed_by_time
      tr decision_cutoff window.
  Proof.
    intros Hexec Henv [_Hvalid [Hdecisions _Hagreement]] v Hhonest.
    change (node_is_honest v = true) in Hhonest.
    destruct (Hdecisions v Hhonest)
      as [pairs_v [Hdecision _Hpermutation]].
    destruct Hdecision as
      [decision_ev
        [Hin_decision [Hdecision_time Hdecision_output]]].
    destruct
      (cadence_public_acs_decision_has_prior_local_proposal
         (tr:=tr) (net:=net) decision_ev (v:=v) window pairs_v
         Hexec Hhonest Hin_decision Hdecision_output)
      as [first_slot [proposal_ev
        [Hin_proposal [Hproposal_before Hproposal_output]]]].
    exists first_slot.
    split.
    {
      pose proof
        (cadence_public_honest_acs_proposal_after_initial_window
           (tr:=tr) (net:=net) (v:=v) proposal_ev
           window first_slot Hexec Henv Hhonest
           Hin_proposal Hproposal_output)
        as [_Hwindow Hpositive].
      lia.
    }
    exists proposal_ev.
    split.
    {
      exact Hin_proposal.
    }
    split.
    {
      eapply Nat.le_trans.
      {
        exact (Nat.lt_le_incl _ _ Hproposal_before).
      }
      exact Hdecision_time.
    }
    exact Hproposal_output.
  Qed.

  (**
    The executable completion/Conductor step followed by the third-party ACS
    callback contract constructs the next recovery stage.  No callback is
    assumed until all honest Conductor proposals have been derived.
  *)
  Lemma cadence_public_recovery_successor_stage
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (current_window : nat)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (current_pairs : list (Validator * nat))
      (stages : list CadencePublicRecoveryStage) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    2 <= current_window ->
    cadence_public_acs_decision_seen
      tr current_window current_pairs ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff current_window current_pairs ->
    cadence_public_recovery_stages_cover_through
      current_window stages ->
    cadence_public_recovery_stages_seen tr stages ->
    cadence_public_recovery_stages_live tr stages ->
    cadence_public_recovery_stages_bounded_by
      proposal_cutoff decision_cutoff stages ->
    cadence_public_recovery_stages_no_later_than
      current_window stages ->
    GST <=
      cadence_public_recovery_completion_base
        proposal_cutoff decision_cutoff current_pairs ->
    cadence_public_recovery_completion_cutoff
      conductor_open_lag mvba_latency
      proposal_cutoff decision_cutoff current_pairs +
      acs_decision_delay <= tn_time net ->
    exists next_pairs,
      cadence_acs_all_honest_proposed_by_time
        tr
        (cadence_public_recovery_completion_cutoff
           conductor_open_lag mvba_latency
           proposal_cutoff decision_cutoff current_pairs)
        (S current_window) /\
      cadence_public_acs_decision_seen
        tr (S current_window) next_pairs /\
      cadence_acs_common_decision_by
        tr
        (cadence_public_recovery_completion_cutoff
           conductor_open_lag mvba_latency
           proposal_cutoff decision_cutoff current_pairs)
        (cadence_public_recovery_completion_cutoff
           conductor_open_lag mvba_latency
           proposal_cutoff decision_cutoff current_pairs +
         acs_decision_delay)
        (S current_window) next_pairs.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hwindow Hcurrent_seen Hcommon Hcovers Hseen
      Hlive Hbounded Hstages_windows HGST_base Hhorizon.
    set
      (completion_cutoff :=
        cadence_public_recovery_completion_cutoff
          conductor_open_lag mvba_latency
          proposal_cutoff decision_cutoff current_pairs).
    assert (Hcompletion_horizon : completion_cutoff <= tn_time net)
      by lia.
    assert
      (Hall :
        cadence_acs_all_honest_proposed_by_time
          tr completion_cutoff (S current_window)).
    {
      subst completion_cutoff.
      eapply cadence_public_recovery_all_honest_propose_successor;
        eauto.
    }
    assert (HGST_completion : GST <= completion_cutoff).
    {
      subst completion_cutoff.
      unfold cadence_public_recovery_completion_cutoff.
      lia.
    }
    destruct
      (cadence_public_acs_common_decision_from_all_honest_proposals
         (tr:=tr) (net:=net)
         (proposal_cutoff:=completion_cutoff)
         (decision_cutoff:=completion_cutoff + acs_decision_delay)
         (window:=S current_window)
         Henv ltac:(lia) Hall ltac:(rewrite Nat.max_l by lia; lia))
      as [pairs Hcommon_next].
    destruct
      (cadence_public_common_decision_seen_representative
         (tr:=tr) (net:=net)
         (proposal_cutoff:=completion_cutoff)
         (decision_cutoff:=completion_cutoff + acs_decision_delay)
         (window:=S current_window) (pairs:=pairs)
         Henv Hcommon_next)
      as [next_pairs [Hseen_next [_Hpermutation Hcommon_seen]]].
    exists next_pairs.
    split.
    {
      exact Hall.
    }
    split.
    {
      exact Hseen_next.
    }
    exact Hcommon_seen.
  Qed.

  (** Extending the ghost stage list preserves its structural invariants. *)
  Lemma cadence_public_recovery_extend_stage_invariants
      (tr : list CadencePublicEventT)
      (current_window : nat)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (stages : list CadencePublicRecoveryStage)
      (next_proposal_cutoff next_decision_cutoff : GlobalTime)
      (next_pairs : list (Validator * nat)) :
    2 <= current_window ->
    cadence_public_recovery_stages_cover_through
      current_window stages ->
    cadence_public_recovery_stages_seen tr stages ->
    cadence_public_recovery_stages_live tr stages ->
    cadence_public_recovery_stages_bounded_by
      proposal_cutoff decision_cutoff stages ->
    cadence_public_recovery_stages_no_later_than
      current_window stages ->
    proposal_cutoff <= next_proposal_cutoff ->
    decision_cutoff <= next_decision_cutoff ->
    cadence_acs_all_honest_proposed_by_time
      tr next_proposal_cutoff (S current_window) ->
    cadence_public_acs_decision_seen
      tr (S current_window) next_pairs ->
    cadence_acs_common_decision_by
      tr next_proposal_cutoff next_decision_cutoff
      (S current_window) next_pairs ->
    let next_stage :=
      {| cprs_window := S current_window;
         cprs_proposal_cutoff := next_proposal_cutoff;
         cprs_decision_cutoff := next_decision_cutoff;
         cprs_pairs := next_pairs |} in
    cadence_public_recovery_stages_cover_through
      (S current_window) (next_stage :: stages) /\
    cadence_public_recovery_stages_seen
      tr (next_stage :: stages) /\
    cadence_public_recovery_stages_live
      tr (next_stage :: stages) /\
    cadence_public_recovery_stages_bounded_by
      next_proposal_cutoff next_decision_cutoff (next_stage :: stages) /\
    cadence_public_recovery_stages_no_later_than
      (S current_window) (next_stage :: stages).
  Proof using Type.
    intros Hwindow Hcovers Hseen Hlive Hbounded Hwindows
      Hproposal_bound Hdecision_bound Hall Hnext_seen Hnext_common.
    cbn.
    split.
    {
      intros window Hwindow_range.
      destruct (Nat.eq_dec window (S current_window)) as [Heq | Hneq].
      {
        exists
          {| cprs_window := S current_window;
             cprs_proposal_cutoff := next_proposal_cutoff;
             cprs_decision_cutoff := next_decision_cutoff;
             cprs_pairs := next_pairs |}.
        split.
        {
          simpl.
          left.
          reflexivity.
        }
        exact (eq_sym Heq).
      }
      destruct (Hcovers window) as [stage [Hstage Hstage_window]].
      {
        lia.
      }
      exists stage.
      split.
      {
        simpl.
        right.
        exact Hstage.
      }
      exact Hstage_window.
    }
    split.
    {
      intros stage Hstage.
      simpl in Hstage.
      destruct Hstage as [Heq | Hstage].
      {
        subst stage.
        exact Hnext_seen.
      }
      apply Hseen.
      exact Hstage.
    }
    split.
    {
      intros stage Hstage.
      simpl in Hstage.
      destruct Hstage as [Heq | Hstage].
      {
        subst stage.
        split; assumption.
      }
      apply Hlive.
      exact Hstage.
    }
    split.
    {
      intros stage Hstage.
      simpl in Hstage.
      destruct Hstage as [Heq | Hstage].
      {
        subst stage.
        simpl.
        split; lia.
      }
      destruct (Hbounded stage Hstage) as [Hproposal Hdecision].
      split; lia.
    }
    intros stage Hstage.
    simpl in Hstage.
    destruct Hstage as [Heq | Hstage].
    {
      subst stage.
      simpl.
      lia.
    }
    pose proof (Hwindows stage Hstage).
    lia.
  Qed.

  (**
    Target-bounded form of one recovery step.  The only timing premise is the
    arithmetic fact later supplied by the recovery induction: the derived
    completion cutoff still precedes the target slot's public start.
  *)
  Lemma cadence_public_recovery_successor_stage_at_most_target
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (current_window target_slot : nat)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (current_pairs : list (Validator * nat))
      (stages : list CadencePublicRecoveryStage) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    2 <= current_window ->
    cadence_public_acs_decision_seen
      tr current_window current_pairs ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff current_window current_pairs ->
    cadence_public_recovery_stages_cover_through
      current_window stages ->
    cadence_public_recovery_stages_seen tr stages ->
    cadence_public_recovery_stages_live tr stages ->
    cadence_public_recovery_stages_bounded_by
      proposal_cutoff decision_cutoff stages ->
    cadence_public_recovery_stages_no_later_than
      current_window stages ->
    GST <=
      cadence_public_recovery_completion_base
        proposal_cutoff decision_cutoff current_pairs ->
    acs_conductor_decision_first_slot conductor_config current_pairs +
      acs_conductor_window_size conductor_config <= target_slot ->
    cadence_public_recovery_completion_cutoff
      conductor_open_lag mvba_latency
      proposal_cutoff decision_cutoff current_pairs +
      clock_epsilon <=
      slot_start network_delta
        (acs_slot_at conductor_config target_slot) ->
    cadence_public_recovery_completion_cutoff
      conductor_open_lag mvba_latency
      proposal_cutoff decision_cutoff current_pairs +
      acs_decision_delay <= tn_time net ->
    exists next_pairs,
      cadence_acs_all_honest_proposed_by_time
        tr
        (cadence_public_recovery_completion_cutoff
           conductor_open_lag mvba_latency
           proposal_cutoff decision_cutoff current_pairs)
        (S current_window) /\
      cadence_public_acs_decision_seen
        tr (S current_window) next_pairs /\
      cadence_acs_common_decision_by
        tr
        (cadence_public_recovery_completion_cutoff
           conductor_open_lag mvba_latency
           proposal_cutoff decision_cutoff current_pairs)
        (cadence_public_recovery_completion_cutoff
           conductor_open_lag mvba_latency
           proposal_cutoff decision_cutoff current_pairs +
         acs_decision_delay)
        (S current_window) next_pairs /\
      acs_conductor_decision_first_slot conductor_config next_pairs <=
        target_slot.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hwindow Hcurrent_seen Hcommon Hcovers Hseen
      Hlive Hbounded Hstages_windows HGST_base Htarget_after Htarget_time
      Hhorizon.
    destruct
      (cadence_public_recovery_successor_stage
         (tr:=tr) (net:=net)
         (current_window:=current_window)
         (proposal_cutoff:=proposal_cutoff)
         (decision_cutoff:=decision_cutoff)
         (current_pairs:=current_pairs) (stages:=stages)
         Hexec Hsafety Henv Hwindow Hcurrent_seen Hcommon Hcovers Hseen
         Hlive Hbounded Hstages_windows HGST_base Hhorizon)
      as [next_pairs [Hall [Hnext_seen Hnext_common]]].
    assert
      (Hnext_bound :
        acs_conductor_decision_first_slot conductor_config next_pairs <=
          target_slot).
    {
      eapply cadence_public_successor_decision_at_most_target.
      {
        exact Hexec.
      }
      {
        exact Hsafety.
      }
      {
        exact Henv.
      }
      {
        replace (Nat.pred (S current_window)) with current_window by lia.
        exact Hcurrent_seen.
      }
      {
        lia.
      }
      {
        exact Htarget_after.
      }
      {
        exact Htarget_time.
      }
      {
        exact Hnext_common.
      }
    }
    exists next_pairs.
    split.
    {
      exact Hall.
    }
    split.
    {
      exact Hnext_seen.
    }
    split.
    {
      exact Hnext_common.
    }
    exact Hnext_bound.
  Qed.

  (**
    The successor proposal recovered from a completed cover cannot skip a
    target slot whose scheduled start is still in the future.  This is the
    trace-level form of the executable Conductor's least-unstarted-slot rule;
    it adds no progress premise to
    [cadence_public_completed_cover_proposes_successor_by_time].
  *)
  Lemma cadence_public_completed_cover_proposes_successor_at_most_target_by_time
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (decision_cutoff completion_cutoff : GlobalTime)
      (v : Validator) (window : nat)
      (pairs : list (Validator * nat))
      (completion_slots : list nat)
      (target_slot : nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    2 <= window ->
    node_is_honest v = true ->
    cadence_acs_decision_output_by
      tr decision_cutoff v window pairs ->
    In
      (acs_conductor_decision_first_slot conductor_config pairs +
       acs_conductor_readiness_threshold conductor_config - 1)
      completion_slots ->
    (forall slot_no,
      In slot_no completion_slots ->
      cadence_slot_completed_by_time
        tr completion_cutoff v slot_no) ->
    (forall conductor scheduled_slot,
      CadenceConductorPublicHistory tr conductor ->
      acs_current_window conductor = window ->
      acs_conductor_member
        scheduled_slot (acs_scheduled_slots conductor) = true ->
      scheduled_slot <=
        acs_conductor_decision_first_slot conductor_config pairs +
        acs_conductor_readiness_threshold conductor_config - 1 ->
      In scheduled_slot completion_slots) ->
    acs_conductor_decision_first_slot conductor_config pairs +
      acs_conductor_window_size conductor_config <= target_slot ->
    completion_cutoff + clock_epsilon <=
      slot_start network_delta
        (acs_slot_at conductor_config target_slot) ->
    exists next_first_slot,
      next_first_slot <= target_slot /\
      cadence_acs_proposed_by_time
        tr completion_cutoff v (S window) next_first_slot.
  Proof using Type EqDecision1.
    intros Hexec Henv Hwindow Hhonest Hdecision
      Hreadiness_slot_in Hcompleted Hcompletion_cover
      Htarget_after Htarget_time.
    pose proof Hdecision as Hdecision_seen.
    destruct Hdecision_seen as
      [decision_ev
        [Hin_decision [_Hdecision_time Hdecision_output]]].
    assert
      (Hseen : cadence_public_acs_decision_seen tr window pairs).
    {
      exists v, decision_ev.
      repeat split; assumption.
    }
    destruct
      (cadence_public_completed_cover_proposes_successor_by_time
         (tr:=tr) (net:=net)
         (decision_cutoff:=decision_cutoff)
         (completion_cutoff:=completion_cutoff)
         (v:=v) (window:=window) (pairs:=pairs) completion_slots
         Hexec Henv Hwindow Hhonest Hdecision
         Hreadiness_slot_in Hcompleted Hcompletion_cover)
      as [next_first_slot Hproposal].
    destruct Hproposal as
      [proposal_ev
        [Hin_proposal [Hproposal_time Hproposal_output]]].
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) proposal_ev v
         Hexec Hin_proposal Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htrace [Hprefix [Hstep [_Hsuffix Hstate_before]]]]]]]]].
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor_env.
    assert
      (Hnetwork_history : cadence_network_public_history tr net_before).
    {
      eapply cadence_timed_step_star_network_public_history.
      {
        exact Hconductor_env.
      }
      {
        intros ev0 Hin0.
        rewrite Htrace.
        apply in_app_iff.
        left.
        exact Hin0.
      }
      {
        exact Hprefix.
      }
      {
        intros v0 st0 _Hhonest0 Hstarted0 _Hstate0.
        simpl in Hstarted0.
        contradiction.
      }
    }
    assert (Hstarted_before : In v (tn_started net_before)).
    {
      eapply cadence_timed_step_acs_proposal_output_started_before;
        eauto.
    }
    pose proof
      (Hnetwork_history v st_before Hhonest Hstarted_before Hstate_before)
      as Hhistory.
    pose proof
      (cadence_public_liveness_bounded_clock_skew Henv
         (h:=v) (te_time proposal_ev) Hhonest)
      as [Hclock_fast _Hclock_slow].
    assert
      (Hlocal_before_target :
        local_clock v (te_time proposal_ev) <=
          acs_conductor_slot_start conductor_config target_slot).
    {
      unfold acs_conductor_slot_start.
      rewrite
        (cadence_public_slot_schedule_network_delta_matches
           (cadence_public_liveness_slot_schedule Henv)).
      change
        (local_clock v (te_time proposal_ev) <=
         te_time proposal_ev + clock_epsilon)
        in Hclock_fast.
      lia.
    }
    assert (Hnext_at_most : next_first_slot <= target_slot).
    {
      eapply cadence_public_timed_step_successor_proposal_at_most.
      {
        apply periodic_conductor_config_first_slot_oracle_correct.
        exact
          (cadence_public_slot_period_positive
             (cadence_public_liveness_recovery_timing Henv)).
      }
      {
        exact Hconductor_env.
      }
      {
        exact (cadence_public_liveness_mvba_callback_clock Henv).
      }
      {
        exact Hhonest.
      }
      {
        exact Hin_proposal.
      }
      {
        replace (Nat.pred (S window)) with window by lia.
        exact Hseen.
      }
      {
        lia.
      }
      {
        exact Htarget_after.
      }
      {
        exact Hlocal_before_target.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hhistory.
      }
      {
        exact Hproposal_output.
      }
    }
    exists next_first_slot.
    split.
    {
      exact Hnext_at_most.
    }
    exists proposal_ev.
    repeat split; assumption.
  Qed.

  (**
    If the completion cutoff is still before the current window's last slot,
    the successor proposal obtained above is contiguous.  The additional
    inequality is arithmetic; proposal occurrence still comes entirely from
    the executable completion handler.
  *)
  Lemma cadence_public_completed_cover_proposes_contiguous_successor_by_time
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (decision_cutoff completion_cutoff : GlobalTime)
      (v : Validator) (window : nat)
      (pairs : list (Validator * nat))
      (completion_slots : list nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    2 <= window ->
    node_is_honest v = true ->
    cadence_acs_decision_output_by
      tr decision_cutoff v window pairs ->
    In
      (acs_conductor_decision_first_slot conductor_config pairs +
       acs_conductor_readiness_threshold conductor_config - 1)
      completion_slots ->
    (forall slot_no,
      In slot_no completion_slots ->
      cadence_slot_completed_by_time
        tr completion_cutoff v slot_no) ->
    (forall conductor scheduled_slot,
      CadenceConductorPublicHistory tr conductor ->
      acs_current_window conductor = window ->
      acs_conductor_member
        scheduled_slot (acs_scheduled_slots conductor) = true ->
      scheduled_slot <=
        acs_conductor_decision_first_slot conductor_config pairs +
        acs_conductor_readiness_threshold conductor_config - 1 ->
      In scheduled_slot completion_slots) ->
    completion_cutoff + clock_epsilon <=
      slot_start network_delta
        (acs_slot_at conductor_config
           (acs_conductor_decision_first_slot conductor_config pairs +
            acs_conductor_window_size conductor_config - 1)) ->
    exists next_first_slot,
      next_first_slot =
        acs_conductor_decision_first_slot conductor_config pairs +
        acs_conductor_window_size conductor_config /\
      cadence_acs_proposed_by_time
        tr completion_cutoff v (S window) next_first_slot.
  Proof using Type EqDecision1.
    intros Hexec Henv Hwindow Hhonest Hdecision
      Hreadiness_slot_in Hcompleted Hcompletion_cover Hbefore_last.
    pose proof Hdecision as Hdecision_seen.
    destruct Hdecision_seen as
      [decision_ev
        [Hin_decision [_Hdecision_time Hdecision_output]]].
    assert
      (Hseen : cadence_public_acs_decision_seen tr window pairs).
    {
      exists v, decision_ev.
      repeat split; assumption.
    }
    destruct
      (cadence_public_completed_cover_proposes_successor_by_time
         (tr:=tr) (net:=net)
         (decision_cutoff:=decision_cutoff)
         (completion_cutoff:=completion_cutoff)
         (v:=v) (window:=window) (pairs:=pairs) completion_slots
         Hexec Henv Hwindow Hhonest Hdecision
         Hreadiness_slot_in Hcompleted Hcompletion_cover)
      as [next_first_slot Hproposal].
    destruct Hproposal as
      [proposal_ev
        [Hin_proposal [Hproposal_time Hproposal_output]]].
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) proposal_ev v
         Hexec Hin_proposal Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htrace [Hprefix [Hstep [_Hsuffix Hstate_before]]]]]]]]].
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor_env.
    assert
      (Hnetwork_history : cadence_network_public_history tr net_before).
    {
      eapply cadence_timed_step_star_network_public_history.
      {
        exact Hconductor_env.
      }
      {
        intros ev0 Hin0.
        rewrite Htrace.
        apply in_app_iff.
        left.
        exact Hin0.
      }
      {
        exact Hprefix.
      }
      {
        intros v0 st0 _Hhonest0 Hstarted0 _Hstate0.
        simpl in Hstarted0.
        contradiction.
      }
    }
    assert (Hstarted_before : In v (tn_started net_before)).
    {
      eapply cadence_timed_step_acs_proposal_output_started_before;
        eauto.
    }
    pose proof
      (Hnetwork_history v st_before Hhonest Hstarted_before Hstate_before)
      as Hhistory.
    pose proof
      (cadence_public_liveness_bounded_clock_skew Henv
         (h:=v) (te_time proposal_ev) Hhonest)
      as [Hclock_fast _Hclock_slow].
    assert
      (Hlocal_before_last :
        local_clock v (te_time proposal_ev) <=
        acs_conductor_slot_start conductor_config
          (acs_conductor_decision_first_slot conductor_config pairs +
           acs_conductor_window_size conductor_config - 1)).
    {
      unfold acs_conductor_slot_start.
      rewrite
        (cadence_public_slot_schedule_network_delta_matches
           (cadence_public_liveness_slot_schedule Henv)).
      change
        (local_clock v (te_time proposal_ev) <=
         te_time proposal_ev + clock_epsilon)
        in Hclock_fast.
      lia.
    }
    assert
      (Hcontiguous :
        next_first_slot =
          acs_conductor_decision_first_slot conductor_config pairs +
          acs_conductor_window_size conductor_config).
    {
      eapply cadence_public_timed_step_target_proposal_contiguous.
      {
        apply periodic_conductor_config_first_slot_oracle_correct.
        exact
          (cadence_public_slot_period_positive
             (cadence_public_liveness_recovery_timing Henv)).
      }
      {
        exact Hconductor_env.
      }
      {
        exact (cadence_public_liveness_mvba_callback_clock Henv).
      }
      {
        exact Hhonest.
      }
      {
        exact Hin_proposal.
      }
      {
        replace (Nat.pred (S window)) with window by lia.
        exact Hseen.
      }
      {
        lia.
      }
      {
        exact Hlocal_before_last.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hhistory.
      }
      {
        exact Hproposal_output.
      }
    }
    exists next_first_slot.
    split.
    {
      exact Hcontiguous.
    }
    exists proposal_ev.
    repeat split; assumption.
  Qed.

  (**
    The first ACS-selected recovery window may jump over stale slot numbers.
    Its actual scheduled prefix is therefore the initial window followed by
    the readiness prefix of the selected window, not the numeric interval
    from slot one.  Completing that finite scheduled cover makes every honest
    Conductor propose to ACS window three.
  *)
  Lemma cadence_public_window_two_completed_prefix_proposes_window_three
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (decision_cutoff completion_cutoff : GlobalTime)
      (v : Validator) (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    node_is_honest v = true ->
    cadence_acs_decision_output_by
      tr decision_cutoff v 2 pairs ->
    (forall slot_no,
      In slot_no (acs_conductor_initial_window_slots conductor_config) ->
      cadence_slot_completed_by_time
        tr completion_cutoff v slot_no) ->
    (forall slot_no,
      In slot_no
        (acs_conductor_range_from
           (acs_conductor_decision_first_slot conductor_config pairs)
           (acs_conductor_readiness_threshold conductor_config)) ->
      cadence_slot_completed_by_time
        tr completion_cutoff v slot_no) ->
    exists first_slot,
      cadence_acs_proposed_by_time
        tr completion_cutoff v 3 first_slot.
  Proof using Type EqDecision1.
    intros Hexec Henv Hhonest Hdecision Hinitial_completed
      Hselected_completed.
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor_env.
    pose proof
      (cadence_public_readiness_threshold_positive Henv)
      as Hthreshold_positive.
    destruct Hdecision as
      [ev_decision
        [Hin_decision [Hdecision_time Hdecision_output]]].
    assert
      (Hseen : cadence_public_acs_decision_seen tr 2 pairs).
    {
      exists v, ev_decision.
      repeat split; assumption.
    }
    pose proof
      (cadence_conductor_safety_acs_decisions_positive
         Hconductor_env
         (v:=v) ev_decision 2 pairs
         Hhonest Hin_decision Hdecision_output)
      as Hfirst_positive.
    eapply
      (cadence_public_completed_cover_proposes_successor_by_time
         (tr:=tr) (net:=net)
         (decision_cutoff:=decision_cutoff)
         (completion_cutoff:=completion_cutoff)
         (v:=v) (window:=2) (pairs:=pairs)
         (acs_conductor_initial_window_slots conductor_config ++
          acs_conductor_range_from
            (acs_conductor_decision_first_slot conductor_config pairs)
            (acs_conductor_readiness_threshold conductor_config))).
    {
      exact Hexec.
    }
    {
      exact Henv.
    }
    {
      lia.
    }
    {
      exact Hhonest.
    }
    {
      unfold cadence_acs_decision_output_by.
      exists ev_decision.
      repeat split; assumption.
    }
    {
      apply in_app_iff.
      right.
      apply acs_conductor_range_from_in_bounds_complete;
        lia.
    }
    {
      intros slot_no Hin.
      apply in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      {
        exact (Hinitial_completed slot_no Hin).
      }
      {
        exact (Hselected_completed slot_no Hin).
      }
    }
    {
      intros conductor scheduled_slot Hhistory Hcurrent Hscheduled Hle.
      destruct
        (cadence_public_history_scheduled_slots_sourced
           Hhistory scheduled_slot Hscheduled)
        as [Hinitial | [source_window [source_pairs
          [Hsource_two [Hsource_current [Hsource_seen Hsource_in]]]]]].
      {
        apply in_app_iff.
        left.
        exact Hinitial.
      }
      {
        assert (Hsource_window : source_window = 2) by lia.
        subst source_window.
        pose proof
          (cadence_public_acs_decision_seen_agree
             Hconductor_env Hsource_seen Hseen)
          as Hfirst_agree.
        apply in_app_iff.
        right.
        unfold acs_conductor_window_slots in Hsource_in.
        pose proof
          (acs_conductor_range_from_in_bounds
             (acs_conductor_decision_first_slot
                conductor_config source_pairs)
             (acs_conductor_window_size conductor_config)
             scheduled_slot Hsource_in)
          as [Hlower _Hupper].
        apply acs_conductor_range_from_in_bounds_complete;
          lia.
      }
    }
  Qed.

  (**
    Composition form of the preceding handler theorem.  The two deadline
    premises are pure arithmetic obligations: they bound the already-proved
    one-shot Chorus completion deadlines for the initial window and for the
    readiness prefix selected by ACS window two.  No vote, certificate,
    completion, or Conductor proposal is assumed.
  *)
  Lemma cadence_public_window_two_all_honest_propose_window_three
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff decision_cutoff completion_cutoff : GlobalTime)
      (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    cadence_acs_all_honest_proposed_by_time
      tr proposal_cutoff 2 ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff 2 pairs ->
    (forall slot_no,
      In slot_no (acs_conductor_initial_window_slots conductor_config) ->
      cadence_public_one_shot_completion_deadline
        GST timer_lag mvba_latency
        (cadence_public_initial_slot_open_cutoff GST timer_lag slot_no)
        (acs_slot_at conductor_config slot_no) <= completion_cutoff) ->
    (forall slot_no,
      In slot_no
        (acs_conductor_range_from
           (acs_conductor_decision_first_slot conductor_config pairs)
           (acs_conductor_readiness_threshold conductor_config)) ->
      cadence_public_one_shot_completion_deadline
        GST timer_lag mvba_latency
        (Nat.max
           (Nat.max proposal_cutoff decision_cutoff)
           (slot_start network_delta
              (acs_slot_at conductor_config slot_no)) +
         conductor_open_lag)
        (acs_slot_at conductor_config slot_no) <= completion_cutoff) ->
    completion_cutoff <= tn_time net ->
    cadence_acs_all_honest_proposed_by_time
      tr completion_cutoff 3.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hall_two Hcommon_two
      Hinitial_deadline Hselected_deadline Hhorizon v Hhonest.
    destruct Hcommon_two as [Hvalid [Hdecisions Hagree]].
    destruct (Hdecisions v Hhonest)
      as [pairs_v [Hdecision_v Hperm_v]].
    assert
      (Hfirst_v :
        acs_conductor_decision_first_slot conductor_config pairs_v =
        acs_conductor_decision_first_slot conductor_config pairs).
    {
      unfold acs_conductor_decision_first_slot.
      apply acs_median_slot_number_permutation.
      apply Permutation.Permutation_map.
      exact Hperm_v.
    }
    assert
      (Hinitial_completed :
        forall slot_no,
          In slot_no
            (acs_conductor_initial_window_slots conductor_config) ->
          cadence_slot_completed_by_time
            tr completion_cutoff v slot_no).
    {
      intros slot_no Hin_initial.
      pose proof
        (Hinitial_deadline slot_no Hin_initial)
        as Hdeadline.
      assert
        (Hcompleted :
          cadence_slot_completed_by_time
            tr
            (cadence_public_one_shot_completion_deadline
               GST timer_lag mvba_latency
               (cadence_public_initial_slot_open_cutoff
                  GST timer_lag slot_no)
               (acs_slot_at conductor_config slot_no))
            v slot_no).
      {
        eapply cadence_public_initial_window_slot_completed;
          eauto.
        lia.
      }
      destruct Hcompleted as [ev [Hin_ev [Htime Hout]]].
      exists ev.
      repeat split; try assumption.
      lia.
    }
    assert
      (Hselected_completed :
        forall slot_no,
          In slot_no
            (acs_conductor_range_from
               (acs_conductor_decision_first_slot conductor_config pairs_v)
               (acs_conductor_readiness_threshold conductor_config)) ->
          cadence_slot_completed_by_time
            tr completion_cutoff v slot_no).
    {
      intros slot_no Hin_selected_v.
      assert
        (Hin_selected :
          In slot_no
            (acs_conductor_range_from
               (acs_conductor_decision_first_slot conductor_config pairs)
               (acs_conductor_readiness_threshold conductor_config))).
      {
        rewrite <- Hfirst_v.
        exact Hin_selected_v.
      }
      pose proof
        (Hselected_deadline slot_no Hin_selected)
        as Hdeadline.
      assert
        (Hin_window_v :
          In slot_no
            (acs_conductor_window_slots
               conductor_config
               (acs_conductor_decision_first_slot
                  conductor_config pairs_v))).
      {
        unfold acs_conductor_window_slots.
        apply acs_conductor_range_from_in_bounds_complete.
        {
          unfold acs_conductor_window_slots in Hin_selected_v.
          pose proof
            (acs_conductor_range_from_in_bounds
               (acs_conductor_decision_first_slot
                  conductor_config pairs_v)
               (acs_conductor_readiness_threshold conductor_config)
               slot_no Hin_selected_v)
            as [Hlower _Hupper].
          exact Hlower.
        }
        {
          unfold acs_conductor_window_slots in Hin_selected_v.
          pose proof
            (acs_conductor_range_from_in_bounds
               (acs_conductor_decision_first_slot
                  conductor_config pairs_v)
               (acs_conductor_readiness_threshold conductor_config)
               slot_no Hin_selected_v)
            as [_Hlower Hupper].
          pose proof
            (cadence_public_slot_schedule_config_wf
               (cadence_public_liveness_slot_schedule Henv))
            as [_Hwindow_positive [Hthreshold_below _Hschedule_wf]].
          lia.
        }
      }
      assert
        (Hcompleted :
          cadence_slot_completed_by_time
            tr
            (cadence_public_one_shot_completion_deadline
               GST timer_lag mvba_latency
               (Nat.max
                  (Nat.max proposal_cutoff decision_cutoff)
                  (slot_start network_delta
                     (acs_slot_at conductor_config slot_no)) +
                conductor_open_lag)
               (acs_slot_at conductor_config slot_no))
            v slot_no).
      {
        eapply
          (cadence_public_selected_window_all_honest_completed
             (tr:=tr) (net:=net)
             (proposal_cutoff:=proposal_cutoff)
             (decision_cutoff:=decision_cutoff)
             (window:=2) (pairs:=pairs) slot_no).
        {
          exact Hexec.
        }
        {
          exact Hsafety.
        }
        {
          exact Henv.
        }
        {
          lia.
        }
        {
          exact Hall_two.
        }
        {
          exact (conj Hvalid (conj Hdecisions Hagree)).
        }
        {
          rewrite <- Hfirst_v.
          exact Hin_window_v.
        }
        {
          lia.
        }
        {
          exact Hhonest.
        }
      }
      destruct Hcompleted as [ev [Hin_ev [Htime Hout]]].
      exists ev.
      repeat split; try assumption.
      lia.
    }
    destruct
      (cadence_public_window_two_completed_prefix_proposes_window_three
         (tr:=tr) (net:=net)
         (decision_cutoff:=decision_cutoff)
         (completion_cutoff:=completion_cutoff)
         (v:=v) (pairs:=pairs_v)
         Hexec Henv Hhonest Hdecision_v
         Hinitial_completed Hselected_completed)
      as [first_slot Hproposal].
    unfold cadence_acs_valid_proposal_by_time.
    exists first_slot.
    split.
    {
      pose proof
        (cadence_public_liveness_conductor_safety_environment Henv)
        as Hconductor_env.
      destruct Hproposal as
        [ev_proposal [Hin_proposal [Hproposal_time Hproposal_output]]].
      destruct
        (cadence_public_honest_acs_proposal_follows_previous_window
           (tr:=tr) (net:=net) (v:=v) ev_proposal
           (window:=3) first_slot
           Hexec Hconductor_env Hhonest Hin_proposal Hproposal_output
           (ltac:(lia)))
        as [previous_pairs [Hprevious_seen Hprevious_bound]].
      destruct Hprevious_seen as
        [decision_v [decision_ev
          [Hdecision_honest [Hin_decision Hdecision_output]]]].
      pose proof
        ((cadence_conductor_safety_acs_decisions_positive Hconductor_env)
           decision_v decision_ev 2 previous_pairs
           Hdecision_honest Hin_decision Hdecision_output)
        as Hprevious_positive.
      pose proof
        (cadence_public_slot_schedule_config_wf
           (cadence_public_liveness_slot_schedule Henv))
        as [Hwindow_positive _Hconfig].
      lia.
    }
    exact Hproposal.
  Qed.

  (**
    One honest ACS callback propagates the selected window's openings through
    the third-party ACS totality contract and the executable Conductor timer
    path.  Each receiver's own callback is traced to its earlier local ACS
    proposal; the callback therefore schedules the same median-selected slots,
    and generic bounded timer fairness opens them after at most
    [conductor_open_lag].
  *)
  Lemma cadence_public_selected_window_opening_totality
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (source : Validator) (source_ev : CadencePublicEventT)
      (window : nat) (pairs : list (Validator * nat))
      (slot_no : nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    (forall source0 source_ev0 window0 source_pairs0 deadline0,
      node_is_honest source0 = true ->
      In source_ev0 tr ->
      @event_outputs CadencePublicTimedParamsT
        source0
        (COutputAcs (CAcsOutputDecided window0 source_pairs0))
        source_ev0 ->
      reliable_delivery_deadline
        GST network_delta (te_time source_ev0) <= deadline0 ->
      forall v,
        node_is_honest v = true ->
        exists pairs0,
          cadence_acs_decision_output_by
            tr deadline0 v window0 pairs0) ->
    2 <= window ->
    node_is_honest source = true ->
    In source_ev tr ->
    @event_outputs CadencePublicTimedParamsT
      source (COutputAcs (CAcsOutputDecided window pairs)) source_ev ->
    In slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    Nat.max
      (reliable_delivery_deadline
         GST network_delta (te_time source_ev))
      (slot_start network_delta
         (acs_slot_at conductor_config slot_no)) +
      conductor_open_lag <= tn_time net ->
    forall v,
      node_is_honest v = true ->
      cadence_slot_opened_by_time
        tr
        (Nat.max
           (reliable_delivery_deadline
              GST network_delta (te_time source_ev))
           (slot_start network_delta
              (acs_slot_at conductor_config slot_no)) +
         conductor_open_lag)
        v (acs_slot_at conductor_config slot_no).
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Htotality Hwindow Hsource_honest
      Hin_source Hsource_output Hin_slot Hhorizon v Hhonest.
    set
      (decision_cutoff :=
        reliable_delivery_deadline
          GST network_delta (te_time source_ev)).
    destruct
      (Htotality
         source source_ev window pairs decision_cutoff
         Hsource_honest Hin_source Hsource_output
         ltac:(subst decision_cutoff; reflexivity)
         v Hhonest)
      as [pairs_v Hdecision_v].
    destruct Hdecision_v as
      [decision_ev [Hin_decision [Hdecision_time Hdecision_output]]].
    pose proof
      (cadence_public_liveness_acs_decision_sets_agree Henv)
      as Hagreement.
    unfold cadence_acs_decision_sets_agree in Hagreement.
    pose proof
      (Hagreement
         source v source_ev decision_ev window pairs pairs_v
         Hsource_honest Hhonest Hin_source Hin_decision
         Hsource_output Hdecision_output)
      as Hpermutation.
    assert
      (Hfirst_v :
        acs_conductor_decision_first_slot conductor_config pairs_v =
        acs_conductor_decision_first_slot conductor_config pairs).
    {
      unfold acs_conductor_decision_first_slot.
      apply acs_median_slot_number_permutation.
      apply Permutation.Permutation_map.
      exact (Permutation.Permutation_sym Hpermutation).
    }
    assert
      (Hin_slot_v :
        In slot_no
          (acs_conductor_window_slots
             conductor_config
             (acs_conductor_decision_first_slot
                conductor_config pairs_v))).
    {
      rewrite Hfirst_v.
      exact Hin_slot.
    }
    destruct
      (cadence_public_acs_decision_has_prior_local_proposal
         (tr:=tr) (net:=net) decision_ev (v:=v) window pairs_v
         Hexec Hhonest Hin_decision Hdecision_output)
      as [first_slot [proposal_ev
        [Hin_proposal [Hproposal_before Hproposal_output]]]].
    destruct
      (cadence_public_prior_proposal_then_decision_schedules_window_exact
         (tr:=tr) (net:=net)
         Hexec Hsafety Henv
         (v:=v) (window:=window) pairs_v decision_ev
         Hwindow Hhonest Hin_decision Hdecision_output
         (ex_intro _ first_slot
            (ex_intro _ proposal_ev
               (conj Hin_proposal
                  (conj Hproposal_before Hproposal_output))))
         slot_no Hin_slot_v)
      as [schedule_ev [deadline
        [Hin_schedule
          [Hschedule_time [Hdeadline Hschedule_output]]]]].
    eapply
      (cadence_public_exact_scheduled_slot_opened_by_time
         (tr:=tr) (net:=net)
         (schedule_cutoff:=decision_cutoff)
         (v:=v) (slot_no:=slot_no)
         (deadline:=deadline) schedule_ev);
      eauto.
    {
      pose proof
        (cadence_public_liveness_acs_decisions_valid Henv
           (v:=source) source_ev window pairs
           Hsource_honest Hin_source Hsource_output)
        as Hvalid.
      assert
        (Hfirst_positive :
          0 < acs_conductor_decision_first_slot
                conductor_config pairs_v).
      {
        rewrite Hfirst_v.
        exact (cadence_acs_valid_decision_median_positive Hvalid).
      }
      exact
        (@acs_conductor_window_slots_positive
           Validator conductor_config
           (acs_conductor_decision_first_slot
              conductor_config pairs_v)
           slot_no Hfirst_positive Hin_slot_v).
    }
    {
      eapply Nat.le_trans;
        eauto.
    }
  Qed.

  (**
    Relative form of selected-window opening totality.  If one honest node has
    opened a selected slot by [source_open_cutoff], its selecting ACS callback
    occurred earlier and the slot's public start is no later than that opening.
    ACS totality and bounded timer fairness therefore make every honest node
    open by one network delay plus [conductor_open_lag] after the later of GST
    and [source_open_cutoff].
  *)
  Lemma cadence_public_selected_window_opening_totality_from_open
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (source : Validator) (source_ev : CadencePublicEventT)
      (window : nat) (pairs : list (Validator * nat))
      (slot_no : nat) (source_open_cutoff : GlobalTime) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    (forall source0 source_ev0 window0 source_pairs0 deadline0,
      node_is_honest source0 = true ->
      In source_ev0 tr ->
      @event_outputs CadencePublicTimedParamsT
        source0
        (COutputAcs (CAcsOutputDecided window0 source_pairs0))
        source_ev0 ->
      reliable_delivery_deadline
        GST network_delta (te_time source_ev0) <= deadline0 ->
      forall v,
        node_is_honest v = true ->
        exists pairs0,
          cadence_acs_decision_output_by
            tr deadline0 v window0 pairs0) ->
    2 <= window ->
    node_is_honest source = true ->
    In source_ev tr ->
    @event_outputs CadencePublicTimedParamsT
      source (COutputAcs (CAcsOutputDecided window pairs)) source_ev ->
    In slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    cadence_slot_opened_by_time
      tr source_open_cutoff source
      (acs_slot_at conductor_config slot_no) ->
    reliable_delivery_deadline
      GST network_delta source_open_cutoff + conductor_open_lag <=
      tn_time net ->
    forall v,
      node_is_honest v = true ->
      cadence_slot_opened_by_time
        tr
        (reliable_delivery_deadline
           GST network_delta source_open_cutoff + conductor_open_lag)
        v (acs_slot_at conductor_config slot_no).
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Htotality Hwindow Hsource_honest
      Hin_source Hsource_output Hin_slot Hsource_opened Hhorizon
      v Hhonest.
    pose proof
      (cadence_public_liveness_acs_decisions_valid Henv
         (v:=source) source_ev window pairs
         Hsource_honest Hin_source Hsource_output)
      as Hvalid.
    assert (Hslot_positive : 0 < slot_no).
    {
      exact
        (@acs_conductor_window_slots_positive
           Validator conductor_config
           (acs_conductor_decision_first_slot conductor_config pairs)
           slot_no
           (cadence_acs_valid_decision_median_positive Hvalid)
           Hin_slot).
    }
    pose proof
      (cadence_public_slot_schedule_wf
         (cadence_public_liveness_slot_schedule Henv))
      as Hschedule_wf.
    destruct Hschedule_wf as
      [Hslot_numbers [_Hproposers_nodup _Hdeadlines_monotone]].
    assert
      (Hsource_opened_number :
        cadence_slot_number_opened_by_time
          tr source_open_cutoff source slot_no).
    {
      exists (acs_slot_at conductor_config slot_no).
      split.
      {
        exact (Hslot_numbers slot_no Hslot_positive).
      }
      exact Hsource_opened.
    }
    pose proof
      (cadence_public_selected_window_decision_precedes_open
         (tr:=tr) (net:=net)
         (v:=source) (window:=window) pairs source_ev
         (slot_no:=slot_no) (open_cutoff:=source_open_cutoff)
         Hexec Henv Hsource_honest Hin_source Hsource_output
         Hwindow Hin_slot Hsource_opened_number)
      as Hdecision_before.
    assert
      (Hslot_start :
        slot_start network_delta
          (acs_slot_at conductor_config slot_no) <= source_open_cutoff).
    {
      destruct Hsource_opened as
        [open_ev [Hin_open [Hopen_time Hopen_output]]].
      eapply Nat.le_trans.
      {
        eapply
          (cadence_public_liveness_no_early_open_scheduled
             (s:=acs_slot_at conductor_config slot_no)
             (v:=source) open_ev Hexec Henv).
        - unfold cadence_slot_in_schedule.
          split.
          + exact Hslot_positive.
          + reflexivity.
        - exact Hsource_honest.
        - exact Hin_open.
        - exact Hopen_output.
      }
      exact Hopen_time.
    }
    assert
      (Hopen_bound :
        Nat.max
          (reliable_delivery_deadline
             GST network_delta (te_time source_ev))
          (slot_start network_delta
             (acs_slot_at conductor_config slot_no)) +
        conductor_open_lag <=
        reliable_delivery_deadline
          GST network_delta source_open_cutoff + conductor_open_lag).
    {
      unfold reliable_delivery_deadline in *.
      apply Nat.add_le_mono_r.
      apply Nat.max_lub.
      {
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_l.
        lia.
      }
      lia.
    }
    pose proof
      (cadence_public_selected_window_opening_totality
         (tr:=tr) (net:=net)
         (source:=source) source_ev
         (window:=window) pairs slot_no
         Hexec Hsafety Henv Htotality Hwindow Hsource_honest
         Hin_source Hsource_output Hin_slot ltac:(lia)
         (v:=v) Hhonest)
      as Hopened.
    destruct Hopened as [ev [Hin [Htime Houtput]]].
    exists ev.
    repeat split; try assumption.
    lia.
  Qed.

  (**
    Concrete Chorus completion totality inside executable Cadence.  Once every
    honest validator has opened the canonical slot, one honest completion
    carries enough certified evidence for every other honest validator to
    complete by any later observation cutoff that covers both the opening and
    the reliable-delivery deadline.  The proof uses the existing one-slot
    projection and the reactive Chorus handler theorem; no completion of the
    receiver is assumed.
  *)
  Lemma cadence_public_completion_totality
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (s : SlotT) (sender receiver : Validator)
      (completion_cutoff observation_cutoff : GlobalTime) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    cadence_slot_in_schedule conductor_config s ->
    node_is_honest sender = true ->
    node_is_honest receiver = true ->
    cadence_slot_completed_by_time
      tr completion_cutoff sender (slot_number s) ->
    (forall v,
      node_is_honest v = true ->
      cadence_slot_opened_by_time
        tr observation_cutoff v s) ->
    reliable_delivery_deadline
      GST network_delta completion_cutoff <= observation_cutoff ->
    observation_cutoff <= tn_time net ->
    cadence_slot_completed_by_time
      tr observation_cutoff receiver (slot_number s).
  Proof using Type EqDecision1.
    intros Hexec Henv Hscheduled Hsender_honest Hreceiver_honest
      Hsender_completed Hopened Hdelivery Hhorizon.
    destruct Hscheduled as [Hslot_positive Hslot_canonical].
    destruct
      (cadence_initialized_execution_projects_from_final_schedule
         (source_trace:=tr) (watched_slot:=s)
         (final_source:=net)
         (watched_slot_no:=slot_number s)
         Hexec
         (cadence_public_liveness_conductor_safety_environment Henv)
         (eq_sym Hslot_canonical) eq_refl)
      as [target_net [target_trace
        [Htarget_exec [Hfinal_projects
          [Hobservations [Hsteps Hdeliveries]]]]]].
    {
      intros honest_v final_local Hhonest_v Hstarted Hstate.
      eapply cadence_public_liveness_opened_slot_in_final_schedule.
      {
        exact Hexec.
      }
      {
        exact Henv.
      }
      {
        exact Hhonest_v.
      }
      {
        exact (Hopened honest_v Hhonest_v).
      }
      {
        exact Hstate.
      }
    }
    assert (Htarget_horizon : observation_cutoff <= tn_time target_net).
    {
      eapply Nat.le_trans.
      {
        exact Hhorizon.
      }
      {
        exact
          (Nat.eq_le_incl
             _ _ (cadence_projected_time Hfinal_projects)).
      }
    }
    assert
      (Htarget_reliable :
        @same_contents_reliable_delivery_across_gst
          (CadencePublicProjectedMcpTimedParams tr s)
          GST network_delta
          (fun packet =>
            mcp_reliable_packet packet /\
            In (mcp_message_slot (tp_body packet)) [s])
          target_trace (tn_time target_net)).
    {
      eapply cadence_reliable_delivery_projects_to_chorus; eauto.
      pose proof
        (cadence_public_liveness_network_delivery Henv)
        as Hsource_reliable.
      replace (tn_time target_net) with (tn_time net).
      {
        exact Hsource_reliable.
      }
      {
        exact (cadence_projected_time Hfinal_projects).
      }
    }
    assert
      (Htarget_openings_scheduled :
        forall v opened,
          node_is_honest v = true ->
          mcp_slot_opened_by_time
            target_trace (tn_time target_net) v opened ->
          mcp_slot_in_schedule
            (acs_slot_at conductor_config) opened).
    {
      intros v opened Hhonest Hopened_target.
      unfold mcp_slot_in_schedule.
      exact
        (cadence_public_projected_openings_scheduled_from_schedule
           (source_trace:=tr) (watched_slot:=s)
           (target_trace:=target_trace)
           (conj Hslot_positive Hslot_canonical) Hobservations
           (v:=v) (t:=tn_time target_net) (s:=opened)
           Hhonest Hopened_target).
    }
    assert
      (Htarget_sender_completed :
        mcp_slot_completed_by_time
          target_trace completion_cutoff sender (slot_number s)).
    {
      eapply cadence_public_projected_completion_by_time_from_source;
        eauto.
    }
    assert
      (Htarget_receiver_opened :
        exists ev_open,
          In ev_open target_trace /\
          mcp_open_slot_input_event receiver s ev_open /\
          mcp_event_outputs receiver (MOutputOpened s) ev_open /\
          te_time ev_open <= observation_cutoff).
    {
      eapply cadence_public_projected_opens_watched_slot; eauto.
    }
    destruct
      (classic
         (mcp_slot_completed_by_time
            target_trace observation_cutoff receiver (slot_number s)))
      as [Hreceiver_completed | Hreceiver_not_completed].
    {
      exact
        (cadence_completed_by_time_from_projected_trace
           Hsteps Hreceiver_honest Hreceiver_completed).
    }
    assert
      (Hreceiver_not_skipped :
        ~ mcp_slot_skipped_by_time
            target_trace observation_cutoff receiver (slot_number s)).
    {
      intros Hskipped.
      eapply
        (cadence_public_projected_no_honest_open_skip_conflict
           (source_trace:=tr) (watched_slot:=s)
           (target_trace:=target_trace)
           Hobservations
           (v_open:=receiver) (v_skip:=receiver)
           (t_open:=observation_cutoff) (t_skip:=observation_cutoff)
           (slot_no:=slot_number s)
           Hreceiver_honest Hreceiver_honest).
      {
        exists s.
        split.
        {
          reflexivity.
        }
        destruct Htarget_receiver_opened as
          [ev_open [Hin_open [_Hinput [Houtput Htime]]]].
        exists ev_open.
        repeat split; assumption.
      }
      {
        exact Hskipped.
      }
    }
    destruct Htarget_sender_completed as
      [sender_ev
        [Hin_sender [Hsender_time Hsender_output]]].
    assert
      (Htarget_completed :
        mcp_slot_completed_by_time
          target_trace observation_cutoff receiver (slot_number s)).
    {
      eapply
        (mcp_reactive_completion_event_propagates_to_honest_receiver
           (GST:=GST)
           (slot_at:=acs_slot_at conductor_config)
           (open_cutoff:=observation_cutoff)
           (delivery_cutoff:=observation_cutoff)
           [s]
           (tr:=target_trace) (net:=target_net)
           (sender:=sender) (receiver:=receiver)
           sender_ev (target_slot:=s)).
      {
        exact Htarget_exec.
      }
      {
        exact Htarget_reliable.
      }
      {
        change
          (mcp_slot_in_schedule
             (acs_slot_at conductor_config) s).
        split; assumption.
      }
      {
        simpl.
        auto.
      }
      {
        exact Hsender_honest.
      }
      {
        exact Hreceiver_honest.
      }
      {
        exact Hin_sender.
      }
      {
        exact Hsender_output.
      }
      {
        exact (validators_all receiver).
      }
      {
        unfold reliable_delivery_deadline in *.
        eapply Nat.le_trans.
        {
          apply Nat.add_le_mono_r.
          apply Nat.max_le_compat_l.
          exact Hsender_time.
        }
        exact Hdelivery.
      }
      {
        exact Htarget_horizon.
      }
      {
        exact Htarget_receiver_opened.
      }
      {
        apply Nat.le_refl.
      }
      {
        exact Htarget_openings_scheduled.
      }
      {
        exact Hreceiver_not_completed.
      }
      {
        exact Hreceiver_not_skipped.
      }
    }
    exact
      (cadence_completed_by_time_from_projected_trace
         Hsteps Hreceiver_honest Htarget_completed).
  Qed.

  (**
    Relative completion synchronization for an ACS-selected slot.  A source
    completion implies that the source opened the canonical slot.  Opening
    totality first gives every honest receiver the slot, and the source's
    completion packet then propagates the certified evidence within the same
    relative deadline.
  *)
  Lemma cadence_public_selected_window_completion_totality_from_completion
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (source : Validator) (source_ev : CadencePublicEventT)
      (window : nat) (pairs : list (Validator * nat))
      (slot_no : nat) (source_completion_cutoff : GlobalTime) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    (forall source0 source_ev0 window0 source_pairs0 deadline0,
      node_is_honest source0 = true ->
      In source_ev0 tr ->
      @event_outputs CadencePublicTimedParamsT
        source0
        (COutputAcs (CAcsOutputDecided window0 source_pairs0))
        source_ev0 ->
      reliable_delivery_deadline
        GST network_delta (te_time source_ev0) <= deadline0 ->
      forall v,
        node_is_honest v = true ->
        exists pairs0,
          cadence_acs_decision_output_by
            tr deadline0 v window0 pairs0) ->
    2 <= window ->
    node_is_honest source = true ->
    In source_ev tr ->
    @event_outputs CadencePublicTimedParamsT
      source (COutputAcs (CAcsOutputDecided window pairs)) source_ev ->
    In slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    cadence_slot_completed_by_time
      tr source_completion_cutoff source slot_no ->
    reliable_delivery_deadline
      GST network_delta source_completion_cutoff + conductor_open_lag <=
      tn_time net ->
    forall v,
      node_is_honest v = true ->
      cadence_slot_completed_by_time
        tr
        (reliable_delivery_deadline
           GST network_delta source_completion_cutoff + conductor_open_lag)
        v slot_no.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Htotality Hwindow Hsource_honest
      Hin_source Hsource_output Hin_slot Hsource_completed Hhorizon
      v Hhonest.
    pose proof
      (cadence_public_liveness_acs_decisions_valid Henv
         (v:=source) source_ev window pairs
         Hsource_honest Hin_source Hsource_output)
      as Hvalid.
    assert (Hslot_positive : 0 < slot_no).
    {
      exact
        (@acs_conductor_window_slots_positive
           Validator conductor_config
           (acs_conductor_decision_first_slot conductor_config pairs)
           slot_no
           (cadence_acs_valid_decision_median_positive Hvalid)
           Hin_slot).
    }
    assert
      (Hscheduled :
        cadence_slot_in_schedule
          conductor_config (acs_slot_at conductor_config slot_no)).
    {
      unfold cadence_slot_in_schedule.
      split.
      {
        exact Hslot_positive.
      }
      reflexivity.
    }
    assert
      (Hsource_opened_number :
        cadence_slot_number_opened_by_time
          tr source_completion_cutoff source slot_no).
    {
      eapply cadence_completed_observation_implies_opened_by_time;
        eauto.
    }
    assert
      (Hsource_opened :
        cadence_slot_opened_by_time
          tr source_completion_cutoff source
          (acs_slot_at conductor_config slot_no)).
    {
      eapply cadence_slot_number_opened_as_canonical_by_time;
        eauto.
      exact
        (cadence_public_liveness_conductor_safety_environment Henv).
    }
    assert
      (Hopened :
        forall honest_v,
          node_is_honest honest_v = true ->
          cadence_slot_opened_by_time
            tr
            (reliable_delivery_deadline
               GST network_delta source_completion_cutoff +
             conductor_open_lag)
            honest_v (acs_slot_at conductor_config slot_no)).
    {
      intros honest_v Hhonest_v.
      eapply
        (cadence_public_selected_window_opening_totality_from_open
           (tr:=tr) (net:=net)
           (source:=source) source_ev
           (window:=window) pairs
           (slot_no:=slot_no)
           (source_open_cutoff:=source_completion_cutoff)
           Hexec Hsafety Henv Htotality Hwindow Hsource_honest
           Hin_source Hsource_output Hin_slot Hsource_opened Hhorizon
           (v:=honest_v) Hhonest_v).
    }
    eapply
      (cadence_public_completion_totality
         (tr:=tr) (net:=net)
         (s:=acs_slot_at conductor_config slot_no)
         (sender:=source) (receiver:=v)
         (completion_cutoff:=source_completion_cutoff)
         (observation_cutoff:=
            reliable_delivery_deadline
              GST network_delta source_completion_cutoff +
            conductor_open_lag));
      eauto.
    {
      unfold reliable_delivery_deadline.
      lia.
    }
  Qed.

  (** Completion evidence at one honest node synchronizes any legitimately
      scheduled slot.  Initial slots use their public startup schedule; selected
      slots recover the same node's selecting ACS callback from the opening that
      preceded completion. *)
  Lemma cadence_public_selected_through_completion_totality
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (source : Validator) (current_window candidate : nat)
      (source_completion_cutoff : GlobalTime) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    (forall source0 source_ev0 window0 source_pairs0 deadline0,
      node_is_honest source0 = true ->
      In source_ev0 tr ->
      @event_outputs CadencePublicTimedParamsT
        source0
        (COutputAcs (CAcsOutputDecided window0 source_pairs0))
        source_ev0 ->
      reliable_delivery_deadline
        GST network_delta (te_time source_ev0) <= deadline0 ->
      forall v0,
        node_is_honest v0 = true ->
        exists pairs0,
          cadence_acs_decision_output_by
            tr deadline0 v0 window0 pairs0) ->
    node_is_honest source = true ->
    cadence_public_slot_selected_through tr current_window candidate ->
    cadence_slot_completed_by_time
      tr source_completion_cutoff source candidate ->
    reliable_delivery_deadline
      GST network_delta source_completion_cutoff + conductor_open_lag <=
      tn_time net ->
    forall v,
      node_is_honest v = true ->
      cadence_slot_completed_by_time
        tr
        (reliable_delivery_deadline
           GST network_delta source_completion_cutoff + conductor_open_lag)
        v candidate.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Htotality Hsource_honest Hselected
      Hsource_completed Hhorizon v Hhonest.
    assert
      (Hsource_opened_number :
        cadence_slot_number_opened_by_time
          tr source_completion_cutoff source candidate).
    {
      eapply cadence_completed_observation_implies_opened_by_time; eauto.
    }
    destruct Hselected as
      [Hinitial |
       [source_window [source_pairs
         [Hsource_window [Hsource_bound [Hsource_seen Hcandidate]]]]]].
    {
      assert (Hcandidate_positive : 0 < candidate).
      {
        eapply acs_conductor_window_slots_positive with (first:=1).
        - lia.
        - exact Hinitial.
      }
      assert
        (Hscheduled :
          cadence_slot_in_schedule
            conductor_config (acs_slot_at conductor_config candidate)).
      {
        unfold cadence_slot_in_schedule.
        split; auto.
      }
      assert
        (Hsource_opened :
          cadence_slot_opened_by_time
            tr source_completion_cutoff source
            (acs_slot_at conductor_config candidate)).
      {
        eapply cadence_slot_number_opened_as_canonical_by_time; eauto.
        exact
          (cadence_public_liveness_conductor_safety_environment Henv).
      }
      assert
        (Hslot_start :
          slot_start network_delta
            (acs_slot_at conductor_config candidate) <=
          source_completion_cutoff).
      {
        destruct Hsource_opened as
          [open_ev [Hin_open [Hopen_time Hopen_output]]].
        eapply Nat.le_trans.
        - eapply
            (cadence_public_liveness_no_early_open_scheduled
               (s:=acs_slot_at conductor_config candidate)
               (v:=source) open_ev Hexec Henv);
            eauto.
        - exact Hopen_time.
      }
      assert
        (Hall_opened :
          forall honest_v,
            node_is_honest honest_v = true ->
            cadence_slot_opened_by_time
              tr
              (reliable_delivery_deadline
                 GST network_delta source_completion_cutoff +
               conductor_open_lag)
              honest_v (acs_slot_at conductor_config candidate)).
      {
        intros honest_v Hhonest_v.
        eapply
          (cadence_initial_window_slot_opened_by_time
             (tr:=tr) (net:=net)
             (GST:=GST) (clock_skew:=clock_epsilon)
             (timer_lag:=timer_lag)
             (observation_time:=
               reliable_delivery_deadline
                 GST network_delta source_completion_cutoff +
               conductor_open_lag)
             honest_v (slot_no:=candidate)).
        - exact Hexec.
        - exact
            (cadence_public_liveness_conductor_safety_environment Henv).
        - exact (cadence_public_liveness_bounded_clock_skew Henv).
        - exact (cadence_public_liveness_timer_fairness Henv).
        - exact (cadence_public_liveness_honest_startup Henv).
        - exact Hhonest_v.
        - exact Hcandidate_positive.
        - exact Hinitial.
        - eapply Nat.le_trans.
          + eapply cadence_public_initial_slot_open_cutoff_from_base.
            exact Henv.
          + unfold reliable_delivery_deadline.
            lia.
        - exact Hhorizon.
      }
      eapply
        (cadence_public_completion_totality
           (tr:=tr) (net:=net)
           (s:=acs_slot_at conductor_config candidate)
           (sender:=source) (receiver:=v)
           (completion_cutoff:=source_completion_cutoff)
           (observation_cutoff:=
             reliable_delivery_deadline
               GST network_delta source_completion_cutoff +
             conductor_open_lag)).
      - exact Hexec.
      - exact Henv.
      - exact Hscheduled.
      - exact Hsource_honest.
      - exact Hhonest.
      - exact Hsource_completed.
      - exact Hall_opened.
      - unfold reliable_delivery_deadline.
        lia.
      - exact Hhorizon.
    }
    destruct Hsource_seen as
      [decision_source [decision_ev
        [Hdecision_honest [Hin_decision Hdecision_output]]]].
    assert
      (Htarget_seen :
        cadence_public_acs_decision_seen
          tr source_window source_pairs).
    {
      exists decision_source, decision_ev.
      repeat split; assumption.
    }
    destruct
      (cadence_public_selected_window_open_has_local_decision
         (tr:=tr) (net:=net) (v:=source)
         (window:=source_window) (pairs:=source_pairs)
         (slot_no:=candidate) (open_cutoff:=source_completion_cutoff)
         Hexec Henv Hsource_honest Htarget_seen Hsource_window
         Hcandidate Hsource_opened_number)
      as [local_pairs [local_decision
        [Hin_local [Hlocal_output [Hfirst Hlocal_before]]]]].
    eapply
      (cadence_public_selected_window_completion_totality_from_completion
         (tr:=tr) (net:=net)
         (source:=source) local_decision
         (window:=source_window) local_pairs
         (slot_no:=candidate)
         (source_completion_cutoff:=source_completion_cutoff)).
    - exact Hexec.
    - exact Hsafety.
    - exact Henv.
    - exact Htotality.
    - exact Hsource_window.
    - exact Hsource_honest.
    - exact Hin_local.
    - exact Hlocal_output.
    - rewrite Hfirst.
      exact Hcandidate.
    - exact Hsource_completed.
    - exact Hhorizon.
    - exact Hhonest.
  Qed.

  (** Every element counted by the completed-prefix function is completed. *)
  Lemma acs_conductor_completed_prefix_firstn_member
      (scheduled completed : list nat) (prefix slot_no : nat) :
    prefix <=
      acs_conductor_completed_prefix_length scheduled completed ->
    In slot_no (firstn prefix scheduled) ->
    acs_conductor_member slot_no completed = true.
  Proof using Type.
    revert scheduled slot_no.
    induction prefix as [|prefix IH];
      intros scheduled slot_no Hprefix Hin.
    {
      simpl in Hin.
      contradiction.
    }
    destruct scheduled as [|scheduled_slot rest].
    {
      simpl in Hprefix.
      lia.
    }
    cbn [acs_conductor_completed_prefix_length] in Hprefix.
    destruct
      (acs_conductor_member scheduled_slot completed)
      eqn:Hscheduled_completed.
    2: {
      lia.
    }
    simpl in Hin.
    destruct Hin as [Heq | Hin].
    {
      subst slot_no.
      exact Hscheduled_completed.
    }
    eapply (IH rest slot_no).
    {
      lia.
    }
    exact Hin.
  Qed.

  (**
    The Boolean readiness test means that the schedule prefix obtained by
    removing the configured unready tail consists only of completed slots.
    This is the reverse direction needed when an observed ACS proposal is
    traced back to Conductor's readiness guard.
  *)
  Lemma acs_conductor_ready_firstn_completed
      (conductor : @AcsConductorState Validator) (slot_no : nat) :
    acs_conductor_ready conductor_config conductor = true ->
    In slot_no
      (firstn
         (length (acs_scheduled_slots conductor) -
          (acs_conductor_window_size conductor_config -
           acs_conductor_readiness_threshold conductor_config))
         (acs_scheduled_slots conductor)) ->
    acs_conductor_member
      slot_no (acs_completed_slots conductor) = true.
  Proof using Type.
    intros Hready Hin.
    unfold acs_conductor_ready in Hready.
    apply Nat.leb_le in Hready.
    eapply
      (acs_conductor_completed_prefix_firstn_member
         (acs_scheduled_slots conductor)
         (acs_completed_slots conductor)
         (prefix:=
            length (acs_scheduled_slots conductor) -
            (acs_conductor_window_size conductor_config -
             acs_conductor_readiness_threshold conductor_config))
         slot_no).
    {
      lia.
    }
    exact Hin.
  Qed.

  (** An emitted ACS proposal witnesses that the proposal guard saw readiness. *)
  Lemma acs_conductor_maybe_propose_output_ready
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator))
      (window first_slot : nat) :
    acs_conductor_maybe_propose conductor_config now conductor =
      (outputs, conductor') ->
    In (AcsCOutputAcsPropose window first_slot) outputs ->
    acs_conductor_ready conductor_config conductor = true.
  Proof using Type.
    intros Hpropose Houtput.
    unfold acs_conductor_maybe_propose in Hpropose.
    destruct
      (acs_conductor_ready conductor_config conductor &&
       negb
         (acs_conductor_member
            (S (acs_current_window conductor))
            (acs_proposed_windows conductor)))
      eqn:Hguard.
    {
      apply Bool.andb_true_iff in Hguard.
      exact (proj1 Hguard).
    }
    inversion Hpropose; subst outputs conductor'; clear Hpropose.
    contradiction.
  Qed.

  (**
    A proposal emitted while recording a Chorus completion witnesses readiness
    of the intermediate Conductor state that contains that completion.
  *)
  Lemma acs_conductor_after_completion_output_ready
      (completed_slot : nat) (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator))
      (window first_slot : nat) :
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (outputs, conductor') ->
    In (AcsCOutputAcsPropose window first_slot) outputs ->
    acs_conductor_ready
      conductor_config
      {|
        acs_current_window := acs_current_window conductor;
        acs_scheduled_slots := acs_scheduled_slots conductor;
        acs_completed_slots :=
          acs_conductor_add_slot
            completed_slot (acs_completed_slots conductor);
        acs_last_slots := acs_last_slots conductor;
        acs_proposed_windows := acs_proposed_windows conductor;
        acs_pending_decisions := acs_pending_decisions conductor;
      |} = true.
  Proof using Type.
    intros Hcompletion Houtput.
    unfold acs_conductor_after_completion in Hcompletion.
    set
      (marked :=
        {|
          acs_current_window := acs_current_window conductor;
          acs_scheduled_slots := acs_scheduled_slots conductor;
          acs_completed_slots :=
            acs_conductor_add_slot
              completed_slot (acs_completed_slots conductor);
          acs_last_slots := acs_last_slots conductor;
          acs_proposed_windows := acs_proposed_windows conductor;
          acs_pending_decisions := acs_pending_decisions conductor;
        |})
      in *.
    destruct
      (acs_conductor_maybe_propose conductor_config now marked)
      as [proposal_outputs proposed] eqn:Hpropose.
    destruct
      (acs_conductor_maybe_enter_pending conductor_config now proposed)
      as [entry_outputs entered] eqn:Henter.
    inversion Hcompletion; subst outputs conductor'; clear Hcompletion.
    apply in_app_or in Houtput.
    destruct Houtput as [Houtput | Houtput].
    {
      change (acs_conductor_ready conductor_config marked = true).
      eapply acs_conductor_maybe_propose_output_ready;
        eauto.
    }
    exfalso.
    eapply acs_conductor_maybe_enter_pending_no_propose;
      eauto.
  Qed.

  (**
    Any honest successor-window estimate emitted by [cutoff] is contiguous if
    that cutoff, including the possible fast-clock error, precedes the current
    window's final slot.  This form applies to every proposal considered by
    ACS validity, not only to the particular proposal constructed by a forward
    completion proof.
  *)
  Lemma cadence_public_honest_successor_proposal_contiguous_by_time
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (cutoff : GlobalTime)
      (v : Validator) (window proposed_first_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    node_is_honest v = true ->
    cadence_public_acs_decision_seen tr window previous_pairs ->
    2 <= window ->
    cadence_acs_proposed_by_time
      tr cutoff v (S window) proposed_first_slot ->
    cutoff + clock_epsilon <=
      slot_start network_delta
        (acs_slot_at conductor_config
           (acs_conductor_decision_first_slot
              conductor_config previous_pairs +
            acs_conductor_window_size conductor_config - 1)) ->
    proposed_first_slot =
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_window_size conductor_config.
  Proof using Type EqDecision1.
    intros Hexec Henv Hhonest Hprevious Hwindow Hproposal Hcutoff.
    destruct Hproposal as
      [proposal_ev
        [Hin_proposal [Hproposal_time Hproposal_output]]].
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) proposal_ev v
         Hexec Hin_proposal Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htrace [Hprefix [Hstep [_Hsuffix Hstate_before]]]]]]]]].
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor_env.
    assert (Hnetwork_history : cadence_network_public_history tr net_before).
    {
      eapply cadence_timed_step_star_network_public_history.
      {
        exact Hconductor_env.
      }
      {
        intros ev0 Hin0.
        rewrite Htrace.
        apply in_app_iff.
        left.
        exact Hin0.
      }
      {
        exact Hprefix.
      }
      {
        intros v0 st0 _Hhonest0 Hstarted0 _Hstate0.
        simpl in Hstarted0.
        contradiction.
      }
    }
    assert (Hstarted_before : In v (tn_started net_before)).
    {
      eapply cadence_timed_step_acs_proposal_output_started_before;
        eauto.
    }
    pose proof
      (Hnetwork_history v st_before Hhonest Hstarted_before Hstate_before)
      as Hhistory.
    pose proof
      (cadence_public_liveness_bounded_clock_skew Henv
         (h:=v) (te_time proposal_ev) Hhonest)
      as [Hclock_fast _Hclock_slow].
    assert
      (Hlocal_before_last :
        local_clock v (te_time proposal_ev) <=
        acs_conductor_slot_start conductor_config
          (acs_conductor_decision_first_slot
             conductor_config previous_pairs +
           acs_conductor_window_size conductor_config - 1)).
    {
      unfold acs_conductor_slot_start.
      rewrite
        (cadence_public_slot_schedule_network_delta_matches
           (cadence_public_liveness_slot_schedule Henv)).
      change
        (local_clock v (te_time proposal_ev) <=
         te_time proposal_ev + clock_epsilon)
        in Hclock_fast.
      lia.
    }
    eapply cadence_public_timed_step_target_proposal_contiguous.
    {
      apply periodic_conductor_config_first_slot_oracle_correct.
      exact
        (cadence_public_slot_period_positive
           (cadence_public_liveness_recovery_timing Henv)).
    }
    {
      exact Hconductor_env.
    }
    {
      exact (cadence_public_liveness_mvba_callback_clock Henv).
    }
    {
      exact Hhonest.
    }
    {
      exact Hin_proposal.
    }
    {
      replace (Nat.pred (S window)) with window by lia.
      exact Hprevious.
    }
    {
      lia.
    }
    {
      exact Hlocal_before_last.
    }
    {
      exact Hstep.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hhistory.
    }
    {
      exact Hproposal_output.
    }
  Qed.

  (**
    Smooth recovery step.  The forward completion proof makes every honest
    Conductor propose to the successor ACS instance.  If that proposal cutoff
    still precedes the current window's last slot, every honest estimate is the
    same contiguous first slot; ACS validity and the Byzantine bound then fix
    the decided median to that slot despite arbitrary Byzantine estimates.
  *)
  Lemma cadence_public_recovery_smooth_successor_stage
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (current_window : nat)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (current_pairs : list (Validator * nat))
      (stages : list CadencePublicRecoveryStage) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    2 <= current_window ->
    cadence_public_acs_decision_seen
      tr current_window current_pairs ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff current_window current_pairs ->
    cadence_public_recovery_stages_cover_through
      current_window stages ->
    cadence_public_recovery_stages_seen tr stages ->
    cadence_public_recovery_stages_live tr stages ->
    cadence_public_recovery_stages_bounded_by
      proposal_cutoff decision_cutoff stages ->
    cadence_public_recovery_stages_no_later_than
      current_window stages ->
    GST <=
      cadence_public_recovery_completion_base
        proposal_cutoff decision_cutoff current_pairs ->
    cadence_public_recovery_completion_cutoff
      conductor_open_lag mvba_latency
      proposal_cutoff decision_cutoff current_pairs +
      clock_epsilon <=
      slot_start network_delta
        (acs_slot_at conductor_config
           (acs_conductor_decision_first_slot
              conductor_config current_pairs +
            acs_conductor_window_size conductor_config - 1)) ->
    cadence_public_recovery_completion_cutoff
      conductor_open_lag mvba_latency
      proposal_cutoff decision_cutoff current_pairs +
      acs_decision_delay <= tn_time net ->
    exists next_pairs,
      cadence_acs_all_honest_proposed_by_time
        tr
        (cadence_public_recovery_completion_cutoff
           conductor_open_lag mvba_latency
           proposal_cutoff decision_cutoff current_pairs)
        (S current_window) /\
      cadence_public_acs_decision_seen
        tr (S current_window) next_pairs /\
      cadence_acs_common_decision_by
        tr
        (cadence_public_recovery_completion_cutoff
           conductor_open_lag mvba_latency
           proposal_cutoff decision_cutoff current_pairs)
        (cadence_public_recovery_completion_cutoff
           conductor_open_lag mvba_latency
           proposal_cutoff decision_cutoff current_pairs +
         acs_decision_delay)
        (S current_window) next_pairs /\
      acs_conductor_decision_first_slot conductor_config next_pairs =
        acs_conductor_decision_first_slot
          conductor_config current_pairs +
        acs_conductor_window_size conductor_config.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Hwindow Hcurrent_seen Hcommon Hcovers Hseen
      Hlive Hbounded Hstages_windows HGST_base Hbefore_last Hhorizon.
    set
      (completion_cutoff :=
        cadence_public_recovery_completion_cutoff
          conductor_open_lag mvba_latency
          proposal_cutoff decision_cutoff current_pairs).
    destruct
      (cadence_public_recovery_successor_stage
         (tr:=tr) (net:=net)
         (current_window:=current_window)
         (proposal_cutoff:=proposal_cutoff)
         (decision_cutoff:=decision_cutoff)
         (current_pairs:=current_pairs) (stages:=stages)
         Hexec Hsafety Henv Hwindow Hcurrent_seen Hcommon Hcovers Hseen
         Hlive Hbounded Hstages_windows HGST_base)
      as [next_pairs [Hall [Hnext_seen Hnext_common]]].
    {
      subst completion_cutoff.
      exact Hhorizon.
    }
    assert
      (Hnext_first :
        acs_conductor_decision_first_slot conductor_config next_pairs =
          acs_conductor_decision_first_slot
            conductor_config current_pairs +
          acs_conductor_window_size conductor_config).
    {
      eapply cadence_public_unanimous_honest_estimate_fixes_median.
      {
        exact Hsafety.
      }
      {
        exact (proj1 Hnext_common).
      }
      {
        intros v proposed_slot Hhonest Hproposal.
        eapply cadence_public_honest_successor_proposal_contiguous_by_time.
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
          exact Hcurrent_seen.
        }
        {
          exact Hwindow.
        }
        {
          exact Hproposal.
        }
        {
          subst completion_cutoff.
          exact Hbefore_last.
        }
      }
    }
    subst completion_cutoff.
    exists next_pairs.
    split.
    {
      exact Hall.
    }
    split.
    {
      exact Hnext_seen.
    }
    split.
    {
      exact Hnext_common.
    }
    exact Hnext_first.
  Qed.

  (**
    Reverse the executable readiness test at an explicitly decomposed schedule
    boundary.  When the suffix after [boundary] is exactly Conductor's allowed
    unready tail, readiness says that the entire prefix through [boundary] is
    completed.
  *)
  Lemma acs_conductor_ready_completed_before_exact_tail
      (conductor : @AcsConductorState Validator)
      (before after : list nat) (boundary candidate : nat) :
    acs_scheduled_slots conductor = before ++ boundary :: after ->
    length after =
      acs_conductor_window_size conductor_config -
      acs_conductor_readiness_threshold conductor_config ->
    acs_conductor_ready conductor_config conductor = true ->
    In candidate (before ++ [boundary]) ->
    acs_conductor_member
      candidate (acs_completed_slots conductor) = true.
  Proof using Type.
    intros Hscheduled Htail Hready Hin.
    unfold acs_conductor_ready in Hready.
    apply Nat.leb_le in Hready.
    assert
      (Hprefix :
        S (length before) <=
        acs_conductor_completed_prefix_length
          (acs_scheduled_slots conductor)
          (acs_completed_slots conductor)).
    {
      change (length after = window_size - readiness_threshold) in Htail.
      rewrite Hscheduled in Hready |- *.
      rewrite app_length in Hready.
      simpl in Hready.
      lia.
    }
    eapply
      (acs_conductor_completed_prefix_firstn_member
         (acs_scheduled_slots conductor)
         (acs_completed_slots conductor)
         (prefix:=S (length before))
         candidate).
    {
      exact Hprefix.
    }
    rewrite Hscheduled.
    rewrite firstn_app.
    rewrite firstn_all2 by lia.
    replace (S (length before) - length before) with 1 by lia.
    simpl.
    exact Hin.
  Qed.

  (**
    In a reachable noninitial Conductor state, the numerical readiness slot is
    exactly the boundary whose remaining schedule suffix is the configured
    unready tail.  Thus readiness entails completion of every scheduled slot
    no later than that boundary.
  *)
  Lemma cadence_public_ready_completes_through_current_readiness
      (tr : list CadencePublicEventT)
      (conductor : @AcsConductorState Validator)
      (window : nat) (pairs : list (Validator * nat)) :
    CadenceConductorSafetyEnvironment tr ->
    cadence_acs_decisions_nonoverlap tr ->
    CadenceConductorPublicHistory tr conductor ->
    acs_conductor_proposal_frontier_invariant
      conductor_config conductor ->
    2 <= window ->
    acs_current_window conductor = window ->
    cadence_public_acs_decision_seen tr window pairs ->
    0 < acs_conductor_readiness_threshold conductor_config ->
    acs_conductor_readiness_threshold conductor_config <
      acs_conductor_window_size conductor_config ->
    acs_conductor_ready conductor_config conductor = true ->
    forall candidate,
      acs_conductor_member
        candidate (acs_scheduled_slots conductor) = true ->
      candidate <=
        acs_conductor_decision_first_slot conductor_config pairs +
        acs_conductor_readiness_threshold conductor_config - 1 ->
      acs_conductor_member
        candidate (acs_completed_slots conductor) = true.
  Proof using Type.
    intros Henv Hnonoverlap Hhistory Hfrontier Hwindow Hcurrent Hseen
      Hthreshold_positive Hthreshold_below Hready candidate
      Hcandidate_scheduled Hcandidate_before.
    set
      (first :=
        acs_conductor_decision_first_slot conductor_config pairs).
    set
      (boundary :=
        first + acs_conductor_readiness_threshold conductor_config - 1).
    assert (Hfirst_positive : 0 < first).
    {
      subst first.
      destruct Hseen as [v [ev [Hhonest [Hin Houtput]]]].
      eapply cadence_conductor_safety_acs_decisions_positive;
        eauto.
    }
    destruct
      (cadence_public_history_entered_windows_scheduled
         Hhistory (window:=window) Hwindow ltac:(lia))
      as [entered_pairs [Hentered_seen Hentered_scheduled]].
    assert
      (Hentered_first :
        acs_conductor_decision_first_slot
          conductor_config entered_pairs = first).
    {
      subst first.
      eapply cadence_public_acs_decision_seen_agree;
        eauto.
    }
    assert
      (Hboundary_in_window :
        In boundary
          (acs_conductor_window_slots conductor_config first)).
    {
      unfold acs_conductor_window_slots.
      apply acs_conductor_range_from_in_bounds_complete;
        subst boundary;
        lia.
    }
    assert
      (Hboundary_scheduled :
        acs_conductor_member
          boundary (acs_scheduled_slots conductor) = true).
    {
      apply Hentered_scheduled.
      rewrite Hentered_first.
      exact Hboundary_in_window.
    }
    pose proof
      (cadence_public_history_scheduled_slots_reached
         Hhistory Hnonoverlap boundary Hboundary_scheduled)
      as Hboundary_reached.
    destruct
      (scheduled_prefix_reaches_slot_decompose
         boundary (acs_scheduled_slots conductor) Hboundary_reached)
      as [before [after [Hscheduled Hbefore]]].
    assert (Hnodup : List.NoDup (acs_scheduled_slots conductor)).
    {
      exact (proj2 (proj2 Hfrontier)).
    }
    assert (Hafter_nodup : List.NoDup after).
    {
      rewrite Hscheduled in Hnodup.
      apply List.NoDup_app_remove_l in Hnodup.
      inversion Hnodup.
      assumption.
    }
    assert
      (Hall_reached :
        forall scheduled_slot,
          acs_conductor_member
            scheduled_slot (acs_scheduled_slots conductor) = true ->
          scheduled_prefix_reaches_slot
            scheduled_slot (acs_scheduled_slots conductor)).
    {
      intros scheduled_slot Hmember.
      eapply cadence_public_history_scheduled_slots_reached;
        eauto.
    }
    destruct
      (cadence_public_history_current_window_bounds
         Hhistory Hnonoverlap)
      as [[Hinitial _Hinitial_bounds] |
          [current_pairs [_Hcurrent_positive
            [Hcurrent_seen Hcurrent_bounds]]]].
    {
      lia.
    }
    assert
      (Hcurrent_first :
        acs_conductor_decision_first_slot
          conductor_config current_pairs = first).
    {
      rewrite Hcurrent in Hcurrent_seen.
      subst first.
      eapply cadence_public_acs_decision_seen_agree;
        eauto.
    }
    set
      (tail :=
        acs_conductor_range_from
          (S boundary)
          (acs_conductor_window_size conductor_config -
           acs_conductor_readiness_threshold conductor_config)).
    assert (Hafter_in_tail : incl after tail).
    {
      intros later Hin_after.
      assert
        (Hlater_scheduled :
          acs_conductor_member
            later (acs_scheduled_slots conductor) = true).
      {
        apply cadence_acs_conductor_member_in_true.
        rewrite Hscheduled.
        apply in_or_app.
        right.
        simpl.
        right.
        exact Hin_after.
      }
      assert (Hboundary_later : boundary < later).
      {
        eapply scheduled_prefix_reaches_later_slot.
        {
          rewrite <- Hscheduled.
          exact Hnodup.
        }
        {
          exact Hin_after.
        }
        {
          rewrite <- Hscheduled.
          exact (Hall_reached later Hlater_scheduled).
        }
      }
      pose proof (Hcurrent_bounds later Hlater_scheduled) as Hlater_upper.
      unfold tail.
      apply acs_conductor_range_from_in_bounds_complete;
        rewrite Hcurrent_first in Hlater_upper;
        subst boundary;
        lia.
    }
    assert (Htail_in_after : incl tail after).
    {
      intros later Hin_tail.
      assert
        (Htail_bounds :
          S boundary <= later <
          S boundary +
            (acs_conductor_window_size conductor_config -
             acs_conductor_readiness_threshold conductor_config)).
      {
        unfold tail in Hin_tail.
        exact
          (acs_conductor_range_from_in_bounds
             (S boundary)
             (acs_conductor_window_size conductor_config -
              acs_conductor_readiness_threshold conductor_config)
             later Hin_tail).
      }
      assert
        (Hlater_in_window :
          In later
            (acs_conductor_window_slots conductor_config first)).
      {
        unfold acs_conductor_window_slots.
        apply acs_conductor_range_from_in_bounds_complete;
          subst boundary;
          lia.
      }
      assert
        (Hlater_scheduled :
          acs_conductor_member
            later (acs_scheduled_slots conductor) = true).
      {
        apply Hentered_scheduled.
        rewrite Hentered_first.
        exact Hlater_in_window.
      }
      apply cadence_acs_conductor_member_true_in in Hlater_scheduled.
      rewrite Hscheduled in Hlater_scheduled.
      apply in_app_or in Hlater_scheduled.
      destruct Hlater_scheduled as [Hin_before | Hin_boundary_after].
      {
        apply Forall_forall with (x:=later) in Hbefore;
          try assumption.
        lia.
      }
      simpl in Hin_boundary_after.
      destruct Hin_boundary_after as [Heq | Hin_after].
      {
        subst later.
        lia.
      }
      exact Hin_after.
    }
    assert (Htail_nodup : List.NoDup tail).
    {
      unfold tail.
      apply acs_conductor_range_from_nodup.
    }
    assert (Hafter_length : length after = length tail).
    {
      pose proof
        (List.NoDup_incl_length Hafter_nodup Hafter_in_tail)
        as Hle.
      pose proof
        (List.NoDup_incl_length Htail_nodup Htail_in_after)
        as Hge.
      lia.
    }
    assert
      (Htail_length :
        length after =
          acs_conductor_window_size conductor_config -
          acs_conductor_readiness_threshold conductor_config).
    {
      rewrite Hafter_length.
      unfold tail.
      apply acs_conductor_range_from_length.
    }
    eapply
      (acs_conductor_ready_completed_before_exact_tail
         conductor before after boundary candidate).
    {
      exact Hscheduled.
    }
    {
      exact Htail_length.
    }
    {
      exact Hready.
    }
    pose proof Hcandidate_scheduled as Hcandidate_member.
    apply cadence_acs_conductor_member_true_in in Hcandidate_scheduled.
    rewrite Hscheduled in Hcandidate_scheduled.
    apply in_app_or in Hcandidate_scheduled.
    destruct Hcandidate_scheduled as [Hin_before | Hin_boundary_after].
    {
      apply in_or_app.
      left.
      exact Hin_before.
    }
    simpl in Hin_boundary_after.
    destruct Hin_boundary_after as [Heq | Hin_after].
    {
      subst candidate.
      apply in_or_app.
      right.
      simpl.
      left.
      reflexivity.
    }
    exfalso.
    assert (Hboundary_candidate : boundary < candidate).
    {
      eapply scheduled_prefix_reaches_later_slot.
      {
        rewrite <- Hscheduled.
        exact Hnodup.
      }
      {
        exact Hin_after.
      }
      {
        rewrite <- Hscheduled.
        exact (Hall_reached candidate Hcandidate_member).
      }
    }
    subst boundary.
    lia.
  Qed.

  (** Every member of the finite readiness cover is sourced by either the
      configured initial window or one of the witnessed ACS decisions. *)
  Lemma cadence_public_recovery_completion_slot_selected_through
      (tr : list CadencePublicEventT)
      (current_window : nat)
      (stages : list CadencePublicRecoveryStage)
      (candidate : nat) :
    acs_conductor_readiness_threshold conductor_config <
      acs_conductor_window_size conductor_config ->
    cadence_public_recovery_stages_seen tr stages ->
    cadence_public_recovery_stages_no_later_than
      current_window stages ->
    In candidate
      (cadence_public_recovery_completion_slots
         current_window stages) ->
    cadence_public_slot_selected_through
      tr current_window candidate.
  Proof using Type.
    intros Hthreshold Hseen Hbounded Hcandidate.
    unfold cadence_public_recovery_completion_slots in Hcandidate.
    apply in_app_iff in Hcandidate.
    destruct Hcandidate as [Hinitial | Hselected].
    {
      left.
      exact Hinitial.
    }
    apply in_flat_map in Hselected.
    destruct Hselected as [stage [Hstage Hcandidate]].
    right.
    exists (cprs_window stage), (cprs_pairs stage).
    repeat split.
    - exact (proj1 (Hbounded stage Hstage)).
    - exact (proj2 (Hbounded stage Hstage)).
    - exact (Hseen stage Hstage).
    - unfold cadence_public_recovery_stage_completion_slots in Hcandidate.
      destruct
        (bool_decide (cprs_window stage = current_window)) eqn:Heq.
      + unfold acs_conductor_window_slots.
        apply acs_conductor_range_from_in_bounds_complete.
        * exact
            (proj1
               (acs_conductor_range_from_in_bounds
                  (acs_conductor_decision_first_slot
                     conductor_config (cprs_pairs stage))
                  (acs_conductor_readiness_threshold conductor_config)
                  candidate Hcandidate)).
        * pose proof
            (proj2
               (acs_conductor_range_from_in_bounds
                  (acs_conductor_decision_first_slot
                     conductor_config (cprs_pairs stage))
                  (acs_conductor_readiness_threshold conductor_config)
                  candidate Hcandidate)).
          lia.
      + exact Hcandidate.
  Qed.

  (**
    If completion routing emits a noninitial ACS proposal, every slot that was
    already scheduled through the preceding window's readiness boundary is
    completed in the resulting Conductor state.  The proof follows the exact
    completion callback that made the readiness guard true and then uses only
    state-preservation lemmas for the remaining routing work.
  *)
  Lemma cadence_public_feed_chorus_proposal_completed_readiness_prefix
      (tr : list CadencePublicEventT)
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat))
      (candidate : nat) :
    CadenceConductorSafetyEnvironment tr ->
    cadence_acs_decisions_nonoverlap tr ->
    CadenceConductorPublicHistory tr conductor ->
    acs_conductor_proposal_frontier_invariant
      conductor_config conductor ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    0 < acs_conductor_readiness_threshold conductor_config ->
    acs_conductor_readiness_threshold conductor_config <
      acs_conductor_window_size conductor_config ->
    cadence_public_slot_selected_through
      tr (Nat.pred window) candidate ->
    candidate <=
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_readiness_threshold conductor_config - 1 ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        (cr_outputs
           (@cadence_feed_chorus_completions
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCertT MvbaCert _
              validators conductor_config acs_decision_delay me now
              mcp_outputs conductor acs)) ->
      cadence_public_acs_decision_seen tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      (cr_outputs
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert _
            validators conductor_config acs_decision_delay me now
            mcp_outputs conductor acs)) ->
    acs_conductor_member candidate
      (acs_completed_slots
         (cr_conductor
            (@cadence_feed_chorus_completions
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCertT MvbaCert _
               validators conductor_config acs_decision_delay me now
               mcp_outputs conductor acs))) = true.
  Proof using Type.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Henv Hnonoverlap Hhistory Hfrontier Hprevious
        Hwindow Hthreshold_positive Hthreshold_below
        Hcandidate_source Hcandidate_before Hseen Hproposal.
    {
      contradiction.
    }
    destruct mcp_output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions] in Hproposal |- *;
      try (eapply IH; eauto; fail).
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    cbn [acs_conductor_handle_input] in Hproposal |- *.
    rewrite Hcompletion in Hproposal |- *.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         conductor_outputs conductor_after acs)
      as routed_conductor eqn:Hrouted.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         rest
         (cr_conductor routed_conductor)
         (cr_acs routed_conductor))
      as routed_rest eqn:Hrest.
    change
      (In
         (COutputConductor
            (AcsCOutputAcsPropose window first_slot))
         (cr_outputs routed_conductor ++ cr_outputs routed_rest))
      in Hproposal.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hproposal | Hproposal].
    {
      assert
        (Hconductor_proposal :
          In
            (AcsCOutputAcsPropose window first_slot)
            conductor_outputs).
      {
        rewrite Hrouted in Hproposal.
        eapply cadence_route_conductor_outputs_acs_propose_source.
        exact Hproposal.
      }
      pose proof
        (acs_conductor_after_completion_output_next_window
           conductor_config completed_slot now conductor
           (conductor':=conductor_after)
           (outputs:=conductor_outputs)
           window first_slot Hcompletion Hconductor_proposal)
        as Hnext_window.
      set
        (marked :=
          {|
            acs_current_window := acs_current_window conductor;
            acs_scheduled_slots := acs_scheduled_slots conductor;
            acs_completed_slots :=
              acs_conductor_add_slot
                completed_slot (acs_completed_slots conductor);
            acs_last_slots := acs_last_slots conductor;
            acs_proposed_windows := acs_proposed_windows conductor;
            acs_pending_decisions := acs_pending_decisions conductor;
          |}).
      assert
        (Hmarked_history :
          CadenceConductorPublicHistory tr marked).
      {
        subst marked.
        destruct Hhistory.
        constructor; simpl; assumption.
      }
      assert
        (Hmarked_frontier :
          acs_conductor_proposal_frontier_invariant
            conductor_config marked).
      {
        destruct Hfrontier as
          [Hproposed_frontier [Hnext_ready Hscheduled_nodup]].
        subst marked.
        split.
        {
          exact Hproposed_frontier.
        }
        split.
        {
          intros Hnext_member.
          eapply acs_conductor_ready_completed_superset
            with (conductor:=conductor).
          {
            reflexivity.
          }
          {
            intros slot_no Hold.
            apply acs_conductor_member_add_slot_preserve.
            exact Hold.
          }
          {
            exact (Hnext_ready Hnext_member).
          }
        }
        {
          exact Hscheduled_nodup.
        }
      }
      assert
        (Hmarked_ready :
          acs_conductor_ready conductor_config marked = true).
      {
        subst marked.
        eapply acs_conductor_after_completion_output_ready;
          eauto.
      }
      assert
        (Hcandidate_scheduled :
          acs_conductor_member candidate
            (acs_scheduled_slots marked) = true).
      {
        assert
          (Hprevious_entered :
            Nat.pred window <= acs_current_window marked).
        {
          subst marked.
          simpl.
          lia.
        }
        destruct Hcandidate_source as
          [Hcandidate_initial |
           [source_window [source_pairs
             [Hsource_two [Hsource_bound
               [Hsource_seen Hcandidate_source]]]]]].
        {
          eapply cadence_public_history_initial_window_scheduled;
            eauto.
        }
        destruct
          (cadence_public_history_entered_windows_scheduled
             Hmarked_history (window:=source_window) Hsource_two
             ltac:(subst marked; simpl; lia))
          as [entered_pairs [Hentered_seen Hentered_scheduled]].
        pose proof
          (cadence_public_acs_decision_seen_agree
             Henv Hentered_seen Hsource_seen)
          as Hfirst_agree.
        apply Hentered_scheduled.
        rewrite Hfirst_agree.
        exact Hcandidate_source.
      }
      assert
        (Hmarked_completed :
          acs_conductor_member candidate
            (acs_completed_slots marked) = true).
      {
        eapply
          (cadence_public_ready_completes_through_current_readiness
             (tr:=tr) (conductor:=marked)
             (window:=Nat.pred window) (pairs:=previous_pairs));
          try eassumption.
        {
          lia.
        }
        {
          subst marked.
          simpl.
          lia.
        }
      }
      assert
        (Hafter_completed :
          acs_conductor_member candidate
            (acs_completed_slots conductor_after) = true).
      {
        pose proof Hcompletion as Hcompletion'.
        unfold acs_conductor_after_completion in Hcompletion'.
        fold marked in Hcompletion'.
        destruct
          (acs_conductor_maybe_propose conductor_config now marked)
          as [proposal_outputs proposed] eqn:Hpropose.
        destruct
          (acs_conductor_maybe_enter_pending
             conductor_config now proposed)
          as [entry_outputs entered] eqn:Henter.
        inversion Hcompletion'; subst conductor_after; clear Hcompletion'.
        eapply acs_conductor_maybe_enter_pending_completed_member_preserved.
        {
          eapply acs_conductor_maybe_propose_completed_member_preserved.
          {
            exact Hmarked_completed.
          }
          {
            exact Hpropose.
          }
        }
        {
          exact Henter.
        }
      }
      assert
        (Hrouted_completed :
          acs_conductor_member candidate
            (acs_completed_slots (cr_conductor routed_conductor)) = true).
      {
        rewrite Hrouted.
        eapply cadence_route_conductor_outputs_completed_member_preserved.
        exact Hafter_completed.
      }
      rewrite Hrest.
      eapply cadence_feed_chorus_completions_completed_member_preserved.
      exact Hrouted_completed.
    }
    {
      change
        (acs_conductor_member candidate
           (acs_completed_slots (cr_conductor routed_rest)) = true).
      rewrite Hrest.
      eapply
        (IH
           (cr_conductor routed_conductor)
           (cr_acs routed_conductor));
        try eassumption.
      {
        rewrite Hrouted.
        eapply cadence_route_conductor_outputs_public_history.
        {
          exact Henv.
        }
        {
          eapply acs_conductor_public_history_after_completion;
            eauto.
        }
        {
          intros decision_window pairs Hin.
          apply Hseen.
          cbn
            [cadence_feed_chorus_completions
             acs_conductor_handle_input].
          rewrite Hcompletion.
          apply in_or_app.
          left.
          exact Hin.
        }
      }
      {
        rewrite Hrouted.
        eapply cadence_route_conductor_outputs_proposal_frontier.
        eapply acs_conductor_after_completion_proposal_frontier;
          eauto.
      }
      {
        intros decision_window pairs Hin.
        apply Hseen.
        cbn
          [cadence_feed_chorus_completions
           acs_conductor_handle_input].
        rewrite Hcompletion.
        apply in_or_app.
        right.
        rewrite <- Hrouted.
        exact Hin.
      }
      {
        rewrite Hrest in Hproposal.
        exact Hproposal.
      }
    }
  Qed.

  Lemma cadence_public_finish_chorus_proposal_completed_readiness_prefix
      (tr : list CadencePublicEventT)
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (chorus :
        @McpLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat))
      (candidate : nat) :
    CadenceConductorSafetyEnvironment tr ->
    cadence_acs_decisions_nonoverlap tr ->
    CadenceConductorPublicHistory tr conductor ->
    acs_conductor_proposal_frontier_invariant
      conductor_config conductor ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    0 < acs_conductor_readiness_threshold conductor_config ->
    acs_conductor_readiness_threshold conductor_config <
      acs_conductor_window_size conductor_config ->
    cadence_public_slot_selected_through
      tr (Nat.pred window) candidate ->
    candidate <=
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_readiness_threshold conductor_config - 1 ->
    @cadence_finish_chorus_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    acs_conductor_member candidate
      (acs_completed_slots (cls_conductor st')) = true.
  Proof using Type.
    intros Henv Hnonoverlap Hhistory Hfrontier Hprevious Hwindow
      Hthreshold_positive Hthreshold_below Hcandidate_source
      Hcandidate_before Hfinish Hseen Hproposal.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hchorus | Hconductor].
    {
      apply in_map_iff in Hchorus.
      destruct Hchorus as [chorus_output [Heq _Hin]].
      discriminate Heq.
    }
    assert
      (Hresult :
        acs_conductor_member candidate
          (acs_completed_slots
             (cr_conductor
                (@cadence_feed_chorus_completions
                   Validator Payload Root Chunk MerkleProof Share Sig
                   FastCommitCertT MvbaCert _
                   validators conductor_config acs_decision_delay me now
                   mcp_outputs conductor acs))) = true).
    {
      eapply
        cadence_public_feed_chorus_proposal_completed_readiness_prefix;
        try eassumption.
      {
        intros decision_window pairs Hin.
        apply Hseen.
        apply in_or_app.
        right.
        rewrite <- Hrouted in Hin.
        simpl in Hin.
        exact Hin.
      }
      {
        rewrite <- Hrouted.
        simpl.
        exact Hconductor.
      }
    }
    rewrite <- Hrouted in Hresult.
    exact Hresult.
  Qed.

  Lemma cadence_public_honest_net_handler_proposal_completed_readiness_prefix
      (tr : list CadencePublicEventT)
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat))
      (candidate : nat) :
    CadenceConductorSafetyEnvironment tr ->
    cadence_acs_decisions_nonoverlap tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    acs_conductor_proposal_frontier_invariant
      conductor_config (cls_conductor st) ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    0 < acs_conductor_readiness_threshold conductor_config ->
    acs_conductor_readiness_threshold conductor_config <
      acs_conductor_window_size conductor_config ->
    cadence_public_slot_selected_through
      tr (Nat.pred window) candidate ->
    candidate <=
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_readiness_threshold conductor_config - 1 ->
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    acs_conductor_member candidate
      (acs_completed_slots (cls_conductor st')) = true.
  Proof.
    intros Henv Hnonoverlap Hhistory Hfrontier Hprevious Hwindow
      Hthreshold_positive Hthreshold_below Hcandidate_source
      Hcandidate_before Hhandler Hseen Hproposal.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply
        cadence_public_finish_chorus_proposal_completed_readiness_prefix;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message
           validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_input_handler_proposal_completed_readiness_prefix
      (tr : list CadencePublicEventT)
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat))
      (candidate : nat) :
    CadenceConductorSafetyEnvironment tr ->
    cadence_acs_decisions_nonoverlap tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    acs_conductor_proposal_frontier_invariant
      conductor_config (cls_conductor st) ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    0 < acs_conductor_readiness_threshold conductor_config ->
    acs_conductor_readiness_threshold conductor_config <
      acs_conductor_window_size conductor_config ->
    cadence_public_slot_selected_through
      tr (Nat.pred window) candidate ->
    candidate <=
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_readiness_threshold conductor_config - 1 ->
    cadence_honest_input_handler
      validators recover_proposals
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    acs_conductor_member candidate
      (acs_completed_slots (cls_conductor st')) = true.
  Proof.
    intros Henv Hnonoverlap Hhistory Hfrontier Hprevious Hwindow
      Hthreshold_positive Hthreshold_below Hcandidate_source
      Hcandidate_before Hhandler Hseen Hproposal.
    destruct inp as [proposal | input_now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      apply in_map_iff in Hproposal.
      destruct Hproposal as [chorus_output [Heq _Hin]].
      discriminate Heq.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me input_now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply
        cadence_public_finish_chorus_proposal_completed_readiness_prefix;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_timer_handler_proposal_completed_readiness_prefix
      (tr : list CadencePublicEventT)
      (now : LocalTime) (me : Validator)
      (tm : @CadenceTimer Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat))
      (candidate : nat) :
    CadenceConductorSafetyEnvironment tr ->
    cadence_acs_decisions_nonoverlap tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    acs_conductor_proposal_frontier_invariant
      conductor_config (cls_conductor st) ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    0 < acs_conductor_readiness_threshold conductor_config ->
    acs_conductor_readiness_threshold conductor_config <
      acs_conductor_window_size conductor_config ->
    cadence_public_slot_selected_through
      tr (Nat.pred window) candidate ->
    candidate <=
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_readiness_threshold conductor_config - 1 ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    (forall decision_window pairs,
      In
        (COutputAcs (CAcsOutputDecided decision_window pairs))
        outputs ->
      cadence_public_acs_decision_seen tr decision_window pairs) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    acs_conductor_member candidate
      (acs_completed_slots (cls_conductor st')) = true.
  Proof.
    intros Henv Hnonoverlap Hhistory Hfrontier Hprevious Hwindow
      Hthreshold_positive Hthreshold_below Hcandidate_source
      Hcandidate_before Hhandler Hseen Hproposal.
    destruct tm as [chorus_timer | open_slot | decision_window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply
        cadence_public_finish_chorus_proposal_completed_readiness_prefix;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate conductor_config
           me (slot_number open_slot)
           (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply
        cadence_public_finish_chorus_proposal_completed_readiness_prefix;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators decision_window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_public_timed_step_proposal_completed_readiness_prefix
      (tr : list CadencePublicEventT)
      (net net' : CadencePublicNetworkT)
      (ev : CadencePublicEventT)
      (v : Validator) (st : CadenceLocalStateT)
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat))
      (candidate : nat) :
    CadenceConductorSafetyEnvironment tr ->
    cadence_acs_decisions_nonoverlap tr ->
    node_is_honest v = true ->
    In ev tr ->
    CadenceConductorPublicHistory tr (cls_conductor st) ->
    acs_conductor_proposal_frontier_invariant
      conductor_config (cls_conductor st) ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    0 < acs_conductor_readiness_threshold conductor_config ->
    acs_conductor_readiness_threshold conductor_config <
      acs_conductor_window_size conductor_config ->
    cadence_public_slot_selected_through
      tr (Nat.pred window) candidate ->
    candidate <=
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_readiness_threshold conductor_config - 1 ->
    @timed_step CadencePublicTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadencePublicTimedParamsT
      v
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      ev ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      acs_conductor_member candidate
        (acs_completed_slots (cls_conductor st')) = true.
  Proof.
    intros Henv Hnonoverlap Hhonest Hin_ev Hhistory Hfrontier Hprevious
      Hwindow Hthreshold_positive Hthreshold_below Hcandidate_source
      Hcandidate_before Hstep Hstate Hproposal.
    destruct
      (cadence_public_timed_step_output_matches_post_state
         (fun st0 st' =>
           CadenceConductorPublicHistory tr (cls_conductor st0) ->
           acs_conductor_proposal_frontier_invariant
             conductor_config (cls_conductor st0) ->
           acs_conductor_member candidate
             (acs_completed_slots (cls_conductor st')) = true)
         (COutputConductor
            (AcsCOutputAcsPropose window first_slot))
         (net:=net) (net':=net') (ev:=ev) v (st:=st)
         ltac:(
           intros me src msg st0 st1 outputs sent
             Hhandler Hout Hembed Hhistory0 Hfrontier0;
           assert (Hme : me = v) by
             (pose proof (Hembed _ Hout) as Hout_me;
              exact
                (cadence_public_event_output_owner_unique
                   ev v me _ _ Hproposal Hout_me));
           subst me;
           eapply
             cadence_public_honest_net_handler_proposal_completed_readiness_prefix;
             try eassumption;
           intros decision_window pairs Hdecision;
           exists v, ev;
           repeat split; try assumption;
           exact (Hembed _ Hdecision))
         ltac:(
           intros me inp st0 st1 outputs sent
             Hhandler Hout _Hevent_input Hembed
             Hhistory0 Hfrontier0;
           assert (Hme : me = v) by
             (pose proof (Hembed _ Hout) as Hout_me;
              exact
                (cadence_public_event_output_owner_unique
                   ev v me _ _ Hproposal Hout_me));
           subst me;
           eapply
             cadence_public_honest_input_handler_proposal_completed_readiness_prefix;
             try eassumption;
           intros decision_window pairs Hdecision;
           exists v, ev;
           repeat split; try assumption;
           exact (Hembed _ Hdecision))
         ltac:(
           intros me st0 st1 outputs sent timers
             Hhandler Hout _Hembed _Hhistory0 _Hfrontier0;
           exfalso;
           eapply cadence_honest_startup_handler_no_acs_proposal;
             eauto)
         ltac:(
           intros me tm st0 st1 outputs sent timers
             Hhandler Hout Hembed Hhistory0 Hfrontier0;
           assert (Hme : me = v) by
             (pose proof (Hembed _ Hout) as Hout_me;
              exact
                (cadence_public_event_output_owner_unique
                   ev v me _ _ Hproposal Hout_me));
           subst me;
           eapply
             cadence_public_honest_timer_handler_proposal_completed_readiness_prefix;
             try eassumption;
           intros decision_window pairs Hdecision;
           exists v, ev;
           repeat split; try assumption;
           exact (Hembed _ Hdecision))
         Hstep Hstate Hproposal)
      as [st' [Hstate' Hcompleted]].
    exists st'.
    split.
    {
      exact Hstate'.
    }
    eapply Hcompleted; eassumption.
  Qed.

  Lemma cadence_public_maybe_propose_completed_slots_eq
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_maybe_propose conductor_config now conductor =
      (outputs, conductor') ->
    acs_completed_slots conductor' = acs_completed_slots conductor.
  Proof using Type.
    intros Hpropose.
    unfold acs_conductor_maybe_propose in Hpropose.
    destruct
      (acs_conductor_ready conductor_config conductor &&
       negb
         (acs_conductor_member
            (S (acs_current_window conductor))
            (acs_proposed_windows conductor)));
      inversion Hpropose;
      reflexivity.
  Qed.

  Lemma cadence_public_maybe_enter_decided_completed_slots_eq
      (now : LocalTime) (window : nat) (pairs : list (Validator * nat))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_maybe_enter_decided_window
      conductor_config now window pairs conductor =
      (outputs, conductor') ->
    acs_completed_slots conductor' = acs_completed_slots conductor.
  Proof using Type.
    intros Henter.
    unfold acs_conductor_maybe_enter_decided_window in Henter.
    destruct
      (bool_decide (window = S (acs_current_window conductor)) &&
       acs_conductor_ready conductor_config conductor)
      eqn:Hguard.
    {
      unfold acs_conductor_enter_window in Henter.
      inversion Henter.
      reflexivity.
    }
    {
      inversion Henter.
      reflexivity.
    }
  Qed.

  Lemma cadence_public_maybe_enter_pending_completed_slots_eq
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_maybe_enter_pending conductor_config now conductor =
      (outputs, conductor') ->
    acs_completed_slots conductor' = acs_completed_slots conductor.
  Proof using Type.
    intros Henter.
    unfold acs_conductor_maybe_enter_pending in Henter.
    destruct
      (acs_conductor_lookup_decision
         (S (acs_current_window conductor))
         (acs_pending_decisions conductor))
      as [pairs |].
    {
      eapply cadence_public_maybe_enter_decided_completed_slots_eq.
      exact Henter.
    }
    {
      inversion Henter.
      reflexivity.
    }
  Qed.

  Lemma cadence_public_after_decision_completed_slots_eq
      (window : nat) (pairs : list (Validator * nat)) (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_after_decision
      conductor_config window pairs now conductor =
      (outputs, conductor') ->
    acs_completed_slots conductor' = acs_completed_slots conductor.
  Proof using Type.
    intros Hdecision.
    unfold acs_conductor_after_decision in Hdecision.
    eapply cadence_public_maybe_enter_decided_completed_slots_eq
      in Hdecision.
    exact Hdecision.
  Qed.

  Lemma cadence_public_feed_acs_decisions_completed_slots_eq
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list CadenceOutputT)
      (timers : list (timer_command (@CadenceTimer Validator))) :
    @cadence_feed_acs_decisions
      Validator Payload Root Sig conductor_config now
      acs_outputs conductor = (outputs, conductor', timers) ->
    acs_completed_slots conductor' = acs_completed_slots conductor.
  Proof using Type.
    revert conductor outputs conductor' timers.
    induction acs_outputs as [|acs_output rest IH];
      intros conductor outputs conductor' timers Hfeed.
    {
      inversion Hfeed.
      reflexivity.
    }
    destruct acs_output as [window pairs].
    cbn [cadence_feed_acs_decisions acs_conductor_handle_input] in Hfeed.
    destruct
      (acs_conductor_after_decision
         conductor_config window pairs now conductor)
      as [conductor_outputs conductor1] eqn:Hdecision.
    destruct
      (cadence_route_conductor_schedule_outputs conductor_outputs)
      as [scheduled_outputs scheduled_timers].
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config now rest conductor1)
      as [[rest_outputs conductor2] rest_timers] eqn:Hrest.
    inversion Hfeed; subst conductor' outputs timers; clear Hfeed.
    rewrite
      (IH conductor1 rest_outputs conductor2 rest_timers Hrest).
    eapply cadence_public_after_decision_completed_slots_eq.
    exact Hdecision.
  Qed.

  Lemma cadence_public_route_conductor_outputs_completed_slots_eq
      (me : Validator) (now : LocalTime)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    acs_completed_slots
      (cr_conductor
         (@cadence_route_conductor_outputs
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert _
            validators conductor_config acs_decision_delay me now
            conductor_outputs conductor acs)) =
    acs_completed_slots conductor.
  Proof using Type.
    revert conductor acs.
    induction conductor_outputs as [|output rest IH];
      intros conductor acs.
    {
      reflexivity.
    }
    destruct output as
      [scheduled_slot scheduled_not_before | proposed_window proposed_slot].
    {
      cbn [cadence_route_conductor_outputs].
      apply IH.
    }
    cbn [cadence_route_conductor_outputs].
    destruct
      (cadence_acs_handle_input
         validators me
         (CAcsInputPropose proposed_window proposed_slot) acs)
      as [[acs_outputs acs'] acs_sent].
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config now
         acs_outputs conductor)
      as [[decision_outputs conductor1] decision_timers] eqn:Hdecisions.
    cbn.
    rewrite IH.
    eapply cadence_public_feed_acs_decisions_completed_slots_eq.
    exact Hdecisions.
  Qed.

  Lemma cadence_public_after_completion_completed_slots_eq
      (completed_slot : nat) (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (outputs, conductor') ->
    acs_completed_slots conductor' =
      acs_conductor_add_slot completed_slot
        (acs_completed_slots conductor).
  Proof using Type.
    intros Hcompletion.
    unfold acs_conductor_after_completion in Hcompletion.
    set
      (marked :=
        {|
          acs_current_window := acs_current_window conductor;
          acs_scheduled_slots := acs_scheduled_slots conductor;
          acs_completed_slots :=
            acs_conductor_add_slot
              completed_slot (acs_completed_slots conductor);
          acs_last_slots := acs_last_slots conductor;
          acs_proposed_windows := acs_proposed_windows conductor;
          acs_pending_decisions := acs_pending_decisions conductor;
        |}).
    destruct
      (acs_conductor_maybe_propose conductor_config now marked)
      as [proposal_outputs proposed] eqn:Hpropose.
    destruct
      (acs_conductor_maybe_enter_pending conductor_config now proposed)
      as [entry_outputs entered] eqn:Henter.
    subst marked.
    rewrite Hpropose in Hcompletion.
    cbn in Hcompletion.
    rewrite Henter in Hcompletion.
    inversion Hcompletion; subst conductor' outputs; clear Hcompletion.
    rewrite
      (cadence_public_maybe_enter_pending_completed_slots_eq
         now proposed Henter).
    rewrite
      (cadence_public_maybe_propose_completed_slots_eq
         now _ Hpropose).
    reflexivity.
  Qed.

  Lemma cadence_public_feed_chorus_completed_member_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (slot_no : nat) :
    acs_conductor_member slot_no
      (acs_completed_slots
         (cr_conductor
            (@cadence_feed_chorus_completions
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCertT MvbaCert _
               validators conductor_config acs_decision_delay me now
               mcp_outputs conductor acs))) = true ->
    acs_conductor_member
      slot_no (acs_completed_slots conductor) = true \/
    In (MOutputCompleted slot_no) mcp_outputs.
  Proof using Type.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Hmember.
    {
      left.
      exact Hmember.
    }
    destruct mcp_output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions] in Hmember |- *;
      try
        (destruct (IH conductor acs Hmember) as [Hold | Hsource];
         [left; exact Hold | right; right; exact Hsource]).
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    cbn [acs_conductor_handle_input] in Hmember.
    rewrite Hcompletion in Hmember.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         conductor_outputs conductor_after acs)
      as routed_conductor eqn:Hrouted.
    destruct
      (IH
         (cr_conductor routed_conductor)
         (cr_acs routed_conductor)
         Hmember)
      as [Hrouted_member | Hrest_source].
    {
      rewrite Hrouted in Hrouted_member.
      rewrite
        cadence_public_route_conductor_outputs_completed_slots_eq
        in Hrouted_member.
      rewrite
        (cadence_public_after_completion_completed_slots_eq
           completed_slot now conductor Hcompletion)
        in Hrouted_member.
      destruct
        (acs_conductor_member_add_slot_inv
           slot_no completed_slot (acs_completed_slots conductor)
           Hrouted_member)
        as [Hold | Heq].
      {
        left.
        exact Hold.
      }
      {
        right.
        left.
        subst slot_no.
        reflexivity.
      }
    }
    {
      right.
      right.
      exact Hrest_source.
    }
  Qed.

  Lemma cadence_public_finish_chorus_completed_member_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (slot_no : nat) :
    @cadence_finish_chorus_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    acs_conductor_member slot_no
      (acs_completed_slots (cls_conductor st')) = true ->
    acs_conductor_member slot_no (acs_completed_slots conductor) = true \/
    In (COutputChorus (MOutputCompleted slot_no)) outputs.
  Proof using Type.
    intros Hfinish Hmember.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    simpl in Hmember.
    assert
      (Hmember_routed :
        acs_conductor_member slot_no
          (acs_completed_slots
             (cr_conductor
                (@cadence_feed_chorus_completions
                   Validator Payload Root Chunk MerkleProof Share Sig
                   FastCommitCertT MvbaCert _
                   validators conductor_config acs_decision_delay me now
                   mcp_outputs conductor acs))) = true).
    {
      rewrite <- Hrouted.
      exact Hmember.
    }
    destruct
      (cadence_public_feed_chorus_completed_member_source
         me now mcp_outputs conductor acs slot_no Hmember_routed)
      as [Hbefore | Hsource].
    {
      left.
      exact Hbefore.
    }
    {
      right.
      simpl.
      apply in_or_app.
      left.
      apply in_map.
      exact Hsource.
    }
  Qed.

  Lemma cadence_public_finish_acs_completed_slots_eq
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command (@CadenceTimer Validator))) :
    @cadence_finish_acs_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    acs_completed_slots (cls_conductor st') =
      acs_completed_slots conductor.
  Proof using Type.
    intros Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config now
         acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers] eqn:Hfeed.
    inversion Hfinish; subst outputs st' timers; clear Hfinish.
    simpl.
    eapply cadence_public_feed_acs_decisions_completed_slots_eq.
    exact Hfeed.
  Qed.

  Lemma cadence_public_honest_net_handler_conductor_completed_member_source
      (now : LocalTime) (me src : Validator) (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    forall slot_no,
      acs_conductor_member slot_no
        (acs_completed_slots (cls_conductor st')) = true ->
      acs_conductor_member slot_no
        (acs_completed_slots (cls_conductor st)) = true \/
      In (COutputChorus (MOutputCompleted slot_no)) outputs.
  Proof using Type.
    intros Hhandler slot_no Hmember.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_public_finish_chorus_completed_member_source;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (@cadence_finish_acs_step
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      left.
      rewrite
        (cadence_public_finish_acs_completed_slots_eq
           now acs_outputs (cls_chorus st) (cls_conductor st) acs'
           Hfinish)
        in Hmember.
      exact Hmember.
    }
  Qed.

  Lemma cadence_public_honest_input_handler_conductor_completed_member_source
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate cadence_valid_mvba_input
      valid_mvba_certificate conductor_config acs_decision_delay
      me inp st = (outputs, st', sent) ->
    forall slot_no,
      acs_conductor_member slot_no
        (acs_completed_slots (cls_conductor st')) = true ->
      acs_conductor_member slot_no
        (acs_completed_slots (cls_conductor st)) = true \/
      In (COutputChorus (MOutputCompleted slot_no)) outputs.
  Proof using Type.
    intros Hhandler slot_no Hmember.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate cadence_valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      left.
      exact Hmember.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate cadence_valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_public_finish_chorus_completed_member_source;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_startup_handler_conductor_completed_member_source
      (me : Validator) (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator))) :
    @cadence_honest_startup_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    forall slot_no,
      acs_conductor_member slot_no
        (acs_completed_slots (cls_conductor st')) = true ->
      acs_conductor_member slot_no
        (acs_completed_slots (cls_conductor st)) = true \/
      In (COutputChorus (MOutputCompleted slot_no)) outputs.
  Proof using Type.
    intros Hhandler slot_no Hmember.
    unfold cadence_honest_startup_handler in Hhandler.
    unfold acs_conductor_startup in Hhandler.
    remember
      (List.map
         (acs_conductor_schedule_open_output conductor_config 0)
         (acs_conductor_initial_window_slots conductor_config))
      as conductor_outputs.
    remember
      {|
        acs_current_window := 1;
        acs_scheduled_slots :=
          acs_conductor_initial_window_slots conductor_config;
        acs_completed_slots := [];
        acs_last_slots :=
          [(1, acs_conductor_window_size conductor_config)];
        acs_proposed_windows := [];
        acs_pending_decisions := [];
      |}
      as conductor_start.
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor_start (cls_acs st))
      as [routed_outputs routed_conductor routed_acs routed_sent routed_timers]
      eqn:Hrouted.
    inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
    simpl in Hmember.
    pose proof
      (cadence_public_route_conductor_outputs_completed_slots_eq
         me 0 conductor_outputs conductor_start (cls_acs st))
      as Hcompleted.
    rewrite Hrouted in Hcompleted.
    simpl in Hcompleted.
    rewrite Hcompleted in Hmember.
    subst conductor_start.
    simpl in Hmember.
    discriminate Hmember.
  Qed.

  Lemma cadence_public_honest_timer_handler_conductor_completed_member_source
      (now : LocalTime) (me : Validator)
      (tm : @CadenceTimer Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator))) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    forall slot_no,
      acs_conductor_member slot_no
        (acs_completed_slots (cls_conductor st')) = true ->
      acs_conductor_member slot_no
        (acs_completed_slots (cls_conductor st)) = true \/
      In (COutputChorus (MOutputCompleted slot_no)) outputs.
  Proof using Type.
    intros Hhandler slot_no Hmember.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply cadence_public_finish_chorus_completed_member_source;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate conductor_config
           me (slot_number s)
           (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply cadence_public_finish_chorus_completed_member_source;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (@cadence_finish_acs_step
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCertT
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      left.
      rewrite
        (cadence_public_finish_acs_completed_slots_eq
           now acs_outputs (cls_chorus st) (cls_conductor st) acs' Hfinish)
        in Hmember.
      exact Hmember.
    }
  Qed.

  Lemma cadence_public_timed_step_conductor_completed_member_source_for_node
      (net net' : CadencePublicNetworkT) (ev : CadencePublicEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step CadencePublicTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    forall slot_no,
      acs_conductor_member slot_no
        (acs_completed_slots (cls_conductor st')) = true ->
      acs_conductor_member slot_no
        (acs_completed_slots (cls_conductor st)) = true \/
      @event_outputs CadencePublicTimedParamsT v
        (COutputChorus (MOutputCompleted slot_no)) ev.
  Proof using Type.
    intros Hstep Hstate Hstate_after slot_no Hmember.
    pose proof Hstep as Hsource.
    eapply cadence_timed_step_slot_source_for_node
      with
        (marked := fun st0 slot0 =>
          acs_conductor_member slot0
            (acs_completed_slots (cls_conductor st0)))
        (source_output := fun _ slot0 out =>
          out = COutputChorus (MOutputCompleted slot0))
      in Hsource.
    {
      destruct Hsource as [Hbefore | [out [Hout Houtput]]].
      {
        left.
        exact Hbefore.
      }
      {
        subst out.
        right.
        exact Houtput.
      }
    }
    {
      intros now me src msg st0 st1 outputs sent Hhandler slot0 Hmark.
      destruct
        (cadence_public_honest_net_handler_conductor_completed_member_source
           now me src msg st0 Hhandler slot0 Hmark)
        as [Hbefore | Houtput].
      {
        left.
        exact Hbefore.
      }
      {
        right.
        exists (COutputChorus (MOutputCompleted slot0)).
        split; [reflexivity|exact Houtput].
      }
    }
    {
      intros me inp st0 st1 outputs sent Hhandler slot0 Hmark.
      destruct
        (cadence_public_honest_input_handler_conductor_completed_member_source
           me inp st0 Hhandler slot0 Hmark)
        as [Hbefore | Houtput].
      {
        left.
        exact Hbefore.
      }
      {
        right.
        exists (COutputChorus (MOutputCompleted slot0)).
        split; [reflexivity|exact Houtput].
      }
    }
    {
      intros me st0 st1 outputs sent timers Hhandler slot0 Hmark.
      destruct
        (cadence_public_honest_startup_handler_conductor_completed_member_source
           Hhandler slot0 Hmark)
        as [Hbefore | Houtput].
      {
        left.
        exact Hbefore.
      }
      {
        right.
        exists (COutputChorus (MOutputCompleted slot0)).
        split; [reflexivity|exact Houtput].
      }
    }
    {
      intros now me tm st0 st1 outputs sent timers Hhandler slot0 Hmark.
      destruct
        (cadence_public_honest_timer_handler_conductor_completed_member_source
           now me tm st0 Hhandler slot0 Hmark)
        as [Hbefore | Houtput].
      {
        left.
        exact Hbefore.
      }
      {
        right.
        exists (COutputChorus (MOutputCompleted slot0)).
        split; [reflexivity|exact Houtput].
      }
    }
    {
      exact Hstate.
    }
    {
      exact Hstate_after.
    }
    {
      exact Hmember.
    }
  Qed.

  Lemma cadence_public_timed_step_star_conductor_completed_member_source_for_node
      (net net' : CadencePublicNetworkT) (tr : list CadencePublicEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step_star CadencePublicTimedParamsT net net' tr ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    forall slot_no,
      acs_conductor_member slot_no
        (acs_completed_slots (cls_conductor st')) = true ->
      acs_conductor_member slot_no
        (acs_completed_slots (cls_conductor st)) = true \/
      exists ev_done,
        In ev_done tr /\
        @event_outputs CadencePublicTimedParamsT v
          (COutputChorus (MOutputCompleted slot_no)) ev_done.
  Proof using Type.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st0 st3 Hstate0 Hstate3 slot_no Hmember.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      left.
      exact Hmember.
    }
    {
      destruct
        (cadence_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      destruct (IH st2 st3 Hstate2 Hstate3 slot_no Hmember)
        as [Hmember_mid | [ev_done [Hin_done Hout_done]]].
      {
        destruct
          (cadence_public_timed_step_conductor_completed_member_source_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) (st':=st2)
             v Hstep Hstate0 Hstate2 slot_no Hmember_mid)
          as [Hmember_initial | Hout_step].
        {
          left.
          exact Hmember_initial.
        }
        {
          right.
          exists ev.
          split.
          {
            simpl.
            left.
            reflexivity.
          }
          {
            exact Hout_step.
          }
        }
      }
      {
        right.
        exists ev_done.
        split.
        {
          simpl.
          right.
          exact Hin_done.
        }
        {
          exact Hout_done.
        }
      }
    }
  Qed.

  Lemma cadence_public_conductor_completed_member_by_trace_end
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (v : Validator) (st : CadenceLocalStateT)
      (slot_no : nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    node_is_honest v = true ->
    tn_state net v = CadenceHonestNodeState st ->
    acs_conductor_member slot_no
      (acs_completed_slots (cls_conductor st)) = true ->
    cadence_slot_completed_by_time tr (tn_time net) v slot_no.
  Proof.
    intros Hexec Hhonest Hstate Hmember.
    assert
      (Hinitial_state :
        tn_state (@timed_init_network CadencePublicTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      change
        (@cadence_initial_node_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT CadenceByzantineDataT
           node_is_honest cadence_public_byzantine_init v =
         CadenceHonestNodeState cadence_initial_local_state).
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (cadence_public_timed_step_star_conductor_completed_member_source_for_node
         (net:=@timed_init_network CadencePublicTimedParamsT)
         (net':=net) (tr:=tr) v
         (st:=cadence_initial_local_state) (st':=st)
         Hexec Hinitial_state Hstate slot_no Hmember)
      as [Hinitial_member | [ev_done [Hin_done Hout_done]]].
    {
      cbn in Hinitial_member.
      discriminate.
    }
    exists ev_done.
    repeat split; try assumption.
    exact
      (@event_time_in_initialized_execution_le
         CadencePublicTimedParamsT tr net ev_done
         Hexec Hin_done).
  Qed.

  (**
    A noninitial ACS proposal is emitted only after the preceding window's
    readiness prefix has completed locally.  Unlike the state-level handler
    lemma, this theorem exposes those completions as actual Chorus output
    events no later than the proposal event.
  *)
  Lemma cadence_public_successor_proposal_completes_readiness_at_event
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (v : Validator) (ev : CadencePublicEventT)
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat))
      (candidate : nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    node_is_honest v = true ->
    In ev tr ->
    @event_outputs CadencePublicTimedParamsT
      v
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      ev ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    cadence_public_slot_selected_through
      tr (Nat.pred window) candidate ->
    candidate <=
      acs_conductor_decision_first_slot
        conductor_config previous_pairs +
      acs_conductor_readiness_threshold conductor_config - 1 ->
    cadence_slot_completed_by_time tr (te_time ev) v candidate.
  Proof using Type EqDecision1.
    intros Hexec Henv Hhonest Hin_ev Hproposal Hprevious Hwindow
      Hcandidate_source Hcandidate_before.
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) ev v Hexec Hin_ev Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htrace [Hprefix [Hstep [_Hsuffix Hstate_before]]]]]]]]].
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor_env.
    assert (Hnetwork_history : cadence_network_public_history tr net_before).
    {
      eapply cadence_timed_step_star_network_public_history.
      {
        exact Hconductor_env.
      }
      {
        intros ev0 Hin0.
        rewrite Htrace.
        apply in_app_iff.
        left.
        exact Hin0.
      }
      {
        exact Hprefix.
      }
      {
        intros v0 st0 _Hhonest0 Hstarted0 _Hstate0.
        simpl in Hstarted0.
        contradiction.
      }
    }
    assert (Hstarted_before : In v (tn_started net_before)).
    {
      eapply cadence_timed_step_acs_proposal_output_started_before;
        eauto.
    }
    pose proof
      (Hnetwork_history v st_before Hhonest Hstarted_before Hstate_before)
      as Hhistory.
    pose proof
      (cadence_initialized_network_proposal_frontier Hprefix)
      as Hnetwork_frontier.
    pose proof
      (Hnetwork_frontier v st_before Hhonest Hstarted_before Hstate_before)
      as Hfrontier.
    pose proof
      (cadence_public_acs_decisions_nonoverlap_holds
         Hexec Hconductor_env)
      as Hnonoverlap.
    pose proof
      (cadence_public_liveness_slot_schedule Henv)
      as Hschedule.
    destruct
      (cadence_public_slot_schedule_config_wf Hschedule)
      as [_Hwindow_positive [Hthreshold_below _Hschedule_wf]].
    destruct
      (cadence_public_timed_step_proposal_completed_readiness_prefix
         (tr:=tr) (net:=net_before) (net':=net_after) (ev:=ev)
         (v:=v) (st:=st_before) (window:=window)
         (previous_pairs:=previous_pairs)
         (candidate:=candidate)
         first_slot
         Hconductor_env Hnonoverlap Hhonest Hin_ev Hhistory Hfrontier
         Hprevious Hwindow
         (cadence_public_readiness_threshold_positive Henv)
         Hthreshold_below Hcandidate_source Hcandidate_before
         Hstep Hstate_before Hproposal)
      as [st_after [Hstate_after Hcandidate_completed]].
    assert
      (Hprefix_execution :
        @initialized_timed_execution
          CadencePublicTimedParamsT (pre ++ [ev]) net_after).
    {
      unfold initialized_timed_execution.
      eapply cadence_timed_step_star_snoc;
        eauto.
    }
    destruct
      (cadence_public_conductor_completed_member_by_trace_end
         (tr:=pre ++ [ev]) (net:=net_after) (v:=v) (st:=st_after)
         candidate
         Hprefix_execution Hhonest Hstate_after Hcandidate_completed)
      as [ev_done [Hin_done [Hdone_time Hdone_output]]].
    exists ev_done.
    split.
    {
      rewrite Htrace.
      apply in_app_iff in Hin_done.
      apply in_app_iff.
      destruct Hin_done as [Hin_pre | Hin_last].
      {
        left.
        exact Hin_pre.
      }
      {
        right.
        simpl in Hin_last |- *.
        destruct Hin_last as [Heq | Hin_empty].
        {
          left.
          exact Heq.
        }
        contradiction.
      }
    }
    split.
    {
      pose proof (proj2 (timed_step_time Hstep)) as Hev_net_after.
      eapply Nat.le_trans.
      {
        exact Hdone_time.
      }
      apply Nat.eq_le_incl.
      symmetry.
      exact Hev_net_after.
    }
    exact Hdone_output.
  Qed.

  (***
    One honest successor proposal is a synchronization point.  The proposal
    proves that its sender completed the exact finite readiness cover; reliable
    delivery synchronizes those completions, after which every honest Conductor
    emits the same successor-window ACS proposal.
  *)
  Lemma cadence_public_successor_proposal_rebases_all_honest
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (source : Validator) (proposal_ev : CadencePublicEventT)
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    (forall source0 source_ev0 window0 source_pairs0 deadline0,
      node_is_honest source0 = true ->
      In source_ev0 tr ->
      @event_outputs CadencePublicTimedParamsT
        source0
        (COutputAcs (CAcsOutputDecided window0 source_pairs0))
        source_ev0 ->
      reliable_delivery_deadline
        GST network_delta (te_time source_ev0) <= deadline0 ->
      forall v0,
        node_is_honest v0 = true ->
        exists pairs0,
          cadence_acs_decision_output_by
            tr deadline0 v0 window0 pairs0) ->
    node_is_honest source = true ->
    In proposal_ev tr ->
    @event_outputs CadencePublicTimedParamsT
      source
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      proposal_ev ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    reliable_delivery_deadline
      GST network_delta (te_time proposal_ev) + conductor_open_lag <=
      tn_time net ->
    cadence_acs_all_honest_proposed_by_time
      tr
      (reliable_delivery_deadline
         GST network_delta (te_time proposal_ev) + conductor_open_lag)
      window.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Htotality Hsource_honest Hin_proposal
      Hproposal Hprevious Hwindow Hhorizon.
    set (current_window := Nat.pred window).
    set
      (readiness_slot :=
        acs_conductor_decision_first_slot
          conductor_config previous_pairs +
        acs_conductor_readiness_threshold conductor_config - 1).
    set
      (completion_cutoff :=
        reliable_delivery_deadline
          GST network_delta (te_time proposal_ev) + conductor_open_lag).
    assert (Hcurrent_window : 2 <= current_window) by
      (subst current_window; lia).
    pose proof (cadence_public_readiness_threshold_positive Henv)
      as Hthreshold_positive.
    pose proof
      (cadence_public_slot_schedule_config_wf
         (cadence_public_liveness_slot_schedule Henv))
      as [_Hwindow_positive [Hthreshold_below _Hschedule_wf]].
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor_env.
    assert
      (Hreadiness_in_window :
        In readiness_slot
          (acs_conductor_window_slots
             conductor_config
             (acs_conductor_decision_first_slot
                conductor_config previous_pairs))).
    {
      subst readiness_slot.
      unfold acs_conductor_window_slots.
      apply acs_conductor_range_from_in_bounds_complete; lia.
    }
    assert
      (Hreadiness_selected :
        cadence_public_slot_selected_through
          tr current_window readiness_slot).
    {
      right.
      exists current_window, previous_pairs.
      repeat split.
      - exact Hcurrent_window.
      - lia.
      - subst current_window.
        exact Hprevious.
      - exact Hreadiness_in_window.
    }
    assert
      (Hsource_readiness_completed :
        cadence_slot_completed_by_time
          tr (te_time proposal_ev) source readiness_slot).
    {
      eapply
        (cadence_public_successor_proposal_completes_readiness_at_event
           (tr:=tr) (net:=net) (v:=source) proposal_ev
           (window:=window) first_slot
           (previous_pairs:=previous_pairs) (candidate:=readiness_slot));
        eauto.
    }
    assert
      (Hsource_readiness_opened :
        cadence_slot_number_opened_by_time
          tr (te_time proposal_ev) source readiness_slot).
    {
      eapply cadence_completed_observation_implies_opened_by_time;
        eauto.
    }
    assert
      (Hcurrent_seen :
        cadence_public_acs_decision_seen
          tr current_window previous_pairs).
    {
      subst current_window.
      exact Hprevious.
    }
    destruct
      (cadence_public_selected_window_open_has_local_decision
         (tr:=tr) (net:=net) (v:=source)
         (window:=current_window) (pairs:=previous_pairs)
         (slot_no:=readiness_slot) (open_cutoff:=te_time proposal_ev)
         Hexec Henv Hsource_honest Hcurrent_seen Hcurrent_window
         Hreadiness_in_window Hsource_readiness_opened)
      as [local_pairs [local_decision
        [Hin_local [Hlocal_output [Hfirst Hlocal_before]]]]].
    set
      (decision_cutoff :=
        reliable_delivery_deadline
          GST network_delta (te_time local_decision)).
    assert
      (Hcommon :
        cadence_acs_common_decision_by
          tr (te_time local_decision) decision_cutoff
          current_window local_pairs).
    {
      split.
      {
        eapply cadence_public_liveness_acs_decisions_valid;
          eauto.
      }
      split.
      {
        intros v Hhonest.
        destruct
          (Htotality source local_decision current_window local_pairs
             decision_cutoff Hsource_honest Hin_local Hlocal_output
             ltac:(subst decision_cutoff; reflexivity)
             v Hhonest)
          as [pairs_v Hdecision_v].
        exists pairs_v.
        split.
        - exact Hdecision_v.
        - destruct Hdecision_v as
            [ev_v [Hin_v [_Htime_v Houtput_v]]].
          apply Permutation.Permutation_sym.
          eapply
            (cadence_public_liveness_acs_decision_sets_agree
               Henv
               (v1:=source) (v2:=v)
               local_decision ev_v current_window local_pairs pairs_v);
            eauto.
      }
      {
        intros v pairs_v Hhonest Hdecision_v.
        destruct Hdecision_v as
          [ev_v [Hin_v [_Htime_v Houtput_v]]].
        apply Permutation.Permutation_sym.
        eapply
          (cadence_public_liveness_acs_decision_sets_agree
             Henv
             (v1:=source) (v2:=v)
             local_decision ev_v current_window local_pairs pairs_v);
          eauto.
      }
    }
    assert (Hdecision_before_completion : decision_cutoff <= completion_cutoff).
    {
      subst decision_cutoff completion_cutoff.
      unfold reliable_delivery_deadline.
      lia.
    }
    assert
      (Hseen_prefix :
        forall earlier_window,
          2 <= earlier_window <= current_window ->
          exists pairs,
            cadence_public_acs_decision_seen
              tr earlier_window pairs).
    {
      intros earlier_window Hearlier.
      eapply cadence_public_acs_decision_seen_has_earlier;
        eauto.
    }
    destruct
      (cadence_public_seen_prefix_has_recovery_stages
         (tr:=tr) (current_window:=current_window) Hseen_prefix)
      as [stages [Hcovers [Hstages_seen Hstages_bounded]]].
    set
      (completion_slots :=
        cadence_public_recovery_completion_slots
          current_window stages).
    assert
      (Hreadiness_in_cover : In readiness_slot completion_slots).
    {
      destruct (Hcovers current_window ltac:(lia))
        as [stage [Hstage Hstage_window]].
      eapply cadence_public_recovery_stage_slot_in_completion_cover.
      - exact Hstage.
      - unfold cadence_public_recovery_stage_completion_slots.
        case_bool_decide as Hsame.
        + pose proof (Hstages_seen stage Hstage) as Hstage_seen.
          rewrite Hstage_window in Hstage_seen.
          pose proof
            (cadence_public_acs_decision_seen_agree
               Hconductor_env Hstage_seen Hcurrent_seen)
            as Hstage_first.
          rewrite Hstage_first.
          subst readiness_slot.
          apply acs_conductor_range_from_in_bounds_complete; lia.
        + contradiction.
    }
    assert
      (Hsource_completed_cover :
        forall candidate,
          In candidate completion_slots ->
          cadence_slot_completed_by_time
            tr (te_time proposal_ev) source candidate).
    {
      intros candidate Hcandidate.
      assert
        (Hcandidate_selected :
          cadence_public_slot_selected_through
            tr current_window candidate).
      {
        eapply cadence_public_recovery_completion_slot_selected_through;
          eauto.
      }
      pose proof
        (cadence_public_recovery_completion_slot_bounds
           (tr:=tr) (net:=net)
           (current_window:=current_window)
           (current_pairs:=previous_pairs)
           (stages:=stages) candidate
           Hexec Hconductor_env Hthreshold_positive Hcurrent_seen
           Hstages_seen Hstages_bounded Hcandidate)
        as [_Hcandidate_positive Hcandidate_before].
      eapply
        (cadence_public_successor_proposal_completes_readiness_at_event
           (tr:=tr) (net:=net) (v:=source) proposal_ev
           (window:=window) first_slot
           (previous_pairs:=previous_pairs) (candidate:=candidate));
        eauto.
    }
    assert
      (Hall_completed_cover :
        forall v candidate,
          node_is_honest v = true ->
          In candidate completion_slots ->
          cadence_slot_completed_by_time
            tr completion_cutoff v candidate).
    {
      intros v candidate Hhonest Hcandidate.
      assert
        (Hcandidate_selected :
          cadence_public_slot_selected_through
            tr current_window candidate).
      {
        eapply cadence_public_recovery_completion_slot_selected_through;
          eauto.
      }
      exact
        (cadence_public_selected_through_completion_totality
           (tr:=tr) (net:=net)
           (source:=source) (current_window:=current_window)
           (candidate:=candidate)
           (source_completion_cutoff:=te_time proposal_ev)
           Hexec Hsafety Henv Htotality Hsource_honest
           Hcandidate_selected
           (Hsource_completed_cover candidate Hcandidate)
           Hhorizon (v:=v) Hhonest).
    }
    assert
      (Hcover_history :
        forall conductor candidate,
          CadenceConductorPublicHistory tr conductor ->
          acs_current_window conductor = current_window ->
          acs_conductor_member
            candidate (acs_scheduled_slots conductor) = true ->
          candidate <=
            acs_conductor_decision_first_slot
              conductor_config local_pairs +
            acs_conductor_readiness_threshold conductor_config - 1 ->
          In candidate completion_slots).
    {
      intros conductor candidate Hhistory Hcurrent Hscheduled Hbefore.
      subst completion_slots.
      eapply
        (cadence_public_recovery_completion_slots_cover_history
           (tr:=tr) (current_window:=current_window)
           (current_pairs:=local_pairs) (stages:=stages)
           (conductor:=conductor) (slot_no:=candidate));
        eauto.
      - exists source, local_decision.
        repeat split; assumption.
    }
    replace window with (S current_window) by
      (subst current_window; lia).
    eapply
      (cadence_public_completed_cover_all_honest_propose_successor_by_time
         (tr:=tr) (net:=net)
         (proposal_cutoff:=te_time local_decision)
         (decision_cutoff:=decision_cutoff)
         (completion_cutoff:=completion_cutoff)
         (window:=current_window) (pairs:=local_pairs)
         completion_slots);
      eauto.
    - rewrite Hfirst.
      exact Hreadiness_in_cover.
  Qed.

  (** A concrete successor proposal identifies the sender's preceding local
      ACS callback.  ACS totality rebases that callback to a common decision
      by the same delivery horizon used to synchronize the successor
      proposals. *)
  Lemma cadence_public_successor_proposal_previous_common_by_rebase
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (source : Validator) (proposal_ev : CadencePublicEventT)
      (window first_slot : nat)
      (previous_pairs : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    (forall source0 source_ev0 window0 source_pairs0 deadline0,
      node_is_honest source0 = true ->
      In source_ev0 tr ->
      @event_outputs CadencePublicTimedParamsT
        source0
        (COutputAcs (CAcsOutputDecided window0 source_pairs0))
        source_ev0 ->
      reliable_delivery_deadline
        GST network_delta (te_time source_ev0) <= deadline0 ->
      forall v0,
        node_is_honest v0 = true ->
        exists pairs0,
          cadence_acs_decision_output_by
            tr deadline0 v0 window0 pairs0) ->
    node_is_honest source = true ->
    In proposal_ev tr ->
    @event_outputs CadencePublicTimedParamsT
      source
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      proposal_ev ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    reliable_delivery_deadline
      GST network_delta (te_time proposal_ev) + conductor_open_lag <=
      tn_time net ->
    exists local_pairs local_decision,
      In local_decision tr /\
      @event_outputs CadencePublicTimedParamsT
        source
        (COutputAcs
           (CAcsOutputDecided (Nat.pred window) local_pairs))
        local_decision /\
      acs_conductor_decision_first_slot conductor_config local_pairs =
        acs_conductor_decision_first_slot
          conductor_config previous_pairs /\
      cadence_acs_common_decision_by
        tr (te_time local_decision)
        (reliable_delivery_deadline
           GST network_delta (te_time proposal_ev) + conductor_open_lag)
        (Nat.pred window) local_pairs.
  Proof using Type EqDecision1.
    intros Hexec Henv Htotality Hsource_honest Hin_proposal Hproposal
      Hprevious Hwindow Hhorizon.
    set (current_window := Nat.pred window).
    set
      (readiness_slot :=
        acs_conductor_decision_first_slot
          conductor_config previous_pairs +
        acs_conductor_readiness_threshold conductor_config - 1).
    set
      (rebase_cutoff :=
        reliable_delivery_deadline
          GST network_delta (te_time proposal_ev) + conductor_open_lag).
    assert (Hcurrent_window : 2 <= current_window) by
      (subst current_window; lia).
    pose proof (cadence_public_readiness_threshold_positive Henv)
      as Hthreshold_positive.
    pose proof
      (cadence_public_slot_schedule_config_wf
         (cadence_public_liveness_slot_schedule Henv))
      as [_Hwindow_positive [Hthreshold_below _Hschedule_wf]].
    assert
      (Hreadiness_in_window :
        In readiness_slot
          (acs_conductor_window_slots
             conductor_config
             (acs_conductor_decision_first_slot
                conductor_config previous_pairs))).
    {
      subst readiness_slot.
      unfold acs_conductor_window_slots.
      apply acs_conductor_range_from_in_bounds_complete; lia.
    }
    assert
      (Hsource_readiness_completed :
        cadence_slot_completed_by_time
          tr (te_time proposal_ev) source readiness_slot).
    {
      eapply
        (cadence_public_successor_proposal_completes_readiness_at_event
           (tr:=tr) (net:=net) (v:=source) proposal_ev
           (window:=window) first_slot
           (previous_pairs:=previous_pairs) (candidate:=readiness_slot));
        eauto.
      right.
      exists current_window, previous_pairs.
      split.
      {
        exact Hcurrent_window.
      }
      split.
      {
        lia.
      }
      split.
      {
        subst current_window.
        exact Hprevious.
      }
      exact Hreadiness_in_window.
    }
    assert
      (Hsource_readiness_opened :
        cadence_slot_number_opened_by_time
          tr (te_time proposal_ev) source readiness_slot).
    {
      eapply cadence_completed_observation_implies_opened_by_time;
        eauto.
    }
    assert
      (Hcurrent_seen :
        cadence_public_acs_decision_seen
          tr current_window previous_pairs).
    {
      subst current_window.
      exact Hprevious.
    }
    destruct
      (cadence_public_selected_window_open_has_local_decision
         (tr:=tr) (net:=net) (v:=source)
         (window:=current_window) (pairs:=previous_pairs)
         (slot_no:=readiness_slot) (open_cutoff:=te_time proposal_ev)
         Hexec Henv Hsource_honest Hcurrent_seen Hcurrent_window
         Hreadiness_in_window Hsource_readiness_opened)
      as [local_pairs [local_decision
        [Hin_local [Hlocal_output [Hfirst Hlocal_before]]]]].
    assert
      (Hlocal_deadline :
        reliable_delivery_deadline
          GST network_delta (te_time local_decision) <= rebase_cutoff).
    {
      subst rebase_cutoff.
      unfold reliable_delivery_deadline.
      lia.
    }
    assert
      (Hcommon :
        cadence_acs_common_decision_by
          tr (te_time local_decision) rebase_cutoff
          current_window local_pairs).
    {
      eapply cadence_public_acs_common_decision_from_one;
        eauto.
    }
    exists local_pairs, local_decision.
    split.
    {
      exact Hin_local.
    }
    split.
    {
      subst current_window.
      exact Hlocal_output.
    }
    split.
    {
      exact Hfirst.
    }
    subst current_window rebase_cutoff.
    exact Hcommon.
  Qed.

  (** Absolute cutoff for synchronizing all honest proposals to a selected
      ACS window whose first slot is [first_slot]. *)
  Definition cadence_public_rebased_proposal_cutoff
      (GST conductor_open_lag first_slot : nat) : GlobalTime :=
    reliable_delivery_deadline
      GST network_delta
      (slot_start network_delta
         (acs_slot_at conductor_config first_slot) + clock_epsilon) +
    conductor_open_lag.

  (** ACS decision cutoff following the rebased proposal cutoff. *)
  Definition cadence_public_rebased_decision_cutoff
      (GST conductor_open_lag first_slot : nat) : GlobalTime :=
    cadence_public_rebased_proposal_cutoff
      GST conductor_open_lag first_slot + acs_decision_delay.

  (** Rebase an already selected successor window onto its public slot
      schedule.  ACS validity supplies an honest estimate at or below the
      median.  The executable proposal-time theorem bounds that estimate's
      event by the median slot start; reliable delivery then synchronizes all
      honest proposals, and the ACS boundary contract returns a common
      decision at the absolute cutoff. *)
  Lemma cadence_public_common_successor_rebased
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (proposal_cutoff decision_cutoff : GlobalTime)
      (window : nat)
      (previous_pairs pairs : list (Validator * nat)) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    (forall source0 source_ev0 window0 source_pairs0 deadline0,
      node_is_honest source0 = true ->
      In source_ev0 tr ->
      @event_outputs CadencePublicTimedParamsT
        source0
        (COutputAcs (CAcsOutputDecided window0 source_pairs0))
        source_ev0 ->
      reliable_delivery_deadline
        GST network_delta (te_time source_ev0) <= deadline0 ->
      forall v0,
        node_is_honest v0 = true ->
        exists pairs0,
          cadence_acs_decision_output_by
            tr deadline0 v0 window0 pairs0) ->
    (forall proposal_ev0 proposal_validator0 window0 first_slot0,
      node_is_honest proposal_validator0 = true ->
      In proposal_ev0 tr ->
      @event_outputs CadencePublicTimedParamsT
        proposal_validator0
        (COutputConductor
           (AcsCOutputAcsPropose window0 first_slot0))
        proposal_ev0 ->
      te_time proposal_ev0 <=
        slot_start network_delta
          (acs_slot_at conductor_config first_slot0) + clock_epsilon) ->
    cadence_public_acs_decision_seen
      tr (Nat.pred window) previous_pairs ->
    3 <= window ->
    cadence_acs_common_decision_by
      tr proposal_cutoff decision_cutoff window pairs ->
    cadence_public_rebased_decision_cutoff
      GST conductor_open_lag
      (acs_conductor_decision_first_slot conductor_config pairs) <=
      tn_time net ->
    exists rebased_pairs,
      acs_conductor_decision_first_slot conductor_config rebased_pairs =
        acs_conductor_decision_first_slot conductor_config pairs /\
      cadence_acs_all_honest_proposed_by_time
        tr
        (cadence_public_rebased_proposal_cutoff
           GST conductor_open_lag
           (acs_conductor_decision_first_slot conductor_config pairs))
        window /\
      cadence_public_acs_decision_seen tr window rebased_pairs /\
      cadence_acs_common_decision_by
        tr
        (cadence_public_rebased_proposal_cutoff
           GST conductor_open_lag
           (acs_conductor_decision_first_slot conductor_config pairs))
        (cadence_public_rebased_decision_cutoff
           GST conductor_open_lag
           (acs_conductor_decision_first_slot conductor_config pairs))
        window rebased_pairs.
  Proof using Type EqDecision1.
    intros Hexec Hsafety Henv Htotality Hproposal_times Hprevious Hwindow
      Hcommon Hhorizon.
    set
      (first_slot :=
        acs_conductor_decision_first_slot conductor_config pairs).
    set
      (rebased_proposal_cutoff :=
        cadence_public_rebased_proposal_cutoff
          GST conductor_open_lag first_slot).
    set
      (rebased_decision_cutoff :=
        cadence_public_rebased_decision_cutoff
          GST conductor_open_lag first_slot).
    destruct Hcommon as [Hvalid [Hdecisions Hagreement]].
    pose proof
      (cadence_acs_valid_decision_median_range
         (cadence_public_byzantine_bound Hsafety)
         Hvalid)
      as Hrange.
    destruct Hrange as
      [low_validator [low_slot
        [high_validator [high_slot
          [Hlow_in [Hlow_honest
            [Hhigh_in [Hhigh_honest
              [Hlow_bound Hhigh_bound]]]]]]]]].
    destruct Hvalid as [Hnodup [Hquorum Hpair_source]].
    destruct (Hpair_source low_validator low_slot Hlow_in)
      as [Hlow_positive Hlow_source].
    pose proof (Hlow_source Hlow_honest) as Hlow_proposal.
    destruct Hlow_proposal as
      [proposal_ev
        [Hin_proposal [Hproposal_time Hproposal_output]]].
    assert
      (Hproposal_absolute :
        te_time proposal_ev <=
        slot_start network_delta
          (acs_slot_at conductor_config first_slot) + clock_epsilon).
    {
      pose proof
        (Hproposal_times
           proposal_ev low_validator window low_slot
           Hlow_honest Hin_proposal Hproposal_output)
        as Hlow_time.
      pose proof
        (cadence_public_liveness_recovery_timing Henv)
        as Htiming.
      assert (Hfirst_positive : 0 < first_slot).
      {
        subst first_slot.
        exact (cadence_acs_valid_decision_median_positive
                 (conj Hnodup (conj Hquorum Hpair_source))).
      }
      rewrite
        (cadence_public_periodic_slot_starts Htiming Hlow_positive)
        in Hlow_time.
      rewrite
        (cadence_public_periodic_slot_starts Htiming Hfirst_positive).
      eapply Nat.le_trans.
      {
        exact Hlow_time.
      }
      apply Nat.add_le_mono_r.
      apply Nat.mul_le_mono_r.
      lia.
    }
    set
      (source_rebase :=
        reliable_delivery_deadline
          GST network_delta (te_time proposal_ev) + conductor_open_lag).
    assert (Hsource_rebase : source_rebase <= rebased_proposal_cutoff).
    {
      subst source_rebase rebased_proposal_cutoff.
      unfold
        cadence_public_rebased_proposal_cutoff,
        reliable_delivery_deadline.
      lia.
    }
    assert (Hsource_horizon : source_rebase <= tn_time net).
    {
      assert
        (Hproposal_decision :
          rebased_proposal_cutoff <=
          cadence_public_rebased_decision_cutoff
            GST conductor_open_lag first_slot).
      {
        subst rebased_proposal_cutoff.
        unfold cadence_public_rebased_decision_cutoff.
        lia.
      }
      eapply Nat.le_trans.
      {
        exact Hsource_rebase.
      }
      eapply Nat.le_trans.
      {
        exact Hproposal_decision.
      }
      subst first_slot.
      exact Hhorizon.
    }
    assert
      (Hall_source :
        cadence_acs_all_honest_proposed_by_time
          tr source_rebase window).
    {
      subst source_rebase.
      eapply
        (cadence_public_successor_proposal_rebases_all_honest
           (source:=low_validator) proposal_ev
           (window:=window) low_slot
           (previous_pairs:=previous_pairs));
        eauto.
    }
    assert
      (Hall :
        cadence_acs_all_honest_proposed_by_time
          tr rebased_proposal_cutoff window).
    {
      intros v Hhonest.
      destruct (Hall_source v Hhonest)
        as [proposed_slot [Hpositive Hproposal]].
      exists proposed_slot.
      split.
      {
        exact Hpositive.
      }
      destruct Hproposal as
        [ev [Hin_ev [Hev_time Hev_output]]].
      exists ev.
      repeat split; try assumption.
      lia.
    }
    destruct
      (cadence_public_acs_common_decision_from_all_honest_proposals
         (tr:=tr) (net:=net)
         (proposal_cutoff:=rebased_proposal_cutoff)
         (decision_cutoff:=rebased_decision_cutoff)
         (window:=window) Henv ltac:(lia) Hall)
      as [rebased0 Hcommon0].
    {
      subst rebased_decision_cutoff.
      unfold cadence_public_rebased_decision_cutoff.
      assert (HGST : GST <= rebased_proposal_cutoff).
      {
        subst rebased_proposal_cutoff.
        unfold
          cadence_public_rebased_proposal_cutoff,
          reliable_delivery_deadline.
        eapply Nat.le_trans with
          (m :=
            Nat.max GST
              (slot_start network_delta
                 (acs_slot_at conductor_config first_slot) +
               clock_epsilon)).
        {
          apply Nat.le_max_l.
        }
        lia.
      }
      rewrite
        (Nat.max_l rebased_proposal_cutoff GST HGST).
      lia.
    }
    destruct
      (cadence_public_common_decision_seen_representative
         (tr:=tr) (net:=net)
         (proposal_cutoff:=rebased_proposal_cutoff)
         (decision_cutoff:=rebased_decision_cutoff)
         (window:=window) (pairs:=rebased0) Henv Hcommon0)
      as [rebased_pairs [Hrebased_seen
        [_Hrebased_permutation Hrebased_common]]].
    destruct
      (cadence_public_common_decision_seen_representative
         (tr:=tr) (net:=net)
         (proposal_cutoff:=proposal_cutoff)
         (decision_cutoff:=decision_cutoff)
         (window:=window) (pairs:=pairs) Henv
         (conj (conj Hnodup (conj Hquorum Hpair_source))
            (conj Hdecisions Hagreement)))
      as [old_pairs [Hold_seen [_Hold_permutation _Hold_common]]].
    assert
      (Hfirst :
        acs_conductor_decision_first_slot conductor_config rebased_pairs =
        acs_conductor_decision_first_slot conductor_config pairs).
    {
      eapply eq_trans.
      {
        eapply cadence_public_acs_decision_seen_agree.
        {
          exact
            (cadence_public_liveness_conductor_safety_environment Henv).
        }
        {
          exact Hrebased_seen.
        }
        exact Hold_seen.
      }
      unfold acs_conductor_decision_first_slot.
      apply acs_median_slot_number_permutation.
      apply Permutation.Permutation_map.
      exact _Hold_permutation.
    }
    exists rebased_pairs.
    split.
    {
      exact Hfirst.
    }
    split.
    {
      exact Hall.
    }
    split.
    {
      exact Hrebased_seen.
    }
    exact Hrebased_common.
  Qed.

  (**
    The executable slot-search rule never proposes a slot whose scheduled
    start precedes the local time used for the search.  In the branch that
    advances beyond the current window, this uses monotonicity of the public
    slot schedule; the other branch is the first-slot oracle directly.
  *)
  Lemma cadence_public_next_estimate_starts_after_now
      (now : LocalTime) (st : @AcsConductorState Validator) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    slot_schedule_deadlines_monotone
      (acs_slot_at conductor_config) ->
    now <=
      acs_conductor_slot_start conductor_config
        (acs_conductor_next_estimate conductor_config st now).
  Proof.
    intros Horacle Hmonotone.
    pose proof (Horacle now)
      as [Hcandidate_positive [Hcandidate_start _Hcandidate_minimal]].
    unfold acs_conductor_next_estimate.
    case_bool_decide as Hcandidate_before.
    {
      eapply Nat.le_trans.
      {
        exact Hcandidate_start.
      }
      unfold acs_conductor_slot_start, slot_start.
      apply Nat.sub_le_mono_r.
      apply Hmonotone.
      {
        exact Hcandidate_positive.
      }
      {
        lia.
      }
    }
    {
      exact Hcandidate_start.
    }
  Qed.

  Lemma cadence_public_maybe_propose_starts_after_now
      (now : LocalTime)
      (st st' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator))
      (window first_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    slot_schedule_deadlines_monotone
      (acs_slot_at conductor_config) ->
    acs_conductor_maybe_propose conductor_config now st = (outputs, st') ->
    In (AcsCOutputAcsPropose window first_slot) outputs ->
    now <= acs_conductor_slot_start conductor_config first_slot.
  Proof.
    intros Horacle Hmonotone Hpropose Hout.
    unfold acs_conductor_maybe_propose in Hpropose.
    destruct
      (acs_conductor_ready conductor_config st &&
       negb
         (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st))).
    {
      inversion Hpropose; subst outputs st'; clear Hpropose.
      simpl in Hout.
      destruct Hout as [Hout | []].
      inversion Hout; subst window first_slot.
      eapply cadence_public_next_estimate_starts_after_now;
        eassumption.
    }
    {
      inversion Hpropose; subst outputs st'; clear Hpropose.
      contradiction.
    }
  Qed.

  Lemma cadence_public_after_completion_proposal_starts_after_now
      (completed_slot : nat) (now : LocalTime)
      (st st' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator))
      (window first_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    slot_schedule_deadlines_monotone
      (acs_slot_at conductor_config) ->
    acs_conductor_after_completion
      conductor_config completed_slot now st = (outputs, st') ->
    In (AcsCOutputAcsPropose window first_slot) outputs ->
    now <= acs_conductor_slot_start conductor_config first_slot.
  Proof.
    intros Horacle Hmonotone Hcompletion Hout.
    unfold acs_conductor_after_completion in Hcompletion.
    set
      (marked :=
        {|
          acs_current_window := acs_current_window st;
          acs_scheduled_slots := acs_scheduled_slots st;
          acs_completed_slots :=
            acs_conductor_add_slot completed_slot (acs_completed_slots st);
          acs_last_slots := acs_last_slots st;
          acs_proposed_windows := acs_proposed_windows st;
          acs_pending_decisions := acs_pending_decisions st;
        |})
      in *.
    destruct
      (acs_conductor_maybe_propose conductor_config now marked)
      as [proposal_outputs proposed] eqn:Hpropose.
    destruct
      (acs_conductor_maybe_enter_pending conductor_config now proposed)
      as [entry_outputs entered] eqn:Henter.
    inversion Hcompletion; subst outputs st'; clear Hcompletion.
    apply in_app_or in Hout.
    destruct Hout as [Hout | Hout].
    {
      eapply cadence_public_maybe_propose_starts_after_now;
        eassumption.
    }
    {
      exfalso.
      eapply acs_conductor_maybe_enter_pending_no_propose;
      eauto.
    }
  Qed.

  Lemma cadence_public_feed_chorus_proposal_starts_after_now
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (window first_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    slot_schedule_deadlines_monotone
      (acs_slot_at conductor_config) ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      (cr_outputs
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert _
            validators conductor_config acs_decision_delay me now
            mcp_outputs conductor acs)) ->
    now <= acs_conductor_slot_start conductor_config first_slot.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Horacle Hmonotone Hproposal.
    {
      contradiction.
    }
    destruct mcp_output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions] in Hproposal |- *;
      try (eapply IH; eauto; fail).
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    cbn [acs_conductor_handle_input] in Hproposal |- *.
    rewrite Hcompletion in Hproposal.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         conductor_outputs conductor_after acs)
      as routed_conductor eqn:Hrouted.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         rest
         (cr_conductor routed_conductor)
         (cr_acs routed_conductor))
      as routed_rest eqn:Hrest.
    change
      (In
         (COutputConductor (AcsCOutputAcsPropose window first_slot))
         (cr_outputs routed_conductor ++ cr_outputs routed_rest))
      in Hproposal.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hproposal | Hproposal].
    {
      assert
        (Hconductor_proposal :
          In
            (AcsCOutputAcsPropose window first_slot)
            conductor_outputs).
      {
        rewrite Hrouted in Hproposal.
        eapply cadence_route_conductor_outputs_acs_propose_source.
        exact Hproposal.
      }
      eapply cadence_public_after_completion_proposal_starts_after_now;
        eassumption.
    }
    {
      eapply
        (IH
           (cr_conductor routed_conductor)
           (cr_acs routed_conductor));
        try eassumption.
      rewrite Hrest in Hproposal.
      exact Hproposal.
    }
  Qed.

  Lemma cadence_public_finish_chorus_proposal_starts_after_now
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (chorus :
        @McpLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (window first_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    slot_schedule_deadlines_monotone
      (acs_slot_at conductor_config) ->
    @cadence_finish_chorus_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert _
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    now <= acs_conductor_slot_start conductor_config first_slot.
  Proof.
    intros Horacle Hmonotone Hfinish Hproposal.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hchorus | Hconductor].
    {
      apply in_map_iff in Hchorus.
      destruct Hchorus as [chorus_output [Heq _Hin]].
      discriminate Heq.
    }
    eapply cadence_public_feed_chorus_proposal_starts_after_now;
      try eassumption.
    rewrite <- Hrouted.
    simpl.
    exact Hconductor.
  Qed.

  Lemma cadence_public_honest_net_proposal_starts_after_now
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    slot_schedule_deadlines_monotone
      (acs_slot_at conductor_config) ->
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    now <= acs_conductor_slot_start conductor_config first_slot.
  Proof.
    intros Horacle Hmonotone Hhandler Hproposal.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           cadence_valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_public_finish_chorus_proposal_starts_after_now;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message
           validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_public_honest_input_proposal_starts_after_now
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    slot_schedule_deadlines_monotone
      (acs_slot_at conductor_config) ->
    cadence_honest_input_handler
      validators recover_proposals
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    match inp with
    | CInputProposal _ => False
    | CInputMvbaDecision input_now _ _ _ =>
        input_now <= acs_conductor_slot_start conductor_config first_slot
    end.
  Proof.
    intros Horacle Hmonotone Hhandler Hproposal.
    destruct inp as [proposal | input_now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler |- *.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      apply in_map_iff in Hproposal.
      destruct Hproposal as [chorus_output [Heq _Hin]].
      discriminate Heq.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _
           validators recover_proposals
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me input_now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_public_finish_chorus_proposal_starts_after_now;
      eauto.
    }
  Qed.

  Lemma cadence_public_honest_timer_proposal_starts_after_now
      (now : LocalTime) (me : Validator)
      (tm : @CadenceTimer Validator)
      (st st' :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator)))
      (window first_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    slot_schedule_deadlines_monotone
      (acs_slot_at conductor_config) ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_fast_commit_certificate
      cadence_valid_mvba_input cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    now <= acs_conductor_slot_start conductor_config first_slot.
  Proof.
    intros Horacle Hmonotone Hhandler Hproposal.
    destruct tm as [chorus_timer | open_slot | decision_window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply cadence_public_finish_chorus_proposal_starts_after_now;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_fast_commit_certificate conductor_config
           me (slot_number open_slot)
           (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply cadence_public_finish_chorus_proposal_starts_after_now;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators decision_window (cls_acs st))
        as [acs_outputs acs'].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
      eauto.
    }
  Qed.

  Lemma cadence_public_timed_step_proposal_starts_after_local_clock
      (tr : list CadencePublicEventT)
      (net net' : CadencePublicNetworkT)
      (ev : CadencePublicEventT)
      (v : Validator)
      (st :
        @CadenceLocalState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT)
      (window first_slot : nat) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    slot_schedule_deadlines_monotone
      (acs_slot_at conductor_config) ->
    cadence_mvba_callbacks_use_local_clock tr ->
    node_is_honest v = true ->
    In ev tr ->
    @timed_step CadencePublicTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadencePublicTimedParamsT
      v
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      ev ->
    local_clock v (te_time ev) <=
      acs_conductor_slot_start conductor_config first_slot.
  Proof.
    intros Horacle Hmonotone Hcallback_clock Hhonest Hin_ev
      Hstep Hstate Hproposal.
    eapply
      (cadence_public_timed_step_output_matches_pre_state
         (fun _ =>
           local_clock v (te_time ev) <=
             acs_conductor_slot_start conductor_config first_slot)
         (COutputConductor
            (AcsCOutputAcsPropose window first_slot))
         (net:=net) (net':=net') (ev:=ev) v (st:=st)).
    {
      intros me src msg st0 st1 outputs sent
        Hhandler Hout Hembed.
      assert (Hme : me = v).
      {
        pose proof (Hembed _ Hout) as Hout_me.
        exact
          (cadence_public_event_output_owner_unique
             ev v me _ _ Hproposal Hout_me).
      }
      subst me.
      eapply cadence_public_honest_net_proposal_starts_after_now;
        eauto.
    }
    {
      intros me inp st0 st1 outputs sent
        Hhandler Hout Hevent_input Hembed.
      assert (Hme : me = v).
      {
        pose proof (Hembed _ Hout) as Hout_me.
        exact
          (cadence_public_event_output_owner_unique
             ev v me _ _ Hproposal Hout_me).
      }
      subst me.
      assert
        (Hstarts :
          match inp with
          | CInputProposal _ => False
          | CInputMvbaDecision input_now _ _ _ =>
              input_now <=
                acs_conductor_slot_start conductor_config first_slot
          end).
      {
        eapply cadence_public_honest_input_proposal_starts_after_now;
          eauto.
      }
      destruct inp as [proposal | input_now s mb cert].
      {
        contradiction.
      }
      pose proof
        (Hcallback_clock
           v ev input_now s mb cert
           Hhonest Hin_ev Hevent_input)
        as Hcallback_now.
      rewrite Hcallback_now in Hstarts.
      exact Hstarts.
    }
    {
      intros me st0 st1 outputs sent timers
        Hhandler Hout _Hembed.
      exfalso.
      eapply cadence_honest_startup_handler_no_acs_proposal;
        eauto.
    }
    {
      intros me tm st0 st1 outputs sent timers
        Hhandler Hout Hembed.
      assert (Hme : me = v).
      {
        pose proof (Hembed _ Hout) as Hout_me.
        exact
          (cadence_public_event_output_owner_unique
             ev v me _ _ Hproposal Hout_me).
      }
      subst me.
      eapply cadence_public_honest_timer_proposal_starts_after_now;
        eauto.
    }
    {
      exact Hstep.
    }
    {
      exact Hstate.
    }
    {
      exact Hproposal.
    }
  Qed.

  (**
    Global-time form of the executable estimate bound.  A lagging honest
    clock can trail global physical time by at most [clock_epsilon], hence an
    honest proposal event occurs no later than that allowance after the start
    of the slot it proposes.
  *)
  Lemma cadence_public_honest_proposal_time_le_slot_start
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (ev : CadencePublicEventT)
      (v : Validator) (window first_slot : nat) :
    @initialized_timed_execution CadencePublicTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    node_is_honest v = true ->
    In ev tr ->
    @event_outputs CadencePublicTimedParamsT
      v
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      ev ->
    te_time ev <=
      slot_start network_delta
        (acs_slot_at conductor_config first_slot) +
      clock_epsilon.
  Proof using Type EqDecision1.
    intros Hexec Henv Hhonest Hin_ev Hproposal.
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) ev v Hexec Hin_ev Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htrace [Hprefix [Hstep [_Hsuffix Hstate_before]]]]]]]]].
    pose proof
      (cadence_public_liveness_slot_schedule Henv)
      as Hschedule.
    pose proof
      (cadence_public_slot_schedule_wf Hschedule)
      as [_Hnumbers [_Hproposers Hmonotone]].
    assert
      (Hlocal :
        local_clock v (te_time ev) <=
          acs_conductor_slot_start conductor_config first_slot).
    {
      eapply cadence_public_timed_step_proposal_starts_after_local_clock.
      {
        apply periodic_conductor_config_first_slot_oracle_correct.
        exact
          (cadence_public_slot_period_positive
             (cadence_public_liveness_recovery_timing Henv)).
      }
      {
        exact Hmonotone.
      }
      {
        exact (cadence_public_liveness_mvba_callback_clock Henv).
      }
      {
        exact Hhonest.
      }
      {
        exact Hin_ev.
      }
      {
        exact Hstep.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hproposal.
      }
    }
    pose proof
      (cadence_public_liveness_bounded_clock_skew Henv
         (h:=v) (te_time ev) Hhonest)
      as [_Hclock_fast Hclock_slow].
    unfold acs_conductor_slot_start in Hlocal.
    rewrite
      (cadence_public_slot_schedule_network_delta_matches Hschedule)
      in Hlocal.
    change
      (te_time ev <= local_clock v (te_time ev) + clock_epsilon)
      in Hclock_slow.
    lia.
  Qed.

  (** Fixed-period slot starts turn a slot-number offset into the same physical
      time offset.  This arithmetic adapter keeps the recovery proof phrased in
      the public schedule rather than unfolding [periodic_conductor_config]. *)
  Lemma cadence_public_periodic_slot_start_offset
      (ell conductor_open_lag timer_lag mvba_latency : nat)
      (first offset : nat) :
    @CadenceRecoveryTimingEnvironment
      Validator network_delta phase_gap clock_epsilon conductor_config
      acs_decision_delay
      ell conductor_open_lag timer_lag mvba_latency slot_period ->
    0 < first ->
    slot_start network_delta
        (acs_slot_at conductor_config (first + offset)) =
      slot_start network_delta (acs_slot_at conductor_config first) +
        offset * slot_period.
  Proof.
    intros Htiming Hfirst.
    rewrite
      (@cadence_public_periodic_slot_starts
         Validator network_delta phase_gap clock_epsilon conductor_config
         acs_decision_delay
         ell conductor_open_lag timer_lag mvba_latency slot_period
         Htiming first Hfirst).
    rewrite
      (@cadence_public_periodic_slot_starts
         Validator network_delta phase_gap clock_epsilon conductor_config
         acs_decision_delay
         ell conductor_open_lag timer_lag mvba_latency slot_period
         Htiming (first + offset) ltac:(lia)).
    nia.
  Qed.

  (** A recovery stage rebased to its selected first slot has enough time to
      complete its readiness cover and decide the successor before any target
      at least one full window later.  The two branches of the reliable
      deadline are handled separately: a stage already past GST uses the
      readiness-pipeline inequalities, while a stale pre-GST stage uses the
      public [ell] recovery grace. *)
  Lemma cadence_public_rebased_recovery_fits_target
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT)
      (pairs : list (Validator * nat))
      (first_slot target_slot : nat) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    acs_conductor_decision_first_slot conductor_config pairs = first_slot ->
    0 < first_slot ->
    first_slot + acs_conductor_window_size conductor_config <= target_slot ->
    GST + ell <=
      slot_start network_delta
        (acs_slot_at conductor_config target_slot) ->
    GST <=
      cadence_public_recovery_completion_base
        (cadence_public_rebased_proposal_cutoff
           GST conductor_open_lag first_slot)
        (cadence_public_rebased_decision_cutoff
           GST conductor_open_lag first_slot)
        pairs /\
    cadence_public_recovery_completion_cutoff
        conductor_open_lag mvba_latency
        (cadence_public_rebased_proposal_cutoff
           GST conductor_open_lag first_slot)
        (cadence_public_rebased_decision_cutoff
           GST conductor_open_lag first_slot)
        pairs + clock_epsilon <=
      slot_start network_delta
        (acs_slot_at conductor_config target_slot) /\
    cadence_public_recovery_completion_cutoff
        conductor_open_lag mvba_latency
        (cadence_public_rebased_proposal_cutoff
           GST conductor_open_lag first_slot)
        (cadence_public_rebased_decision_cutoff
           GST conductor_open_lag first_slot)
        pairs + acs_decision_delay <=
      slot_start network_delta
        (acs_slot_at conductor_config target_slot).
  Proof.
    intros Henv Hfirst Hfirst_positive Htarget_after Heligible.
    pose proof (cadence_public_liveness_recovery_timing Henv) as Htiming.
    pose proof (cadence_public_window_pipeline_fits Htiming) as Hpipeline.
    pose proof
      (cadence_public_readiness_before_window_end Htiming)
      as Hreadiness_end.
    pose proof
      (cadence_public_readiness_absorbs_totality_and_acs Htiming)
      as Habsorbs.
    pose proof (cadence_public_recovery_grace Htiming) as Hgrace.
    pose proof (cadence_public_readiness_threshold_positive Henv)
      as Hreadiness_positive.
    set
      (proposal_cutoff :=
        cadence_public_rebased_proposal_cutoff
          GST conductor_open_lag first_slot).
    set
      (decision_cutoff :=
        cadence_public_rebased_decision_cutoff
          GST conductor_open_lag first_slot).
    set
      (readiness_start :=
        slot_start network_delta
          (acs_slot_at conductor_config
             (first_slot +
              acs_conductor_readiness_threshold conductor_config - 1))).
    set
      (target_start :=
        slot_start network_delta
          (acs_slot_at conductor_config target_slot)).
    assert
      (Hreadiness_start :
        readiness_start =
          slot_start network_delta
            (acs_slot_at conductor_config first_slot) +
          (acs_conductor_readiness_threshold conductor_config - 1) *
            slot_period).
    {
      subst readiness_start.
      replace
        (first_slot +
         acs_conductor_readiness_threshold conductor_config - 1)
        with
        (first_slot +
         (acs_conductor_readiness_threshold conductor_config - 1))
        by lia.
      eapply cadence_public_periodic_slot_start_offset;
        eauto.
    }
    assert
      (Htarget_start :
        target_start =
          slot_start network_delta
            (acs_slot_at conductor_config first_slot) +
          (target_slot - first_slot) * slot_period).
    {
      subst target_start.
      pose proof
        (cadence_public_periodic_slot_start_offset
           (ell:=ell) (conductor_open_lag:=conductor_open_lag)
           (timer_lag:=timer_lag) (mvba_latency:=mvba_latency)
           (first:=first_slot) (target_slot - first_slot)
           Htiming Hfirst_positive)
        as Hoffset.
      replace (first_slot + (target_slot - first_slot)) with target_slot
        in Hoffset by lia.
      exact Hoffset.
    }
    assert
      (Hreadiness_epsilon :
        readiness_start +
          cadence_open_to_complete_bound
            phase_gap conductor_open_lag mvba_latency +
          clock_epsilon <= target_start).
    {
      rewrite Hreadiness_start, Htarget_start.
      nia.
    }
    assert
      (Hreadiness_acs :
        readiness_start +
          cadence_open_to_complete_bound
            phase_gap conductor_open_lag mvba_latency +
          acs_decision_delay <= target_start).
    {
      rewrite Hreadiness_start, Htarget_start.
      nia.
    }
    assert (Hproposal_decision : proposal_cutoff <= decision_cutoff).
    {
      subst proposal_cutoff decision_cutoff.
      unfold cadence_public_rebased_decision_cutoff.
      lia.
    }
    assert (HGST_proposal : GST <= proposal_cutoff).
    {
      subst proposal_cutoff.
      unfold cadence_public_rebased_proposal_cutoff,
        reliable_delivery_deadline.
      pose proof
        (Nat.le_max_l
           GST
           (slot_start network_delta
              (acs_slot_at conductor_config first_slot) + clock_epsilon)).
      lia.
    }
    assert
      (Hdecision_epsilon :
        decision_cutoff +
          cadence_open_to_complete_bound
            phase_gap conductor_open_lag mvba_latency +
          clock_epsilon <= target_start).
    {
      subst proposal_cutoff decision_cutoff.
      unfold cadence_public_rebased_decision_cutoff,
        cadence_public_rebased_proposal_cutoff,
        reliable_delivery_deadline.
      destruct
        (Nat.max_spec
           GST
           (slot_start network_delta
              (acs_slot_at conductor_config first_slot) + clock_epsilon))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax.
      - eapply Nat.le_trans with
          (m :=
            readiness_start +
              cadence_open_to_complete_bound
                phase_gap conductor_open_lag mvba_latency +
              clock_epsilon).
        + rewrite Hreadiness_start.
          lia.
        + exact Hreadiness_epsilon.
      - change
          (GST + network_delta + conductor_open_lag + acs_decision_delay +
             cadence_open_to_complete_bound
               phase_gap conductor_open_lag mvba_latency +
             clock_epsilon <= target_start).
        subst target_start.
        nia.
    }
    assert
      (Hdecision_acs :
        decision_cutoff +
          cadence_open_to_complete_bound
            phase_gap conductor_open_lag mvba_latency +
          acs_decision_delay <= target_start).
    {
      subst proposal_cutoff decision_cutoff.
      unfold cadence_public_rebased_decision_cutoff,
        cadence_public_rebased_proposal_cutoff,
        reliable_delivery_deadline.
      destruct
        (Nat.max_spec
           GST
           (slot_start network_delta
              (acs_slot_at conductor_config first_slot) + clock_epsilon))
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax.
      - eapply Nat.le_trans with
          (m :=
            readiness_start +
              cadence_open_to_complete_bound
                phase_gap conductor_open_lag mvba_latency +
              acs_decision_delay).
        + rewrite Hreadiness_start.
          lia.
        + exact Hreadiness_acs.
      - change
          (GST + network_delta + conductor_open_lag + acs_decision_delay +
             cadence_open_to_complete_bound
               phase_gap conductor_open_lag mvba_latency +
             acs_decision_delay <= target_start).
        subst target_start.
        nia.
    }
    split.
    {
      unfold cadence_public_recovery_completion_base.
      rewrite Hfirst.
      eapply Nat.le_trans.
      {
        exact HGST_proposal.
      }
      eapply Nat.le_trans.
      {
        apply Nat.le_max_l.
      }
      apply Nat.le_max_l.
    }
    split.
    {
      unfold cadence_public_recovery_completion_cutoff,
        cadence_public_recovery_completion_base.
      rewrite Hfirst.
      fold readiness_start.
      rewrite
        (Nat.max_r proposal_cutoff decision_cutoff Hproposal_decision).
      destruct (Nat.max_spec decision_cutoff readiness_start)
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        assumption.
    }
    {
      unfold cadence_public_recovery_completion_cutoff,
        cadence_public_recovery_completion_base.
      rewrite Hfirst.
      fold readiness_start.
      rewrite
        (Nat.max_r proposal_cutoff decision_cutoff Hproposal_decision).
      destruct (Nat.max_spec decision_cutoff readiness_start)
        as [[_ Hmax] | [_ Hmax]];
        rewrite Hmax;
        assumption.
    }
  Qed.

End CadencePublicLiveness.
