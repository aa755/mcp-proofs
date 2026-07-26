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
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_reactive_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_periodic_config.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_cadence_theorem_statements.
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
      (net net' : CadencePublicNetworkT)
      (ev : CadencePublicEventT)
      (packet : CadencePublicPacketT) :
    @timed_step CadencePublicTimedParamsT net net' ev ->
    In packet (@event_sent_packets CadencePublicTimedParamsT ev) ->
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
          (@tag_packets_from_sender CadencePublicTimedParamsT
             event_time (tn_next_id net0) (tp_dst delivered)
             sent new_packets next_id' packet Htag Hpacket)
          as Hsender;
        destruct
          (@tag_packets_from_in CadencePublicTimedParamsT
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
            @tag_packets_from CadencePublicTimedParamsT
              ?now ?next ?src ?sent = (?tagged, ?next') |- _ =>
          pose proof
            (@tag_packets_from_sender CadencePublicTimedParamsT
               now next src sent tagged next' packet Htag Hpacket)
            as Hsender;
          destruct
            (@tag_packets_from_in CadencePublicTimedParamsT
               now next src sent tagged next' packet Htag Hpacket)
            as [dst [body [_ [Hsrc _]]]];
          congruence
        end).
    all: contradiction.
  Qed.

End CadencePublicLiveness.
