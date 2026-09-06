(**
  * Causal Entry Fixation At The Share Threshold

  This file connects the executable share-release rules to every future
  honest finalization, not just to the choice of fast or fallback path.
  A fixing meta-block is witnessed in a prefix of the distributed execution;
  the same entry vector must govern every continuation satisfying the
  cryptographic and third-party safety contracts.

  This is the protocol part of hiding. Computational secrecy, adversarial
  knowledge, and the paper's real/ideal simulation are separate obligations.
  Most names in these HTML files are hyperlinks to their definitions.
*)

From Stdlib Require Import Arith Bool Classical List Lia.
From stdpp Require Import base decidable.
Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_fallback_construction_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_periodic_config.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_cadence_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_cadence_trace_observations.
Require Import monad.proofs.consensus.mcp.mcp_cadence_concrete_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_safety_proofs.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.
Set Implicit Arguments.
Set Default Goal Selector "!".

Section CadenceHiding.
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
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Share Sig.
  Let FallbackCommitVoteRecordT : Type :=
    @FallbackCommitVoteRecord Validator Root Share Sig.
  Let FastCommitCertT : Type := list CommitVoteRecordT.
  Let EvidenceT : Type := @Evidence Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert.
  Let CadenceInputT : Type :=
    @CadenceInput Validator Payload Root Sig MvbaCert.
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
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT -> list ChunkMessageT -> list (Validator * Share) ->
    option (@ProposalVector Validator Payload).
  Let fast_certificate_shares (cert : FastCommitCertT) :=
    map (fun vote => (commit_vote_voter vote, commit_vote_share vote)) cert.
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

  Let valid_fallback_vote :
      Validator -> FallbackVoteMessageT -> bool :=
    concrete_valid_fallback_vote
      validators
      cadence_validator_sign_proposal_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot.

  Let cadence_try_fast_metablock :
      SlotT -> list VoteMessageT -> option MetaBlockT :=
    try_concrete_fast_metablock
      validators cadence_validator_sign_entry.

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

  Let cadence_concrete_byzantine_initial_keys : list PrivateKey :=
    List.map validator_private_key
      (List.filter (fun v => negb (node_is_honest v)) validators).

  Let cadence_concrete_byzantine_init
      (v : Validator) : CadenceByzantineDataT :=
    @cadence_parametric_init
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig
      cadence_concrete_byzantine_initial_keys v.

  Let cadence_concrete_byzantine_net_handler :=
    @cadence_parametric_net_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Let cadence_concrete_byzantine_input_handler :=
    @cadence_parametric_input_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Let cadence_concrete_byzantine_startup_handler :=
    @cadence_parametric_startup_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Let cadence_concrete_byzantine_timer_handler :=
    @cadence_parametric_timer_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Let CadenceConcreteTimedParamsT : TimedParams :=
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
      valid_fallback_vote cadence_valid_mvba_input valid_mvba_certificate
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_concrete_byzantine_init
      cadence_concrete_byzantine_net_handler
      cadence_concrete_byzantine_input_handler
      cadence_concrete_byzantine_startup_handler
      cadence_concrete_byzantine_timer_handler local_clock.

  Let CadenceConcreteEventT : Type :=
    @timed_event CadenceConcreteTimedParamsT.
  Let CadenceConcretePacketT : Type :=
    @timed_packet CadenceConcreteTimedParamsT.
  Let CadenceConcreteNetworkT : Type :=
    @timed_network CadenceConcreteTimedParamsT.


  Let ShareReleaseT : Type :=
    cadence_share_release
      validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      validator_private_key sign
      valid_chunk_message valid_vote_message valid_mvba_certificate
      window_size readiness_threshold slot_period slot_proposers_at
      acs_decision_delay byzantine_handlers local_clock.

  (** Authenticity of the whole trace is derived, not an extra premise. *)
  Lemma cadence_hiding_trace_authentication
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT) :
    initialized_timed_execution tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    cadence_trace_signatures_safe
      validator_private_key sign byzantine_handlers tr (tn_time net).
  Proof.
    intros Hexec Henv.
    eapply cadence_initialized_trace_signatures_safe.
    { exact (cadence_public_fallback_decode_source Henv). }
    { exact (cadence_public_byzantine_handler_parametricity Henv). }
    { exact Hexec. }
    intros v ev now s mb cert Hev Hinput.
    eapply (cadence_public_mvba_preserves_signatures Henv); eauto.
    eapply event_time_in_initialized_execution_le; eauto.
  Qed.

  (** Extending an execution cannot revoke a share that was already sent. *)
  Lemma cadence_share_release_valid_incl
      (pre tr : list CadenceConcreteEventT) (s : SlotT)
      (release : ShareReleaseT) :
    incl pre tr ->
    cadence_share_release_valid pre s release ->
    cadence_share_release_valid tr s release.
  Proof.
    intros Hin Hrelease.
    destruct release; unfold cadence_share_release_valid in *; simpl in *;
      intuition.
  Qed.

  Local Lemma cadence_hiding_callback_authentication
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT) :
    initialized_timed_execution tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    forall v ev now s mb cert,
      In ev tr ->
      @event_input CadenceConcreteTimedParamsT
        v (CInputMvbaDecision now s mb cert) ev ->
      @MetaBlock_R Validator Root Sig Sig
        (cadence_safe_signature_relation
          (cadence_concrete_signature_safe tr (tn_time net))) mb mb.
  Proof.
    intros Hexec Henv v ev now s mb cert Hev Hinput.
    eapply (cadence_public_mvba_preserves_signatures Henv); eauto.
    eapply event_time_in_initialized_execution_le; eauto.
  Qed.

  (** A blocking set of honest fast releases rules out the fallback path.
      Every remaining commit source is a fast meta-block, whose entries agree
      by the already-proved first-round vote invariant. *)
  Local Lemma cadence_fast_barrier_fixes_commit_entries
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (s : SlotT) (releases : list ShareReleaseT)
      (fast_owners : list Validator) (mb : MetaBlockT) :
    initialized_timed_execution tr net ->
    CadenceSafetyEnvironment registered_signer tr net ->
    List.NoDup fast_owners ->
    incl fast_owners validators ->
    mcp_fallback_qc_size validators <= length fast_owners ->
    (forall v, In v fast_owners ->
      node_is_honest v = true /\
      exists release, In release releases /\
        cadence_share_release_owner release = v /\
        cadence_share_release_valid tr s release /\
        cadence_fast_share_release_causal tr release) ->
    cadence_valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
        (cadence_concrete_signature_safe tr (tn_time net))) mb mb ->
    forall entries authentication,
      cadence_commit_authentication_quorum
        validator_private_key sign byzantine_handlers
        tr (tn_time net) s entries authentication ->
      entries = metablock_entries mb.
  Proof.
    intros Hexec Henv Hnodup Hin Hsize Hfast Hvalid Hslot Hsafe
      entries authentication Hquorum.
    pose proof (cadence_public_validator_keys_registered Henv) as Hregistered.
    pose proof (cadence_public_signature_binding Henv) as Hbinding.
    pose proof (cadence_public_byzantine_bound Henv) as Hbound.
    pose proof (cadence_hiding_trace_authentication Hexec Henv) as Htrace.
    pose proof (cadence_hiding_callback_authentication Hexec Henv) as Hcallback.
    destruct (cadence_commit_authentication_quorum_honest_origin
      registered_signer Hregistered Hbinding Hbound Hquorum)
      as [voter [signature [_ [Hhonest Horigin]]]].
    pose proof (cadence_honest_commit_value_has_source
      Hexec Htrace Hcallback Horigin) as Hsource.
    destruct Hsource as
      [fast_ev fast_packet fast_vote fast_mb
        Hfast_ev Hfast_packet Hfast_sender Hfast_body Hfast_voter
        Hfast_slot Hfast_entries Hfast_valid Hfast_mb_slot
        Hfast_mb_entries Hfast_mb_safe
      |decision_ev release_ev packet vote now source_mb source_cert
        Hrelease_ev Horder Hpacket Hsender Hbody Hvoter
        Hvote_slot Hvote_entries Hinput Hsource_valid
        Hsource_slot Hsource_entries Hsource_safe].
    {
      rewrite <- Hfast_mb_entries.
      eapply cadence_safe_valid_fast_metablocks_agree;
        eauto; congruence.
    }
    {
      pose proof (cadence_public_mvba_external_validity Henv
        source_mb source_cert Hsource_valid) as Hvalid_input.
      destruct (metablock_fallback_certificate source_mb)
        as [path_cert |] eqn:Hpath.
      {
        exfalso.
        assert (Hpath_valid :
          fallback_path_certificate_valid
            validators cadence_validator_sign_fallback_slot s path_cert = true).
        {
          rewrite <- Hsource_slot.
          eapply cadence_valid_mvba_input_fallback_path_valid; eauto.
        }
        pose proof (cadence_safe_metablock_fallback_path_certificate
          Hsource_safe Hpath) as Hpath_safe.
        pose proof (cadence_fallback_path_authentication_quorum_holds
          s Hpath_valid Hpath_safe) as Hpath_quorum.
        eapply cadence_fast_share_barrier_excludes_fallback_path_quorum;
          eauto.
      }
      {
        rewrite <- Hsource_entries.
        eapply cadence_safe_valid_fast_metablocks_agree; eauto.
        { eapply cadence_valid_mvba_input_without_fallback_is_fast; eauto. }
        congruence.
      }
    }
  Qed.

  (**
    The fixing meta-block already occurs in the prefix, either as a valid
    FastBlock sent by the protocol or as a certified MVBA callback at an honest
    node. Its occurrence alone does not imply fixation: the share threshold
    supplies the additional blocking-set argument in the theorem below.
  *)
  Definition cadence_fixing_metablock_observed
      (pre : list CadenceConcreteEventT) (s : SlotT) (mb : MetaBlockT) : Prop :=
    (cadence_valid_fast_metablock mb = true /\
      exists ev packet,
        In ev pre /\ In packet (event_sent_packets ev) /\
        tp_body packet = CMsgChorus (MMsgFastBlock s mb)) \/
    (exists v ev now cert,
      node_is_honest v = true /\ In ev pre /\
      @event_input CadenceConcreteTimedParamsT
        v (CInputMvbaDecision now s mb cert) ev /\
      cadence_valid_mvba_input mb = true /\
      valid_mvba_certificate mb cert = true).

  (**
    ** One entry vector for every continuation

    At any prefix containing a reconstruction threshold of justified share
    releases, there is an already-observed meta-block whose entries constrain
    every commit quorum in every admissible continuation. The existential
    witness is chosen BEFORE the continuation, so an adversary cannot select
    between different certified vectors by choosing its later actions.

    The prefix need not contain any finalization or commit quorum. Byzantine
    validators contribute their own shares without having to vote. The fault
    bound and the third-party safety environment are the existing ones; no
    timing, delivery, or protocol-progress premise is added.

    [cadence_share_reconstruction_threshold] counts protocol-origin releases;
    it does not define all information an arbitrary cryptographic adversary
    knows. The theorem therefore establishes fixation at that boundary, not
    computational secrecy before it.
  *)
  Theorem cadence_threshold_prefix_fixes_entries
      (pre : list CadenceConcreteEventT) (net0 : CadenceConcreteNetworkT)
      (s : SlotT) (releases : list ShareReleaseT) :
    initialized_timed_execution pre net0 ->
    (forall byz : list Validator,
      List.NoDup byz ->
      (forall v : Validator, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    cadence_share_reconstruction_threshold pre s releases ->
    exists mb : MetaBlockT,
      metablock_slot mb = s /\
      cadence_fixing_metablock_observed pre s mb /\
      forall (suffix : list CadenceConcreteEventT)
             (net : CadenceConcreteNetworkT),
        initialized_timed_execution (pre ++ suffix) net ->
        CadenceSafetyEnvironment registered_signer (pre ++ suffix) net ->
        forall (entries : list EntryT) (authentication : list (Validator * Sig)),
          cadence_commit_authentication_quorum
            validator_private_key sign byzantine_handlers
            (pre ++ suffix) (tn_time net) s entries authentication ->
          entries = metablock_entries mb.
  Proof.
    intros Hpre Hbound Hthreshold.
    destruct (cadence_share_reconstruction_threshold_causal
      Hpre Hbound Hthreshold) as
      [[release [Hrelease Hcausal]] |
        [owners [Hnodup [Howners [Hsize Hfast]]]]].
    {
      pose proof (proj2 (proj2 Hthreshold)) as Hvalid_releases.
      apply Forall_forall with (x:=release) in Hvalid_releases;
        [|exact Hrelease].
      destruct release as [owner | ev packet vote | ev packet vote];
        try contradiction.
      destruct Hvalid_releases as
        [_ [Hhonest [Hev [Hpacket [Hbody [Hslot Hshare]]]]]].
      destruct Hcausal as [decision [now [slot [mb [cert
        [Horder [Hinput [Hvalid [Hcert [Hmbslot
          [Hvoter [Hvoteslot [Hentries Hcanonical]]]]]]]]]]]]].
      assert (Hdecision : In decision pre).
      { eapply cadence_event_at_or_before_cause_in; eauto. }
      assert (Hslots : slot = s) by congruence.
      rewrite Hslots in Hinput, Hmbslot.
      exists mb.
      split; [exact Hmbslot |].
      split.
      {
        right.
        exists (tp_sender packet), decision, now, cert.
        repeat split; assumption.
      }
      intros suffix net Hexec Henv entries authentication Hquorum.
      assert (Hdecision_full : In decision (pre ++ suffix)).
      { apply in_or_app; auto. }
      eapply cadence_commit_quorum_agrees_with_certified_mvba
        with (target:=tp_sender packet) (target_ev:=decision)
          (target_now:=now) (cert:=cert).
      { exact Hexec. }
      { exact (cadence_public_validator_keys_registered Henv). }
      { exact (cadence_public_signature_binding Henv). }
      { exact (cadence_public_byzantine_bound Henv). }
      { exact (cadence_public_mvba_external_validity Henv). }
      { exact (cadence_public_mvba_agreement Henv). }
      { exact (cadence_hiding_callback_authentication Hexec Henv). }
      { exact (cadence_hiding_trace_authentication Hexec Henv). }
      { exact Hquorum. }
      { exact Hcert. }
      { exact Hmbslot. }
      {
        eapply cadence_hiding_callback_authentication;
          eauto.
      }
      { exact Hhonest. }
      { exact Hdecision_full. }
      { exact Hinput. }
    }
    {
      destruct owners as [|owner owners].
      {
        unfold mcp_fallback_qc_size in Hsize.
        simpl in Hsize. lia.
      }
      destruct (Hfast owner (or_introl eq_refl)) as
        [Hhonest [release [Hrelease [Howner [Hvalid_release Hcausal]]]]].
      destruct release as [v | ev packet vote | ev packet vote];
        try contradiction.
      destruct Hvalid_release as
        [_ [Hpacket_honest [Hev [Hpacket [Hbody [Hslot Hshare]]]]]].
      destruct Hcausal as [mb [fast_packet
        [Hvalid [Hmbslot [Hentries [Hvoter
          [Hfast_packet [Hfast_body Hcanonical]]]]]]]].
      exists mb.
      split; [congruence |].
      split.
      {
        left. split; [exact Hvalid |].
        exists ev, fast_packet.
        repeat split; try assumption.
        rewrite <- Hslot. exact Hfast_body.
      }
      intros suffix net Hexec Henv entries authentication Hquorum.
      assert (Hincl : incl pre (pre ++ suffix)).
      { intros event H. apply in_or_app; auto. }
      assert (Hlifted : forall v, In v (owner :: owners) ->
        node_is_honest v = true /\
        exists release, In release releases /\
          cadence_share_release_owner release = v /\
          cadence_share_release_valid (pre ++ suffix) s release /\
          cadence_fast_share_release_causal (pre ++ suffix) release).
      {
        intros v Hv.
        destruct (Hfast v Hv) as [Hh [r [Hr [Ho [Hvld Hc]]]]].
        split; [exact Hh |].
        exists r. split; [exact Hr |]. split; [exact Ho |]. split.
        { eapply cadence_share_release_valid_incl; eauto. }
        destruct r; exact Hc.
      }
      assert (Hmbsafe :
        @MetaBlock_R Validator Root Sig Sig
          (cadence_safe_signature_relation
            (cadence_concrete_signature_safe
              (pre ++ suffix) (tn_time net))) mb mb).
      {
        pose proof (cadence_hiding_trace_authentication Hexec Henv) as Htrace.
        pose proof (proj1 Htrace ev (Hincl ev Hev)
          fast_packet Hfast_packet) as Hmessage.
        rewrite Hfast_body in Hmessage.
        eapply cadence_fast_block_message_safe; exact Hmessage.
      }
      eapply cadence_fast_barrier_fixes_commit_entries;
        eauto; congruence.
    }
  Qed.


  (**
    ** Honest outputs cannot be selected after the threshold

    The same prefix meta-block fixes the whole finalization output, including
    the recovered proposals, in every continuation. This uses the existing
    recovery implementation's agreement and slot-correctness laws;
    it assumes neither that a future finalization occurs nor that a future
    finalization has any particular value. Continuations still satisfy the
    stated cryptographic and MVBA safety contracts.

    Consequently two continuations of the same threshold prefix cannot yield
    different honest finalization vectors for this slot, even when neither
    continuation had been chosen when the shares were released. This does not
    prohibit sending arbitrary later messages, and it does not establish
    cryptographic independence of proposals already in the fixed vector.
  *)
  Theorem cadence_threshold_prefix_fixes_finalizations
      (pre : list CadenceConcreteEventT) (net0 : CadenceConcreteNetworkT)
      (s : SlotT) (releases : list ShareReleaseT) :
    initialized_timed_execution pre net0 ->
    (forall byz : list Validator,
      List.NoDup byz ->
      (forall v : Validator, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    cadence_share_reconstruction_threshold pre s releases ->
    exists (mb : MetaBlockT) (fixed : @ProposalVector Validator Payload),
      metablock_slot mb = s /\
      cadence_fixing_metablock_observed pre s mb /\
      forall (suffix : list CadenceConcreteEventT)
             (net : CadenceConcreteNetworkT),
        initialized_timed_execution (pre ++ suffix) net ->
        CadenceSafetyEnvironment registered_signer (pre ++ suffix) net ->
        forall (v : Validator) (ev : CadenceConcreteEventT)
               (pv : @ProposalVector Validator Payload),
          node_is_honest v = true ->
          In ev (pre ++ suffix) ->
          cadence_chorus_event_outputs v (MOutputFinalized pv) ev ->
          pv_slot pv = s ->
          pv = fixed /\
          cadence_recovered recover_proposals s (metablock_entries mb) pv.
  Proof.
    intros Hpre Hbound Hthreshold.
    destruct (cadence_threshold_prefix_fixes_entries Hpre Hbound Hthreshold)
      as [mb [Hslot [Hobserved Hfixed]]].
    assert (Hrecovered :
      forall suffix net,
        initialized_timed_execution (pre ++ suffix) net ->
        CadenceSafetyEnvironment registered_signer (pre ++ suffix) net ->
        forall v ev pv,
          node_is_honest v = true ->
          In ev (pre ++ suffix) ->
          cadence_chorus_event_outputs v (MOutputFinalized pv) ev ->
          pv_slot pv = s ->
          cadence_recovered recover_proposals s (metablock_entries mb) pv).
    { intros suffix net Hexec Henv v ev pv Hhonest Hev Houtput Hpvslot.
      pose proof (cadence_hiding_trace_authentication Hexec Henv) as Htrace.
      destruct (cadence_initialized_finalization_authentication_source
        ev v pv Hexec Htrace Hhonest Hev Houtput)
        as [slot [entries [authentication [Hpv Hquorum]]]].
      assert (Hslots : slot = s).
      { destruct Hpv as [chunks [shares Hresult]].
        pose proof (cadence_safety_recover_proposals_slot Henv
          slot entries chunks shares Hresult). congruence. }
      subst slot.
      rewrite (Hfixed suffix net Hexec Henv entries authentication Hquorum) in Hpv.
      exact Hpv. }
    destruct (classic (exists fixed,
      cadence_recovered recover_proposals s (metablock_entries mb) fixed))
      as [[fixed Hfixed_recovery]|Hnever].
    { exists mb, fixed. split; [exact Hslot|]. split; [exact Hobserved|].
      intros suffix net Hexec Henv v ev pv Hhonest Hev Houtput Hpvslot.
      pose proof (Hrecovered suffix net Hexec Henv v ev pv
        Hhonest Hev Houtput Hpvslot) as Hpv.
      split; [|exact Hpv].
      destruct Hpv as [chunks [shares Hresult]].
      destruct Hfixed_recovery as [chunks' [shares' Hresult']].
      eapply (cadence_safety_recover_proposals_agree Henv); eassumption. }
    { exists mb, {| pv_slot := s; pv_entries := [] |}.
      split; [exact Hslot|]. split; [exact Hobserved|].
      intros suffix net Hexec Henv v ev pv Hhonest Hev Houtput Hpvslot.
      exfalso. apply Hnever. exists pv.
      eapply Hrecovered; eassumption. }
  Qed.

End CadenceHiding.

(**
  ** Assumption audit

  The following output was checked with fully qualified printing. The safety
  environment and Byzantine bound are universally quantified premises of the
  theorems, not global axioms; they are not listed by [Print Assumptions].
  The inherited equality axiom below is used by the dependent protocol proofs.

<<
Set Printing Fully Qualified.
Print Assumptions cadence_threshold_prefix_fixes_entries.
Axioms:
Stdlib.Logic.Eqdep.Eq_rect_eq.eq_rect_eq :
  forall (U : Type) (p : U) (Q : U -> Type) (x : Q p) (h : p = p),
    x = Corelib.Init.Logic.eq_rect p Q x p h

Print Assumptions cadence_threshold_prefix_fixes_finalizations.
Axioms:
Stdlib.Logic.Eqdep.Eq_rect_eq.eq_rect_eq :
  forall (U : Type) (p : U) (Q : U -> Type) (x : Q p) (h : p = p),
    x = Corelib.Init.Logic.eq_rect p Q x p h
>>
*)
