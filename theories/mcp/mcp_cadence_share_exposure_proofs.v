(**
  * From Adversarial Share Exposure To Entry Fixation

  The observer sees every raw share field in every emitted packet, including
  forwarded certificates, recovery bundles, and malformed messages. Byzantine
  nodes also possess every corrupted validator's share for every slot. Their
  handlers are polymorphic in the share type and retain arbitrary received
  shares in persistent memory. The memory compiler does not expose its codec
  to those handlers.

  This file proves the missing exposure invariant from the executable honest
  handlers and relational parametricity, then connects a reconstruction
  threshold in that observer view to the previously proved entry fixation.
  [cadence_before_fixation_share_bound] is the direct numerical result:
  before fixation, fewer than [mcp_quorum_size validators] distinct canonical
  shares are derivable. [cadence_derived_threshold_fixes_finalizations] chooses
  one vector that constrains every admissible continuation. The threshold is
  [2f+1] for [3f+1] validators in this causal-share variant, not [f+1].
  It does not claim a computational secrecy reduction for threshold encryption.
  Most names in these HTML files are hyperlinks to their definitions.
*)
From Stdlib Require Import Arith Bool Classical List Lia.
From stdpp Require Import base decidable countable.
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
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Require Import monad.proofs.consensus.mcp.mcp_share_support.
Require Import monad.proofs.consensus.mcp.mcp_cadence_share_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_cadence_hiding_proofs.

Import ListNotations.
Set Implicit Arguments.
Set Default Goal Selector "!".

Section CadenceShareExposure.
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

  Context `{!Countable Share}.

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
  Variable share_handlers :
    @CadenceShareByzantineHandlers
      Validator Payload Root Chunk MerkleProof MvbaCert.
  Hypothesis share_handlers_parametric :
    CadenceShareHandlerRelParametricity share_handlers.
  Variable public_share_read : nat -> list Share -> nat.

  Let share_ops : @CadenceShareOps Validator Share := {|
    cadence_corrupt_shares := fun s =>
      List.map (fun v => decrypt_share v s)
        (List.filter (fun v => negb (node_is_honest v)) validators);
    cadence_share_equal := fun a b => bool_decide (a = b);
    cadence_share_read := public_share_read;
  |}.
  Let byzantine_handlers := cadence_compile_share_handlers share_handlers share_ops.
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


  Let CadenceConcreteNodeStateT : Type :=
    @CadenceNodeState Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCertT CadenceByzantineDataT.

  Local Lemma raw_shares_known_iff (P : Share -> Prop) (msg : CadenceMessageT) :
    Forall P (cadence_message_shares msg) <->
      cadence_share_message_known P msg.
  Proof.
    destruct msg as [msg|].
    2: { simpl. split; intros; constructor. }
    destruct msg; cbn [cadence_message_shares mcp_message_shares
      cadence_share_message_known cadence_share_mcp_message_known].
    all: try (split; intros; constructor).
    all: try (rewrite Forall_cons_iff, Forall_nil_iff; tauto).
    all: try apply Forall_map.
    {
      destruct recovery_certificate; cbn [retained_certificate_shares
        cadence_share_retained_known]; apply Forall_map.
    }
    destruct replay_message; cbn [buffered_message_shares cadence_share_buffered_known].
    all: try (split; intros; constructor).
    all: rewrite Forall_cons_iff, Forall_nil_iff; tauto.
  Qed.

  Definition cadence_justified_share
      (tr : list CadenceConcreteEventT) (share : Share) : Prop :=
    exists (s : SlotT) (release : ShareReleaseT),
      cadence_share_release_valid tr s release /\
      share = decrypt_share (cadence_share_release_owner release) s.

  Local Lemma corrupt_share_justified tr v s :
    In v validators -> node_is_honest v = false ->
    cadence_justified_share tr (decrypt_share v s).
  Proof.
    intros Hin Hbad. exists s, (ltac:(constructor 1; exact v) : ShareReleaseT).
    split; [split; assumption|reflexivity].
  Qed.

  Local Lemma corrupt_oracle_justified tr s :
    Forall (cadence_justified_share tr) (cadence_corrupt_shares share_ops s).
  Proof.
    apply Forall_forall. intros share Hin.
    apply in_map_iff in Hin as [v [<- Hin]].
    apply filter_In in Hin as [Hin Hbad].
    apply negb_true_iff in Hbad.
    apply corrupt_share_justified; assumption.
  Qed.

  Local Lemma honest_direct_shares_justified
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT) (packet : CadenceConcretePacketT) :
    initialized_timed_execution tr net ->
    In ev tr -> In packet (event_sent_packets ev) ->
    node_is_honest (tp_sender packet) = true ->
    match tp_body packet with
    | CMsgChorus msg => Forall (cadence_justified_share tr) (direct_message_shares msg)
    | CMsgAcs _ => True
    end.
  Proof.
    intros Hexec Hev Hpacket Hhonest.
    destruct (tp_body packet) as [msg|] eqn:Hbody; [|exact I].
    destruct msg; cbn [direct_message_shares]; try solve [constructor].
    {
      constructor; [|constructor].
      destruct (cadence_initialized_honest_fast_share_release_causal
        validator_private_key sign byzantine_handlers ev packet Hexec Hhonest Hev Hpacket Hbody)
        as [mb [fast_packet [Hvalid [Hslot [Hentries [Hvoter [_ [_ Hshare]]]]]]]].
      exists (commit_vote_slot commit_vote),
        (ltac:(constructor 2; [exact ev|exact packet|exact commit_vote]) : ShareReleaseT).
      split; [|exact Hshare].
      split; [apply validators_all|].
      repeat split; try assumption; try reflexivity.
      rewrite Hvoter. exact Hshare.
    }
    {
      constructor; [|constructor].
      destruct (cadence_initialized_honest_fallback_share_release_causal
        validator_private_key sign byzantine_handlers ev packet Hexec Hhonest Hev Hpacket Hbody)
        as [decision_ev [now [s [mb [cert
          [_ [_ [_ [_ [_ [Hvoter [Hslot [_ Hshare]]]]]]]]]]]]].
      exists s, (ltac:(constructor 3; [exact ev|exact packet|exact fallback_commit_vote]) : ShareReleaseT).
      split; [|exact Hshare].
      split; [apply validators_all|].
      repeat split; try assumption; try reflexivity.
      rewrite Hvoter. exact Hshare.
    }
  Qed.

  Section ExecutionSupport.
    Variable known : Share -> Prop.
    Hypothesis own_known : forall s, Forall known (cadence_corrupt_shares share_ops s).

    Local Definition node_share_support (v : Validator) (st : CadenceConcreteNodeStateT) : Prop :=
      match st with
      | CadenceHonestNodeState local =>
          node_is_honest v = true /\
          Forall known (local_state_shares (cls_chorus local))
      | CadenceByzantineNodeState local =>
          node_is_honest v = false /\
          cadence_share_state_known known (cadence_share_unpack local)
      end.

    Local Definition direct_share_support (v : Validator) (msg : CadenceMessageT) : Prop :=
      node_is_honest v = true ->
      match msg with
      | CMsgChorus msg => Forall known (direct_message_shares msg)
      | CMsgAcs _ => True
      end.

    Local Lemma node_net_support now me src msg st outputs st' sent :
      @net_handlers CadenceConcreteTimedParamsT now me src msg st = (outputs, st', sent) ->
      node_share_support me st ->
      Forall known (cadence_message_shares msg) ->
      Forall (fun item => direct_share_support me (snd item)) sent ->
      node_share_support me st' /\
      Forall (fun item => Forall known (cadence_message_shares (snd item))) sent.
    Proof.
      cbn [net_handlers timed_protocol_params CadenceConcreteTimedParamsT CadenceTimedParams
        CadenceTimedProtocolParams].
      destruct st as [local|local]; cbn [cadence_net_handler node_share_support].
      {
        destruct (cadence_honest_net_handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          as [[out1 local1] sent1] eqn:Hrun.
        intros Heq [Hhonest Hlocal] Hmsg Hdirect.
        inversion Heq; subst; clear Heq.
        assert (Hdir : forall dst msg0, In (dst, CMsgChorus msg0) sent ->
          Forall known (direct_message_shares msg0)).
        { intros dst msg0 Hin. rewrite Forall_forall in Hdirect.
          exact (Hdirect _ Hin Hhonest). }
        assert (Hsupport : Forall known (local_state_shares (cls_chorus local1)) /\
          Forall (fun item => Forall known (cadence_message_shares (snd item))) sent).
        { eapply cadence_honest_net_handler_shares;
            [exact validators_all|exact Hrun|exact Hlocal|exact Hmsg|exact Hdir]. }
        destruct Hsupport as [Hs Hsent].
        split; [split; assumption|exact Hsent].
      }
      destruct (cadence_concrete_byzantine_net_handler _ _ _ _ _)
        as [[out1 local1] sent1] eqn:Hrun.
      intros Heq [Hbad Hlocal] Hmsg _. inversion Heq; subst; clear Heq.
      assert (Hsupport : cadence_share_state_known known (cadence_share_unpack local1) /\
        Forall (fun item => cadence_share_message_known known (snd item)) sent).
      { eapply cadence_compiled_share_net_support; eauto.
        apply raw_shares_known_iff. exact Hmsg. }
      destruct Hsupport as [Hs Hsent]. split; [split; assumption|].
      apply Forall_forall. intros item Hin. apply raw_shares_known_iff.
      rewrite Forall_forall in Hsent. exact (Hsent item Hin).
    Qed.
    Local Lemma node_input_support me inp st outputs st' sent :
      @input_handlers CadenceConcreteTimedParamsT me inp st = (outputs, st', sent) ->
      node_share_support me st ->
      Forall (fun item => direct_share_support me (snd item)) sent ->
      node_share_support me st' /\
      Forall (fun item => Forall known (cadence_message_shares (snd item))) sent.
    Proof.
      cbn [input_handlers timed_protocol_params CadenceConcreteTimedParamsT
        CadenceTimedParams CadenceTimedProtocolParams].
      destruct st as [local|local]; cbn [cadence_input_handler node_share_support].
      {
        destruct (cadence_honest_input_handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          as [[out1 local1] sent1] eqn:Hrun.
        intros Heq [Hhonest Hlocal] Hdirect.
        inversion Heq; subst; clear Heq.
        assert (Hdir : forall dst msg0, In (dst, CMsgChorus msg0) sent ->
          Forall known (direct_message_shares msg0)).
        { intros dst msg0 Hin. rewrite Forall_forall in Hdirect.
          exact (Hdirect _ Hin Hhonest). }
        assert (Hsupport : Forall known (local_state_shares (cls_chorus local1)) /\
          Forall (fun item => Forall known (cadence_message_shares (snd item))) sent).
        { eapply (cadence_honest_input_handler_shares validators
            decrypt_share recover_proposals fallback_decoded_root
            cadence_validator_sign_entry cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot cadence_validator_sign_commit_entries
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            valid_vote_message cadence_valid_mvba_input cadence_valid_commit_vote
            cadence_valid_fast_commit_certificate valid_fallback_vote valid_mvba_certificate
            cadence_try_fast_metablock cadence_try_fallback_metablock validators_all
            conductor_config acs_decision_delay);
            [exact Hrun|exact Hlocal|exact Hdir]. }
        destruct Hsupport as [Hs Hsent]. split; [split; assumption|exact Hsent].
      }
      destruct (cadence_concrete_byzantine_input_handler _ _ _)
        as [[out1 local1] sent1] eqn:Hrun.
      intros Heq [Hbad Hlocal] _. inversion Heq; subst; clear Heq.
      assert (Hsupport : cadence_share_state_known known (cadence_share_unpack local1) /\
        Forall (fun item => cadence_share_message_known known (snd item)) sent).
      { eapply cadence_compiled_share_input_support; eauto. }
      destruct Hsupport as [Hs Hsent]. split; [split; assumption|].
      apply Forall_forall. intros item Hin. apply raw_shares_known_iff.
      rewrite Forall_forall in Hsent. exact (Hsent item Hin).
    Qed.

    Local Lemma node_startup_support me st outputs st' sent commands :
      @startup_handler CadenceConcreteTimedParamsT me st = (outputs, st', sent, commands) ->
      node_share_support me st ->
      Forall (fun item => direct_share_support me (snd item)) sent ->
      node_share_support me st' /\
      Forall (fun item => Forall known (cadence_message_shares (snd item))) sent.
    Proof.
      cbn [startup_handler timed_protocol_params CadenceConcreteTimedParamsT
        CadenceTimedParams CadenceTimedProtocolParams].
      destruct st as [local|local]; cbn [cadence_startup_handler node_share_support].
      {
        destruct (cadence_honest_startup_handler _ _ _ _ _)
          as [[[out1 local1] sent1] commands1] eqn:Hrun.
        intros Heq [Hhonest Hlocal] _. inversion Heq; subst; clear Heq.
        assert (Hsupport : Forall known (local_state_shares (cls_chorus local1)) /\
          Forall (fun item => Forall known (cadence_message_shares (snd item))) sent).
        { eapply cadence_honest_startup_handler_shares; [exact Hrun|exact Hlocal]. }
        destruct Hsupport as [Hs Hsent]. split; [split; assumption|exact Hsent].
      }
      destruct (cadence_concrete_byzantine_startup_handler _ _)
        as [[[out1 local1] sent1] commands1] eqn:Hrun.
      intros Heq [Hbad Hlocal] _. inversion Heq; subst; clear Heq.
      assert (Hsupport : cadence_share_state_known known (cadence_share_unpack local1) /\
        Forall (fun item => cadence_share_message_known known (snd item)) sent).
      { eapply cadence_compiled_share_startup_support; eauto. }
      destruct Hsupport as [Hs Hsent]. split; [split; assumption|].
      apply Forall_forall. intros item Hin. apply raw_shares_known_iff.
      rewrite Forall_forall in Hsent. exact (Hsent item Hin).
    Qed.

    Local Lemma node_timer_support now me tm st outputs st' sent commands :
      @handle_timer CadenceConcreteTimedParamsT now me tm st = (outputs, st', sent, commands) ->
      node_share_support me st ->
      Forall (fun item => direct_share_support me (snd item)) sent ->
      node_share_support me st' /\
      Forall (fun item => Forall known (cadence_message_shares (snd item))) sent.
    Proof.
      cbn [handle_timer timed_protocol_params CadenceConcreteTimedParamsT
        CadenceTimedParams CadenceTimedProtocolParams].
      destruct st as [local|local]; cbn [cadence_timer_handler node_share_support].
      {
        destruct (cadence_honest_timer_handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          as [[[out1 local1] sent1] commands1] eqn:Hrun.
        intros Heq [Hhonest Hlocal] _. inversion Heq; subst; clear Heq.
        assert (Hsupport : Forall known (local_state_shares (cls_chorus local1)) /\
          Forall (fun item => Forall known (cadence_message_shares (snd item))) sent).
        { eapply (cadence_honest_timer_handler_shares validators phase_gap
            decrypt_share recover_proposals fallback_decoded_root
            cadence_validator_sign_entry cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot cadence_validator_sign_commit_entries
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            valid_vote_message cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_valid_commit_vote cadence_valid_fast_commit_certificate
            valid_fallback_vote cadence_try_fast_metablock cadence_try_fallback_metablock
            network_delta proposal_root proposal_chunk proposal_merkle_proof
            cadence_validator_sign_proposal_root clock_epsilon conductor_config acs_decision_delay);
            [exact Hrun|exact Hlocal]. }
        destruct Hsupport as [Hs Hsent]. split; [split; assumption|exact Hsent].
      }
      destruct (cadence_concrete_byzantine_timer_handler _ _ _ _)
        as [[[out1 local1] sent1] commands1] eqn:Hrun.
      intros Heq [Hbad Hlocal] _. inversion Heq; subst; clear Heq.
      assert (Hsupport : cadence_share_state_known known (cadence_share_unpack local1) /\
        Forall (fun item => cadence_share_message_known known (snd item)) sent).
      { eapply cadence_compiled_share_timer_support; eauto. }
      destruct Hsupport as [Hs Hsent]. split; [split; assumption|].
      apply Forall_forall. intros item Hin. apply raw_shares_known_iff.
      rewrite Forall_forall in Hsent. exact (Hsent item Hin).
    Qed.

    Local Lemma initial_share_support :
      @timed_state_support CadenceConcreteTimedParamsT node_share_support
        (fun msg => Forall known (cadence_message_shares msg)) timed_init_network.
    Proof.
      split; [|constructor].
      intro v. cbn [tn_state timed_init_network init_handlers timed_protocol_params
        CadenceConcreteTimedParamsT CadenceTimedParams CadenceTimedProtocolParams].
      unfold cadence_initial_node_state.
      destruct (node_is_honest v) eqn:Hhonest; split; try exact Hhonest.
      { constructor. }
      eapply cadence_compiled_share_initial_knowledge; eauto.
    Qed.

    Local Lemma initialized_share_support
        (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT) :
      initialized_timed_execution tr net ->
      Forall (fun ev : CadenceConcreteEventT => Forall (fun packet : CadenceConcretePacketT =>
        direct_share_support (tp_sender packet) (tp_body packet))
        (event_sent_packets ev)) tr ->
      (forall v, node_share_support v (tn_state net v)) /\
      Forall (fun ev : CadenceConcreteEventT => Forall (fun packet : CadenceConcretePacketT =>
        Forall known (cadence_message_shares (tp_body packet)))
        (event_sent_packets ev)) tr.
    Proof.
      intros Hexec Hrelease.
      assert (Hsupport :
        @timed_state_support CadenceConcreteTimedParamsT node_share_support
          (fun msg => Forall known (cadence_message_shares msg)) net /\
        Forall (fun ev : CadenceConcreteEventT => Forall (fun packet : CadenceConcretePacketT =>
          Forall known (cadence_message_shares (tp_body packet)))
          (event_sent_packets ev)) tr).
      {
        eapply (@timed_execution_support CadenceConcreteTimedParamsT
          node_share_support (fun msg => Forall known (cadence_message_shares msg))
          direct_share_support);
          [exact node_net_support|exact node_input_support
          |exact node_startup_support|exact node_timer_support
          |exact Hexec|exact initial_share_support|exact Hrelease].
      }
      destruct Hsupport as [[Hstates Hpackets] Htrace]. auto.
    Qed.
  End ExecutionSupport.

  (** This is an adversary view, not a release predicate. It includes every
      emitted packet (even one never delivered) and the actual decoded memory
      of each Byzantine node at the observation horizon. Honest private state
      is not exposed. Repetition and forwarding do not create new share values. *)
  Definition cadence_observer_share
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (share : Share) : Prop :=
    (exists v s, In v validators /\ node_is_honest v = false /\
      share = decrypt_share v s) \/
    (exists (ev : CadenceConcreteEventT) (packet : CadenceConcretePacketT),
      In ev tr /\ In packet (event_sent_packets ev) /\
      In share (cadence_message_shares (tp_body packet))) \/
    (exists (v : Validator) (state : CadenceByzantineDataT),
      node_is_honest v = false /\
      tn_state net v = CadenceByzantineNodeState state /\
      In share (snd (snd (snd (cadence_share_unpack state))))).

  (** End-to-end exposure invariant. Neither synchrony nor a no-leak trace
      assumption occurs in this statement. Handler parametricity is the
      abstraction theorem for the source code, and the honest cases are proved
      from their executable definitions. *)
  Theorem cadence_observer_share_has_release
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT) share :
    initialized_timed_execution tr net ->
    cadence_observer_share tr net share ->
    cadence_justified_share tr share.
  Proof.
    intros Hexec Havailable.
    assert (Hsupport :
      (forall v, node_share_support (cadence_justified_share tr) v (tn_state net v)) /\
      Forall (fun ev : CadenceConcreteEventT =>
        Forall (fun packet : CadenceConcretePacketT =>
          Forall (cadence_justified_share tr)
            (cadence_message_shares (tp_body packet)))
          (event_sent_packets ev)) tr).
    {
      eapply initialized_share_support.
      { apply corrupt_oracle_justified. }
      { exact Hexec. }
      apply Forall_forall. intros ev Hev. apply Forall_forall. intros packet Hpacket.
      unfold direct_share_support. intro Hhonest.
      eapply honest_direct_shares_justified; eauto.
    }
    destruct Hsupport as [Hstates Htrace].
    destruct Havailable as [[v [s [Hin [Hbad ->]]]]|
      [[ev [packet [Hev [Hpacket Hin]]]]|[v [state [Hbad [Hstate Hin]]]]]].
    { apply corrupt_share_justified; assumption. }
    {
      rewrite Forall_forall in Htrace. specialize (Htrace ev Hev).
      rewrite Forall_forall in Htrace. specialize (Htrace packet Hpacket).
      rewrite Forall_forall in Htrace. exact (Htrace share Hin).
    }
    specialize (Hstates v). rewrite Hstate in Hstates.
    destruct Hstates as [_ Hshares].
    unfold cadence_share_state_known in Hshares.
    rewrite Forall_forall in Hshares. exact (Hshares share Hin).
  Qed.

  (**
    Idealized primitive binding: a canonical share value identifies its
    validator and encryption slot. This prevents a share for one slot or
    validator being reused as another's canonical share. In a cryptographic
    implementation this boundary is supplied by the share representation and
    verification scheme, with the usual negligible-error qualification; it is
    not a property of Chorus or Conductor.
  *)
  Definition canonical_share_binding : Prop :=
    forall (v v' : Validator) (s s' : SlotT),
      decrypt_share v s = decrypt_share v' s' ->
      v = v' /\ s = s'.

  (** A reconstruction threshold in the actual observer view, counted by
      distinct registered validators rather than by packet copies. *)
  Definition cadence_observer_threshold
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (s : SlotT) : Prop :=
    exists owners : list Validator,
      List.NoDup owners /\
      incl owners validators /\
      mcp_quorum_size validators <= length owners /\
      Forall (fun v => cadence_observer_share tr net (decrypt_share v s)) owners.

  Local Lemma releases_for_owners tr s owners :
    Forall (fun v => exists release : ShareReleaseT,
      cadence_share_release_owner release = v /\
      cadence_share_release_valid tr s release) owners ->
    exists releases : list ShareReleaseT,
      List.map (fun release : ShareReleaseT => cadence_share_release_owner release) releases = owners /\
      Forall (cadence_share_release_valid tr s) releases.
  Proof.
    intro H. induction H as [|v rest [release [Howner Hvalid]] Hrest IH].
    { exists []; split; [reflexivity|constructor]. }
    destruct IH as [releases [Howners Hvalids]].
    exists (release :: releases). split.
    { simpl. rewrite Howner, Howners. reflexivity. }
    constructor; assumption.
  Qed.

  Theorem cadence_observer_threshold_has_release_threshold
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT) (s : SlotT) :
    canonical_share_binding ->
    initialized_timed_execution tr net ->
    cadence_observer_threshold tr net s ->
    exists releases : list ShareReleaseT,
      cadence_share_reconstruction_threshold tr s releases.
  Proof.
    intros Hbinding Hexec [owners [Hnodup [Hin [Hsize Hknown]]]].
    assert (Hreleases : Forall (fun v => exists release : ShareReleaseT,
      cadence_share_release_owner release = v /\
      cadence_share_release_valid tr s release) owners).
    {
      apply Forall_forall. intros v Hv.
      rewrite Forall_forall in Hknown.
      destruct (cadence_observer_share_has_release Hexec (Hknown v Hv))
        as [slot [release [Hvalid Heq]]].
      destruct (Hbinding _ _ _ _ Heq) as [Howner Hslot].
      subst slot. exists release; split; [symmetry; exact Howner|exact Hvalid].
    }
    destruct (releases_for_owners Hreleases) as [releases [Howners Hvalid]].
    exists releases. split.
    { rewrite <- Howners, map_length in Hsize. exact Hsize. }
    split.
    { rewrite <- Howners in Hnodup. exact Hnodup. }
    exact Hvalid.
  Qed.

  (**
    The reconstruction threshold cannot be reached in the adversary's actual
    view before the slot's entry vector is fixed. The existential meta-block is
    outside the quantification over continuations: obtaining the modeled share
    threshold cannot leave a choice of different finalizable entry vectors.
    Connecting plaintext knowledge to that threshold is the encryption
    primitive's separate secrecy obligation.

    The continuation contracts are the existing signature, DA, ACS, and MVBA
    safety contracts. No synchrony, timer reliability, zero-skew, or assumption
    that the protocol keeps its shares secret is used.
  *)
  Theorem cadence_observer_threshold_fixes_entries
      (pre : list CadenceConcreteEventT) (net0 : CadenceConcreteNetworkT)
      (s : SlotT) :
    canonical_share_binding ->
    initialized_timed_execution pre net0 ->
    (forall byz : list Validator,
      List.NoDup byz ->
      (forall v : Validator, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    cadence_observer_threshold pre net0 s ->
    exists mb : MetaBlockT,
      metablock_slot mb = s /\
      cadence_fixing_metablock_observed
        validator_private_key sign byzantine_handlers pre s mb /\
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
    intros Hbinding Hpre Hbound Hknown.
    destruct (cadence_observer_threshold_has_release_threshold Hbinding Hpre Hknown)
      as [releases Hthreshold].
    eapply cadence_threshold_prefix_fixes_entries; eauto.
  Qed.

  (** The same boundary fixes every future honest finalization output, not
      merely the path taken by fast or fallback consensus. *)
  Theorem cadence_observer_threshold_fixes_finalizations
      (pre : list CadenceConcreteEventT) (net0 : CadenceConcreteNetworkT)
      (s : SlotT) :
    canonical_share_binding ->
    initialized_timed_execution pre net0 ->
    (forall byz : list Validator,
      List.NoDup byz ->
      (forall v : Validator, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    cadence_observer_threshold pre net0 s ->
    exists (mb : MetaBlockT) (fixed : @ProposalVector Validator Payload),
      metablock_slot mb = s /\
      cadence_fixing_metablock_observed
        validator_private_key sign byzantine_handlers pre s mb /\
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
          mcp_cadence_safety_proofs.cadence_recovered
            recover_proposals s (metablock_entries mb) pv.
  Proof.
    intros Hbinding Hpre Hbound Hknown.
    destruct (cadence_observer_threshold_has_release_threshold Hbinding Hpre Hknown)
      as [releases Hthreshold].
    eapply cadence_threshold_prefix_fixes_finalizations; eauto.
  Qed.

  (**
    Public reconstruction may reveal additional shares after a threshold is
    already known. Count finite applications of that operation here, allowing
    every validator's canonical share for the reconstructed slot. This grants
    the observer more power than merely retaining and forwarding packets.
    The next theorem shows that this closure cannot manufacture the first
    threshold. It does not assume that interpolation is impossible. These are
    observer deductions at the observation horizon, not additional operations
    offered to Byzantine handlers by the source interface.
  *)
  Fixpoint cadence_derivable_share (depth : nat)
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (share : Share) : Prop :=
    match depth with
    | 0 => cadence_observer_share tr net share
    | S rest =>
        cadence_observer_share tr net share \/
        exists (s : SlotT) (v : Validator) (owners : list Validator),
          share = decrypt_share v s /\
          List.NoDup owners /\
          incl owners validators /\
          mcp_quorum_size validators <= length owners /\
          Forall (fun owner => cadence_derivable_share rest tr net
            (decrypt_share owner s)) owners
    end.

  Local Lemma derivable_canonical_share_inverse depth tr net :
    canonical_share_binding ->
    forall v s, cadence_derivable_share depth tr net (decrypt_share v s) ->
      cadence_observer_share tr net (decrypt_share v s) \/
      cadence_observer_threshold tr net s.
  Proof.
    intro Hbinding. induction depth as [|depth IH]; intros v s Hknown.
    { left; exact Hknown. }
    destruct Hknown as [Hknown|[slot [owner [owners
      [Heq [Hnodup [Hin [Hsize Hshares]]]]]]]].
    { left; exact Hknown. }
    destruct (Hbinding _ _ _ _ Heq) as [_ Hslot]. subst slot. right.
    destruct (classic (cadence_observer_threshold tr net s)) as [Hthreshold|Hnot].
    { exact Hthreshold. }
    exists owners. repeat split; try assumption.
    apply Forall_forall. intros u Hu.
    rewrite Forall_forall in Hshares.
    destruct (IH u s (Hshares u Hu)); tauto.
  Qed.

  Theorem cadence_derived_threshold_is_observed
      depth (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT) s owners :
    canonical_share_binding ->
    List.NoDup owners ->
    incl owners validators ->
    mcp_quorum_size validators <= length owners ->
    Forall (fun owner =>
      cadence_derivable_share depth tr net (decrypt_share owner s)) owners ->
    cadence_observer_threshold tr net s.
  Proof.
    intros Hbinding Hnodup Hin Hsize Hshares.
    destruct (classic (cadence_observer_threshold tr net s)) as [Hthreshold|Hnot].
    { exact Hthreshold. }
    exists owners. repeat split; try assumption.
    apply Forall_forall. intros u Hu.
    rewrite Forall_forall in Hshares.
    destruct (derivable_canonical_share_inverse depth tr net Hbinding u s
      (Hshares u Hu)); tauto.
  Qed.

  (** Even after closing the observer's view under threshold reconstruction,
      enough distinct shares imply the same prefix-fixed entry vector. *)
  Corollary cadence_derived_threshold_fixes_finalizations
      depth (pre : list CadenceConcreteEventT) (net0 : CadenceConcreteNetworkT)
      (s : SlotT) (owners : list Validator) :
    canonical_share_binding ->
    initialized_timed_execution pre net0 ->
    (forall byz : list Validator,
      List.NoDup byz ->
      (forall v : Validator, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    List.NoDup owners ->
    incl owners validators ->
    mcp_quorum_size validators <= length owners ->
    Forall (fun v => cadence_derivable_share depth pre net0 (decrypt_share v s)) owners ->
    exists (mb : MetaBlockT) (fixed : @ProposalVector Validator Payload),
      metablock_slot mb = s /\
      cadence_fixing_metablock_observed
        validator_private_key sign byzantine_handlers pre s mb /\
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
          mcp_cadence_safety_proofs.cadence_recovered
            recover_proposals s (metablock_entries mb) pv.
  Proof.
    intros Hbinding Hpre Hbound Hnodup Hin Hsize Hshares.
    eapply cadence_observer_threshold_fixes_finalizations; try eassumption.
    eapply cadence_derived_threshold_is_observed; eauto.
  Qed.

  (** Fixation means one entry vector constrains all certified commits across
      every admissible continuation of this prefix. The vector is chosen
      before the continuation, not separately for each future execution.
      This is not a progress property: without an admissible future commit,
      the universal constraint is vacuous. Liveness is proved separately. *)
  Definition cadence_prefix_entry_fixation
      (pre : list CadenceConcreteEventT) (s : SlotT) : Prop :=
    exists fixed : list EntryT,
      forall (suffix : list CadenceConcreteEventT)
             (net : CadenceConcreteNetworkT),
        initialized_timed_execution (pre ++ suffix) net ->
        CadenceSafetyEnvironment registered_signer (pre ++ suffix) net ->
        forall (entries : list EntryT) (authentication : list (Validator * Sig)),
          cadence_commit_authentication_quorum
            validator_private_key sign byzantine_handlers
            (pre ++ suffix) (tn_time net) s entries authentication ->
          entries = fixed.

  (** Before the entry vector is fixed, the adversary has strictly fewer
      than the reconstruction threshold of distinct slot shares. This counts
      raw packet exposure, colluding nodes' memory and own shares, and finite
      applications of threshold reconstruction. No synchrony, timer, or
      share-secrecy premise is needed. Fixation uses the existing safety
      contracts to specify which continuations are admissible. *)
  Corollary cadence_before_fixation_share_bound
      depth (pre : list CadenceConcreteEventT) (net0 : CadenceConcreteNetworkT)
      (s : SlotT) (owners : list Validator) :
    canonical_share_binding ->
    initialized_timed_execution pre net0 ->
    (forall byz : list Validator,
      List.NoDup byz ->
      (forall v : Validator, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    ~ cadence_prefix_entry_fixation pre s ->
    List.NoDup owners ->
    incl owners validators ->
    Forall (fun v => cadence_derivable_share depth pre net0
      (decrypt_share v s)) owners ->
    length owners < mcp_quorum_size validators.
  Proof.
    intros Hbinding Hpre Hbound Hnot Hnodup Hin Hshares.
    destruct (Nat.lt_ge_cases (length owners) (mcp_quorum_size validators))
      as [Hlt|Hsize]; [exact Hlt|].
    exfalso.
    assert (Hthreshold : cadence_observer_threshold pre net0 s).
    { eapply cadence_derived_threshold_is_observed; eauto. }
    destruct (cadence_observer_threshold_fixes_entries
      Hbinding Hpre Hbound Hthreshold) as [mb [_ [_ Hfixed]]].
    apply Hnot. exists (metablock_entries mb). exact Hfixed.
  Qed.

End CadenceShareExposure.

(* begin hide *)
Set Printing Fully Qualified.
Print Assumptions cadence_observer_share_has_release.
Print Assumptions cadence_derived_threshold_fixes_finalizations.
Print Assumptions cadence_before_fixation_share_bound.
Unset Printing Fully Qualified.
(* end hide *)

(* Assumption audit, with Set Printing Fully Qualified:

   Print Assumptions cadence_observer_share_has_release.
   Closed under the global context

   Print Assumptions cadence_derived_threshold_fixes_finalizations.
   Print Assumptions cadence_before_fixation_share_bound.
   Both print:
   Axioms:
   Stdlib.Logic.Eqdep.Eq_rect_eq.eq_rect_eq :
     forall (U : Type) (p : U) (Q : U -> Type) (x : Q p) (h : p = p),
       x = Corelib.Init.Logic.eq_rect p Q x p h
   Stdlib.Logic.Classical_Prop.classic : forall P : Prop, P \/ ~ P

   Section premises remain universally quantified theorem arguments; Print
   Assumptions does not list those arguments. In particular, source-handler
   relational parametricity and canonical_share_binding are explicit premises,
   not proved cryptographic facts. No protocol no-leak invariant is assumed.
*)
