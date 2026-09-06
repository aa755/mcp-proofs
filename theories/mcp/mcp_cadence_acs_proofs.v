(**
  Local proofs for the executable ACS component used by Cadence.

  The Cadence product protocol contains a small executable ACS layer rather
  than an abstract "ACS decided" callback.  This file proves initial facts
  about that layer:

  - a fresh ACS proposal broadcasts the owner's init and echo messages;
  - an ACS decision output contains exactly the local delivered set;
  - decision outputs are preserved when the Cadence timer feeds ACS decisions
    into the Conductor.

  These are not yet the full ACS agreement/liveness theorem.  They are the
  local executable facts that later composed Cadence proofs can use instead of
  assuming that ACS callbacks appear by magic.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_theorem_statements.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpCadenceAcsProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.
  Context `{!EqDecision FastCommitCert}.
  Context `{!EqDecision MvbaCert}.
  Context `{!EqDecision CadenceByzantineData}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Share Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let CadenceAcsStateT : Type := @CadenceAcsState Validator.
  Let CadenceAcsInstanceStateT : Type := @CadenceAcsInstanceState Validator.
  Let CadenceAcsOutputT : Type := @CadenceAcsOutput Validator.
  Let CadenceAcsMessageT : Type := @CadenceAcsMessage Validator.
  Let AcsConductorConfigT : Type := @AcsConductorConfig Validator.
  Let AcsConductorStateT : Type := @AcsConductorState Validator.
  Let AcsConductorOutputT : Type := @AcsConductorOutput Validator.
  Let CadenceOutputT : Type :=
    @CadenceOutput Validator Payload Root Sig.
  Let CadenceTimerT : Type := @CadenceTimer Validator.
  Let CadenceLocalStateT : Type :=
    @CadenceLocalState
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let CadenceNodeStateT : Type :=
    @CadenceNodeState
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      CadenceByzantineData.
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let CadenceRoutingStateT : Type :=
    @CadenceRoutingState
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.

  Variable validators : list Validator.
  Hypothesis validators_all : forall v : Validator, In v validators.
  Hypothesis validators_nodup : List.NoDup validators.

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
    option (ProposalVector Validator Payload).
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator ->
    list VoteMessageT -> list ChunkMessageT -> option (Root * Sig).

  Variable sign_proposal_root : Validator -> SlotT -> Root -> Sig.
  Variable sign_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.
  Variable sign_commit_entries : Validator -> SlotT -> list EntryT -> Sig.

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

  Variable conductor_config : AcsConductorConfigT.
  Variable acs_decision_delay : LocalTime.
  Variable node_is_honest : Validator -> bool.
  Variable cadence_byzantine_init :
    Validator -> CadenceByzantineData.
  Variable cadence_byzantine_net_handler :
    LocalTime -> Validator -> Validator -> CadenceMessageT ->
    CadenceByzantineData ->
    list CadenceOutputT * CadenceByzantineData *
      list (Validator * CadenceMessageT).
  Variable cadence_byzantine_input_handler :
    Validator -> @CadenceInput Validator Payload Root Sig MvbaCert ->
    CadenceByzantineData ->
    list CadenceOutputT * CadenceByzantineData *
      list (Validator * CadenceMessageT).
  Variable cadence_byzantine_startup_handler :
    Validator -> CadenceByzantineData ->
    list CadenceOutputT * CadenceByzantineData *
      list (Validator * CadenceMessageT) *
      list (timer_command CadenceTimerT).
  Variable cadence_byzantine_timer_handler :
    LocalTime -> Validator -> CadenceTimerT -> CadenceByzantineData ->
    list CadenceOutputT * CadenceByzantineData *
      list (Validator * CadenceMessageT) *
      list (timer_command CadenceTimerT).
  Variable local_clock : Validator -> GlobalTime -> LocalTime.

  Let CadenceTimedParamsT : TimedParams :=
    CadenceTimedParams
      (validators:=validators)
      validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_byzantine_init cadence_byzantine_net_handler
      cadence_byzantine_input_handler cadence_byzantine_startup_handler
      cadence_byzantine_timer_handler local_clock.
  Let CadenceEventT : Type := @timed_event CadenceTimedParamsT.
  Let CadenceNetworkT : Type := @timed_network CadenceTimedParamsT.

  Lemma cadence_acs_lookup_put_instance_same
      (window : nat)
      (instance : CadenceAcsInstanceStateT)
      (st : CadenceAcsStateT) :
    cadence_acs_lookup_instance
      window (cas_instances (cadence_acs_put_instance window instance st)) =
    instance.
  Proof.
    simpl.
    case_bool_decide.
    {
      reflexivity.
    }
    {
      contradiction.
    }
  Qed.

  Lemma cadence_acs_send_ready_preserves_own_estimate
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_send_ready validators me window origin first_slot instance =
      (instance', sent) ->
    cais_own_estimate instance' = cais_own_estimate instance.
  Proof.
    intros Hsend.
    unfold cadence_acs_send_ready in Hsend.
    destruct (cadence_acs_member_validator origin (cais_sent_readies instance)).
    {
      inversion Hsend; subst; clear Hsend.
      reflexivity.
    }
    {
      inversion Hsend; subst; clear Hsend.
      reflexivity.
    }
  Qed.

  Lemma cadence_acs_send_ready_output_pre_not_sent
      (me dst : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_send_ready validators me window origin first_slot instance =
      (instance', sent) ->
    In (dst, CAcsMsgReady window origin first_slot me) sent ->
    cadence_acs_member_validator origin (cais_sent_readies instance) = false.
  Proof.
    intros Hsend Hin.
    unfold cadence_acs_send_ready in Hsend.
    destruct
      (cadence_acs_member_validator origin (cais_sent_readies instance))
      eqn:Hsent.
    {
      inversion Hsend; subst; clear Hsend.
      contradiction.
    }
    {
      reflexivity.
    }
  Qed.

  Lemma cadence_acs_send_ready_output_post_sent
      (me dst : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_send_ready validators me window origin first_slot instance =
      (instance', sent) ->
    In (dst, CAcsMsgReady window origin first_slot me) sent ->
    cadence_acs_member_validator origin (cais_sent_readies instance') = true.
  Proof.
    intros Hsend Hin.
    unfold cadence_acs_send_ready in Hsend.
    destruct
      (cadence_acs_member_validator origin (cais_sent_readies instance))
      eqn:Hsent.
    {
      inversion Hsend; subst; clear Hsend.
      contradiction.
    }
    {
      inversion Hsend; subst; clear Hsend.
      simpl.
      rewrite bool_decide_true by reflexivity.
      reflexivity.
    }
  Qed.

  Lemma cadence_acs_send_ready_no_output_if_sent
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_member_validator origin (cais_sent_readies instance) = true ->
    cadence_acs_send_ready validators me window origin first_slot instance =
      (instance', sent) ->
    instance' = instance /\ sent = [].
  Proof.
    intros Halready Hsend.
    unfold cadence_acs_send_ready in Hsend.
    rewrite Halready in Hsend.
    inversion Hsend; subst; clear Hsend.
    split; reflexivity.
  Qed.

  Lemma cadence_acs_mark_proposed_own_estimate
      (first_slot : nat) (instance : CadenceAcsInstanceStateT) :
    cais_own_estimate (cadence_acs_mark_proposed first_slot instance) =
    Some first_slot.
  Proof.
    reflexivity.
  Qed.

  Lemma cadence_acs_mark_echo_sent_preserves_own_estimate
      (origin : Validator) (instance : CadenceAcsInstanceStateT) :
    cais_own_estimate (cadence_acs_mark_echo_sent origin instance) =
    cais_own_estimate instance.
  Proof.
    unfold cadence_acs_mark_echo_sent.
    destruct (cadence_acs_member_validator origin (cais_sent_echoes instance));
      reflexivity.
  Qed.

  Lemma cadence_acs_record_echo_preserves_own_estimate
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (instance : CadenceAcsInstanceStateT) :
    cais_own_estimate
      (cadence_acs_record_echo origin first_slot sender instance) =
    cais_own_estimate instance.
  Proof.
    reflexivity.
  Qed.

  Lemma cadence_acs_mark_delivered_preserves_own_estimate
      (origin : Validator) (first_slot : nat)
      (instance : CadenceAcsInstanceStateT) :
    cais_own_estimate
      (cadence_acs_mark_delivered origin first_slot instance) =
    cais_own_estimate instance.
  Proof.
    unfold cadence_acs_mark_delivered.
    destruct (cadence_acs_delivered_origin origin (cais_delivered instance));
      reflexivity.
  Qed.

  Lemma cadence_acs_apply_thresholds_preserves_own_estimate
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_apply_thresholds
      validators me window origin first_slot instance =
      (instance', sent) ->
    cais_own_estimate instance' = cais_own_estimate instance.
  Proof.
    intros Happly.
    assert
      (Hvalue :
        cais_own_estimate
          (fst
             (cadence_acs_apply_thresholds
                validators me window origin first_slot instance)) =
        cais_own_estimate instance).
    {
      unfold cadence_acs_apply_thresholds.
      destruct
        (bool_decide
           (cadence_quorum_size validators <=
            cadence_acs_observation_count
              origin first_slot (cais_echoes instance))).
      {
        destruct
          (cadence_acs_send_ready
             validators me window origin first_slot instance)
          as [instance1 sent_from_echo] eqn:Hfirst.
        assert
          (Hown1 :
            cais_own_estimate instance1 = cais_own_estimate instance).
        {
          eapply cadence_acs_send_ready_preserves_own_estimate.
          exact Hfirst.
        }
        simpl.
        destruct
          (bool_decide
             (cadence_f_plus_one validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance1))).
        {
          destruct
            (cadence_acs_send_ready
               validators me window origin first_slot instance1)
            as [instance2 sent_from_ready] eqn:Hsecond.
          assert
            (Hown2 :
              cais_own_estimate instance2 =
              cais_own_estimate instance1).
          {
            eapply cadence_acs_send_ready_preserves_own_estimate.
            exact Hsecond.
          }
          simpl.
          destruct
            (bool_decide
               (cadence_quorum_size validators <=
                cadence_acs_observation_count
                  origin first_slot (cais_readies instance2))).
          {
            unfold cadence_acs_mark_delivered.
            destruct
              (cadence_acs_delivered_origin
                 origin (cais_delivered instance2));
              simpl; try rewrite Hown2; exact Hown1.
          }
          {
            rewrite Hown2.
            exact Hown1.
          }
        }
        {
          simpl.
          destruct
            (bool_decide
               (cadence_quorum_size validators <=
                cadence_acs_observation_count
                  origin first_slot (cais_readies instance1))).
          {
            unfold cadence_acs_mark_delivered.
            destruct
              (cadence_acs_delivered_origin
                 origin (cais_delivered instance1));
              simpl; exact Hown1.
          }
          {
            exact Hown1.
          }
        }
      }
      {
        simpl.
        destruct
          (bool_decide
             (cadence_f_plus_one validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance))).
        {
          destruct
            (cadence_acs_send_ready
               validators me window origin first_slot instance)
            as [instance2 sent_from_ready] eqn:Hsecond.
          assert
            (Hown2 :
              cais_own_estimate instance2 =
              cais_own_estimate instance).
          {
            eapply cadence_acs_send_ready_preserves_own_estimate.
            exact Hsecond.
          }
          simpl.
          destruct
            (bool_decide
               (cadence_quorum_size validators <=
                cadence_acs_observation_count
                  origin first_slot (cais_readies instance2))).
          {
            unfold cadence_acs_mark_delivered.
            destruct
              (cadence_acs_delivered_origin
                 origin (cais_delivered instance2));
              simpl; exact Hown2.
          }
          {
            exact Hown2.
          }
        }
        {
          simpl.
          destruct
            (bool_decide
               (cadence_quorum_size validators <=
                cadence_acs_observation_count
                  origin first_slot (cais_readies instance))).
          {
            unfold cadence_acs_mark_delivered.
            destruct
              (cadence_acs_delivered_origin
                 origin (cais_delivered instance));
              reflexivity.
          }
          {
            reflexivity.
          }
        }
      }
    }
    rewrite Happly in Hvalue.
    simpl in Hvalue.
    exact Hvalue.
  Qed.

  Lemma cadence_acs_apply_thresholds_ready_output_pre_not_sent
      (me dst : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_apply_thresholds
      validators me window origin first_slot instance =
      (instance', sent) ->
    In (dst, CAcsMsgReady window origin first_slot me) sent ->
    cadence_acs_member_validator origin (cais_sent_readies instance) = false.
  Proof.
    intros Happly Hin.
    destruct
      (cadence_acs_member_validator origin (cais_sent_readies instance))
      eqn:Hsent.
    {
      exfalso.
      unfold cadence_acs_apply_thresholds in Happly.
      destruct
        (bool_decide
           (cadence_quorum_size validators <=
            cadence_acs_observation_count
              origin first_slot (cais_echoes instance))).
      {
        unfold cadence_acs_send_ready in Happly.
        rewrite Hsent in Happly.
        simpl in Happly.
        destruct
          (bool_decide
             (cadence_f_plus_one validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance))).
        {
          unfold cadence_acs_send_ready in Happly.
          rewrite Hsent in Happly.
          simpl in Happly.
          destruct
            (bool_decide
               (cadence_quorum_size validators <=
                cadence_acs_observation_count
                  origin first_slot (cais_readies instance)));
            inversion Happly; subst; clear Happly; contradiction.
        }
        {
          simpl in Happly.
          destruct
            (bool_decide
               (cadence_quorum_size validators <=
                cadence_acs_observation_count
                  origin first_slot (cais_readies instance)));
            inversion Happly; subst; clear Happly; contradiction.
        }
      }
      {
        simpl in Happly.
        destruct
          (bool_decide
             (cadence_f_plus_one validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance))).
        {
          unfold cadence_acs_send_ready in Happly.
          rewrite Hsent in Happly.
          simpl in Happly.
          destruct
            (bool_decide
               (cadence_quorum_size validators <=
                cadence_acs_observation_count
                  origin first_slot (cais_readies instance)));
            inversion Happly; subst; clear Happly; contradiction.
        }
        {
          simpl in Happly.
          destruct
            (bool_decide
               (cadence_quorum_size validators <=
                cadence_acs_observation_count
                  origin first_slot (cais_readies instance)));
            inversion Happly; subst; clear Happly; contradiction.
        }
      }
    }
    {
      reflexivity.
    }
  Qed.

  Lemma cadence_acs_handle_input_propose_records_own_estimate
      (me : Validator)
      (window first_slot : nat)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    0 < first_slot ->
    cais_own_estimate
      (cadence_acs_lookup_instance window (cas_instances st)) = None ->
    cadence_acs_handle_input
      validators me (CAcsInputPropose window first_slot) st =
      (outputs, st', sent) ->
    cais_own_estimate
      (cadence_acs_lookup_instance window (cas_instances st')) =
    Some first_slot.
  Proof.
    intros Hfirst Hfresh Hhandle.
    simpl in Hhandle.
    unfold cadence_acs_valid_first_slot in Hhandle.
    rewrite bool_decide_true in Hhandle by exact Hfirst.
    rewrite Hfresh in Hhandle.
    destruct
      (cadence_acs_apply_thresholds
         validators me window me first_slot
         (cadence_acs_record_echo me first_slot me
            (cadence_acs_mark_echo_sent me
               (cadence_acs_mark_proposed first_slot
                  (cadence_acs_lookup_instance window (cas_instances st))))))
      as [instance threshold_sent] eqn:Hthresholds.
    inversion Hhandle; subst; clear Hhandle.
    rewrite cadence_acs_lookup_put_instance_same.
    pose proof Hthresholds as Hthresholds_own.
    eapply cadence_acs_apply_thresholds_preserves_own_estimate
      in Hthresholds_own.
    rewrite Hthresholds_own.
    rewrite cadence_acs_record_echo_preserves_own_estimate.
    rewrite cadence_acs_mark_echo_sent_preserves_own_estimate.
    apply cadence_acs_mark_proposed_own_estimate.
  Qed.

  Lemma cadence_acs_lookup_put_instance_other
      (target window : nat)
      (instance : CadenceAcsInstanceStateT)
      (st : CadenceAcsStateT) :
    target <> window ->
    cadence_acs_lookup_instance
      target (cas_instances (cadence_acs_put_instance window instance st)) =
    cadence_acs_lookup_instance target (cas_instances st).
  Proof.
    intros Hneq.
    simpl.
    case_bool_decide.
    {
      contradiction.
    }
    {
      reflexivity.
    }
  Qed.

  Lemma cadence_acs_handle_input_preserves_existing_own_estimate
      (me : Validator)
      (inp : CadenceAcsInput)
      (window first_slot : nat)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cais_own_estimate
      (cadence_acs_lookup_instance window (cas_instances st)) =
    Some first_slot ->
    cadence_acs_handle_input validators me inp st =
      (outputs, st', sent) ->
    cais_own_estimate
      (cadence_acs_lookup_instance window (cas_instances st')) =
    Some first_slot.
  Proof.
    intros Hown Hhandle.
    destruct inp as [proposal_window proposal_first_slot].
    cbn [cadence_acs_handle_input] in Hhandle.
    unfold cadence_acs_valid_first_slot in Hhandle.
    destruct (bool_decide (0 < proposal_first_slot)).
    {
      destruct
        (cais_own_estimate
           (cadence_acs_lookup_instance
              proposal_window (cas_instances st)))
        as [existing |] eqn:Hproposal.
      {
        inversion Hhandle; subst; clear Hhandle.
        exact Hown.
      }
      {
        destruct
          (cadence_acs_apply_thresholds
             validators me proposal_window me proposal_first_slot
             (cadence_acs_record_echo me proposal_first_slot me
                (cadence_acs_mark_echo_sent me
                   (cadence_acs_mark_proposed proposal_first_slot
                      (cadence_acs_lookup_instance
                         proposal_window (cas_instances st))))))
          as [instance threshold_sent].
        inversion Hhandle; subst; clear Hhandle.
        destruct (decide (window = proposal_window)) as [Heq | Hneq].
        {
          subst proposal_window.
          rewrite Hproposal in Hown.
          discriminate.
        }
        {
          rewrite cadence_acs_lookup_put_instance_other by exact Hneq.
          exact Hown.
        }
      }
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      exact Hown.
    }
  Qed.

  Lemma cadence_acs_handle_input_new_own_estimate_source
      (me : Validator)
      (target_window first_slot : nat)
      (inp : CadenceAcsInput)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cais_own_estimate
      (cadence_acs_lookup_instance target_window (cas_instances st)) =
    None ->
    cadence_acs_handle_input validators me inp st =
      (outputs, st', sent) ->
    cais_own_estimate
      (cadence_acs_lookup_instance target_window (cas_instances st')) =
    Some first_slot ->
    inp = CAcsInputPropose target_window first_slot.
  Proof.
    intros Hfresh Hhandle Hnew.
    destruct inp as [proposal_window proposal_first_slot].
    cbn [cadence_acs_handle_input] in Hhandle.
    unfold cadence_acs_valid_first_slot in Hhandle.
    destruct (bool_decide (0 < proposal_first_slot)) eqn:Hvalid.
    {
      destruct
        (cais_own_estimate
           (cadence_acs_lookup_instance
              proposal_window (cas_instances st)))
        as [existing |] eqn:Hproposal.
      {
        inversion Hhandle; subst; clear Hhandle.
        rewrite Hfresh in Hnew.
        discriminate.
      }
      {
        destruct
          (cadence_acs_apply_thresholds
             validators me proposal_window me proposal_first_slot
             (cadence_acs_record_echo me proposal_first_slot me
                (cadence_acs_mark_echo_sent me
                   (cadence_acs_mark_proposed proposal_first_slot
                      (cadence_acs_lookup_instance
                         proposal_window (cas_instances st))))))
          as [instance threshold_sent] eqn:Hthresholds.
        inversion Hhandle; subst; clear Hhandle.
        destruct (decide (target_window = proposal_window)) as [Heq | Hneq].
        {
          subst proposal_window.
          rewrite cadence_acs_lookup_put_instance_same in Hnew.
          pose proof Hthresholds as Hthresholds_own.
          eapply cadence_acs_apply_thresholds_preserves_own_estimate
            in Hthresholds_own.
          rewrite Hthresholds_own in Hnew.
          rewrite cadence_acs_record_echo_preserves_own_estimate in Hnew.
          rewrite cadence_acs_mark_echo_sent_preserves_own_estimate in Hnew.
          rewrite cadence_acs_mark_proposed_own_estimate in Hnew.
          inversion Hnew; subst.
          reflexivity.
        }
        {
          rewrite cadence_acs_lookup_put_instance_other in Hnew by exact Hneq.
          rewrite Hfresh in Hnew.
          discriminate.
        }
      }
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      rewrite Hfresh in Hnew.
      discriminate.
    }
  Qed.

  Lemma cadence_acs_handle_input_propose_preserves_other_own_estimate
      (me : Validator)
      (target proposal_window proposal_first_slot : nat)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    target <> proposal_window ->
    cadence_acs_handle_input
      validators me (CAcsInputPropose proposal_window proposal_first_slot) st =
      (outputs, st', sent) ->
    cais_own_estimate
      (cadence_acs_lookup_instance target (cas_instances st')) =
    cais_own_estimate
      (cadence_acs_lookup_instance target (cas_instances st)).
  Proof.
    intros Hneq Hhandle.
    cbn [cadence_acs_handle_input] in Hhandle.
    unfold cadence_acs_valid_first_slot in Hhandle.
    destruct (bool_decide (0 < proposal_first_slot)).
    {
      destruct
        (cais_own_estimate
           (cadence_acs_lookup_instance
              proposal_window (cas_instances st)))
        as [existing |].
      {
        inversion Hhandle; subst; clear Hhandle.
        reflexivity.
      }
      {
        destruct
          (cadence_acs_apply_thresholds
             validators me proposal_window me proposal_first_slot
             (cadence_acs_record_echo me proposal_first_slot me
                (cadence_acs_mark_echo_sent me
                   (cadence_acs_mark_proposed proposal_first_slot
                      (cadence_acs_lookup_instance
                         proposal_window (cas_instances st))))))
          as [instance threshold_sent].
        inversion Hhandle; subst; clear Hhandle.
        rewrite cadence_acs_lookup_put_instance_other by exact Hneq.
        reflexivity.
      }
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      reflexivity.
    }
  Qed.

  Lemma cadence_broadcast_in_message
      {Message : Type}
      (dst : Validator) (msg msg' : Message) :
    In (dst, msg') (cadence_broadcast validators msg) ->
    msg' = msg.
  Proof.
    unfold cadence_broadcast.
    intros Hin.
    apply in_map_iff in Hin.
    destruct Hin as [dst' [Heq _Hin]].
    inversion Heq; subst.
    reflexivity.
  Qed.

  Lemma cadence_acs_handle_input_propose_sends_init
      (me dst : Validator)
      (window first_slot : nat)
      (st : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (st' : CadenceAcsStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    0 < first_slot ->
    In dst validators ->
    cais_own_estimate
      (cadence_acs_lookup_instance window (cas_instances st)) = None ->
    cadence_acs_handle_input
      validators me (CAcsInputPropose window first_slot) st =
      (outputs, st', sent) ->
    In (dst, CAcsMsgInit window me first_slot) sent.
  Proof.
    intros Hfirst Hdst Hfresh Hhandle.
    simpl in Hhandle.
    unfold cadence_acs_valid_first_slot in Hhandle.
    rewrite bool_decide_true in Hhandle by exact Hfirst.
    rewrite Hfresh in Hhandle.
    destruct
      (cadence_acs_apply_thresholds
         validators me window me first_slot
         (cadence_acs_record_echo me first_slot me
            (cadence_acs_mark_echo_sent me
               (cadence_acs_mark_proposed first_slot
                  (cadence_acs_lookup_instance window (cas_instances st))))))
      as [instance threshold_sent].
    inversion Hhandle; subst; clear Hhandle.
    apply in_or_app.
    left.
    unfold cadence_broadcast.
    change (dst, CAcsMsgInit window me first_slot) with
      ((fun dst0 => (dst0, CAcsMsgInit window me first_slot)) dst).
    apply in_map.
    exact Hdst.
  Qed.

  Lemma cadence_acs_handle_input_propose_ready_output_pre_not_sent
      (me dst : Validator)
      (window first_slot : nat)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_handle_input
      validators me (CAcsInputPropose window first_slot) st =
      (outputs, st', sent) ->
    In (dst, CAcsMsgReady window me first_slot me) sent ->
    cadence_acs_member_validator me
      (cais_sent_readies
         (cadence_acs_lookup_instance window (cas_instances st))) = false.
  Proof.
    intros Hhandle Hin.
    cbn [cadence_acs_handle_input] in Hhandle.
    unfold cadence_acs_valid_first_slot in Hhandle.
    destruct (bool_decide (0 < first_slot)).
    {
      destruct
        (cais_own_estimate
           (cadence_acs_lookup_instance window (cas_instances st)))
        as [existing |] eqn:Hown.
      {
        inversion Hhandle; subst; clear Hhandle.
        contradiction.
      }
      {
        destruct
          (cadence_acs_apply_thresholds
             validators me window me first_slot
             (cadence_acs_record_echo me first_slot me
                (cadence_acs_mark_echo_sent me
                   (cadence_acs_mark_proposed first_slot
                      (cadence_acs_lookup_instance
                         window (cas_instances st))))))
          as [instance threshold_sent] eqn:Hthreshold.
        inversion Hhandle; subst; clear Hhandle.
        apply in_app_iff in Hin.
        destruct Hin as [Hin_init | Hin].
        {
          pose proof
            (cadence_broadcast_in_message
               dst (CAcsMsgInit window me first_slot)
               (CAcsMsgReady window me first_slot me)
               Hin_init) as Heq.
          discriminate Heq.
        }
        apply in_app_iff in Hin.
        destruct Hin as [Hin_echo | Hin_threshold].
        {
          pose proof
            (cadence_broadcast_in_message
               dst (CAcsMsgEcho window me first_slot me)
               (CAcsMsgReady window me first_slot me)
               Hin_echo) as Heq.
          discriminate Heq.
        }
        pose proof Hthreshold as Hpre.
        eapply cadence_acs_apply_thresholds_ready_output_pre_not_sent
          in Hpre.
        {
          simpl in Hpre.
          unfold cadence_acs_mark_echo_sent in Hpre.
          destruct
            (cadence_acs_member_validator
               me
               (cais_sent_echoes
                  (cadence_acs_mark_proposed first_slot
                     (cadence_acs_lookup_instance
                        window (cas_instances st))))).
          {
            simpl in Hpre.
            exact Hpre.
          }
          {
            simpl in Hpre.
            exact Hpre.
          }
        }
        {
          exact Hin_threshold.
        }
      }
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
  Qed.

  Lemma cadence_acs_handle_input_propose_sends_echo
      (me dst : Validator)
      (window first_slot : nat)
      (st : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (st' : CadenceAcsStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    0 < first_slot ->
    In dst validators ->
    cais_own_estimate
      (cadence_acs_lookup_instance window (cas_instances st)) = None ->
    cadence_acs_handle_input
      validators me (CAcsInputPropose window first_slot) st =
      (outputs, st', sent) ->
    In (dst, CAcsMsgEcho window me first_slot me) sent.
  Proof.
    intros Hfirst Hdst Hfresh Hhandle.
    simpl in Hhandle.
    unfold cadence_acs_valid_first_slot in Hhandle.
    rewrite bool_decide_true in Hhandle by exact Hfirst.
    rewrite Hfresh in Hhandle.
    destruct
      (cadence_acs_apply_thresholds
         validators me window me first_slot
         (cadence_acs_record_echo me first_slot me
            (cadence_acs_mark_echo_sent me
               (cadence_acs_mark_proposed first_slot
                  (cadence_acs_lookup_instance window (cas_instances st))))))
      as [instance threshold_sent].
    inversion Hhandle; subst; clear Hhandle.
    apply in_or_app.
    right.
    apply in_or_app.
    left.
    unfold cadence_broadcast.
    change (dst, CAcsMsgEcho window me first_slot me) with
      ((fun dst0 => (dst0, CAcsMsgEcho window me first_slot me)) dst).
    apply in_map.
    exact Hdst.
  Qed.

  Lemma cadence_acs_handle_message_init_ready_output_pre_not_sent
      (me src dst : Validator)
      (window first_slot : nat)
      (sender : Validator)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_handle_message
      validators me src (CAcsMsgInit window sender first_slot) st =
      (outputs, st', sent) ->
    In (dst, CAcsMsgReady window sender first_slot me) sent ->
    cadence_acs_member_validator sender
      (cais_sent_readies
         (cadence_acs_lookup_instance window (cas_instances st))) = false.
  Proof.
    intros Hhandle Hin.
    cbn [cadence_acs_handle_message] in Hhandle.
    destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid;
      cbn in Hhandle.
    {
      destruct (bool_decide (src = sender)); cbn in Hhandle.
      {
        destruct
          (cadence_acs_member_validator
             sender
             (cais_sent_echoes
                (cadence_acs_lookup_instance window (cas_instances st))))
          eqn:Hecho.
        {
          inversion Hhandle; subst; clear Hhandle.
          contradiction.
        }
        {
          destruct
            (cadence_acs_apply_thresholds
               validators me window sender first_slot
               (cadence_acs_record_echo sender first_slot me
                  (cadence_acs_mark_echo_sent sender
                     (cadence_acs_lookup_instance
                        window (cas_instances st)))))
            as [instance threshold_sent] eqn:Hthreshold.
          inversion Hhandle; subst; clear Hhandle.
          apply in_app_iff in Hin.
          destruct Hin as [Hin_echo | Hin_threshold].
          {
            pose proof
              (cadence_broadcast_in_message
                 dst (CAcsMsgEcho window sender first_slot me)
                 (CAcsMsgReady window sender first_slot me)
                 Hin_echo) as Heq.
            discriminate Heq.
          }
          pose proof Hthreshold as Hpre.
          eapply cadence_acs_apply_thresholds_ready_output_pre_not_sent
            in Hpre.
          {
            simpl in Hpre.
            unfold cadence_acs_mark_echo_sent in Hpre.
            destruct
              (cadence_acs_member_validator
                 sender
                 (cais_sent_echoes
                    (cadence_acs_lookup_instance
                       window (cas_instances st)))).
            {
              simpl in Hpre.
              exact Hpre.
            }
            {
              simpl in Hpre.
              exact Hpre.
            }
          }
          {
            exact Hin_threshold.
          }
        }
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        contradiction.
      }
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
  Qed.

  Lemma cadence_acs_handle_message_echo_ready_output_pre_not_sent
      (me src dst : Validator)
      (window first_slot : nat)
      (origin echo_sender : Validator)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_handle_message
      validators me src
      (CAcsMsgEcho window origin first_slot echo_sender) st =
      (outputs, st', sent) ->
    In (dst, CAcsMsgReady window origin first_slot me) sent ->
    cadence_acs_member_validator origin
      (cais_sent_readies
         (cadence_acs_lookup_instance window (cas_instances st))) = false.
  Proof.
    intros Hhandle Hin.
    cbn [cadence_acs_handle_message] in Hhandle.
    destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid;
      cbn in Hhandle.
    {
      destruct (bool_decide (src = echo_sender)); cbn in Hhandle.
      {
        destruct
          (cadence_acs_apply_thresholds
             validators me window origin first_slot
             (cadence_acs_record_echo
                origin first_slot echo_sender
                (cadence_acs_lookup_instance
                   window (cas_instances st))))
          as [instance threshold_sent] eqn:Hthreshold.
        inversion Hhandle; subst; clear Hhandle.
        pose proof Hthreshold as Hpre.
        eapply cadence_acs_apply_thresholds_ready_output_pre_not_sent
          in Hpre.
        {
          simpl in Hpre.
          exact Hpre.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        contradiction.
      }
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
  Qed.

  Lemma cadence_acs_handle_message_ready_ready_output_pre_not_sent
      (me src dst : Validator)
      (window first_slot : nat)
      (origin ready_sender : Validator)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_handle_message
      validators me src
      (CAcsMsgReady window origin first_slot ready_sender) st =
      (outputs, st', sent) ->
    In (dst, CAcsMsgReady window origin first_slot me) sent ->
    cadence_acs_member_validator origin
      (cais_sent_readies
         (cadence_acs_lookup_instance window (cas_instances st))) = false.
  Proof.
    intros Hhandle Hin.
    cbn [cadence_acs_handle_message] in Hhandle.
    destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid;
      cbn in Hhandle.
    {
      destruct (bool_decide (src = ready_sender)); cbn in Hhandle.
      {
        destruct
          (cadence_acs_apply_thresholds
             validators me window origin first_slot
             (cadence_acs_record_ready
                origin first_slot ready_sender
                (cadence_acs_lookup_instance
                   window (cas_instances st))))
          as [instance threshold_sent] eqn:Hthreshold.
        inversion Hhandle; subst; clear Hhandle.
        pose proof Hthreshold as Hpre.
        eapply cadence_acs_apply_thresholds_ready_output_pre_not_sent
          in Hpre.
        {
          simpl in Hpre.
          exact Hpre.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        contradiction.
      }
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
  Qed.

  Lemma cadence_acs_delivered_origin_true_exists
      (origin : Validator)
      (delivered : list (Validator * nat)) :
    cadence_acs_delivered_origin origin delivered = true ->
    exists first_slot,
      In (origin, first_slot) delivered.
  Proof.
    induction delivered as [| [origin' first_slot'] rest IH]; simpl.
    {
      discriminate.
    }
    case_bool_decide as Hsame.
    {
      subst.
      intros _.
      exists first_slot'.
      left; reflexivity.
    }
    {
      intros Hseen.
      destruct (IH Hseen) as [first_slot Hin].
      exists first_slot.
      right; exact Hin.
    }
  Qed.

  Lemma cadence_acs_delivered_origin_false_not_in
      (origin : Validator) (first_slot : nat)
      (delivered : list (Validator * nat)) :
    cadence_acs_delivered_origin origin delivered = false ->
    ~ In (origin, first_slot) delivered.
  Proof.
    induction delivered as [| [origin' first_slot'] rest IH]; simpl.
    {
      intros _ Hin.
      contradiction.
    }
    case_bool_decide as Hsame.
    {
      discriminate.
    }
    {
      intros Hseen Hin.
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead; subst; clear Hhead.
        contradiction.
      }
      {
        eapply IH; eauto.
      }
    }
  Qed.

  Lemma cadence_acs_mark_delivered_origin_seen
      (origin : Validator) (first_slot : nat)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_delivered_origin
      origin
      (cais_delivered
         (cadence_acs_mark_delivered origin first_slot instance)) = true.
  Proof.
    unfold cadence_acs_mark_delivered.
    destruct
      (cadence_acs_delivered_origin
         origin (cais_delivered instance)) eqn:Hseen.
    {
      exact Hseen.
    }
    {
      simpl.
      rewrite bool_decide_true by reflexivity.
      reflexivity.
    }
  Qed.

  Lemma cadence_acs_mark_delivered_nodup_origins
      (origin : Validator) (first_slot : nat)
      (instance : CadenceAcsInstanceStateT) :
    List.NoDup (List.map fst (cais_delivered instance)) ->
    List.NoDup
      (List.map fst
         (cais_delivered
            (cadence_acs_mark_delivered origin first_slot instance))).
  Proof.
    intros Hnodup.
    unfold cadence_acs_mark_delivered.
    destruct
      (cadence_acs_delivered_origin
         origin (cais_delivered instance)) eqn:Hseen.
    {
      exact Hnodup.
    }
    {
      simpl.
      constructor.
      {
        intro Hin.
        apply List.in_map_iff in Hin.
        destruct Hin as [[origin' first_slot'] [Hfst Hin]].
        simpl in Hfst; subst origin'.
        pose proof
          (cadence_acs_delivered_origin_false_not_in
             origin first_slot' (cais_delivered instance) Hseen)
          as Hnot_seen.
        exact (Hnot_seen Hin).
      }
      {
        exact Hnodup.
      }
    }
  Qed.

  Lemma cadence_acs_send_ready_nodup_delivered_origins
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_send_ready
      validators me window origin first_slot instance =
      (instance', sent) ->
    List.NoDup (List.map fst (cais_delivered instance)) ->
    List.NoDup (List.map fst (cais_delivered instance')).
  Proof.
    intros Hsend Hnodup.
    unfold cadence_acs_send_ready in Hsend.
    destruct
      (cadence_acs_member_validator
         origin (cais_sent_readies instance)) eqn:Hmember.
    {
      inversion Hsend; subst; clear Hsend.
      exact Hnodup.
    }
    {
      inversion Hsend; subst; clear Hsend.
      simpl.
      exact Hnodup.
    }
  Qed.

  Lemma cadence_acs_apply_thresholds_nodup_delivered_origins
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_apply_thresholds
      validators me window origin first_slot instance =
      (instance', sent) ->
    List.NoDup (List.map fst (cais_delivered instance)) ->
    List.NoDup (List.map fst (cais_delivered instance')).
  Proof.
    intros Happly Hnodup.
    unfold cadence_acs_apply_thresholds in Happly.
    destruct
      (bool_decide
         (cadence_quorum_size validators <=
          cadence_acs_observation_count
            origin first_slot (cais_echoes instance))) eqn:Hecho_quorum.
    {
      destruct
        (cadence_acs_send_ready
           validators me window origin first_slot instance)
        as [instance1 sent1] eqn:Hsend_echo.
      assert
        (Hnodup1 :
          List.NoDup (List.map fst (cais_delivered instance1))).
      {
        eapply cadence_acs_send_ready_nodup_delivered_origins; eauto.
      }
      destruct
        (bool_decide
           (cadence_f_plus_one validators <=
            cadence_acs_observation_count
              origin first_slot (cais_readies instance1)))
        eqn:Hready_quorum.
      {
        destruct
          (cadence_acs_send_ready
             validators me window origin first_slot instance1)
          as [instance2 sent2] eqn:Hsend_ready.
        assert
          (Hnodup2 :
            List.NoDup (List.map fst (cais_delivered instance2))).
        {
          eapply cadence_acs_send_ready_nodup_delivered_origins; eauto.
        }
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance2))).
        {
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_nodup_origins.
          exact Hnodup2.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hnodup2.
        }
      }
      {
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance1))).
        {
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_nodup_origins.
          exact Hnodup1.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hnodup1.
        }
      }
    }
    {
      destruct
        (bool_decide
           (cadence_f_plus_one validators <=
            cadence_acs_observation_count
              origin first_slot (cais_readies instance)))
        eqn:Hready_quorum.
      {
        destruct
          (cadence_acs_send_ready
             validators me window origin first_slot instance)
          as [instance1 sent1] eqn:Hsend_ready.
        assert
          (Hnodup1 :
            List.NoDup (List.map fst (cais_delivered instance1))).
        {
          eapply cadence_acs_send_ready_nodup_delivered_origins; eauto.
        }
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance1))).
        {
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_nodup_origins.
          exact Hnodup1.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hnodup1.
        }
      }
      {
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance))).
        {
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_nodup_origins.
          exact Hnodup.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hnodup.
        }
      }
    }
  Qed.

  Definition cadence_acs_observation_key
      (obs : CadenceAcsObservation) : Validator * (nat * Validator) :=
    (cao_origin obs, (cao_first_slot obs, cao_sender obs)).

  Definition cadence_acs_observations_nodup
      (observations : list CadenceAcsObservation) : Prop :=
    List.NoDup (List.map cadence_acs_observation_key observations).

  Definition cadence_acs_instance_observations_nodup
      (instance : CadenceAcsInstanceStateT) : Prop :=
    cadence_acs_observations_nodup (cais_echoes instance) /\
    cadence_acs_observations_nodup (cais_readies instance).

  Definition cadence_acs_state_observations_nodup
      (st : CadenceAcsStateT) : Prop :=
    forall window instance,
      In (window, instance) (cas_instances st) ->
      cadence_acs_instance_observations_nodup instance.

  Lemma cadence_acs_observation_seen_false_key_not_in
      (origin : Validator)
      (first_slot : nat)
      (sender : Validator)
      (observations : list CadenceAcsObservation) :
    cadence_acs_observation_seen origin first_slot sender observations =
    false ->
    ~ In
        (cadence_acs_observation_key
           (mkCadenceAcsObservation origin first_slot sender))
        (List.map cadence_acs_observation_key observations).
  Proof.
    induction observations as [| obs rest IH].
    {
      simpl.
      intros _ Hin.
      exact Hin.
    }
    {
      simpl.
      destruct obs as [obs_origin obs_first_slot obs_sender].
      simpl.
      intros Hseen Hin.
      apply Bool.orb_false_iff in Hseen.
      destruct Hseen as [Hhead Hrest].
      simpl in Hin.
      destruct Hin as [Hhead_key | Htail_key].
      {
        inversion Hhead_key; subst.
        rewrite
          (bool_decide_eq_true_2
             (origin = origin /\
              first_slot = first_slot /\
              sender = sender)) in Hhead.
        2: {
          repeat split; reflexivity.
        }
        discriminate.
      }
      {
        exact (IH Hrest Htail_key).
      }
    }
  Qed.

  Lemma cadence_acs_record_observation_nodup
      (origin : Validator)
      (first_slot : nat)
      (sender : Validator)
      (observations : list CadenceAcsObservation) :
    cadence_acs_observations_nodup observations ->
    cadence_acs_observations_nodup
      (cadence_acs_record_observation
         origin first_slot sender observations).
  Proof.
    intros Hnodup.
    unfold cadence_acs_observations_nodup in *.
    unfold cadence_acs_record_observation.
    destruct
      (cadence_acs_observation_seen origin first_slot sender observations)
      eqn:Hseen.
    {
      exact Hnodup.
    }
    {
      simpl.
      constructor.
      {
        eapply cadence_acs_observation_seen_false_key_not_in.
        exact Hseen.
      }
      {
        exact Hnodup.
      }
    }
  Qed.

  Lemma cadence_acs_record_echo_observations_nodup
      (origin : Validator)
      (first_slot : nat)
      (sender : Validator)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_observations_nodup (cais_echoes instance) ->
    cadence_acs_observations_nodup
      (cais_echoes
         (cadence_acs_record_echo
            origin first_slot sender instance)).
  Proof.
    simpl.
    apply cadence_acs_record_observation_nodup.
  Qed.

  Lemma cadence_acs_record_ready_observations_nodup
      (origin : Validator)
      (first_slot : nat)
      (sender : Validator)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_observations_nodup (cais_readies instance) ->
    cadence_acs_observations_nodup
      (cais_readies
         (cadence_acs_record_ready
            origin first_slot sender instance)).
  Proof.
    simpl.
    apply cadence_acs_record_observation_nodup.
  Qed.

  Lemma cadence_acs_empty_instance_observations_nodup :
    cadence_acs_instance_observations_nodup cadence_acs_empty_instance.
  Proof.
    split; constructor.
  Qed.

  Lemma cadence_acs_lookup_instance_observations_nodup_from_list
      (window : nat)
      (instances : list (nat * CadenceAcsInstanceStateT)) :
    (forall window' instance',
      In (window', instance') instances ->
      cadence_acs_instance_observations_nodup instance') ->
    cadence_acs_instance_observations_nodup
      (cadence_acs_lookup_instance window instances).
  Proof.
    induction instances as [| [window' instance'] rest IH]; simpl.
    {
      intros _.
      exact cadence_acs_empty_instance_observations_nodup.
    }
    {
      intros Hnodup_all.
      case_bool_decide.
      {
        apply Hnodup_all with (window' := window').
        left; reflexivity.
      }
      {
        apply IH.
        intros other_window other_instance Hin.
        apply Hnodup_all with (window' := other_window).
        right; exact Hin.
      }
    }
  Qed.

  Lemma cadence_acs_lookup_instance_observations_nodup
      (window : nat) (st : CadenceAcsStateT) :
    cadence_acs_state_observations_nodup st ->
    cadence_acs_instance_observations_nodup
      (cadence_acs_lookup_instance window (cas_instances st)).
  Proof.
    intros Hstate.
    apply cadence_acs_lookup_instance_observations_nodup_from_list.
    exact Hstate.
  Qed.

  Lemma cadence_acs_put_instance_state_observations_nodup
      (window : nat)
      (instance : CadenceAcsInstanceStateT)
      (st : CadenceAcsStateT) :
    cadence_acs_state_observations_nodup st ->
    cadence_acs_instance_observations_nodup instance ->
    cadence_acs_state_observations_nodup
      (cadence_acs_put_instance window instance st).
  Proof.
    intros Hstate Hinstance other_window other_instance Hin.
    simpl in Hin.
    destruct Hin as [Hhead | Htail].
    {
      inversion Hhead; subst; clear Hhead.
      exact Hinstance.
    }
    {
      eapply Hstate; eauto.
    }
  Qed.

  Lemma cadence_acs_mark_proposed_observations_nodup
      (first_slot : nat)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_instance_observations_nodup instance ->
    cadence_acs_instance_observations_nodup
      (cadence_acs_mark_proposed first_slot instance).
  Proof.
    simpl.
    auto.
  Qed.

  Lemma cadence_acs_mark_echo_sent_observations_nodup
      (origin : Validator)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_instance_observations_nodup instance ->
    cadence_acs_instance_observations_nodup
      (cadence_acs_mark_echo_sent origin instance).
  Proof.
    unfold cadence_acs_mark_echo_sent.
    destruct
      (cadence_acs_member_validator
         origin (cais_sent_echoes instance)); simpl; auto.
  Qed.

  Lemma cadence_acs_mark_ready_sent_observations_nodup
      (origin : Validator)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_instance_observations_nodup instance ->
    cadence_acs_instance_observations_nodup
      (cadence_acs_mark_ready_sent origin instance).
  Proof.
    simpl.
    auto.
  Qed.

  Lemma cadence_acs_record_echo_instance_observations_nodup
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_instance_observations_nodup instance ->
    cadence_acs_instance_observations_nodup
      (cadence_acs_record_echo origin first_slot sender instance).
  Proof.
    intros [Hechoes Hreadies].
    split.
    {
      apply cadence_acs_record_echo_observations_nodup.
      exact Hechoes.
    }
    {
      exact Hreadies.
    }
  Qed.

  Lemma cadence_acs_record_ready_instance_observations_nodup
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_instance_observations_nodup instance ->
    cadence_acs_instance_observations_nodup
      (cadence_acs_record_ready origin first_slot sender instance).
  Proof.
    intros [Hechoes Hreadies].
    split.
    {
      exact Hechoes.
    }
    {
      apply cadence_acs_record_ready_observations_nodup.
      exact Hreadies.
    }
  Qed.

  Lemma cadence_acs_mark_delivered_observations_nodup
      (origin : Validator) (first_slot : nat)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_instance_observations_nodup instance ->
    cadence_acs_instance_observations_nodup
      (cadence_acs_mark_delivered origin first_slot instance).
  Proof.
    unfold cadence_acs_mark_delivered.
    destruct
      (cadence_acs_delivered_origin origin (cais_delivered instance));
      simpl; auto.
  Qed.

  Lemma cadence_acs_mark_decided_observations_nodup
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_instance_observations_nodup instance ->
    cadence_acs_instance_observations_nodup
      (cadence_acs_mark_decided instance).
  Proof.
    simpl.
    auto.
  Qed.

  Lemma cadence_acs_send_ready_observations_nodup
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_send_ready
      validators me window origin first_slot instance =
      (instance', sent) ->
    cadence_acs_instance_observations_nodup instance ->
    cadence_acs_instance_observations_nodup instance'.
  Proof.
    intros Hsend Hnodup.
    unfold cadence_acs_send_ready in Hsend.
    destruct
      (cadence_acs_member_validator origin (cais_sent_readies instance)).
    {
      inversion Hsend; subst; clear Hsend.
      exact Hnodup.
    }
    {
      inversion Hsend; subst; clear Hsend.
      apply cadence_acs_record_ready_instance_observations_nodup.
      apply cadence_acs_mark_ready_sent_observations_nodup.
      exact Hnodup.
    }
  Qed.

  Lemma cadence_acs_apply_thresholds_observations_nodup
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_apply_thresholds
      validators me window origin first_slot instance =
      (instance', sent) ->
    cadence_acs_instance_observations_nodup instance ->
    cadence_acs_instance_observations_nodup instance'.
  Proof.
    intros Happly Hnodup.
    unfold cadence_acs_apply_thresholds in Happly.
    destruct
      (bool_decide
         (cadence_quorum_size validators <=
          cadence_acs_observation_count
            origin first_slot (cais_echoes instance))).
    {
      destruct
        (cadence_acs_send_ready
           validators me window origin first_slot instance)
        as [instance1 sent1] eqn:Hsend_echo.
      assert
        (Hnodup1 : cadence_acs_instance_observations_nodup instance1).
      {
        eapply cadence_acs_send_ready_observations_nodup; eauto.
      }
      destruct
        (bool_decide
           (cadence_f_plus_one validators <=
            cadence_acs_observation_count
              origin first_slot (cais_readies instance1))).
      {
        destruct
          (cadence_acs_send_ready
             validators me window origin first_slot instance1)
          as [instance2 sent2] eqn:Hsend_ready.
        assert
          (Hnodup2 : cadence_acs_instance_observations_nodup instance2).
        {
          eapply cadence_acs_send_ready_observations_nodup; eauto.
        }
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance2))).
        {
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_observations_nodup.
          exact Hnodup2.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hnodup2.
        }
      }
      {
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance1))).
        {
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_observations_nodup.
          exact Hnodup1.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hnodup1.
        }
      }
    }
    {
      destruct
        (bool_decide
           (cadence_f_plus_one validators <=
            cadence_acs_observation_count
              origin first_slot (cais_readies instance))).
      {
        destruct
          (cadence_acs_send_ready
             validators me window origin first_slot instance)
          as [instance1 sent1] eqn:Hsend_ready.
        assert
          (Hnodup1 : cadence_acs_instance_observations_nodup instance1).
        {
          eapply cadence_acs_send_ready_observations_nodup; eauto.
        }
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance1))).
        {
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_observations_nodup.
          exact Hnodup1.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hnodup1.
        }
      }
      {
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance))).
        {
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_observations_nodup.
          exact Hnodup.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hnodup.
        }
      }
    }
  Qed.

  Lemma cadence_acs_maybe_decide_observations_nodup
      (window : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (outputs : list CadenceAcsOutputT) :
    cadence_acs_maybe_decide validators window instance =
      (outputs, instance') ->
    cadence_acs_instance_observations_nodup instance ->
    cadence_acs_instance_observations_nodup instance'.
  Proof.
    intros Hdecide Hnodup.
    unfold cadence_acs_maybe_decide in Hdecide.
    case_bool_decide.
    {
      inversion Hdecide; subst; clear Hdecide.
      apply cadence_acs_mark_decided_observations_nodup.
      exact Hnodup.
    }
    {
      inversion Hdecide; subst; clear Hdecide.
      exact Hnodup.
    }
  Qed.

  Lemma cadence_acs_handle_input_state_observations_nodup
      (me : Validator)
      (inp : CadenceAcsInput)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_handle_input validators me inp st =
      (outputs, st', sent) ->
    cadence_acs_state_observations_nodup st ->
    cadence_acs_state_observations_nodup st'.
  Proof.
    intros Hhandle Hstate.
    destruct inp as [window first_slot].
    simpl in Hhandle.
    destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
    2: {
      inversion Hhandle; subst; clear Hhandle.
      exact Hstate.
    }
    destruct
      (cais_own_estimate
         (cadence_acs_lookup_instance window (cas_instances st)))
      as [estimate |] eqn:Hestimate.
    {
      inversion Hhandle; subst; clear Hhandle.
      exact Hstate.
    }
    {
      destruct
        (cadence_acs_apply_thresholds
           validators me window me first_slot
           (cadence_acs_record_echo me first_slot me
              (cadence_acs_mark_echo_sent me
                 (cadence_acs_mark_proposed first_slot
                    (cadence_acs_lookup_instance
                       window (cas_instances st))))))
        as [instance' threshold_sent] eqn:Hthreshold.
      inversion Hhandle; subst; clear Hhandle.
      apply cadence_acs_put_instance_state_observations_nodup.
      {
        exact Hstate.
      }
      {
        eapply cadence_acs_apply_thresholds_observations_nodup.
        {
          exact Hthreshold.
        }
        {
          apply cadence_acs_record_echo_instance_observations_nodup.
          apply cadence_acs_mark_echo_sent_observations_nodup.
          apply cadence_acs_mark_proposed_observations_nodup.
          apply cadence_acs_lookup_instance_observations_nodup.
          exact Hstate.
        }
      }
    }
  Qed.

  Lemma cadence_acs_handle_message_state_observations_nodup
      (me src : Validator)
      (msg : CadenceAcsMessageT)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_handle_message validators me src msg st =
      (outputs, st', sent) ->
    cadence_acs_state_observations_nodup st ->
    cadence_acs_state_observations_nodup st'.
  Proof.
    intros Hhandle Hstate.
    destruct msg as
      [window sender first_slot
      | window origin first_slot echo_sender
      | window origin first_slot ready_sender];
      simpl in Hhandle.
    {
      destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      case_bool_decide as Hsrc.
      {
        destruct
          (cadence_acs_member_validator
             sender
             (cais_sent_echoes
                (cadence_acs_lookup_instance
                   window (cas_instances st)))) eqn:Hsent_echo.
        {
          inversion Hhandle; subst; clear Hhandle.
          exact Hstate.
        }
        {
          destruct
            (cadence_acs_apply_thresholds
               validators me window sender first_slot
               (cadence_acs_record_echo sender first_slot me
                  (cadence_acs_mark_echo_sent sender
                     (cadence_acs_lookup_instance
                        window (cas_instances st)))))
            as [instance' threshold_sent] eqn:Hthreshold.
          inversion Hhandle; subst; clear Hhandle.
          apply cadence_acs_put_instance_state_observations_nodup.
          {
            exact Hstate.
          }
          {
            eapply cadence_acs_apply_thresholds_observations_nodup.
            {
              exact Hthreshold.
            }
            {
              apply cadence_acs_record_echo_instance_observations_nodup.
              apply cadence_acs_mark_echo_sent_observations_nodup.
              apply cadence_acs_lookup_instance_observations_nodup.
              exact Hstate.
            }
          }
        }
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
    }
    {
      destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      case_bool_decide as Hsrc.
      {
        destruct
          (cadence_acs_apply_thresholds
             validators me window origin first_slot
             (cadence_acs_record_echo
                origin first_slot echo_sender
                (cadence_acs_lookup_instance
                   window (cas_instances st))))
          as [instance' threshold_sent] eqn:Hthreshold.
        inversion Hhandle; subst; clear Hhandle.
        apply cadence_acs_put_instance_state_observations_nodup.
        {
          exact Hstate.
        }
        {
          eapply cadence_acs_apply_thresholds_observations_nodup.
          {
            exact Hthreshold.
          }
          {
            apply cadence_acs_record_echo_instance_observations_nodup.
            apply cadence_acs_lookup_instance_observations_nodup.
            exact Hstate.
          }
        }
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
    }
    {
      destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      case_bool_decide as Hsrc.
      {
        destruct
          (cadence_acs_apply_thresholds
             validators me window origin first_slot
             (cadence_acs_record_ready
                origin first_slot ready_sender
                (cadence_acs_lookup_instance
                   window (cas_instances st))))
          as [instance' threshold_sent] eqn:Hthreshold.
        inversion Hhandle; subst; clear Hhandle.
        apply cadence_acs_put_instance_state_observations_nodup.
        {
          exact Hstate.
        }
        {
          eapply cadence_acs_apply_thresholds_observations_nodup.
          {
            exact Hthreshold.
          }
          {
            apply cadence_acs_record_ready_instance_observations_nodup.
            apply cadence_acs_lookup_instance_observations_nodup.
            exact Hstate.
          }
        }
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
    }
  Qed.

  Lemma cadence_acs_handle_decide_timer_state_observations_nodup
      (window : nat)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT) :
    cadence_acs_handle_decide_timer validators window st =
      (outputs, st') ->
    cadence_acs_state_observations_nodup st ->
    cadence_acs_state_observations_nodup st'.
  Proof.
    intros Htimer Hstate.
    unfold cadence_acs_handle_decide_timer in Htimer.
    destruct
      (cadence_acs_maybe_decide
         validators window
         (cadence_acs_lookup_instance window (cas_instances st)))
      as [outputs0 instance'] eqn:Hdecide.
    inversion Htimer; subst; clear Htimer.
    apply cadence_acs_put_instance_state_observations_nodup.
    {
      exact Hstate.
    }
    {
      eapply cadence_acs_maybe_decide_observations_nodup.
      {
        exact Hdecide.
      }
      {
        apply cadence_acs_lookup_instance_observations_nodup.
        exact Hstate.
      }
    }
  Qed.

  Definition cadence_acs_state_delivered_origins_nodup
      (st : CadenceAcsStateT) : Prop :=
    forall window instance,
      In (window, instance) (cas_instances st) ->
      List.NoDup (List.map fst (cais_delivered instance)).

  Definition cadence_acs_instance_delivered_ready_quorum
      (instance : CadenceAcsInstanceStateT) : Prop :=
    forall origin first_slot,
      In (origin, first_slot) (cais_delivered instance) ->
      cadence_quorum_size validators <=
      cadence_acs_observation_count
        origin first_slot (cais_readies instance).

  Lemma cadence_acs_observation_count_record_observation_ge
      (target_origin : Validator) (target_first_slot : nat)
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (observations : list (@CadenceAcsObservation Validator)) :
    cadence_acs_observation_count
      target_origin target_first_slot observations <=
    cadence_acs_observation_count
      target_origin target_first_slot
      (cadence_acs_record_observation
         origin first_slot sender observations).
  Proof.
    unfold cadence_acs_record_observation.
    destruct
      (cadence_acs_observation_seen origin first_slot sender observations).
    {
      lia.
    }
    {
      simpl.
      case_bool_decide;
        lia.
    }
  Qed.

  Lemma cadence_acs_observation_count_positive_exists
      (origin : Validator)
      (first_slot : nat)
      (observations : list (@CadenceAcsObservation Validator)) :
    0 <
    cadence_acs_observation_count origin first_slot observations ->
    exists sender,
      In
        (mkCadenceAcsObservation origin first_slot sender)
        observations.
  Proof.
    induction observations as [| obs rest IH].
    {
      simpl.
      lia.
    }
    {
      simpl.
      case_bool_decide as Hmatch.
      {
        destruct Hmatch as [Horigin Hfirst_slot].
        subst.
        destruct obs as [obs_origin obs_first_slot obs_sender].
        simpl in *.
        exists obs_sender.
        left.
        reflexivity.
      }
      {
        intros Hcount.
        destruct (IH Hcount) as [sender Hin].
        exists sender.
        right.
        exact Hin.
      }
    }
  Qed.

  Definition cadence_acs_matching_observation_senders
      (origin : Validator)
      (first_slot : nat)
      (observations : list CadenceAcsObservation)
      : list Validator :=
    List.map cao_sender
      (List.filter
         (fun obs =>
            bool_decide
              (cao_origin obs = origin /\
               cao_first_slot obs = first_slot))
         observations).

  Lemma cadence_acs_matching_observation_senders_spec
      (origin : Validator)
      (first_slot : nat)
      (sender : Validator)
      (observations : list CadenceAcsObservation) :
    In sender
      (cadence_acs_matching_observation_senders
         origin first_slot observations) <->
    In (mkCadenceAcsObservation origin first_slot sender) observations.
  Proof.
    unfold cadence_acs_matching_observation_senders.
    split.
    {
      intros Hin.
      apply in_map_iff in Hin.
      destruct Hin as [obs [Hsender Hfilter]].
      apply List.filter_In in Hfilter.
      destruct Hfilter as [Hobs Hmatch].
      apply bool_decide_eq_true_1 in Hmatch.
      destruct Hmatch as [Horigin Hfirst_slot].
      destruct obs as [obs_origin obs_first_slot obs_sender].
      simpl in *.
      subst.
      exact Hobs.
    }
    {
      intros Hin.
      apply in_map_iff.
      exists (mkCadenceAcsObservation origin first_slot sender).
      split.
      {
        reflexivity.
      }
      {
        apply List.filter_In.
        split.
        {
          exact Hin.
        }
        {
          apply bool_decide_eq_true_2.
          split; reflexivity.
        }
      }
    }
  Qed.

  Lemma cadence_acs_matching_observation_senders_length
      (origin : Validator)
      (first_slot : nat)
      (observations : list CadenceAcsObservation) :
    length
      (cadence_acs_matching_observation_senders
         origin first_slot observations) =
    cadence_acs_observation_count origin first_slot observations.
  Proof.
    induction observations as [| obs rest IH].
    {
      reflexivity.
    }
    {
      unfold cadence_acs_matching_observation_senders in *.
      simpl.
      case_bool_decide as Hmatch.
      {
        simpl.
        rewrite IH.
        reflexivity.
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma cadence_acs_matching_observation_senders_nodup
      (origin : Validator)
      (first_slot : nat)
      (observations : list CadenceAcsObservation) :
    cadence_acs_observations_nodup observations ->
    List.NoDup
      (cadence_acs_matching_observation_senders
         origin first_slot observations).
  Proof.
    induction observations as [| obs rest IH].
    {
      simpl.
      constructor.
    }
    {
      unfold cadence_acs_observations_nodup.
      simpl.
      intros Hnodup.
      inversion Hnodup as [| head tail Hnotin Htail_nodup];
        subst; clear Hnodup.
      destruct obs as [obs_origin obs_first_slot obs_sender].
      unfold cadence_acs_matching_observation_senders.
      simpl.
      case_bool_decide as Hmatch.
      {
        destruct Hmatch as [Horigin Hfirst_slot].
        simpl.
        subst.
        constructor.
        {
          intros Hin_sender.
          apply cadence_acs_matching_observation_senders_spec
            in Hin_sender.
          apply Hnotin.
          change
            (In
               (cadence_acs_observation_key
                  (mkCadenceAcsObservation
                     origin first_slot obs_sender))
               (List.map cadence_acs_observation_key rest)).
          apply in_map.
          exact Hin_sender.
        }
        {
          apply IH.
          unfold cadence_acs_observations_nodup.
          exact Htail_nodup.
        }
      }
      {
        apply IH.
        unfold cadence_acs_observations_nodup.
        exact Htail_nodup.
      }
    }
  Qed.

  Lemma cadence_acs_record_ready_observation_count_ge
      (target_origin : Validator) (target_first_slot : nat)
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_observation_count
      target_origin target_first_slot (cais_readies instance) <=
    cadence_acs_observation_count
      target_origin target_first_slot
      (cais_readies
         (cadence_acs_record_ready
            origin first_slot sender instance)).
  Proof.
    simpl.
    apply cadence_acs_observation_count_record_observation_ge.
  Qed.

  Lemma cadence_acs_send_ready_delivered_ready_quorum
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_send_ready
      validators me window origin first_slot instance =
      (instance', sent) ->
    cadence_acs_instance_delivered_ready_quorum instance ->
    cadence_acs_instance_delivered_ready_quorum instance'.
  Proof.
    intros Hsend Hquorum delivered_origin delivered_slot Hin.
    unfold cadence_acs_send_ready in Hsend.
    destruct
      (cadence_acs_member_validator origin (cais_sent_readies instance)).
    {
      inversion Hsend; subst; clear Hsend.
      exact (Hquorum delivered_origin delivered_slot Hin).
    }
    {
      inversion Hsend; subst; clear Hsend.
      simpl in Hin.
      simpl.
      eapply Nat.le_trans.
      {
        exact (Hquorum delivered_origin delivered_slot Hin).
      }
      {
        apply cadence_acs_observation_count_record_observation_ge.
      }
    }
  Qed.

  Lemma cadence_acs_mark_delivered_ready_quorum
      (origin : Validator) (first_slot : nat)
      (instance : CadenceAcsInstanceStateT) :
    cadence_quorum_size validators <=
    cadence_acs_observation_count
      origin first_slot (cais_readies instance) ->
    cadence_acs_instance_delivered_ready_quorum instance ->
    cadence_acs_instance_delivered_ready_quorum
      (cadence_acs_mark_delivered origin first_slot instance).
  Proof.
    intros Hnew Hquorum delivered_origin delivered_slot Hin.
    unfold cadence_acs_mark_delivered in *.
    destruct
      (cadence_acs_delivered_origin
         origin (cais_delivered instance)).
    {
      exact (Hquorum delivered_origin delivered_slot Hin).
    }
    {
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead; subst; clear Hhead.
        simpl.
        exact Hnew.
      }
      {
        simpl.
        exact (Hquorum delivered_origin delivered_slot Htail).
      }
    }
  Qed.

  Lemma cadence_acs_apply_thresholds_delivered_ready_quorum
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_apply_thresholds
      validators me window origin first_slot instance =
      (instance', sent) ->
    cadence_acs_instance_delivered_ready_quorum instance ->
    cadence_acs_instance_delivered_ready_quorum instance'.
  Proof.
    intros Happly Hquorum.
    unfold cadence_acs_apply_thresholds in Happly.
    destruct
      (bool_decide
         (cadence_quorum_size validators <=
          cadence_acs_observation_count
            origin first_slot (cais_echoes instance))).
    {
      destruct
        (cadence_acs_send_ready
           validators me window origin first_slot instance)
        as [instance1 sent1] eqn:Hsend_echo.
      assert
        (Hquorum1 :
          cadence_acs_instance_delivered_ready_quorum instance1).
      {
        eapply cadence_acs_send_ready_delivered_ready_quorum; eauto.
      }
      destruct
        (bool_decide
           (cadence_f_plus_one validators <=
            cadence_acs_observation_count
              origin first_slot (cais_readies instance1))).
      {
        destruct
          (cadence_acs_send_ready
             validators me window origin first_slot instance1)
          as [instance2 sent2] eqn:Hsend_ready.
        assert
          (Hquorum2 :
            cadence_acs_instance_delivered_ready_quorum instance2).
        {
          eapply cadence_acs_send_ready_delivered_ready_quorum; eauto.
        }
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance2)))
          eqn:Hready_quorum.
        {
          apply bool_decide_eq_true_1 in Hready_quorum.
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_ready_quorum;
            assumption.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hquorum2.
        }
      }
      {
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance1)))
          eqn:Hready_quorum.
        {
          apply bool_decide_eq_true_1 in Hready_quorum.
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_ready_quorum;
            assumption.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hquorum1.
        }
      }
    }
    {
      destruct
        (bool_decide
           (cadence_f_plus_one validators <=
            cadence_acs_observation_count
              origin first_slot (cais_readies instance))).
      {
        destruct
          (cadence_acs_send_ready
             validators me window origin first_slot instance)
          as [instance1 sent1] eqn:Hsend_ready.
        assert
          (Hquorum1 :
            cadence_acs_instance_delivered_ready_quorum instance1).
        {
          eapply cadence_acs_send_ready_delivered_ready_quorum; eauto.
        }
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance1)))
          eqn:Hready_quorum.
        {
          apply bool_decide_eq_true_1 in Hready_quorum.
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_ready_quorum;
            assumption.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hquorum1.
        }
      }
      {
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance)))
          eqn:Hready_quorum.
        {
          apply bool_decide_eq_true_1 in Hready_quorum.
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_ready_quorum;
            assumption.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hquorum.
        }
      }
    }
  Qed.

  Definition cadence_acs_state_delivered_ready_quorums
      (st : CadenceAcsStateT) : Prop :=
    forall window instance,
      In (window, instance) (cas_instances st) ->
      cadence_acs_instance_delivered_ready_quorum instance.

  Lemma cadence_acs_lookup_instance_delivered_ready_quorum_from_list
      (window : nat)
      (instances : list (nat * CadenceAcsInstanceStateT)) :
    (forall window' instance',
      In (window', instance') instances ->
      cadence_acs_instance_delivered_ready_quorum instance') ->
    cadence_acs_instance_delivered_ready_quorum
      (cadence_acs_lookup_instance window instances).
  Proof.
    induction instances as [| [window' instance'] rest IH]; simpl.
    {
      intros _ origin first_slot Hin.
      contradiction.
    }
    {
      intros Hquorums.
      case_bool_decide.
      {
        apply Hquorums with (window' := window').
        left; reflexivity.
      }
      {
        apply IH.
        intros other_window other_instance Hin.
        apply Hquorums with (window' := other_window).
        right; exact Hin.
      }
    }
  Qed.

  Lemma cadence_acs_lookup_instance_delivered_ready_quorum
      (window : nat) (st : CadenceAcsStateT) :
    cadence_acs_state_delivered_ready_quorums st ->
    cadence_acs_instance_delivered_ready_quorum
      (cadence_acs_lookup_instance window (cas_instances st)).
  Proof.
    intros Hstate.
    apply cadence_acs_lookup_instance_delivered_ready_quorum_from_list.
    exact Hstate.
  Qed.

  Lemma cadence_acs_put_instance_state_delivered_ready_quorums
      (window : nat)
      (instance : CadenceAcsInstanceStateT)
      (st : CadenceAcsStateT) :
    cadence_acs_state_delivered_ready_quorums st ->
    cadence_acs_instance_delivered_ready_quorum instance ->
    cadence_acs_state_delivered_ready_quorums
      (cadence_acs_put_instance window instance st).
  Proof.
    intros Hstate Hinstance other_window other_instance Hin.
    simpl in Hin.
    destruct Hin as [Hhead | Htail].
    {
      inversion Hhead; subst; clear Hhead.
      exact Hinstance.
    }
    {
      eapply Hstate; eauto.
    }
  Qed.

  Lemma cadence_acs_mark_proposed_delivered_ready_quorum
      (first_slot : nat)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_instance_delivered_ready_quorum instance ->
    cadence_acs_instance_delivered_ready_quorum
      (cadence_acs_mark_proposed first_slot instance).
  Proof.
    simpl.
    auto.
  Qed.

  Lemma cadence_acs_mark_echo_sent_delivered_ready_quorum
      (origin : Validator)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_instance_delivered_ready_quorum instance ->
    cadence_acs_instance_delivered_ready_quorum
      (cadence_acs_mark_echo_sent origin instance).
  Proof.
    unfold cadence_acs_mark_echo_sent.
    destruct
      (cadence_acs_member_validator
         origin (cais_sent_echoes instance)); simpl; auto.
  Qed.

  Lemma cadence_acs_record_echo_delivered_ready_quorum
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_instance_delivered_ready_quorum instance ->
    cadence_acs_instance_delivered_ready_quorum
      (cadence_acs_record_echo origin first_slot sender instance).
  Proof.
    simpl.
    auto.
  Qed.

  Lemma cadence_acs_record_ready_delivered_ready_quorum
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_instance_delivered_ready_quorum instance ->
    cadence_acs_instance_delivered_ready_quorum
      (cadence_acs_record_ready origin first_slot sender instance).
  Proof.
    intros Hquorum delivered_origin delivered_slot Hin.
    simpl in Hin.
    simpl.
    eapply Nat.le_trans.
    {
      exact (Hquorum delivered_origin delivered_slot Hin).
    }
    {
      apply cadence_acs_observation_count_record_observation_ge.
    }
  Qed.

  Lemma cadence_acs_mark_decided_delivered_ready_quorum
      (instance : CadenceAcsInstanceStateT) :
    cadence_acs_instance_delivered_ready_quorum instance ->
    cadence_acs_instance_delivered_ready_quorum
      (cadence_acs_mark_decided instance).
  Proof.
    simpl.
    auto.
  Qed.

  Lemma cadence_acs_maybe_decide_delivered_ready_quorum
      (window : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (outputs : list CadenceAcsOutputT) :
    cadence_acs_maybe_decide validators window instance =
      (outputs, instance') ->
    cadence_acs_instance_delivered_ready_quorum instance ->
    cadence_acs_instance_delivered_ready_quorum instance'.
  Proof.
    intros Hdecide Hquorum.
    unfold cadence_acs_maybe_decide in Hdecide.
    case_bool_decide.
    {
      inversion Hdecide; subst; clear Hdecide.
      apply cadence_acs_mark_decided_delivered_ready_quorum.
      exact Hquorum.
    }
    {
      inversion Hdecide; subst; clear Hdecide.
      exact Hquorum.
    }
  Qed.

  Lemma cadence_acs_handle_input_state_delivered_ready_quorums
      (me : Validator)
      (inp : CadenceAcsInput)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_handle_input validators me inp st =
      (outputs, st', sent) ->
    cadence_acs_state_delivered_ready_quorums st ->
    cadence_acs_state_delivered_ready_quorums st'.
  Proof.
    intros Hhandle Hstate.
    destruct inp as [window first_slot].
    simpl in Hhandle.
    destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
    2: {
      inversion Hhandle; subst; clear Hhandle.
      exact Hstate.
    }
    destruct
      (cais_own_estimate
         (cadence_acs_lookup_instance window (cas_instances st)))
      as [estimate |] eqn:Hestimate.
    {
      inversion Hhandle; subst; clear Hhandle.
      exact Hstate.
    }
    {
      destruct
        (cadence_acs_apply_thresholds
           validators me window me first_slot
           (cadence_acs_record_echo me first_slot me
              (cadence_acs_mark_echo_sent me
                 (cadence_acs_mark_proposed first_slot
                    (cadence_acs_lookup_instance
                       window (cas_instances st))))))
        as [instance' threshold_sent] eqn:Hthreshold.
      inversion Hhandle; subst; clear Hhandle.
      apply cadence_acs_put_instance_state_delivered_ready_quorums.
      {
        exact Hstate.
      }
      {
        eapply cadence_acs_apply_thresholds_delivered_ready_quorum.
        {
          exact Hthreshold.
        }
        {
          apply cadence_acs_record_echo_delivered_ready_quorum.
          apply cadence_acs_mark_echo_sent_delivered_ready_quorum.
          apply cadence_acs_mark_proposed_delivered_ready_quorum.
          apply cadence_acs_lookup_instance_delivered_ready_quorum.
          exact Hstate.
        }
      }
    }
  Qed.

  Lemma cadence_acs_handle_message_state_delivered_ready_quorums
      (me src : Validator)
      (msg : CadenceAcsMessageT)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_handle_message validators me src msg st =
      (outputs, st', sent) ->
    cadence_acs_state_delivered_ready_quorums st ->
    cadence_acs_state_delivered_ready_quorums st'.
  Proof.
    intros Hhandle Hstate.
    destruct msg as
      [window sender first_slot
      | window origin first_slot echo_sender
      | window origin first_slot ready_sender];
      simpl in Hhandle.
    {
      destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      destruct (bool_decide (src = sender)).
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      destruct
        (cadence_acs_member_validator
           sender
           (cais_sent_echoes
              (cadence_acs_lookup_instance window (cas_instances st))))
        eqn:Hsent_echo.
      {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      destruct
        (cadence_acs_apply_thresholds
           validators me window sender first_slot
           (cadence_acs_record_echo sender first_slot me
              (cadence_acs_mark_echo_sent sender
                 (cadence_acs_lookup_instance
                    window (cas_instances st)))))
        as [instance' threshold_sent] eqn:Hthreshold.
      inversion Hhandle; subst; clear Hhandle.
      apply cadence_acs_put_instance_state_delivered_ready_quorums.
      {
        exact Hstate.
      }
      {
        eapply cadence_acs_apply_thresholds_delivered_ready_quorum.
        {
          exact Hthreshold.
        }
        {
          apply cadence_acs_record_echo_delivered_ready_quorum.
          apply cadence_acs_mark_echo_sent_delivered_ready_quorum.
          apply cadence_acs_lookup_instance_delivered_ready_quorum.
          exact Hstate.
        }
      }
    }
    {
      destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      destruct (bool_decide (src = echo_sender)).
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      destruct
        (cadence_acs_apply_thresholds
           validators me window origin first_slot
           (cadence_acs_record_echo
              origin first_slot echo_sender
              (cadence_acs_lookup_instance window (cas_instances st))))
        as [instance' threshold_sent] eqn:Hthreshold.
      inversion Hhandle; subst; clear Hhandle.
      apply cadence_acs_put_instance_state_delivered_ready_quorums.
      {
        exact Hstate.
      }
      {
        eapply cadence_acs_apply_thresholds_delivered_ready_quorum.
        {
          exact Hthreshold.
        }
        {
          apply cadence_acs_record_echo_delivered_ready_quorum.
          apply cadence_acs_lookup_instance_delivered_ready_quorum.
          exact Hstate.
        }
      }
    }
    {
      destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      destruct (bool_decide (src = ready_sender)).
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      destruct
        (cadence_acs_apply_thresholds
           validators me window origin first_slot
           (cadence_acs_record_ready
              origin first_slot ready_sender
              (cadence_acs_lookup_instance window (cas_instances st))))
        as [instance' threshold_sent] eqn:Hthreshold.
      inversion Hhandle; subst; clear Hhandle.
      apply cadence_acs_put_instance_state_delivered_ready_quorums.
      {
        exact Hstate.
      }
      {
        eapply cadence_acs_apply_thresholds_delivered_ready_quorum.
        {
          exact Hthreshold.
        }
        {
          apply cadence_acs_record_ready_delivered_ready_quorum.
          apply cadence_acs_lookup_instance_delivered_ready_quorum.
          exact Hstate.
        }
      }
    }
  Qed.

  Lemma cadence_acs_handle_decide_timer_state_delivered_ready_quorums
      (window : nat)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT) :
    cadence_acs_handle_decide_timer validators window st =
      (outputs, st') ->
    cadence_acs_state_delivered_ready_quorums st ->
    cadence_acs_state_delivered_ready_quorums st'.
  Proof.
    intros Htimer Hstate.
    unfold cadence_acs_handle_decide_timer in Htimer.
    destruct
      (cadence_acs_maybe_decide
         validators window
         (cadence_acs_lookup_instance window (cas_instances st)))
      as [outputs' instance'] eqn:Hdecide.
    inversion Htimer; subst; clear Htimer.
    apply cadence_acs_put_instance_state_delivered_ready_quorums.
    {
      exact Hstate.
    }
    {
      eapply cadence_acs_maybe_decide_delivered_ready_quorum.
      {
        exact Hdecide.
      }
      {
        apply cadence_acs_lookup_instance_delivered_ready_quorum.
        exact Hstate.
      }
    }
  Qed.

  Lemma cadence_acs_lookup_instance_nodup_from_list
      (window : nat)
      (instances : list (nat * CadenceAcsInstanceStateT)) :
    (forall window' instance',
      In (window', instance') instances ->
      List.NoDup (List.map fst (cais_delivered instance'))) ->
    List.NoDup
      (List.map fst
         (cais_delivered
            (cadence_acs_lookup_instance window instances))).
  Proof.
    induction instances as [| [window' instance'] rest IH]; simpl.
    {
      intros _.
      constructor.
    }
    {
      intros Hnodup_all.
      case_bool_decide.
      {
        apply Hnodup_all with (window' := window').
        left; reflexivity.
      }
      {
        apply IH.
        intros other_window other_instance Hin.
        apply Hnodup_all with (window' := other_window).
        right; exact Hin.
      }
    }
  Qed.

  Lemma cadence_acs_lookup_instance_nodup
      (window : nat) (st : CadenceAcsStateT) :
    cadence_acs_state_delivered_origins_nodup st ->
    List.NoDup
      (List.map fst
         (cais_delivered
            (cadence_acs_lookup_instance window (cas_instances st)))).
  Proof.
    intros Hstate.
    apply cadence_acs_lookup_instance_nodup_from_list.
    exact Hstate.
  Qed.

  Lemma cadence_acs_put_instance_state_nodup
      (window : nat)
      (instance : CadenceAcsInstanceStateT)
      (st : CadenceAcsStateT) :
    cadence_acs_state_delivered_origins_nodup st ->
    List.NoDup (List.map fst (cais_delivered instance)) ->
    cadence_acs_state_delivered_origins_nodup
      (cadence_acs_put_instance window instance st).
  Proof.
    intros Hstate Hinstance other_window other_instance Hin.
    simpl in Hin.
    destruct Hin as [Hhead | Htail].
    {
      inversion Hhead; subst; clear Hhead.
      exact Hinstance.
    }
    {
      eapply Hstate; eauto.
    }
  Qed.

  Lemma cadence_acs_mark_proposed_nodup_delivered_origins
      (first_slot : nat)
      (instance : CadenceAcsInstanceStateT) :
    List.NoDup (List.map fst (cais_delivered instance)) ->
    List.NoDup
      (List.map fst
         (cais_delivered
            (cadence_acs_mark_proposed first_slot instance))).
  Proof.
    simpl.
    auto.
  Qed.

  Lemma cadence_acs_mark_echo_sent_nodup_delivered_origins
      (origin : Validator)
      (instance : CadenceAcsInstanceStateT) :
    List.NoDup (List.map fst (cais_delivered instance)) ->
    List.NoDup
      (List.map fst
         (cais_delivered
            (cadence_acs_mark_echo_sent origin instance))).
  Proof.
    unfold cadence_acs_mark_echo_sent.
    destruct
      (cadence_acs_member_validator
         origin (cais_sent_echoes instance)); simpl; auto.
  Qed.

  Lemma cadence_acs_record_echo_nodup_delivered_origins
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (instance : CadenceAcsInstanceStateT) :
    List.NoDup (List.map fst (cais_delivered instance)) ->
    List.NoDup
      (List.map fst
         (cais_delivered
            (cadence_acs_record_echo
               origin first_slot sender instance))).
  Proof.
    simpl.
    auto.
  Qed.

  Lemma cadence_acs_record_ready_nodup_delivered_origins
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (instance : CadenceAcsInstanceStateT) :
    List.NoDup (List.map fst (cais_delivered instance)) ->
    List.NoDup
      (List.map fst
         (cais_delivered
            (cadence_acs_record_ready
               origin first_slot sender instance))).
  Proof.
    simpl.
    auto.
  Qed.

  Lemma cadence_acs_mark_decided_nodup_delivered_origins
      (instance : CadenceAcsInstanceStateT) :
    List.NoDup (List.map fst (cais_delivered instance)) ->
    List.NoDup
      (List.map fst
         (cais_delivered (cadence_acs_mark_decided instance))).
  Proof.
    simpl.
    auto.
  Qed.

  Lemma cadence_acs_maybe_decide_nodup_delivered_origins
      (window : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (outputs : list CadenceAcsOutputT) :
    cadence_acs_maybe_decide validators window instance =
      (outputs, instance') ->
    List.NoDup (List.map fst (cais_delivered instance)) ->
    List.NoDup (List.map fst (cais_delivered instance')).
  Proof.
    intros Hdecide Hnodup.
    unfold cadence_acs_maybe_decide in Hdecide.
    case_bool_decide.
    {
      inversion Hdecide; subst; clear Hdecide.
      apply cadence_acs_mark_decided_nodup_delivered_origins.
      exact Hnodup.
    }
    {
      inversion Hdecide; subst; clear Hdecide.
      exact Hnodup.
    }
  Qed.

  Lemma cadence_acs_handle_input_state_nodup
      (me : Validator)
      (inp : CadenceAcsInput)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_handle_input validators me inp st =
      (outputs, st', sent) ->
    cadence_acs_state_delivered_origins_nodup st ->
    cadence_acs_state_delivered_origins_nodup st'.
  Proof.
    intros Hhandle Hstate.
    destruct inp as [window first_slot].
    simpl in Hhandle.
    destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
    2: {
      inversion Hhandle; subst; clear Hhandle.
      exact Hstate.
    }
    destruct
      (cais_own_estimate
         (cadence_acs_lookup_instance window (cas_instances st)))
      as [estimate |] eqn:Hestimate.
    {
      inversion Hhandle; subst; clear Hhandle.
      exact Hstate.
    }
    {
      destruct
        (cadence_acs_apply_thresholds
           validators me window me first_slot
           (cadence_acs_record_echo me first_slot me
              (cadence_acs_mark_echo_sent me
                 (cadence_acs_mark_proposed first_slot
                    (cadence_acs_lookup_instance
                       window (cas_instances st))))))
        as [instance' threshold_sent] eqn:Hthreshold.
      inversion Hhandle; subst; clear Hhandle.
      apply cadence_acs_put_instance_state_nodup.
      {
        exact Hstate.
      }
      {
        eapply cadence_acs_apply_thresholds_nodup_delivered_origins.
        {
          exact Hthreshold.
        }
        {
          repeat
            match goal with
            | |- List.NoDup
                (List.map fst
                   (cais_delivered
                      (cadence_acs_record_echo _ _ _ _))) =>
                apply cadence_acs_record_echo_nodup_delivered_origins
            | |- List.NoDup
                (List.map fst
                   (cais_delivered
                      (cadence_acs_mark_echo_sent _ _))) =>
                apply cadence_acs_mark_echo_sent_nodup_delivered_origins
            | |- List.NoDup
                (List.map fst
                   (cais_delivered
                      (cadence_acs_mark_proposed _ _))) =>
                apply cadence_acs_mark_proposed_nodup_delivered_origins
            end.
          apply cadence_acs_lookup_instance_nodup.
          exact Hstate.
        }
      }
    }
  Qed.

  Lemma cadence_acs_handle_message_state_nodup
      (me src : Validator)
      (msg : CadenceAcsMessageT)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    cadence_acs_handle_message validators me src msg st =
      (outputs, st', sent) ->
    cadence_acs_state_delivered_origins_nodup st ->
    cadence_acs_state_delivered_origins_nodup st'.
  Proof.
    intros Hhandle Hstate.
    destruct msg as
      [window sender first_slot
      | window origin first_slot echo_sender
      | window origin first_slot ready_sender];
      simpl in Hhandle.
    {
      destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      case_bool_decide as Hsrc.
      {
        destruct
          (cadence_acs_member_validator
             sender
             (cais_sent_echoes
                (cadence_acs_lookup_instance
                   window (cas_instances st)))) eqn:Hsent_echo.
        {
          inversion Hhandle; subst; clear Hhandle.
          exact Hstate.
        }
        {
          destruct
            (cadence_acs_apply_thresholds
               validators me window sender first_slot
               (cadence_acs_record_echo sender first_slot me
                  (cadence_acs_mark_echo_sent sender
                     (cadence_acs_lookup_instance
                        window (cas_instances st)))))
            as [instance' threshold_sent] eqn:Hthreshold.
          inversion Hhandle; subst; clear Hhandle.
          apply cadence_acs_put_instance_state_nodup.
          {
            exact Hstate.
          }
          {
            eapply cadence_acs_apply_thresholds_nodup_delivered_origins.
            {
              exact Hthreshold.
            }
            {
              apply cadence_acs_record_echo_nodup_delivered_origins.
              apply cadence_acs_mark_echo_sent_nodup_delivered_origins.
              apply cadence_acs_lookup_instance_nodup.
              exact Hstate.
            }
          }
        }
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
    }
    {
      destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      case_bool_decide as Hsrc.
      {
        destruct
          (cadence_acs_apply_thresholds
             validators me window origin first_slot
             (cadence_acs_record_echo
                origin first_slot echo_sender
                (cadence_acs_lookup_instance
                   window (cas_instances st))))
          as [instance' threshold_sent] eqn:Hthreshold.
        inversion Hhandle; subst; clear Hhandle.
        apply cadence_acs_put_instance_state_nodup.
        {
          exact Hstate.
        }
        {
          eapply cadence_acs_apply_thresholds_nodup_delivered_origins.
          {
            exact Hthreshold.
          }
          {
            apply cadence_acs_record_echo_nodup_delivered_origins.
            apply cadence_acs_lookup_instance_nodup.
            exact Hstate.
          }
        }
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
    }
    {
      destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      case_bool_decide as Hsrc.
      {
        destruct
          (cadence_acs_apply_thresholds
             validators me window origin first_slot
             (cadence_acs_record_ready
                origin first_slot ready_sender
                (cadence_acs_lookup_instance
                   window (cas_instances st))))
          as [instance' threshold_sent] eqn:Hthreshold.
        inversion Hhandle; subst; clear Hhandle.
        apply cadence_acs_put_instance_state_nodup.
        {
          exact Hstate.
        }
        {
          eapply cadence_acs_apply_thresholds_nodup_delivered_origins.
          {
            exact Hthreshold.
          }
          {
            apply cadence_acs_record_ready_nodup_delivered_origins.
            apply cadence_acs_lookup_instance_nodup.
            exact Hstate.
          }
        }
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
    }
  Qed.

  Lemma cadence_acs_handle_decide_timer_state_nodup
      (window : nat)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT) :
    cadence_acs_handle_decide_timer validators window st =
      (outputs, st') ->
    cadence_acs_state_delivered_origins_nodup st ->
    cadence_acs_state_delivered_origins_nodup st'.
  Proof.
    intros Htimer Hstate.
    unfold cadence_acs_handle_decide_timer in Htimer.
    destruct
      (cadence_acs_maybe_decide
         validators window
         (cadence_acs_lookup_instance window (cas_instances st)))
      as [outputs0 instance'] eqn:Hdecide.
    inversion Htimer; subst; clear Htimer.
    apply cadence_acs_put_instance_state_nodup.
    {
      exact Hstate.
    }
    {
      eapply cadence_acs_maybe_decide_nodup_delivered_origins.
      {
        exact Hdecide.
      }
      {
        apply cadence_acs_lookup_instance_nodup.
        exact Hstate.
      }
    }
  Qed.

  Lemma cadence_acs_maybe_decide_outputs_delivered
      (window : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (outputs : list CadenceAcsOutputT)
      (pairs : list (Validator * nat)) :
    cadence_acs_maybe_decide validators window instance =
      (outputs, instance') ->
    In (CAcsOutputDecided window pairs) outputs ->
    pairs = cais_delivered instance.
  Proof.
    intros Hdecide Hin.
    unfold cadence_acs_maybe_decide in Hdecide.
    case_bool_decide.
    {
      inversion Hdecide; subst; clear Hdecide.
      simpl in Hin.
      destruct Hin as [Hhead | Hnil].
      {
        inversion Hhead; reflexivity.
      }
      {
        contradiction.
      }
    }
    {
      inversion Hdecide; subst; clear Hdecide.
      contradiction.
    }
  Qed.

  Lemma cadence_acs_maybe_decide_outputs_window
      (timer_window output_window : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (outputs : list CadenceAcsOutputT)
      (pairs : list (Validator * nat)) :
    cadence_acs_maybe_decide validators timer_window instance =
      (outputs, instance') ->
    In (CAcsOutputDecided output_window pairs) outputs ->
    output_window = timer_window.
  Proof.
    intros Hdecide Hin.
    unfold cadence_acs_maybe_decide in Hdecide.
    case_bool_decide.
    {
      inversion Hdecide; subst; clear Hdecide.
      simpl in Hin.
      destruct Hin as [Hhead | Hnil].
      {
        inversion Hhead; reflexivity.
      }
      {
        contradiction.
      }
    }
    {
      inversion Hdecide; subst; clear Hdecide.
      contradiction.
    }
  Qed.

  Lemma cadence_acs_maybe_decide_outputs_singleton
      (timer_window output_window : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (outputs : list CadenceAcsOutputT)
      (pairs : list (Validator * nat)) :
    cadence_acs_maybe_decide validators timer_window instance =
      (outputs, instance') ->
    In (CAcsOutputDecided output_window pairs) outputs ->
    outputs = [CAcsOutputDecided output_window pairs].
  Proof.
    intros Hdecide Hin.
    unfold cadence_acs_maybe_decide in Hdecide.
    case_bool_decide.
    {
      inversion Hdecide; subst; clear Hdecide.
      simpl in Hin.
      destruct Hin as [Hhead | Hnil].
      {
        inversion Hhead; reflexivity.
      }
      {
        contradiction.
      }
    }
    {
      inversion Hdecide; subst; clear Hdecide.
      contradiction.
    }
  Qed.

  Lemma cadence_acs_maybe_decide_outputs_quorum
      (window : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (outputs : list CadenceAcsOutputT)
      (pairs : list (Validator * nat)) :
    cadence_acs_maybe_decide validators window instance =
      (outputs, instance') ->
    In (CAcsOutputDecided window pairs) outputs ->
    cadence_quorum_size validators <= length pairs.
  Proof.
    intros Hdecide Hin.
    unfold cadence_acs_maybe_decide in Hdecide.
    case_bool_decide as Hready.
    {
      destruct Hready as [_ Hquorum].
      inversion Hdecide; subst; clear Hdecide.
      simpl in Hin.
      destruct Hin as [Hhead | Hnil].
      {
        inversion Hhead; subst; clear Hhead.
        exact Hquorum.
      }
      {
        contradiction.
      }
    }
    {
      inversion Hdecide; subst; clear Hdecide.
      contradiction.
    }
  Qed.

  Lemma cadence_acs_handle_decide_timer_outputs_delivered
      (window : nat)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (pairs : list (Validator * nat)) :
    cadence_acs_handle_decide_timer validators window st =
      (outputs, st') ->
    In (CAcsOutputDecided window pairs) outputs ->
    pairs =
      cais_delivered
        (cadence_acs_lookup_instance window (cas_instances st)).
  Proof.
    intros Htimer Hin.
    unfold cadence_acs_handle_decide_timer in Htimer.
    destruct
      (cadence_acs_maybe_decide
         validators window
         (cadence_acs_lookup_instance window (cas_instances st)))
      as [decide_outputs instance'] eqn:Hdecide.
    inversion Htimer; subst; clear Htimer.
    eapply cadence_acs_maybe_decide_outputs_delivered.
    {
      exact Hdecide.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_acs_maybe_decide_outputs_ready_quorum
      (window : nat)
      (instance instance' : CadenceAcsInstanceStateT)
      (outputs : list CadenceAcsOutputT)
      (pairs : list (Validator * nat))
      (origin : Validator) (first_slot : nat) :
    cadence_acs_maybe_decide validators window instance =
      (outputs, instance') ->
    In (CAcsOutputDecided window pairs) outputs ->
    In (origin, first_slot) pairs ->
    cadence_acs_instance_delivered_ready_quorum instance ->
    cadence_quorum_size validators <=
    cadence_acs_observation_count
      origin first_slot (cais_readies instance).
  Proof.
    intros Hdecide Hin Hpair Hquorum.
    assert (Hpairs : pairs = cais_delivered instance).
    {
      eapply cadence_acs_maybe_decide_outputs_delivered.
      {
        exact Hdecide.
      }
      {
        exact Hin.
      }
    }
    subst pairs.
    exact (Hquorum origin first_slot Hpair).
  Qed.

  Lemma cadence_acs_handle_decide_timer_outputs_ready_quorum
      (window : nat)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (pairs : list (Validator * nat))
      (origin : Validator) (first_slot : nat) :
    cadence_acs_handle_decide_timer validators window st =
      (outputs, st') ->
    In (CAcsOutputDecided window pairs) outputs ->
    In (origin, first_slot) pairs ->
    cadence_acs_state_delivered_ready_quorums st ->
    cadence_quorum_size validators <=
    cadence_acs_observation_count
      origin first_slot
      (cais_readies
         (cadence_acs_lookup_instance window (cas_instances st))).
  Proof.
    intros Htimer Hin Hpair Hstate.
    unfold cadence_acs_handle_decide_timer in Htimer.
    destruct
      (cadence_acs_maybe_decide
         validators window
         (cadence_acs_lookup_instance window (cas_instances st)))
      as [decide_outputs instance'] eqn:Hdecide.
    inversion Htimer; subst; clear Htimer.
    eapply cadence_acs_maybe_decide_outputs_ready_quorum.
    {
      exact Hdecide.
    }
    {
      exact Hin.
    }
    {
      exact Hpair.
    }
    {
      apply cadence_acs_lookup_instance_delivered_ready_quorum.
      exact Hstate.
    }
  Qed.

  Lemma cadence_acs_handle_decide_timer_outputs_window
      (timer_window output_window : nat)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (pairs : list (Validator * nat)) :
    cadence_acs_handle_decide_timer validators timer_window st =
      (outputs, st') ->
    In (CAcsOutputDecided output_window pairs) outputs ->
    output_window = timer_window.
  Proof.
    intros Htimer Hin.
    unfold cadence_acs_handle_decide_timer in Htimer.
    destruct
      (cadence_acs_maybe_decide
         validators timer_window
         (cadence_acs_lookup_instance timer_window (cas_instances st)))
      as [decide_outputs instance'] eqn:Hdecide.
    inversion Htimer; subst; clear Htimer.
    eapply cadence_acs_maybe_decide_outputs_window.
    {
      exact Hdecide.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_acs_handle_decide_timer_outputs_singleton
      (timer_window output_window : nat)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (pairs : list (Validator * nat)) :
    cadence_acs_handle_decide_timer validators timer_window st =
      (outputs, st') ->
    In (CAcsOutputDecided output_window pairs) outputs ->
    outputs = [CAcsOutputDecided output_window pairs].
  Proof.
    intros Htimer Hin.
    unfold cadence_acs_handle_decide_timer in Htimer.
    destruct
      (cadence_acs_maybe_decide
         validators timer_window
         (cadence_acs_lookup_instance timer_window (cas_instances st)))
      as [decide_outputs instance'] eqn:Hdecide.
    inversion Htimer; subst; clear Htimer.
    eapply cadence_acs_maybe_decide_outputs_singleton.
    {
      exact Hdecide.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_acs_handle_decide_timer_outputs_quorum
      (window : nat)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (pairs : list (Validator * nat)) :
    cadence_acs_handle_decide_timer validators window st =
      (outputs, st') ->
    In (CAcsOutputDecided window pairs) outputs ->
    cadence_quorum_size validators <= length pairs.
  Proof.
    intros Htimer Hin.
    unfold cadence_acs_handle_decide_timer in Htimer.
    destruct
      (cadence_acs_maybe_decide
         validators window
         (cadence_acs_lookup_instance window (cas_instances st)))
      as [decide_outputs instance'] eqn:Hdecide.
    inversion Htimer; subst; clear Htimer.
    eapply cadence_acs_maybe_decide_outputs_quorum.
    {
      exact Hdecide.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_acs_handle_decide_timer_outputs_nodup
      (window : nat)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (pairs : list (Validator * nat)) :
    cadence_acs_handle_decide_timer validators window st =
      (outputs, st') ->
    In (CAcsOutputDecided window pairs) outputs ->
    cadence_acs_state_delivered_origins_nodup st ->
    List.NoDup (List.map fst pairs).
  Proof.
    intros Htimer Hin Hnodup.
    unfold cadence_acs_handle_decide_timer in Htimer.
    destruct
      (cadence_acs_maybe_decide
         validators window
         (cadence_acs_lookup_instance window (cas_instances st)))
      as [decide_outputs instance'] eqn:Hdecide.
    inversion Htimer; subst; clear Htimer.
    assert
      (Hdelivered :
        pairs =
        cais_delivered
          (cadence_acs_lookup_instance window (cas_instances st))).
    {
      eapply cadence_acs_maybe_decide_outputs_delivered.
      {
        exact Hdecide.
      }
      {
        exact Hin.
      }
    }
    rewrite Hdelivered.
    apply cadence_acs_lookup_instance_nodup.
    exact Hnodup.
  Qed.

  Lemma cadence_feed_acs_decisions_preserves_acs_output
      (now : LocalTime)
      (acs_outputs : list CadenceAcsOutputT)
      (conductor : AcsConductorStateT)
      (window : nat)
      (pairs : list (Validator * nat))
      (cadence_outputs : list CadenceOutputT)
      (conductor' : AcsConductorStateT)
      (timers : list (timer_command CadenceTimerT)) :
    In (CAcsOutputDecided window pairs) acs_outputs ->
    cadence_feed_acs_decisions
      conductor_config now acs_outputs conductor =
      (cadence_outputs, conductor', timers) ->
    In (COutputAcs (CAcsOutputDecided window pairs)) cadence_outputs.
  Proof.
    revert conductor cadence_outputs conductor' timers.
    induction acs_outputs as [| acs_output rest IH]; simpl.
    {
      contradiction.
    }
    intros conductor cadence_outputs conductor' timers Hin Hfeed.
    destruct acs_output as [head_window head_pairs].
    simpl in Hin.
    destruct Hin as [Hhead | Htail].
    {
      inversion Hhead; subst; clear Hhead.
      destruct
        (acs_conductor_after_decision
           conductor_config window pairs now conductor)
        as [conductor_outputs conductor1].
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig
           conductor_outputs)
        as [scheduled_outputs scheduled_timers].
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig
           conductor_config now rest conductor1)
        as [[rest_outputs conductor2] rest_timers].
      inversion Hfeed; subst; clear Hfeed.
      simpl.
      left; reflexivity.
    }
    {
      destruct
        (acs_conductor_after_decision
           conductor_config head_window head_pairs now conductor)
        as [conductor_outputs conductor1].
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig
           conductor_outputs)
        as [scheduled_outputs scheduled_timers].
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig
           conductor_config now rest conductor1)
        as [[rest_outputs conductor2] rest_timers] eqn:Hrest.
      inversion Hfeed; subst; clear Hfeed.
      simpl.
      right.
      apply in_or_app.
      right.
      eapply IH.
      {
        exact Htail.
      }
      {
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_finish_acs_step_preserves_acs_output
      (now : LocalTime)
      (acs_outputs : list CadenceAcsOutputT)
      (chorus : @McpLocalState
                  Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (window : nat)
      (pairs : list (Validator * nat))
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    In (CAcsOutputDecided window pairs) acs_outputs ->
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (cadence_outputs, st', timers) ->
    In (COutputAcs (CAcsOutputDecided window pairs)) cadence_outputs.
  Proof.
    intros Hin Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers] eqn:Hfeed.
    inversion Hfinish; subst; clear Hfinish.
    eapply cadence_feed_acs_decisions_preserves_acs_output.
    {
      exact Hin.
    }
    {
      exact Hfeed.
    }
  Qed.

  Lemma cadence_route_conductor_schedule_outputs_no_acs_decision
      (conductor_outputs : list AcsConductorOutputT)
      (cadence_outputs : list CadenceOutputT)
      (timers : list (timer_command CadenceTimerT))
      (window : nat)
      (pairs : list (Validator * nat)) :
    cadence_route_conductor_schedule_outputs conductor_outputs =
      (cadence_outputs, timers) ->
    ~ In (COutputAcs (CAcsOutputDecided window pairs)) cadence_outputs.
  Proof.
    revert cadence_outputs timers.
    induction conductor_outputs as [| conductor_output rest IH].
    {
      simpl.
      intros cadence_outputs timers Hroute Hin.
      inversion Hroute; subst.
      contradiction.
    }
    {
      intros cadence_outputs timers Hroute Hin.
      simpl in Hroute.
      destruct conductor_output as [scheduled_slot scheduled_not_before
                                   | proposed_window proposed_first_slot].
      {
        destruct
          (@cadence_route_conductor_schedule_outputs
             Validator Payload Root Sig rest)
          as [rest_outputs rest_timers] eqn:Hrest.
        inversion Hroute; subst.
        change
          (In
             (@COutputAcs Validator Payload Root Sig
                (CAcsOutputDecided window pairs))
             (COutputConductor
                (AcsCOutputScheduleOpen
                   scheduled_slot scheduled_not_before) ::
              rest_outputs)) in Hin.
        destruct Hin as [Hhead | Htail].
        {
          discriminate.
        }
        {
          eapply IH.
          {
            reflexivity.
          }
          {
            exact Htail.
          }
        }
      }
      {
        destruct
          (@cadence_route_conductor_schedule_outputs
             Validator Payload Root Sig rest)
          as [rest_outputs rest_timers] eqn:Hrest.
        inversion Hroute; subst.
        change
          (In
             (@COutputAcs Validator Payload Root Sig
                (CAcsOutputDecided window pairs))
             (COutputConductor
                (AcsCOutputAcsPropose
                   proposed_window proposed_first_slot) ::
              rest_outputs)) in Hin.
        destruct Hin as [Hhead | Htail].
        {
          discriminate.
        }
        {
          eapply IH.
          {
            reflexivity.
          }
          {
            exact Htail.
          }
        }
      }
    }
  Qed.

  Lemma cadence_feed_acs_decisions_acs_output_source
      (now : LocalTime)
      (acs_outputs : list CadenceAcsOutputT)
      (conductor : AcsConductorStateT)
      (window : nat)
      (pairs : list (Validator * nat))
      (cadence_outputs : list CadenceOutputT)
      (conductor' : AcsConductorStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_feed_acs_decisions
      conductor_config now acs_outputs conductor =
      (cadence_outputs, conductor', timers) ->
    In (COutputAcs (CAcsOutputDecided window pairs)) cadence_outputs ->
    In (CAcsOutputDecided window pairs) acs_outputs.
  Proof.
    revert conductor cadence_outputs conductor' timers.
    induction acs_outputs as [| acs_output rest IH].
    {
      simpl.
      intros conductor cadence_outputs conductor' timers Hfeed Hin.
      inversion Hfeed; subst; clear Hfeed.
      contradiction.
    }
    {
      intros conductor cadence_outputs conductor' timers Hfeed Hin.
      destruct acs_output as [head_window head_pairs].
      simpl in Hfeed.
      destruct
        (acs_conductor_after_decision
           conductor_config head_window head_pairs now conductor)
        as [conductor_outputs conductor1].
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig conductor_outputs)
        as [scheduled_outputs scheduled_timers] eqn:Hscheduled.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig
           conductor_config now rest conductor1)
        as [[rest_outputs conductor2] rest_timers] eqn:Hrest.
      inversion Hfeed; subst; clear Hfeed.
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead; subst; clear Hhead.
        left; reflexivity.
      }
      {
        apply in_app_or in Htail.
        destruct Htail as [Hscheduled_in | Hrest_in].
        {
          exfalso.
          eapply cadence_route_conductor_schedule_outputs_no_acs_decision.
          {
            exact Hscheduled.
          }
          {
            exact Hscheduled_in.
          }
        }
        {
          right.
          eapply IH.
          {
            exact Hrest.
          }
          {
            exact Hrest_in.
          }
        }
      }
    }
  Qed.

  Lemma cadence_finish_acs_step_acs_output_source
      (now : LocalTime)
      (acs_outputs : list CadenceAcsOutputT)
      (chorus : @McpLocalState
                  Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (window : nat)
      (pairs : list (Validator * nat))
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (cadence_outputs, st', timers) ->
    In (COutputAcs (CAcsOutputDecided window pairs)) cadence_outputs ->
    In (CAcsOutputDecided window pairs) acs_outputs.
  Proof.
    intros Hfinish Hin.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers] eqn:Hfeed.
    inversion Hfinish; subst; clear Hfinish.
    eapply cadence_feed_acs_decisions_acs_output_source.
    {
      exact Hfeed.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_feed_acs_decisions_singleton_feeds_conductor
      (now : LocalTime)
      (window : nat)
      (pairs : list (Validator * nat))
      (conductor conductor' : AcsConductorStateT)
      (cadence_outputs : list CadenceOutputT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_feed_acs_decisions
      conductor_config now [CAcsOutputDecided window pairs] conductor =
      (cadence_outputs, conductor', timers) ->
    exists conductor_outputs,
      acs_conductor_handle_input
        conductor_config
        (AcsCInputAcsDecided window pairs now)
        conductor =
        (conductor_outputs, conductor').
  Proof.
    cbn [cadence_feed_acs_decisions].
    destruct
      (acs_conductor_handle_input
         conductor_config
         (AcsCInputAcsDecided window pairs now)
         conductor)
      as [conductor_outputs conductor1] eqn:Hconductor.
    destruct
      (@cadence_route_conductor_schedule_outputs
         Validator Payload Root Sig conductor_outputs)
      as [scheduled_outputs scheduled_timers].
    intros Hfeed.
    inversion Hfeed; subst; clear Hfeed.
    exists conductor_outputs.
    reflexivity.
  Qed.

  Lemma cadence_finish_acs_step_singleton_feeds_conductor
      (now : LocalTime)
      (window : nat)
      (pairs : list (Validator * nat))
      (chorus : @McpLocalState
                  Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now [CAcsOutputDecided window pairs]
      chorus conductor acs =
      (cadence_outputs, st', timers) ->
    exists conductor_outputs,
      acs_conductor_handle_input
        conductor_config
        (AcsCInputAcsDecided window pairs now)
        conductor =
        (conductor_outputs, cls_conductor st').
  Proof.
    intros Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now
         [CAcsOutputDecided window pairs] conductor)
      as [[decision_outputs conductor'] decision_timers] eqn:Hfeed.
    inversion Hfinish; subst; clear Hfinish.
    eapply cadence_feed_acs_decisions_singleton_feeds_conductor.
    exact Hfeed.
  Qed.

  Lemma cadence_acs_handle_input_no_decision_output
      (me : Validator)
      (inp : CadenceAcsInput)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT))
      (window : nat)
      (pairs : list (Validator * nat)) :
    cadence_acs_handle_input validators me inp st =
      (outputs, st', sent) ->
    ~ In (CAcsOutputDecided window pairs) outputs.
  Proof.
    intros Hhandle Hin.
    destruct inp as [proposed_window proposed_first_slot].
    cbn in Hhandle.
    destruct (cadence_acs_valid_first_slot proposed_first_slot).
    2: {
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
    destruct
      (cais_own_estimate
         (cadence_acs_lookup_instance
            proposed_window (cas_instances st))) as [old |].
    {
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
    {
      destruct
        (cadence_acs_apply_thresholds
           validators me proposed_window me proposed_first_slot
           (cadence_acs_record_echo me proposed_first_slot me
              (cadence_acs_mark_echo_sent me
                 (cadence_acs_mark_proposed proposed_first_slot
                    (cadence_acs_lookup_instance
                       proposed_window (cas_instances st))))))
        as [instance threshold_sent].
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
  Qed.

  Lemma cadence_acs_handle_message_no_decision_output
      (me src : Validator)
      (msg : CadenceAcsMessageT)
      (st st' : CadenceAcsStateT)
      (outputs : list CadenceAcsOutputT)
      (sent : list (Validator * CadenceAcsMessageT))
      (window : nat)
      (pairs : list (Validator * nat)) :
    cadence_acs_handle_message validators me src msg st =
      (outputs, st', sent) ->
    ~ In (CAcsOutputDecided window pairs) outputs.
  Proof.
    intros Hhandle Hin.
    destruct msg as
      [msg_window sender first_slot
      | msg_window origin first_slot echo_sender
      | msg_window origin first_slot ready_sender];
      cbn in Hhandle.
    {
      destruct (cadence_acs_valid_first_slot first_slot).
      2: {
        inversion Hhandle; subst; clear Hhandle.
        contradiction.
      }
      case_bool_decide.
      {
        destruct
          (cadence_acs_member_validator sender
             (cais_sent_echoes
                (cadence_acs_lookup_instance
                   msg_window (cas_instances st)))).
        {
          inversion Hhandle; subst; clear Hhandle.
          contradiction.
        }
        {
          destruct
            (cadence_acs_apply_thresholds
               validators me msg_window sender first_slot
               (cadence_acs_record_echo sender first_slot me
                  (cadence_acs_mark_echo_sent sender
                     (cadence_acs_lookup_instance
                        msg_window (cas_instances st)))))
            as [instance threshold_sent].
          inversion Hhandle; subst; clear Hhandle.
          contradiction.
        }
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        contradiction.
      }
    }
    {
      destruct (cadence_acs_valid_first_slot first_slot).
      2: {
        inversion Hhandle; subst; clear Hhandle.
        contradiction.
      }
      case_bool_decide.
      {
        destruct
          (cadence_acs_apply_thresholds
             validators me msg_window origin first_slot
             (cadence_acs_record_echo origin first_slot echo_sender
                (cadence_acs_lookup_instance
                   msg_window (cas_instances st))))
          as [instance threshold_sent].
        inversion Hhandle; subst; clear Hhandle.
        contradiction.
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        contradiction.
      }
    }
    {
      destruct (cadence_acs_valid_first_slot first_slot).
      2: {
        inversion Hhandle; subst; clear Hhandle.
        contradiction.
      }
      case_bool_decide.
      {
        destruct
          (cadence_acs_apply_thresholds
             validators me msg_window origin first_slot
             (cadence_acs_record_ready origin first_slot ready_sender
                (cadence_acs_lookup_instance
                   msg_window (cas_instances st))))
          as [instance threshold_sent].
        inversion Hhandle; subst; clear Hhandle.
        contradiction.
      }
      {
        inversion Hhandle; subst; clear Hhandle.
        contradiction.
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_no_acs_decision
      (me : Validator)
      (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : CadenceRoutingStateT)
      (window : nat)
      (pairs : list (Validator * nat)) :
    cadence_route_conductor_outputs
      validators conductor_config acs_decision_delay me now
      outputs conductor acs = routed ->
    ~ In
        (@COutputAcs Validator Payload Root Sig
           (CAcsOutputDecided window pairs))
        (cr_outputs routed).
  Proof.
    revert conductor acs routed.
    induction outputs as [| out rest IH].
    {
      intros conductor acs routed Hroute Hin.
      rewrite <- Hroute in Hin.
      simpl in Hin.
      contradiction.
    }
    {
      intros conductor acs routed Hroute Hin.
      destruct out as [scheduled_slot scheduled_not_before
                      | proposed_window proposed_first_slot].
      {
        rewrite <- Hroute in Hin.
        cbn [cadence_route_conductor_outputs] in Hin.
        destruct
          (@cadence_route_conductor_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay me now
             rest conductor acs)
          as [rest_outputs rest_conductor rest_acs rest_sent rest_timers]
          eqn:Hrest.
        cbn [cr_outputs] in Hin.
        simpl in Hin.
        destruct Hin as [Hhead | Htail].
        {
          discriminate.
        }
        {
          eapply IH.
          {
            exact Hrest.
          }
          {
            exact Htail.
          }
        }
      }
      {
        rewrite <- Hroute in Hin.
        cbn [cadence_route_conductor_outputs] in Hin.
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_first_slot) acs)
          as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers]
          eqn:Hfeed.
        destruct
          (@cadence_route_conductor_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay me now
             rest conductor' acs')
          as [rest_outputs rest_conductor rest_acs rest_sent rest_timers]
          eqn:Hrest.
        cbn [cr_outputs] in Hin.
        simpl in Hin.
        destruct Hin as [Hhead | Htail].
        {
          discriminate.
        }
        {
          apply in_app_or in Htail.
          destruct Htail as [Hdecision | Hrest_in].
          {
            pose proof
              (cadence_feed_acs_decisions_acs_output_source
                 now acs_outputs conductor window pairs
                 Hfeed Hdecision) as Hsource.
            exact
              (cadence_acs_handle_input_no_decision_output
                 me
                 (CAcsInputPropose
                    proposed_window proposed_first_slot)
                 acs
                 window pairs
                 Hacs_handle Hsource).
          }
          {
            eapply IH.
            {
              exact Hrest.
            }
            {
              exact Hrest_in.
            }
          }
        }
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_no_acs_decision
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : CadenceRoutingStateT)
      (window : nat)
      (pairs : list (Validator * nat)) :
    cadence_feed_chorus_completions
      validators conductor_config acs_decision_delay me now
      mcp_outputs conductor acs = routed ->
    ~ In
        (@COutputAcs Validator Payload Root Sig
           (CAcsOutputDecided window pairs))
        (cr_outputs routed).
  Proof.
    revert conductor acs routed.
    induction mcp_outputs as [| mcp_output rest IH].
    {
      intros conductor acs routed Hfeed Hin.
      rewrite <- Hfeed in Hin.
      simpl in Hin.
      contradiction.
    }
    {
      intros conductor acs routed Hfeed Hin.
      destruct mcp_output as
        [finalized_vector
        | current_log
        | speculative_vector
        | opened_slot
        | completed_slot
        | mvba_slot mvba_block].
      {
        eapply IH.
        {
          exact Hfeed.
        }
        {
          exact Hin.
        }
      }
      {
        eapply IH.
        {
          exact Hfeed.
        }
        {
          exact Hin.
        }
      }
      {
        eapply IH.
        {
          exact Hfeed.
        }
        {
          exact Hin.
        }
      }
      {
        eapply IH.
        {
          exact Hfeed.
        }
        {
          exact Hin.
        }
      }
      {
        rewrite <- Hfeed in Hin.
        cbn [cadence_feed_chorus_completions] in Hin.
        destruct
          (acs_conductor_handle_input
             conductor_config
             (AcsCInputCompleted completed_slot now)
             conductor)
          as [conductor_outputs conductor'] eqn:Hconductor.
        destruct
          (@cadence_route_conductor_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay me now
             conductor_outputs conductor' acs)
          as [conductor_routed_outputs conductor_routed_conductor
              conductor_routed_acs conductor_routed_sent
              conductor_routed_timers] eqn:Hrouted_conductor.
        destruct
          (@cadence_feed_chorus_completions
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay me now
             rest conductor_routed_conductor conductor_routed_acs)
          as [rest_outputs rest_conductor rest_acs rest_sent rest_timers]
          eqn:Hrouted_rest.
        cbn [cr_outputs cr_conductor cr_acs cr_sent cr_timer_commands] in Hin.
        apply in_app_or in Hin.
        destruct Hin as [Hin_conductor | Hin_rest].
        {
          eapply cadence_route_conductor_outputs_no_acs_decision.
          {
            exact Hrouted_conductor.
          }
          {
            exact Hin_conductor.
          }
        }
        {
          rewrite Hrouted_rest in Hin_rest.
          eapply IH.
          {
            exact Hrouted_rest.
          }
          {
            exact Hin_rest.
          }
        }
      }
      {
        eapply IH.
        {
          exact Hfeed.
        }
        {
          exact Hin.
        }
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_no_acs_decision
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (window : nat)
      (pairs : list (Validator * nat)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    ~ In
        (@COutputAcs Validator Payload Root Sig
           (CAcsOutputDecided window pairs))
        outputs.
  Proof.
    intros Hfinish Hin.
    unfold cadence_finish_chorus_step in Hfinish.
    destruct
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as [routed_outputs routed_conductor routed_acs routed_sent routed_timers]
      eqn:Hrouted.
    inversion Hfinish; subst; clear Hfinish.
    apply in_app_or in Hin.
    destruct Hin as [Hin_chorus | Hin_routed].
    {
      apply in_map_iff in Hin_chorus.
      destruct Hin_chorus as [mcp_output [Houtput _]].
      discriminate.
    }
    {
      eapply cadence_feed_chorus_completions_no_acs_decision.
      {
        exact Hrouted.
      }
      {
        exact Hin_routed.
      }
    }
  Qed.

  Lemma cadence_honest_net_handler_no_acs_decision
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window : nat)
      (pairs : list (Validator * nat)) :
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st =
      (outputs, st', sent) ->
    ~ In
        (@COutputAcs Validator Payload Root Sig
           (CAcsOutputDecided window pairs))
        outputs.
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg].
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_no_acs_decision.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (@cadence_finish_acs_step
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[outputs0 st0] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      assert
        (Hsource :
          In (CAcsOutputDecided window pairs) acs_outputs).
      {
        eapply cadence_finish_acs_step_acs_output_source.
        {
          exact Hfinish.
        }
        {
          exact Hin.
        }
      }
      eapply cadence_acs_handle_message_no_decision_output.
      {
        exact Hacs.
      }
      {
        exact Hsource.
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_no_acs_decision
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window : nat)
      (pairs : list (Validator * nat)) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st =
      (outputs, st', sent) ->
    ~ In
        (@COutputAcs Validator Payload Root Sig
           (CAcsOutputDecided window pairs))
        outputs.
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | now slot mb cert].
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      apply in_map_iff in Hin.
      destruct Hin as [mcp_output [Houtput _]].
      discriminate.
    }
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision slot mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_no_acs_decision.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_open_slot_no_acs_decision
      (now : LocalTime)
      (me : Validator)
      (slot_no : SlotT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (window : nat)
      (pairs : list (Validator * nat)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerOpenSlot slot_no) st =
      (outputs, st', sent, timers) ->
    ~ In
        (@COutputAcs Validator Payload Root Sig
           (CAcsOutputDecided window pairs))
        outputs.
  Proof.
    intros Hhandler Hin.
    cbn [cadence_honest_timer_handler] in Hhandler.
    destruct
      (cadence_open_scheduled_prefix
         validators network_delta phase_gap clock_epsilon recover_proposals fast_certificate_shares
         sign_fallback_entry sign_commit_entries
         valid_commit_vote
         valid_fast_commit_certificate conductor_config
         me (slot_number slot_no)
         (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
    destruct
      (@cadence_finish_chorus_step
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor st) (cls_acs st))
      as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    eapply cadence_finish_chorus_step_no_acs_decision.
    {
      exact Hfinish.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_honest_timer_handler_chorus_no_acs_decision
      (now : LocalTime)
      (me : Validator)
      (chorus_timer : McpTimer)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (window : nat)
      (pairs : list (Validator * nat)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerChorus chorus_timer) st =
      (outputs, st', sent, timers) ->
    ~ In
        (@COutputAcs Validator Payload Root Sig
           (CAcsOutputDecided window pairs))
        outputs.
  Proof.
    intros Hhandler Hin.
    cbn [cadence_honest_timer_handler] in Hhandler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot valid_fast_metablock valid_mvba_input
         try_fallback_metablock
         now me chorus_timer (cls_chorus st))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
      eqn:Hchorus.
    destruct
      (@cadence_finish_chorus_step
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor st) (cls_acs st))
      as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    eapply cadence_finish_chorus_step_no_acs_decision.
    {
      exact Hfinish.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_honest_startup_handler_no_acs_decision
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (window : nat)
      (pairs : list (Validator * nat)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    ~ In
        (@COutputAcs Validator Payload Root Sig
           (CAcsOutputDecided window pairs))
        outputs.
  Proof.
    intros Hhandler Hin.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'] eqn:Hstartup.
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs routed_sent routed_timers]
      eqn:Hrouted.
    inversion Hhandler; subst; clear Hhandler.
    eapply cadence_route_conductor_outputs_no_acs_decision.
    {
      exact Hrouted.
    }
    {
      exact Hin.
    }
  Qed.

  Local Opaque cadence_acs_handle_input cadence_feed_acs_decisions.

  Definition cadence_local_acs_delivered_origins_nodup
      (st : CadenceLocalStateT) : Prop :=
    cadence_acs_state_delivered_origins_nodup (cls_acs st).

  Definition cadence_local_acs_delivered_ready_quorums
      (st : CadenceLocalStateT) : Prop :=
    cadence_acs_state_delivered_ready_quorums (cls_acs st).

  Definition cadence_local_acs_observations_nodup
      (st : CadenceLocalStateT) : Prop :=
    cadence_acs_state_observations_nodup (cls_acs st).

  Lemma cadence_finish_acs_step_state_nodup
      (now : LocalTime)
      (acs_outputs : list CadenceAcsOutputT)
      (chorus : @McpLocalState
                  Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (cadence_outputs, st', timers) ->
    cadence_acs_state_delivered_origins_nodup acs ->
    cadence_local_acs_delivered_origins_nodup st'.
  Proof.
    intros Hfinish Hacs.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers].
    inversion Hfinish; subst; clear Hfinish.
    exact Hacs.
  Qed.

  Lemma cadence_finish_acs_step_state_delivered_ready_quorums
      (now : LocalTime)
      (acs_outputs : list CadenceAcsOutputT)
      (chorus : @McpLocalState
                  Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (cadence_outputs, st', timers) ->
    cadence_acs_state_delivered_ready_quorums acs ->
    cadence_local_acs_delivered_ready_quorums st'.
  Proof.
    intros Hfinish Hacs.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers].
    inversion Hfinish; subst; clear Hfinish.
    exact Hacs.
  Qed.

  Lemma cadence_finish_acs_step_state_observations_nodup
      (now : LocalTime)
      (acs_outputs : list CadenceAcsOutputT)
      (chorus : @McpLocalState
                  Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (cadence_outputs, st', timers) ->
    cadence_acs_state_observations_nodup acs ->
    cadence_local_acs_observations_nodup st'.
  Proof.
    intros Hfinish Hacs.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers].
    inversion Hfinish; subst; clear Hfinish.
    exact Hacs.
  Qed.

  Lemma cadence_route_conductor_outputs_state_nodup
      (me : Validator)
      (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT) :
    cadence_acs_state_delivered_origins_nodup acs ->
    cadence_acs_state_delivered_origins_nodup
      (@cr_acs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH]; simpl.
    {
      intros conductor acs Hacs.
      exact Hacs.
    }
    {
      intros conductor acs Hacs.
      destruct out as [scheduled_slot scheduled_not_before
                      | proposed_window proposed_slot].
      {
        apply IH.
        exact Hacs.
      }
      {
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_slot) acs)
          as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers].
        apply IH.
        eapply cadence_acs_handle_input_state_nodup.
        {
          exact Hacs_handle.
        }
        {
          exact Hacs.
        }
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_state_observations_nodup
      (me : Validator)
      (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT) :
    cadence_acs_state_observations_nodup acs ->
    cadence_acs_state_observations_nodup
      (@cr_acs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH]; simpl.
    {
      intros conductor acs Hacs.
      exact Hacs.
    }
    {
      intros conductor acs Hacs.
      destruct out as [scheduled_slot scheduled_not_before
                      | proposed_window proposed_slot].
      {
        apply IH.
        exact Hacs.
      }
      {
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_slot) acs)
          as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers].
        apply IH.
        eapply cadence_acs_handle_input_state_observations_nodup.
        {
          exact Hacs_handle.
        }
        {
          exact Hacs.
        }
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_state_delivered_ready_quorums
      (me : Validator)
      (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT) :
    cadence_acs_state_delivered_ready_quorums acs ->
    cadence_acs_state_delivered_ready_quorums
      (@cr_acs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH]; simpl.
    {
      intros conductor acs Hacs.
      exact Hacs.
    }
    {
      intros conductor acs Hacs.
      destruct out as [scheduled_slot scheduled_not_before
                      | proposed_window proposed_slot].
      {
        apply IH.
        exact Hacs.
      }
      {
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_slot) acs)
          as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers].
        apply IH.
        eapply cadence_acs_handle_input_state_delivered_ready_quorums.
        {
          exact Hacs_handle.
        }
        {
          exact Hacs.
        }
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_singleton_acs_propose_records_own_estimate
      (me : Validator)
      (now : LocalTime)
      (window first_slot : nat)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT) :
    0 < first_slot ->
    cais_own_estimate
      (cadence_acs_lookup_instance window (cas_instances acs)) = None ->
    cais_own_estimate
      (cadence_acs_lookup_instance
         window
         (cas_instances
            (@cr_acs
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert
               (cadence_route_conductor_outputs
                  validators conductor_config acs_decision_delay me now
                  [AcsCOutputAcsPropose window first_slot]
                  conductor acs)))) =
    Some first_slot.
  Proof.
    intros Hfirst Hfresh.
    cbn [cadence_route_conductor_outputs cr_acs].
    destruct
      (cadence_acs_handle_input
         validators me (CAcsInputPropose window first_slot) acs)
      as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers].
    cbn [cadence_route_conductor_outputs cr_acs].
    eapply cadence_acs_handle_input_propose_records_own_estimate.
    {
      exact Hfirst.
    }
    {
      exact Hfresh.
    }
    {
      exact Hacs_handle.
    }
  Qed.

  Lemma cadence_route_conductor_outputs_singleton_acs_propose_ready_output_pre_not_sent
      (me dst : Validator)
      (now : LocalTime)
      (window first_slot : nat)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT) :
    In
      (dst,
       @CMsgAcs Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (CAcsMsgReady window me first_slot me))
      (@cr_sent
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            [AcsCOutputAcsPropose window first_slot]
            conductor acs)) ->
    cadence_acs_member_validator me
      (cais_sent_readies
         (cadence_acs_lookup_instance window (cas_instances acs))) = false.
  Proof.
    intros Hin.
    cbn [cadence_route_conductor_outputs cr_sent] in Hin.
    destruct
      (cadence_acs_handle_input
         validators me (CAcsInputPropose window first_slot) acs)
      as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers].
    cbn [cadence_route_conductor_outputs cr_sent] in Hin.
    apply in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      unfold wrap_acs_sent in Hin.
      apply in_map_iff in Hin.
      destruct Hin as [[dst' msg'] [Heq Hin]].
      simpl in Heq.
      inversion Heq; subst.
      eapply cadence_acs_handle_input_propose_ready_output_pre_not_sent;
        eauto.
    }
    {
      contradiction.
    }
  Qed.

  Lemma cadence_route_conductor_outputs_preserves_existing_own_estimate
      (me : Validator)
      (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (window first_slot : nat) :
    cais_own_estimate
      (cadence_acs_lookup_instance window (cas_instances acs)) =
    Some first_slot ->
    cais_own_estimate
      (cadence_acs_lookup_instance
         window
         (cas_instances
            (@cr_acs
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert
               (cadence_route_conductor_outputs
                  validators conductor_config acs_decision_delay me now
                  outputs conductor acs)))) =
    Some first_slot.
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH]; intros conductor acs Hown.
    {
      simpl.
      exact Hown.
    }
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_first_slot].
    {
      simpl.
      apply IH.
      exact Hown.
    }
    {
      cbn [cadence_route_conductor_outputs cr_acs].
      destruct
        (cadence_acs_handle_input
           validators me
           (CAcsInputPropose proposed_window proposed_first_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now
           acs_outputs conductor)
        as [[decision_outputs conductor'] decision_timers].
      apply IH.
      eapply cadence_acs_handle_input_preserves_existing_own_estimate.
      {
        exact Hown.
      }
      {
        exact Hacs_handle.
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_acs_propose_records_own_estimate
      (me : Validator)
      (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (window first_slot : nat) :
    0 < first_slot ->
    In (AcsCOutputAcsPropose window first_slot) outputs ->
    (forall other_first_slot,
      In (AcsCOutputAcsPropose window other_first_slot) outputs ->
      other_first_slot = first_slot) ->
    cais_own_estimate
      (cadence_acs_lookup_instance window (cas_instances acs)) = None ->
    cais_own_estimate
      (cadence_acs_lookup_instance
         window
         (cas_instances
            (@cr_acs
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert
               (cadence_route_conductor_outputs
                  validators conductor_config acs_decision_delay me now
                  outputs conductor acs)))) =
    Some first_slot.
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH];
      intros conductor acs Hfirst Hin Hunique Hfresh.
    {
      simpl in Hin.
      contradiction.
    }
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_first_slot].
    {
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        discriminate.
      }
      cbn [cadence_route_conductor_outputs cr_acs].
      apply IH.
      {
        exact Hfirst.
      }
      {
        exact Htail.
      }
      {
        intros other_first_slot Hother.
        apply Hunique.
        right.
        exact Hother.
      }
      {
        exact Hfresh.
      }
    }
    {
      simpl in Hin.
      cbn [cadence_route_conductor_outputs cr_acs].
      destruct
        (cadence_acs_handle_input
           validators me
           (CAcsInputPropose proposed_window proposed_first_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now
           acs_outputs conductor)
        as [[decision_outputs conductor'] decision_timers].
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead; subst proposed_window proposed_first_slot.
        apply cadence_route_conductor_outputs_preserves_existing_own_estimate.
        eapply cadence_acs_handle_input_propose_records_own_estimate.
        {
          exact Hfirst.
        }
        {
          exact Hfresh.
        }
        {
          exact Hacs_handle.
        }
      }
      {
        destruct (decide (window = proposed_window)) as [Heq | Hneq].
        {
          subst proposed_window.
          assert (Hproposed_first : proposed_first_slot = first_slot).
          {
            apply Hunique.
            left.
            reflexivity.
          }
          subst proposed_first_slot.
          apply cadence_route_conductor_outputs_preserves_existing_own_estimate.
          eapply cadence_acs_handle_input_propose_records_own_estimate.
          {
            exact Hfirst.
          }
          {
            exact Hfresh.
          }
          {
            exact Hacs_handle.
          }
        }
        {
          apply IH.
          {
            exact Hfirst.
          }
          {
            exact Htail.
          }
          {
            intros other_first_slot Hother.
            apply Hunique.
            right.
            exact Hother.
          }
          {
            pose proof
              (@cadence_acs_handle_input_propose_preserves_other_own_estimate
                 me window proposed_window proposed_first_slot
                 acs acs' acs_outputs acs_sent Hneq Hacs_handle)
              as Hpreserve_other.
            rewrite
              Hpreserve_other.
            exact Hfresh.
          }
        }
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_new_own_estimate_source
      (me : Validator)
      (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (window first_slot : nat) :
    cais_own_estimate
      (cadence_acs_lookup_instance window (cas_instances acs)) = None ->
    cais_own_estimate
      (cadence_acs_lookup_instance
         window
         (cas_instances
            (@cr_acs
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert
               (cadence_route_conductor_outputs
                  validators conductor_config acs_decision_delay me now
                  outputs conductor acs)))) =
    Some first_slot ->
    In (AcsCOutputAcsPropose window first_slot) outputs.
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH];
      intros conductor acs Hfresh Hnew.
    {
      simpl in Hnew.
      rewrite Hfresh in Hnew.
      discriminate.
    }
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_first_slot].
    {
      cbn [cadence_route_conductor_outputs cr_acs] in Hnew.
      right.
      eapply IH.
      {
        exact Hfresh.
      }
      {
        exact Hnew.
      }
    }
    {
      cbn [cadence_route_conductor_outputs cr_acs] in Hnew.
      destruct
        (cadence_acs_handle_input
           validators me
           (CAcsInputPropose proposed_window proposed_first_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now
           acs_outputs conductor)
        as [[decision_outputs conductor'] decision_timers].
      destruct
        (cais_own_estimate
           (cadence_acs_lookup_instance
              window (cas_instances acs')))
        as [intermediate_first_slot |] eqn:Hintermediate.
      {
        assert
          (Hinput :
            CAcsInputPropose proposed_window proposed_first_slot =
            CAcsInputPropose window intermediate_first_slot).
        {
          eapply cadence_acs_handle_input_new_own_estimate_source.
          {
            exact Hfresh.
          }
          {
            exact Hacs_handle.
          }
          {
            exact Hintermediate.
          }
        }
        inversion Hinput; subst.
        assert (Hsame_first : intermediate_first_slot = first_slot).
        {
          assert
            (Htail_preserves :
              cais_own_estimate
                (cadence_acs_lookup_instance
                   window
                   (cas_instances
                      (@cr_acs
                         Validator Payload Root Chunk MerkleProof Share Sig
                         FastCommitCert MvbaCert
                         (cadence_route_conductor_outputs
                            validators conductor_config acs_decision_delay
                            me now rest conductor' acs')))) =
              Some intermediate_first_slot).
          {
            eapply
              cadence_route_conductor_outputs_preserves_existing_own_estimate.
            exact Hintermediate.
          }
          change
            (cais_own_estimate
              (cadence_acs_lookup_instance
                 window
                 (cas_instances
                    (@cr_acs
                       Validator Payload Root Chunk MerkleProof Share Sig
                       FastCommitCert MvbaCert
                       (cadence_route_conductor_outputs
                          validators conductor_config acs_decision_delay
                          me now rest conductor' acs')))) =
             Some first_slot) in Hnew.
          rewrite Htail_preserves in Hnew.
          inversion Hnew.
          reflexivity.
        }
        subst intermediate_first_slot.
        left.
        reflexivity.
      }
      {
        right.
        eapply IH.
        {
          exact Hintermediate.
        }
        {
          exact Hnew.
        }
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_preserves_conductor_output
      (me : Validator)
      (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (out : AcsConductorOutputT) :
    In out outputs ->
    In
      (COutputConductor out)
      (@cr_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| head rest IH];
      intros conductor acs Hin.
    {
      contradiction.
    }
    destruct head as [scheduled_slot scheduled_not_before
                     | proposed_window proposed_first_slot].
    {
      simpl in Hin.
      cbn [cadence_route_conductor_outputs cr_outputs].
      destruct Hin as [Hhead | Htail].
      {
        subst out.
        left.
        reflexivity.
      }
      {
        right.
        exact (IH conductor acs Htail).
      }
    }
    {
      simpl in Hin.
      cbn [cadence_route_conductor_outputs cr_outputs].
      destruct
        (cadence_acs_handle_input
           validators me
           (CAcsInputPropose proposed_window proposed_first_slot) acs)
        as [[acs_outputs acs'] acs_sent].
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now
           acs_outputs conductor)
        as [[decision_outputs conductor'] decision_timers].
      destruct Hin as [Hhead | Htail].
      {
        subst out.
        left.
        reflexivity.
      }
      {
        right.
        apply in_or_app.
        right.
        exact (IH conductor' acs' Htail).
      }
    }
  Qed.

  Local Transparent cadence_acs_handle_input cadence_feed_acs_decisions.

  Lemma cadence_route_conductor_schedule_outputs_conductor_output_source
      (outputs : list AcsConductorOutputT)
      (cadence_outputs : list CadenceOutputT)
      (timers : list (timer_command CadenceTimerT))
      (out : AcsConductorOutputT) :
    cadence_route_conductor_schedule_outputs outputs =
      (cadence_outputs, timers) ->
    In (COutputConductor out) cadence_outputs ->
    In out outputs.
  Proof.
    revert cadence_outputs timers.
    induction outputs as [| head rest IH];
      intros cadence_outputs timers Hroute Hin.
    {
      simpl in Hroute.
      inversion Hroute; subst.
      contradiction.
    }
    {
      simpl in Hroute.
      destruct
        (@cadence_route_schedule_open
           Validator Payload Root Sig head)
        as [head_outputs head_timers] eqn:Hhead.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig rest)
        as [rest_outputs rest_timers] eqn:Hrest.
      inversion Hroute; subst cadence_outputs timers; clear Hroute.
      simpl in Hin.
      destruct head as [scheduled_slot scheduled_not_before
                       | proposed_window proposed_first_slot];
        simpl in Hhead;
        inversion Hhead; subst head_outputs head_timers; clear Hhead;
        simpl in Hin.
      {
        destruct Hin as [Hhere | Htail].
        {
          inversion Hhere.
          left.
          reflexivity.
        }
        {
          right.
          eapply IH.
          {
            reflexivity.
          }
          {
            exact Htail.
          }
        }
      }
      {
        destruct Hin as [Hhere | Htail].
        {
          inversion Hhere.
          left.
          reflexivity.
        }
        {
          right.
          eapply IH.
          {
            reflexivity.
          }
          {
            exact Htail.
          }
        }
      }
    }
  Qed.

  Lemma cadence_feed_acs_decisions_no_acs_propose_output
      (now : LocalTime)
      (acs_outputs : list CadenceAcsOutputT)
      (conductor conductor' : AcsConductorStateT)
      (cadence_outputs : list CadenceOutputT)
      (timers : list (timer_command CadenceTimerT))
      (window first_slot : nat) :
    cadence_feed_acs_decisions
      conductor_config now acs_outputs conductor =
      (cadence_outputs, conductor', timers) ->
    ~ In
        (COutputConductor (AcsCOutputAcsPropose window first_slot))
        cadence_outputs.
  Proof.
    revert conductor conductor' cadence_outputs timers.
    induction acs_outputs as [| acs_output rest IH];
      intros conductor conductor' cadence_outputs timers Hfeed Hin.
    {
      simpl in Hfeed.
      inversion Hfeed; subst.
      contradiction.
    }
    {
      destruct acs_output as [head_window head_pairs].
      simpl in Hfeed.
      destruct
        (acs_conductor_after_decision
           conductor_config head_window head_pairs now conductor)
        as [conductor_outputs conductor1] eqn:Hdecision.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig conductor_outputs)
        as [scheduled_outputs scheduled_timers] eqn:Hscheduled.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now rest conductor1)
        as [[rest_outputs conductor2] rest_timers] eqn:Hrest.
      inversion Hfeed; subst; clear Hfeed.
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        discriminate.
      }
      {
        apply in_app_or in Htail.
        destruct Htail as [Hin_scheduled | Hin_rest].
        {
          pose proof
            (@cadence_route_conductor_schedule_outputs_conductor_output_source
               conductor_outputs scheduled_outputs scheduled_timers
               (AcsCOutputAcsPropose window first_slot)
               Hscheduled Hin_scheduled) as Hin_conductor.
          eapply acs_conductor_after_decision_no_propose.
          {
            exact Hdecision.
          }
          {
            exact Hin_conductor.
          }
        }
        {
          eapply IH.
          {
            exact Hrest.
          }
          {
            exact Hin_rest.
          }
        }
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_acs_propose_source
      (me : Validator)
      (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (window first_slot : nat) :
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      (@cr_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            outputs conductor acs)) ->
    In (AcsCOutputAcsPropose window first_slot) outputs.
  Proof.
    revert conductor acs.
    induction outputs as [| head rest IH]; intros conductor acs Hin.
    {
      simpl in Hin.
      contradiction.
    }
    {
      destruct head as [scheduled_slot scheduled_not_before
                       | proposed_window proposed_first_slot].
      {
        cbn [cadence_route_conductor_outputs cr_outputs] in Hin.
        destruct Hin as [Hhead | Htail].
        {
          discriminate.
        }
        {
          right.
          exact (IH conductor acs Htail).
        }
      }
      {
        cbn [cadence_route_conductor_outputs cr_outputs] in Hin.
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_first_slot) acs)
          as [[acs_outputs acs'] acs_sent].
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig conductor_config now
             acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers] eqn:Hfeed.
        destruct Hin as [Hhead | Htail].
        {
          inversion Hhead; subst.
          left.
          reflexivity.
        }
        {
          apply in_app_or in Htail.
          destruct Htail as [Hin_decision | Hin_rest].
          {
            exfalso.
            eapply cadence_feed_acs_decisions_no_acs_propose_output.
            {
              exact Hfeed.
            }
            {
              exact Hin_decision.
            }
          }
          {
            right.
            exact (IH conductor' acs' Hin_rest).
          }
        }
      }
    }
  Qed.

  Local Opaque cadence_acs_handle_input cadence_feed_acs_decisions.

  Lemma cadence_route_conductor_outputs_new_own_estimate_output_source
      (me : Validator)
      (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (window first_slot : nat) :
    cais_own_estimate
      (cadence_acs_lookup_instance window (cas_instances acs)) = None ->
    cais_own_estimate
      (cadence_acs_lookup_instance
         window
         (cas_instances
            (@cr_acs
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert
               (cadence_route_conductor_outputs
                  validators conductor_config acs_decision_delay me now
                  outputs conductor acs)))) =
    Some first_slot ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      (@cr_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            outputs conductor acs)).
  Proof.
    intros Hfresh Hnew.
    apply cadence_route_conductor_outputs_preserves_conductor_output.
    eapply cadence_route_conductor_outputs_new_own_estimate_source.
    {
      exact Hfresh.
    }
    {
      exact Hnew.
    }
  Qed.

  Lemma cadence_wrap_acs_sent_in
      (dst : Validator)
      (msg : CadenceAcsMessageT)
      (sent : list (Validator * CadenceAcsMessageT)) :
    In (dst, msg) sent ->
    In (dst,
        @CMsgAcs Validator Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert msg)
      (wrap_acs_sent sent).
  Proof.
    intros Hin.
    unfold wrap_acs_sent.
    change
      (dst,
       @CMsgAcs Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert msg)
      with
      ((fun item =>
          (fst item,
           @CMsgAcs Validator Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert (snd item))) (dst, msg)).
    apply in_map.
    exact Hin.
  Qed.

  Lemma cadence_wrap_acs_sent_ready_in_inv
      (dst me origin : Validator)
      (window first_slot : nat)
      (sent : list (Validator * CadenceAcsMessageT)) :
    In
      (dst,
       @CMsgAcs Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (CAcsMsgReady window origin first_slot me))
      (wrap_acs_sent sent) ->
    In (dst, CAcsMsgReady window origin first_slot me) sent.
  Proof.
    unfold wrap_acs_sent.
    intros Hin.
    apply in_map_iff in Hin.
    destruct Hin as [[dst' msg'] [Heq Hin]].
    simpl in Heq.
    inversion Heq; subst.
    exact Hin.
  Qed.

  Lemma cadence_honest_net_handler_acs_init_ready_output_pre_not_sent
      (now : LocalTime)
      (me src dst : Validator)
      (window first_slot : nat)
      (sender : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src
      (CMsgAcs (CAcsMsgInit window sender first_slot)) st =
      (outputs, st', sent) ->
    In
      (dst,
       @CMsgAcs Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (CAcsMsgReady window sender first_slot me))
      sent ->
    cadence_acs_member_validator sender
      (cais_sent_readies
         (cadence_acs_lookup_instance
            window (cas_instances (cls_acs st)))) = false.
  Proof.
    intros Hhandle Hin.
    unfold cadence_honest_net_handler, cadence_honest_net_handler_full
      in Hhandle.
    destruct
      (cadence_acs_handle_message
         validators me src
         (CAcsMsgInit window sender first_slot) (cls_acs st))
      as [[acs_outputs acs'] acs_sent] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs (cls_chorus st)
         (cls_conductor st) acs')
      as [[outputs0 st0] timer_commands] eqn:Hfinish.
    inversion Hhandle; subst; clear Hhandle.
    apply cadence_wrap_acs_sent_ready_in_inv in Hin.
    eapply cadence_acs_handle_message_init_ready_output_pre_not_sent;
      eauto.
  Qed.

  Lemma cadence_honest_net_handler_acs_echo_ready_output_pre_not_sent
      (now : LocalTime)
      (me src dst : Validator)
      (window first_slot : nat)
      (origin echo_sender : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src
      (CMsgAcs (CAcsMsgEcho window origin first_slot echo_sender)) st =
      (outputs, st', sent) ->
    In
      (dst,
       @CMsgAcs Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (CAcsMsgReady window origin first_slot me))
      sent ->
    cadence_acs_member_validator origin
      (cais_sent_readies
         (cadence_acs_lookup_instance
            window (cas_instances (cls_acs st)))) = false.
  Proof.
    intros Hhandle Hin.
    unfold cadence_honest_net_handler, cadence_honest_net_handler_full
      in Hhandle.
    destruct
      (cadence_acs_handle_message
         validators me src
         (CAcsMsgEcho window origin first_slot echo_sender) (cls_acs st))
      as [[acs_outputs acs'] acs_sent] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs (cls_chorus st)
         (cls_conductor st) acs')
      as [[outputs0 st0] timer_commands] eqn:Hfinish.
    inversion Hhandle; subst; clear Hhandle.
    apply cadence_wrap_acs_sent_ready_in_inv in Hin.
    eapply cadence_acs_handle_message_echo_ready_output_pre_not_sent;
      eauto.
  Qed.

  Lemma cadence_honest_net_handler_acs_ready_ready_output_pre_not_sent
      (now : LocalTime)
      (me src dst : Validator)
      (window first_slot : nat)
      (origin ready_sender : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src
      (CMsgAcs (CAcsMsgReady window origin first_slot ready_sender)) st =
      (outputs, st', sent) ->
    In
      (dst,
       @CMsgAcs Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (CAcsMsgReady window origin first_slot me))
      sent ->
    cadence_acs_member_validator origin
      (cais_sent_readies
         (cadence_acs_lookup_instance
            window (cas_instances (cls_acs st)))) = false.
  Proof.
    intros Hhandle Hin.
    unfold cadence_honest_net_handler, cadence_honest_net_handler_full
      in Hhandle.
    destruct
      (cadence_acs_handle_message
         validators me src
         (CAcsMsgReady window origin first_slot ready_sender) (cls_acs st))
      as [[acs_outputs acs'] acs_sent] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs (cls_chorus st)
         (cls_conductor st) acs')
      as [[outputs0 st0] timer_commands] eqn:Hfinish.
    inversion Hhandle; subst; clear Hhandle.
    apply cadence_wrap_acs_sent_ready_in_inv in Hin.
    eapply cadence_acs_handle_message_ready_ready_output_pre_not_sent;
      eauto.
  Qed.

  Lemma cadence_timed_step_honest_deliver_acs_init_ready_packet_pre_not_sent
      (net net' : CadenceNetworkT)
      (ev : CadenceEventT)
      (v sender : Validator)
      (st : CadenceLocalStateT)
      (delivered q : @timed_packet CadenceTimedParamsT)
      (outputs : list CadenceOutputT)
      (new_packets : list (@timed_packet CadenceTimedParamsT))
      (window first_slot : nat) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    te_kind ev = TimedEventDeliver delivered outputs new_packets ->
    tp_dst delivered = v ->
    tp_body delivered =
      @CMsgAcs Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        (CAcsMsgInit window sender first_slot) ->
    In q (event_sent_packets ev) ->
    tp_body q =
      @CMsgAcs Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        (CAcsMsgReady window sender first_slot v) ->
    cadence_acs_member_validator sender
      (cais_sent_readies
         (cadence_acs_lookup_instance
            window (cas_instances (cls_acs st)))) = false.
  Proof.
    intros Hstep Hstate Hkind Hdst Hbody Hin Hready_body.
    destruct Hstep as
      [net0 event_time pre post p step_outputs d step_sent
       step_new_packets next_id' Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp step_outputs d step_sent step_new_packets
        next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time step_pre step_post scheduled step_outputs d step_sent
        step_timer_commands step_new_packets next_id'
        Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time step_pre step_post dropped Htime Hpackets
      | net0 event_time Htime ];
      try discriminate.
    match type of Hkind with
    | context[match ?commands with [] => _ | _ :: _ => _ end] =>
        destruct commands as [| step_timer_command step_timer_commands];
        try discriminate
    end.
    inversion Hkind; subst p step_outputs step_new_packets; clear Hkind.
    simpl in Hin.
    destruct
      (@tag_packets_from_in
         CadenceTimedParamsT event_time (tn_next_id net0)
         (tp_dst delivered) step_sent new_packets next_id' q Htag Hin)
      as [packet_dst [packet_body
        [Hsent [Hsrc [Hpacket_dst [Hpacket_body Hsent_at]]]]]].
    rewrite Hready_body in Hpacket_body.
    subst packet_body.
    rewrite Hdst in Hhandler.
    rewrite Hstate in Hhandler.
    simpl in Hhandler.
    rewrite Hbody in Hhandler.
    destruct
      (cadence_honest_net_handler
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
         sign_commit_entries
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fast_commit_certificate
         valid_fallback_vote valid_mvba_input
         try_fast_metablock try_fast_commit_certificate try_fallback_metablock
         conductor_config acs_decision_delay
         (@local_time CadenceTimedParamsT v event_time)
         v (tp_src delivered)
         (@CMsgAcs Validator Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert
            (CAcsMsgInit window sender first_slot)) st)
      as [[honest_outputs honest_state] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst; clear Hhandler.
    eapply cadence_honest_net_handler_acs_init_ready_output_pre_not_sent.
    {
      exact Hhonest.
    }
    {
      exact Hsent.
    }
  Qed.

  Lemma cadence_timed_step_honest_deliver_acs_echo_ready_packet_pre_not_sent
      (net net' : CadenceNetworkT)
      (ev : CadenceEventT)
      (v origin echo_sender : Validator)
      (st : CadenceLocalStateT)
      (delivered q : @timed_packet CadenceTimedParamsT)
      (outputs : list CadenceOutputT)
      (new_packets : list (@timed_packet CadenceTimedParamsT))
      (window first_slot : nat) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    te_kind ev = TimedEventDeliver delivered outputs new_packets ->
    tp_dst delivered = v ->
    tp_body delivered =
      @CMsgAcs Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        (CAcsMsgEcho window origin first_slot echo_sender) ->
    In q (event_sent_packets ev) ->
    tp_body q =
      @CMsgAcs Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        (CAcsMsgReady window origin first_slot v) ->
    cadence_acs_member_validator origin
      (cais_sent_readies
         (cadence_acs_lookup_instance
            window (cas_instances (cls_acs st)))) = false.
  Proof.
    intros Hstep Hstate Hkind Hdst Hbody Hin Hready_body.
    destruct Hstep as
      [net0 event_time pre post p step_outputs d step_sent
       step_new_packets next_id' Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp step_outputs d step_sent step_new_packets
        next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time step_pre step_post scheduled step_outputs d step_sent
        step_timer_commands step_new_packets next_id'
        Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time step_pre step_post dropped Htime Hpackets
      | net0 event_time Htime ];
      try discriminate.
    match type of Hkind with
    | context[match ?commands with [] => _ | _ :: _ => _ end] =>
        destruct commands as [| step_timer_command step_timer_commands];
        try discriminate
    end.
    inversion Hkind; subst p step_outputs step_new_packets; clear Hkind.
    simpl in Hin.
    destruct
      (@tag_packets_from_in
         CadenceTimedParamsT event_time (tn_next_id net0)
         (tp_dst delivered) step_sent new_packets next_id' q Htag Hin)
      as [packet_dst [packet_body
        [Hsent [Hsrc [Hpacket_dst [Hpacket_body Hsent_at]]]]]].
    rewrite Hready_body in Hpacket_body.
    subst packet_body.
    rewrite Hdst in Hhandler.
    rewrite Hstate in Hhandler.
    simpl in Hhandler.
    rewrite Hbody in Hhandler.
    destruct
      (cadence_honest_net_handler
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
         sign_commit_entries
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fast_commit_certificate
         valid_fallback_vote valid_mvba_input
         try_fast_metablock try_fast_commit_certificate try_fallback_metablock
         conductor_config acs_decision_delay
         (@local_time CadenceTimedParamsT v event_time)
         v (tp_src delivered)
         (@CMsgAcs Validator Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert
            (CAcsMsgEcho window origin first_slot echo_sender)) st)
      as [[honest_outputs honest_state] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst; clear Hhandler.
    eapply cadence_honest_net_handler_acs_echo_ready_output_pre_not_sent.
    {
      exact Hhonest.
    }
    {
      exact Hsent.
    }
  Qed.

  Lemma cadence_timed_step_honest_deliver_acs_ready_ready_packet_pre_not_sent
      (net net' : CadenceNetworkT)
      (ev : CadenceEventT)
      (v origin ready_sender : Validator)
      (st : CadenceLocalStateT)
      (delivered q : @timed_packet CadenceTimedParamsT)
      (outputs : list CadenceOutputT)
      (new_packets : list (@timed_packet CadenceTimedParamsT))
      (window first_slot : nat) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    te_kind ev = TimedEventDeliver delivered outputs new_packets ->
    tp_dst delivered = v ->
    tp_body delivered =
      @CMsgAcs Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        (CAcsMsgReady window origin first_slot ready_sender) ->
    In q (event_sent_packets ev) ->
    tp_body q =
      @CMsgAcs Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        (CAcsMsgReady window origin first_slot v) ->
    cadence_acs_member_validator origin
      (cais_sent_readies
         (cadence_acs_lookup_instance
            window (cas_instances (cls_acs st)))) = false.
  Proof.
    intros Hstep Hstate Hkind Hdst Hbody Hin Hready_body.
    destruct Hstep as
      [net0 event_time pre post p step_outputs d step_sent
       step_new_packets next_id' Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp step_outputs d step_sent step_new_packets
        next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time step_pre step_post scheduled step_outputs d step_sent
        step_timer_commands step_new_packets next_id'
        Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time step_pre step_post dropped Htime Hpackets
      | net0 event_time Htime ];
      try discriminate.
    match type of Hkind with
    | context[match ?commands with [] => _ | _ :: _ => _ end] =>
        destruct commands as [| step_timer_command step_timer_commands];
        try discriminate
    end.
    inversion Hkind; subst p step_outputs step_new_packets; clear Hkind.
    simpl in Hin.
    destruct
      (@tag_packets_from_in
         CadenceTimedParamsT event_time (tn_next_id net0)
         (tp_dst delivered) step_sent new_packets next_id' q Htag Hin)
      as [packet_dst [packet_body
        [Hsent [Hsrc [Hpacket_dst [Hpacket_body Hsent_at]]]]]].
    rewrite Hready_body in Hpacket_body.
    subst packet_body.
    rewrite Hdst in Hhandler.
    rewrite Hstate in Hhandler.
    simpl in Hhandler.
    rewrite Hbody in Hhandler.
    destruct
      (cadence_honest_net_handler
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
         sign_commit_entries
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fast_commit_certificate
         valid_fallback_vote valid_mvba_input
         try_fast_metablock try_fast_commit_certificate try_fallback_metablock
         conductor_config acs_decision_delay
         (@local_time CadenceTimedParamsT v event_time)
         v (tp_src delivered)
         (@CMsgAcs Validator Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert
            (CAcsMsgReady window origin first_slot ready_sender)) st)
      as [[honest_outputs honest_state] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst; clear Hhandler.
    eapply cadence_honest_net_handler_acs_ready_ready_output_pre_not_sent.
    {
      exact Hhonest.
    }
    {
      exact Hsent.
    }
  Qed.

  Lemma cadence_route_conductor_outputs_acs_propose_sends_init
      (me dst : Validator)
      (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (window first_slot : nat) :
    0 < first_slot ->
    In dst validators ->
    In (AcsCOutputAcsPropose window first_slot) outputs ->
    (forall other_first_slot,
      In (AcsCOutputAcsPropose window other_first_slot) outputs ->
      other_first_slot = first_slot) ->
    cais_own_estimate
      (cadence_acs_lookup_instance window (cas_instances acs)) = None ->
    In (dst, CMsgAcs (CAcsMsgInit window me first_slot))
      (@cr_sent
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH];
      intros conductor acs Hfirst Hdst Hin Hunique Hfresh.
    {
      simpl in Hin.
      contradiction.
    }
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_first_slot].
    {
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        discriminate.
      }
      cbn [cadence_route_conductor_outputs cr_sent].
      apply IH.
      {
        exact Hfirst.
      }
      {
        exact Hdst.
      }
      {
        exact Htail.
      }
      {
        intros other_first_slot Hother.
        apply Hunique.
        right.
        exact Hother.
      }
      {
        exact Hfresh.
      }
    }
    {
      simpl in Hin.
      cbn [cadence_route_conductor_outputs cr_sent].
      destruct
        (cadence_acs_handle_input
           validators me
           (CAcsInputPropose proposed_window proposed_first_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now
           acs_outputs conductor)
        as [[decision_outputs conductor'] decision_timers].
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead; subst proposed_window proposed_first_slot.
        apply in_or_app.
        left.
        apply cadence_wrap_acs_sent_in.
        eapply cadence_acs_handle_input_propose_sends_init.
        {
          exact Hfirst.
        }
        {
          exact Hdst.
        }
        {
          exact Hfresh.
        }
        {
          exact Hacs_handle.
        }
      }
      {
        destruct (decide (window = proposed_window)) as [Heq | Hneq].
        {
          subst proposed_window.
          assert (Hproposed_first : proposed_first_slot = first_slot).
          {
            apply Hunique.
            left.
            reflexivity.
          }
          subst proposed_first_slot.
          apply in_or_app.
          left.
          apply cadence_wrap_acs_sent_in.
          eapply cadence_acs_handle_input_propose_sends_init.
          {
            exact Hfirst.
          }
          {
            exact Hdst.
          }
          {
            exact Hfresh.
          }
          {
            exact Hacs_handle.
          }
        }
        {
          apply in_or_app.
          right.
          apply IH.
          {
            exact Hfirst.
          }
          {
            exact Hdst.
          }
          {
            exact Htail.
          }
          {
            intros other_first_slot Hother.
            apply Hunique.
            right.
            exact Hother.
          }
          {
            pose proof
              (@cadence_acs_handle_input_propose_preserves_other_own_estimate
                 me window proposed_window proposed_first_slot
                 acs acs' acs_outputs acs_sent Hneq Hacs_handle)
              as Hpreserve_other.
            rewrite Hpreserve_other.
            exact Hfresh.
          }
        }
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_acs_propose_sends_echo
      (me dst : Validator)
      (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (window first_slot : nat) :
    0 < first_slot ->
    In dst validators ->
    In (AcsCOutputAcsPropose window first_slot) outputs ->
    (forall other_first_slot,
      In (AcsCOutputAcsPropose window other_first_slot) outputs ->
      other_first_slot = first_slot) ->
    cais_own_estimate
      (cadence_acs_lookup_instance window (cas_instances acs)) = None ->
    In (dst, CMsgAcs (CAcsMsgEcho window me first_slot me))
      (@cr_sent
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH];
      intros conductor acs Hfirst Hdst Hin Hunique Hfresh.
    {
      simpl in Hin.
      contradiction.
    }
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_first_slot].
    {
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        discriminate.
      }
      cbn [cadence_route_conductor_outputs cr_sent].
      apply IH.
      {
        exact Hfirst.
      }
      {
        exact Hdst.
      }
      {
        exact Htail.
      }
      {
        intros other_first_slot Hother.
        apply Hunique.
        right.
        exact Hother.
      }
      {
        exact Hfresh.
      }
    }
    {
      simpl in Hin.
      cbn [cadence_route_conductor_outputs cr_sent].
      destruct
        (cadence_acs_handle_input
           validators me
           (CAcsInputPropose proposed_window proposed_first_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now
           acs_outputs conductor)
        as [[decision_outputs conductor'] decision_timers].
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead; subst proposed_window proposed_first_slot.
        apply in_or_app.
        left.
        apply cadence_wrap_acs_sent_in.
        eapply cadence_acs_handle_input_propose_sends_echo.
        {
          exact Hfirst.
        }
        {
          exact Hdst.
        }
        {
          exact Hfresh.
        }
        {
          exact Hacs_handle.
        }
      }
      {
        destruct (decide (window = proposed_window)) as [Heq | Hneq].
        {
          subst proposed_window.
          assert (Hproposed_first : proposed_first_slot = first_slot).
          {
            apply Hunique.
            left.
            reflexivity.
          }
          subst proposed_first_slot.
          apply in_or_app.
          left.
          apply cadence_wrap_acs_sent_in.
          eapply cadence_acs_handle_input_propose_sends_echo.
          {
            exact Hfirst.
          }
          {
            exact Hdst.
          }
          {
            exact Hfresh.
          }
          {
            exact Hacs_handle.
          }
        }
        {
          apply in_or_app.
          right.
          apply IH.
          {
            exact Hfirst.
          }
          {
            exact Hdst.
          }
          {
            exact Htail.
          }
          {
            intros other_first_slot Hother.
            apply Hunique.
            right.
            exact Hother.
          }
          {
            pose proof
              (@cadence_acs_handle_input_propose_preserves_other_own_estimate
                 me window proposed_window proposed_first_slot
                 acs acs' acs_outputs acs_sent Hneq Hacs_handle)
              as Hpreserve_other.
            rewrite Hpreserve_other.
            exact Hfresh.
          }
        }
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_state_nodup
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : CadenceRoutingStateT) :
    cadence_feed_chorus_completions
      validators conductor_config acs_decision_delay me now
      mcp_outputs conductor acs = routed ->
    cadence_acs_state_delivered_origins_nodup acs ->
    cadence_acs_state_delivered_origins_nodup
      (@cr_acs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert routed).
  Proof.
    revert conductor acs routed.
    induction mcp_outputs as [| out rest IH]; simpl.
    {
      intros conductor acs routed Hfeed Hacs.
      inversion Hfeed; subst.
      exact Hacs.
    }
    {
      intros conductor acs routed Hfeed Hacs.
      destruct out as
        [pv_finalized
        | log
        | pv_speculative
        | opened_slot
        | completed_slot_no
        | mvba_slot mvba_block].
      all: try solve [eapply IH; eauto].
      {
        destruct
          (acs_conductor_after_completion
             conductor_config completed_slot_no now conductor)
          as [conductor_outputs conductor'].
        pose proof
          (cadence_route_conductor_outputs_state_nodup
             me now conductor_outputs conductor' (acs := acs) Hacs)
          as Hrouted_conductor.
        set (routed_conductor :=
               cadence_route_conductor_outputs
                 validators conductor_config acs_decision_delay me now
                 conductor_outputs conductor' acs) in *.
        inversion Hfeed; subst.
        simpl.
        eapply
          (IH (cr_conductor routed_conductor) (cr_acs routed_conductor)).
        {
          reflexivity.
        }
        {
          exact Hrouted_conductor.
        }
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_state_observations_nodup
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : CadenceRoutingStateT) :
    cadence_feed_chorus_completions
      validators conductor_config acs_decision_delay me now
      mcp_outputs conductor acs = routed ->
    cadence_acs_state_observations_nodup acs ->
    cadence_acs_state_observations_nodup
      (@cr_acs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert routed).
  Proof.
    revert conductor acs routed.
    induction mcp_outputs as [| out rest IH]; simpl.
    {
      intros conductor acs routed Hfeed Hacs.
      inversion Hfeed; subst.
      exact Hacs.
    }
    {
      intros conductor acs routed Hfeed Hacs.
      destruct out as
        [pv_finalized
        | log
        | pv_speculative
        | opened_slot
        | completed_slot_no
        | mvba_slot mvba_block].
      all: try solve [eapply IH; eauto].
      {
        destruct
          (acs_conductor_after_completion
             conductor_config completed_slot_no now conductor)
          as [conductor_outputs conductor'].
        pose proof
          (cadence_route_conductor_outputs_state_observations_nodup
             me now conductor_outputs conductor' (acs := acs) Hacs)
          as Hrouted_conductor.
        set (routed_conductor :=
               cadence_route_conductor_outputs
                 validators conductor_config acs_decision_delay me now
                 conductor_outputs conductor' acs) in *.
        inversion Hfeed; subst.
        simpl.
        eapply
          (IH (cr_conductor routed_conductor) (cr_acs routed_conductor)).
        {
          reflexivity.
        }
        {
          exact Hrouted_conductor.
        }
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_state_delivered_ready_quorums
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : CadenceRoutingStateT) :
    cadence_feed_chorus_completions
      validators conductor_config acs_decision_delay me now
      mcp_outputs conductor acs = routed ->
    cadence_acs_state_delivered_ready_quorums acs ->
    cadence_acs_state_delivered_ready_quorums
      (@cr_acs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert routed).
  Proof.
    revert conductor acs routed.
    induction mcp_outputs as [| out rest IH]; simpl.
    {
      intros conductor acs routed Hfeed Hacs.
      inversion Hfeed; subst.
      exact Hacs.
    }
    {
      intros conductor acs routed Hfeed Hacs.
      destruct out as
        [pv_finalized
        | log
        | pv_speculative
        | opened_slot
        | completed_slot_no
        | mvba_slot mvba_block].
      all: try solve [eapply IH; eauto].
      {
        destruct
          (acs_conductor_after_completion
             conductor_config completed_slot_no now conductor)
          as [conductor_outputs conductor'].
        pose proof
          (cadence_route_conductor_outputs_state_delivered_ready_quorums
             me now conductor_outputs conductor' (acs := acs) Hacs)
          as Hrouted_conductor.
        set (routed_conductor :=
               cadence_route_conductor_outputs
                 validators conductor_config acs_decision_delay me now
                 conductor_outputs conductor' acs) in *.
        inversion Hfeed; subst.
        simpl.
        eapply
          (IH (cr_conductor routed_conductor) (cr_acs routed_conductor)).
        {
          reflexivity.
        }
        {
          exact Hrouted_conductor.
        }
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_state_nodup
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (cadence_outputs, st', sent, timers) ->
    cadence_acs_state_delivered_origins_nodup acs ->
    cadence_local_acs_delivered_origins_nodup st'.
  Proof.
    intros Hfinish Hacs.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs) as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst; clear Hfinish.
    unfold cadence_local_acs_delivered_origins_nodup.
    simpl.
    eapply
      (cadence_feed_chorus_completions_state_nodup
         me now mcp_outputs conductor
         (acs := acs)
         (routed :=
            {|
              cr_outputs := routed_outputs;
              cr_conductor := routed_conductor;
              cr_acs := routed_acs;
              cr_sent := sent;
              cr_timer_commands := timers;
            |})).
    {
      symmetry.
      exact Hrouted.
    }
    {
      exact Hacs.
    }
  Qed.

  Lemma cadence_finish_chorus_step_state_observations_nodup
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (cadence_outputs, st', sent, timers) ->
    cadence_acs_state_observations_nodup acs ->
    cadence_local_acs_observations_nodup st'.
  Proof.
    intros Hfinish Hacs.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs) as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst; clear Hfinish.
    unfold cadence_local_acs_observations_nodup.
    simpl.
    eapply
      (cadence_feed_chorus_completions_state_observations_nodup
         me now mcp_outputs conductor
         (acs := acs)
         (routed :=
            {|
              cr_outputs := routed_outputs;
              cr_conductor := routed_conductor;
              cr_acs := routed_acs;
              cr_sent := sent;
              cr_timer_commands := timers;
            |})).
    {
      symmetry.
      exact Hrouted.
    }
    {
      exact Hacs.
    }
  Qed.

  Lemma cadence_finish_chorus_step_state_delivered_ready_quorums
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (cadence_outputs, st', sent, timers) ->
    cadence_acs_state_delivered_ready_quorums acs ->
    cadence_local_acs_delivered_ready_quorums st'.
  Proof.
    intros Hfinish Hacs.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs) as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst; clear Hfinish.
    unfold cadence_local_acs_delivered_ready_quorums.
    simpl.
    eapply
      (cadence_feed_chorus_completions_state_delivered_ready_quorums
         me now mcp_outputs conductor
         (acs := acs)
         (routed :=
            {|
              cr_outputs := routed_outputs;
              cr_conductor := routed_conductor;
              cr_acs := routed_acs;
              cr_sent := sent;
              cr_timer_commands := timers;
            |})).
    {
      symmetry.
      exact Hrouted.
    }
    {
      exact Hacs.
    }
  Qed.

  Lemma cadence_honest_acs_decide_timer_state_nodup
      (now : LocalTime)
      (me : Validator)
      (window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timers) ->
    cadence_local_acs_delivered_origins_nodup st ->
    cadence_local_acs_delivered_origins_nodup st'.
  Proof.
    intros Hhandle Hacs.
    simpl in Hhandle.
    destruct
      (cadence_acs_handle_decide_timer
         validators window (cls_acs st))
      as [acs_outputs acs'] eqn:Hacs_timer.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timer_commands] eqn:Hfinish.
    inversion Hhandle; subst; clear Hhandle.
    eapply cadence_finish_acs_step_state_nodup.
    {
      exact Hfinish.
    }
    {
      eapply cadence_acs_handle_decide_timer_state_nodup.
      {
        exact Hacs_timer.
      }
      {
        exact Hacs.
      }
    }
  Qed.

  Lemma cadence_honest_acs_decide_timer_state_observations_nodup
      (now : LocalTime)
      (me : Validator)
      (window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timers) ->
    cadence_local_acs_observations_nodup st ->
    cadence_local_acs_observations_nodup st'.
  Proof.
    intros Hhandle Hacs.
    simpl in Hhandle.
    destruct
      (cadence_acs_handle_decide_timer
         validators window (cls_acs st))
      as [acs_outputs acs'] eqn:Hacs_timer.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timer_commands] eqn:Hfinish.
    inversion Hhandle; subst; clear Hhandle.
    eapply cadence_finish_acs_step_state_observations_nodup.
    {
      exact Hfinish.
    }
    {
      eapply cadence_acs_handle_decide_timer_state_observations_nodup.
      {
        exact Hacs_timer.
      }
      {
        exact Hacs.
      }
    }
  Qed.

  Lemma cadence_honest_acs_decide_timer_state_delivered_ready_quorums
      (now : LocalTime)
      (me : Validator)
      (window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timers) ->
    cadence_local_acs_delivered_ready_quorums st ->
    cadence_local_acs_delivered_ready_quorums st'.
  Proof.
    intros Hhandle Hacs.
    simpl in Hhandle.
    destruct
      (cadence_acs_handle_decide_timer
         validators window (cls_acs st))
      as [acs_outputs acs'] eqn:Hacs_timer.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timer_commands] eqn:Hfinish.
    inversion Hhandle; subst; clear Hhandle.
    eapply cadence_finish_acs_step_state_delivered_ready_quorums.
    {
      exact Hfinish.
    }
    {
      eapply cadence_acs_handle_decide_timer_state_delivered_ready_quorums.
      {
        exact Hacs_timer.
      }
      {
        exact Hacs.
      }
    }
  Qed.

  Lemma cadence_honest_startup_handler_state_nodup
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_local_acs_delivered_origins_nodup st ->
    cadence_local_acs_delivered_origins_nodup st'.
  Proof.
    intros Hhandle Hacs.
    unfold cadence_honest_startup_handler in Hhandle.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    pose proof
      (cadence_route_conductor_outputs_state_nodup
         me 0 conductor_outputs conductor' (acs := cls_acs st) Hacs)
      as Hrouted_nodup.
    remember
      (cadence_route_conductor_outputs
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as routed eqn:Hrouted.
    destruct routed as [routed_outputs routed_conductor routed_acs
                        routed_sent routed_timers].
    inversion Hhandle; subst; clear Hhandle.
    unfold cadence_local_acs_delivered_origins_nodup.
    simpl in Hrouted_nodup.
    exact Hrouted_nodup.
  Qed.

  Lemma cadence_honest_startup_handler_state_observations_nodup
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_local_acs_observations_nodup st ->
    cadence_local_acs_observations_nodup st'.
  Proof.
    intros Hhandle Hacs.
    unfold cadence_honest_startup_handler in Hhandle.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    pose proof
      (cadence_route_conductor_outputs_state_observations_nodup
         me 0 conductor_outputs conductor' (acs := cls_acs st) Hacs)
      as Hrouted_nodup.
    remember
      (cadence_route_conductor_outputs
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as routed eqn:Hrouted.
    destruct routed as [routed_outputs routed_conductor routed_acs
                        routed_sent routed_timers].
    inversion Hhandle; subst; clear Hhandle.
    unfold cadence_local_acs_observations_nodup.
    simpl in Hrouted_nodup.
    exact Hrouted_nodup.
  Qed.

  Lemma cadence_honest_startup_handler_state_delivered_ready_quorums
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_local_acs_delivered_ready_quorums st ->
    cadence_local_acs_delivered_ready_quorums st'.
  Proof.
    intros Hhandle Hacs.
    unfold cadence_honest_startup_handler in Hhandle.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    pose proof
      (cadence_route_conductor_outputs_state_delivered_ready_quorums
         me 0 conductor_outputs conductor' (acs := cls_acs st) Hacs)
      as Hrouted_quorums.
    remember
      (cadence_route_conductor_outputs
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as routed eqn:Hrouted.
    destruct routed as [routed_outputs routed_conductor routed_acs
                        routed_sent routed_timers].
    inversion Hhandle; subst; clear Hhandle.
    unfold cadence_local_acs_delivered_ready_quorums.
    simpl in Hrouted_quorums.
    exact Hrouted_quorums.
  Qed.

  Lemma cadence_honest_net_handler_state_nodup
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st =
      (outputs, st', sent) ->
    cadence_local_acs_delivered_origins_nodup st ->
    cadence_local_acs_delivered_origins_nodup st'.
  Proof.
    intros Hhandle Hacs.
    unfold cadence_honest_net_handler, cadence_honest_net_handler_full
      in Hhandle.
    destruct msg as [chorus_msg | acs_msg].
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      pose proof
        (cadence_finish_chorus_step_state_nodup Hfinish Hacs)
        as Hnodup.
      inversion Hfinish; subst; clear Hfinish.
      inversion Hhandle; subst; clear Hhandle.
      exact Hnodup.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[outputs0 st0] timer_commands] eqn:Hfinish.
      inversion Hhandle; subst; clear Hhandle.
      eapply cadence_finish_acs_step_state_nodup.
      {
        exact Hfinish.
      }
      {
        eapply cadence_acs_handle_message_state_nodup.
        {
          exact Hacs_handle.
        }
        {
          exact Hacs.
        }
      }
    }
  Qed.

  Lemma cadence_honest_net_handler_state_observations_nodup
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st =
      (outputs, st', sent) ->
    cadence_local_acs_observations_nodup st ->
    cadence_local_acs_observations_nodup st'.
  Proof.
    intros Hhandle Hacs.
    unfold cadence_honest_net_handler, cadence_honest_net_handler_full
      in Hhandle.
    destruct msg as [chorus_msg | acs_msg].
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      pose proof
        (cadence_finish_chorus_step_state_observations_nodup Hfinish Hacs)
        as Hnodup.
      inversion Hfinish; subst; clear Hfinish.
      inversion Hhandle; subst; clear Hhandle.
      exact Hnodup.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[outputs0 st0] timer_commands] eqn:Hfinish.
      inversion Hhandle; subst; clear Hhandle.
      eapply cadence_finish_acs_step_state_observations_nodup.
      {
        exact Hfinish.
      }
      {
        eapply cadence_acs_handle_message_state_observations_nodup.
        {
          exact Hacs_handle.
        }
        {
          exact Hacs.
        }
      }
    }
  Qed.

  Lemma cadence_honest_net_handler_state_delivered_ready_quorums
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st =
      (outputs, st', sent) ->
    cadence_local_acs_delivered_ready_quorums st ->
    cadence_local_acs_delivered_ready_quorums st'.
  Proof.
    intros Hhandle Hacs.
    unfold cadence_honest_net_handler, cadence_honest_net_handler_full
      in Hhandle.
    destruct msg as [chorus_msg | acs_msg].
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      pose proof
        (cadence_finish_chorus_step_state_delivered_ready_quorums
           Hfinish Hacs)
        as Hquorums.
      inversion Hfinish; subst; clear Hfinish.
      inversion Hhandle; subst; clear Hhandle.
      exact Hquorums.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs_handle.
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[outputs0 st0] timer_commands] eqn:Hfinish.
      inversion Hhandle; subst; clear Hhandle.
      eapply cadence_finish_acs_step_state_delivered_ready_quorums.
      {
        exact Hfinish.
      }
      {
        eapply cadence_acs_handle_message_state_delivered_ready_quorums.
        {
          exact Hacs_handle.
        }
        {
          exact Hacs.
        }
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_state_nodup
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st =
      (outputs, st', sent) ->
    cadence_local_acs_delivered_origins_nodup st ->
    cadence_local_acs_delivered_origins_nodup st'.
  Proof.
    intros Hhandle Hacs.
    unfold cadence_honest_input_handler in Hhandle.
    destruct inp as [proposal | now s mb cert].
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandle; subst; clear Hhandle.
      exact Hacs.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      pose proof
        (cadence_finish_chorus_step_state_nodup Hfinish Hacs)
        as Hnodup.
      inversion Hfinish; subst; clear Hfinish.
      inversion Hhandle; subst; clear Hhandle.
      exact Hnodup.
    }
  Qed.

  Lemma cadence_honest_input_handler_state_observations_nodup
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st =
      (outputs, st', sent) ->
    cadence_local_acs_observations_nodup st ->
    cadence_local_acs_observations_nodup st'.
  Proof.
    intros Hhandle Hacs.
    unfold cadence_honest_input_handler in Hhandle.
    destruct inp as [proposal | now s mb cert].
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandle; subst; clear Hhandle.
      exact Hacs.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      pose proof
        (cadence_finish_chorus_step_state_observations_nodup Hfinish Hacs)
        as Hnodup.
      inversion Hfinish; subst; clear Hfinish.
      inversion Hhandle; subst; clear Hhandle.
      exact Hnodup.
    }
  Qed.

  Lemma cadence_honest_input_handler_state_delivered_ready_quorums
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st =
      (outputs, st', sent) ->
    cadence_local_acs_delivered_ready_quorums st ->
    cadence_local_acs_delivered_ready_quorums st'.
  Proof.
    intros Hhandle Hacs.
    unfold cadence_honest_input_handler in Hhandle.
    destruct inp as [proposal | now s mb cert].
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandle; subst; clear Hhandle.
      exact Hacs.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      pose proof
        (cadence_finish_chorus_step_state_delivered_ready_quorums
           Hfinish Hacs)
        as Hquorums.
      inversion Hfinish; subst; clear Hfinish.
      inversion Hhandle; subst; clear Hhandle.
      exact Hquorums.
    }
  Qed.

  Lemma cadence_honest_timer_handler_state_nodup
      (now : LocalTime)
      (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st =
      (outputs, st', sent, timers) ->
    cadence_local_acs_delivered_origins_nodup st ->
    cadence_local_acs_delivered_origins_nodup st'.
  Proof.
    intros Hhandle Hacs.
    destruct tm as [chorus_timer | s | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandle.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      pose proof
        (cadence_finish_chorus_step_state_nodup Hfinish Hacs)
        as Hnodup.
      inversion Hfinish; subst; clear Hfinish.
      inversion Hhandle; subst; clear Hhandle.
      exact Hnodup.
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandle.
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate conductor_config
           me (slot_number s)
           (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      pose proof
        (cadence_finish_chorus_step_state_nodup Hfinish Hacs)
        as Hnodup.
      inversion Hhandle; subst; clear Hhandle.
      exact Hnodup.
    }
    {
      eapply cadence_honest_acs_decide_timer_state_nodup.
      {
        exact Hhandle.
      }
      {
        exact Hacs.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_state_observations_nodup
      (now : LocalTime)
      (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st =
      (outputs, st', sent, timers) ->
    cadence_local_acs_observations_nodup st ->
    cadence_local_acs_observations_nodup st'.
  Proof.
    intros Hhandle Hacs.
    destruct tm as [chorus_timer | s | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandle.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      pose proof
        (cadence_finish_chorus_step_state_observations_nodup Hfinish Hacs)
        as Hnodup.
      inversion Hfinish; subst; clear Hfinish.
      inversion Hhandle; subst; clear Hhandle.
      exact Hnodup.
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandle.
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate conductor_config
           me (slot_number s)
           (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      pose proof
        (cadence_finish_chorus_step_state_observations_nodup Hfinish Hacs)
        as Hnodup.
      inversion Hhandle; subst; clear Hhandle.
      exact Hnodup.
    }
    {
      eapply cadence_honest_acs_decide_timer_state_observations_nodup.
      {
        exact Hhandle.
      }
      {
        exact Hacs.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_state_delivered_ready_quorums
      (now : LocalTime)
      (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st =
      (outputs, st', sent, timers) ->
    cadence_local_acs_delivered_ready_quorums st ->
    cadence_local_acs_delivered_ready_quorums st'.
  Proof.
    intros Hhandle Hacs.
    destruct tm as [chorus_timer | s | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandle.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      pose proof
        (cadence_finish_chorus_step_state_delivered_ready_quorums
           Hfinish Hacs)
        as Hquorums.
      inversion Hfinish; subst; clear Hfinish.
      inversion Hhandle; subst; clear Hhandle.
      exact Hquorums.
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandle.
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate conductor_config
           me (slot_number s)
           (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      pose proof
        (cadence_finish_chorus_step_state_delivered_ready_quorums
           Hfinish Hacs)
        as Hquorums.
      inversion Hhandle; subst; clear Hhandle.
      exact Hquorums.
    }
    {
      eapply cadence_honest_acs_decide_timer_state_delivered_ready_quorums.
      {
        exact Hhandle.
      }
      {
        exact Hacs.
      }
    }
  Qed.

  Definition cadence_node_acs_delivered_origins_nodup
      (st : CadenceNodeStateT) : Prop :=
    match st with
    | CadenceHonestNodeState honest_state =>
        cadence_local_acs_delivered_origins_nodup honest_state
    | CadenceByzantineNodeState _ => True
    end.

  Definition cadence_node_acs_delivered_ready_quorums
      (st : CadenceNodeStateT) : Prop :=
    match st with
    | CadenceHonestNodeState honest_state =>
        cadence_local_acs_delivered_ready_quorums honest_state
    | CadenceByzantineNodeState _ => True
    end.

  Definition cadence_node_acs_observations_nodup
      (st : CadenceNodeStateT) : Prop :=
    match st with
    | CadenceHonestNodeState honest_state =>
        cadence_local_acs_observations_nodup honest_state
    | CadenceByzantineNodeState _ => True
    end.

  Lemma cadence_acs_init_state_nodup :
    cadence_acs_state_delivered_origins_nodup
      (@cadence_acs_init Validator).
  Proof.
    unfold cadence_acs_state_delivered_origins_nodup.
    simpl.
    intros window instance Hin.
    contradiction.
  Qed.

  Lemma cadence_acs_init_state_delivered_ready_quorums :
    cadence_acs_state_delivered_ready_quorums
      (@cadence_acs_init Validator).
  Proof.
    unfold cadence_acs_state_delivered_ready_quorums.
    simpl.
    intros window instance Hin.
    contradiction.
  Qed.

  Lemma cadence_acs_init_state_observations_nodup :
    cadence_acs_state_observations_nodup
      (@cadence_acs_init Validator).
  Proof.
    unfold cadence_acs_state_observations_nodup.
    simpl.
    intros window instance Hin.
    contradiction.
  Qed.

  Lemma cadence_initial_node_state_acs_nodup
      (v : Validator) :
    cadence_node_acs_delivered_origins_nodup
      (cadence_initial_node_state node_is_honest cadence_byzantine_init v).
  Proof.
    unfold cadence_initial_node_state.
    destruct (node_is_honest v).
    {
      unfold cadence_node_acs_delivered_origins_nodup.
      unfold cadence_initial_local_state.
      unfold cadence_local_acs_delivered_origins_nodup.
      simpl.
      exact cadence_acs_init_state_nodup.
    }
    {
      exact I.
    }
  Qed.

  Lemma cadence_initial_node_state_acs_delivered_ready_quorums
      (v : Validator) :
    cadence_node_acs_delivered_ready_quorums
      (cadence_initial_node_state node_is_honest cadence_byzantine_init v).
  Proof.
    unfold cadence_initial_node_state.
    destruct (node_is_honest v).
    {
      unfold cadence_node_acs_delivered_ready_quorums.
      unfold cadence_initial_local_state.
      unfold cadence_local_acs_delivered_ready_quorums.
      simpl.
      exact cadence_acs_init_state_delivered_ready_quorums.
    }
    {
      exact I.
    }
  Qed.

  Lemma cadence_initial_node_state_acs_observations_nodup
      (v : Validator) :
    cadence_node_acs_observations_nodup
      (cadence_initial_node_state node_is_honest cadence_byzantine_init v).
  Proof.
    unfold cadence_initial_node_state.
    destruct (node_is_honest v).
    {
      unfold cadence_node_acs_observations_nodup.
      unfold cadence_initial_local_state.
      unfold cadence_local_acs_observations_nodup.
      simpl.
      exact cadence_acs_init_state_observations_nodup.
    }
    {
      exact I.
    }
  Qed.

  Lemma cadence_initial_honest_node_state_shape
      (v : Validator) :
    node_is_honest v = true ->
    exists st : CadenceLocalStateT,
      cadence_initial_node_state node_is_honest cadence_byzantine_init v =
      CadenceHonestNodeState st.
  Proof.
    intros Hhonest.
    unfold cadence_initial_node_state.
    rewrite Hhonest.
    eexists.
    reflexivity.
  Qed.

  Lemma cadence_net_handler_honest_state_shape
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessageT)
      (st : CadenceLocalStateT)
      (st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_byzantine_net_handler
      now me src msg (CadenceHonestNodeState st) =
      (outputs, st', sent) ->
    exists honest_st' : CadenceLocalStateT,
      st' = CadenceHonestNodeState honest_st'.
  Proof.
    intros Hhandler.
    simpl in Hhandler.
    destruct
      (cadence_honest_net_handler
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
         sign_commit_entries
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fast_commit_certificate
         valid_fallback_vote valid_mvba_input
         try_fast_metablock try_fast_commit_certificate try_fallback_metablock
         conductor_config acs_decision_delay
         now me src msg st)
      as [[outputs0 honest_st'] sent0].
    inversion Hhandler; subst; clear Hhandler.
    exists honest_st'.
    reflexivity.
  Qed.

  Lemma cadence_input_handler_honest_state_shape
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st : CadenceLocalStateT)
      (st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      cadence_byzantine_input_handler
      me inp (CadenceHonestNodeState st) =
      (outputs, st', sent) ->
    exists honest_st' : CadenceLocalStateT,
      st' = CadenceHonestNodeState honest_st'.
  Proof.
    intros Hhandler.
    simpl in Hhandler.
    destruct
      (cadence_honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares
         sign_fallback_entry sign_commit_entries
         valid_commit_vote
         valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
         conductor_config acs_decision_delay
         me inp st)
      as [[outputs0 honest_st'] sent0].
    inversion Hhandler; subst; clear Hhandler.
    exists honest_st'.
    reflexivity.
  Qed.

  Lemma cadence_startup_handler_honest_state_shape
      (me : Validator)
      (st : CadenceLocalStateT)
      (st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_startup_handler
      validators conductor_config acs_decision_delay
      cadence_byzantine_startup_handler
      me (CadenceHonestNodeState st) =
      (outputs, st', sent, timers) ->
    exists honest_st' : CadenceLocalStateT,
      st' = CadenceHonestNodeState honest_st'.
  Proof.
    intros Hhandler.
    simpl in Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    eexists.
    reflexivity.
  Qed.

  Lemma cadence_timer_handler_honest_state_shape
      (now : LocalTime)
      (me : Validator)
      (tm : CadenceTimerT)
      (st : CadenceLocalStateT)
      (st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_byzantine_timer_handler
      now me tm (CadenceHonestNodeState st) =
      (outputs, st', sent, timers) ->
    exists honest_st' : CadenceLocalStateT,
      st' = CadenceHonestNodeState honest_st'.
  Proof.
    intros Hhandler.
    simpl in Hhandler.
    destruct
      (cadence_honest_timer_handler
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
         valid_mvba_input
      try_fallback_metablock
         conductor_config acs_decision_delay
         now me tm st)
      as [[[outputs0 honest_st'] sent0] timers0].
    inversion Hhandler; subst; clear Hhandler.
    exists honest_st'.
    reflexivity.
  Qed.

  Definition cadence_node_state_positive
      (st : CadenceNodeStateT) : Prop :=
    match st with
    | CadenceHonestNodeState honest_state =>
        acs_conductor_pending_decisions_positive
          conductor_config (cls_conductor honest_state) /\
        cadence_acs_state_positive (cls_acs honest_state)
    | CadenceByzantineNodeState _ => True
    end.

  Definition cadence_network_state_positive
      (net : CadenceNetworkT) : Prop :=
    forall v : Validator,
      cadence_node_state_positive (tn_state net v).

  Lemma cadence_initial_node_state_positive
      (v : Validator) :
    cadence_node_state_positive
      (cadence_initial_node_state
         node_is_honest cadence_byzantine_init v).
  Proof.
    unfold cadence_node_state_positive.
    unfold cadence_initial_node_state.
    destruct (node_is_honest v).
    {
      unfold cadence_initial_local_state.
      simpl.
      split.
      {
        apply acs_conductor_pending_decisions_empty_positive.
        reflexivity.
      }
      {
        intros window instance Hin.
        simpl in Hin.
        contradiction.
      }
    }
    {
      exact I.
    }
  Qed.

  Lemma cadence_timed_init_network_state_positive :
    cadence_network_state_positive
      (@timed_init_network CadenceTimedParamsT).
  Proof.
    intros v.
    unfold timed_init_network.
    simpl.
    apply cadence_initial_node_state_positive.
  Qed.

  Lemma cadence_net_handler_node_state_positive
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_byzantine_net_handler
      now me src msg st =
      (outputs, st', sent) ->
    cadence_node_state_positive st ->
    cadence_node_state_positive st'.
  Proof.
    intros Hhandle Hpositive.
    unfold cadence_net_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           conductor_config acs_decision_delay
           now me src msg honest_state)
        as [[outputs0 honest_state'] sent0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hpositive.
      simpl.
      eapply cadence_honest_net_handler_state_positive.
      {
        exact Hpositive.
      }
      {
        exact Hhonest.
      }
    }
    {
      destruct
        (cadence_byzantine_net_handler now me src msg byz_state)
        as [[outputs0 byz_state'] sent0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_input_handler_node_state_positive
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      cadence_byzantine_input_handler
      me inp st =
      (outputs, st', sent) ->
    cadence_node_state_positive st ->
    cadence_node_state_positive st'.
  Proof.
    intros Hhandle Hpositive.
    unfold cadence_input_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           me inp honest_state)
        as [[outputs0 honest_state'] sent0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hpositive.
      simpl.
      eapply cadence_honest_input_handler_state_positive.
      {
        exact Hpositive.
      }
      {
        exact Hhonest.
      }
    }
    {
      destruct
        (cadence_byzantine_input_handler me inp byz_state)
        as [[outputs0 byz_state'] sent0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_startup_handler_node_state_positive
      (me : Validator)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_startup_handler
      validators conductor_config acs_decision_delay
      cadence_byzantine_startup_handler
      me st =
      (outputs, st', sent, timers) ->
    cadence_node_state_positive st ->
    cadence_node_state_positive st'.
  Proof.
    intros Hhandle Hpositive.
    unfold cadence_startup_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_startup_handler
           validators conductor_config acs_decision_delay me honest_state)
        as [[[outputs0 honest_state'] sent0] timers0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hpositive.
      simpl.
      eapply cadence_honest_startup_handler_state_positive.
      {
        exact Hpositive.
      }
      {
        exact Hhonest.
      }
    }
    {
      destruct
        (cadence_byzantine_startup_handler me byz_state)
        as [[[outputs0 byz_state'] sent0] timers0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_timer_handler_node_state_positive
      (now : LocalTime)
      (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    (forall pairs,
      cadence_acs_pairs_positive pairs ->
      cadence_quorum_size validators <= length pairs ->
      0 < acs_conductor_decision_first_slot conductor_config pairs) ->
    cadence_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_byzantine_timer_handler
      now me tm st =
      (outputs, st', sent, timers) ->
    cadence_node_state_positive st ->
    cadence_node_state_positive st'.
  Proof.
    intros Hmedian Hhandle Hpositive.
    unfold cadence_timer_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_timer_handler
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
           valid_mvba_input
      try_fallback_metablock
           conductor_config acs_decision_delay
           now me tm honest_state)
        as [[[outputs0 honest_state'] sent0] timers0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hpositive.
      simpl.
      eapply cadence_honest_timer_handler_state_positive.
      {
        exact Hmedian.
      }
      {
        exact Hpositive.
      }
      {
        exact Hhonest.
      }
    }
    {
      destruct
        (cadence_byzantine_timer_handler now me tm byz_state)
        as [[[outputs0 byz_state'] sent0] timers0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_timed_step_state_positive
      (net net' : CadenceNetworkT) (ev : CadenceEventT) :
    (forall pairs,
      cadence_acs_pairs_positive pairs ->
      cadence_quorum_size validators <= length pairs ->
      0 < acs_conductor_decision_first_slot conductor_config pairs) ->
    @timed_step CadenceTimedParamsT net net' ev ->
    cadence_network_state_positive net ->
    cadence_network_state_positive net'.
  Proof.
    intros Hmedian Hstep Hpositive v.
    unfold cadence_network_state_positive in Hpositive.
    destruct Hstep as
      [net0 event_time pre post p outputs d sent new_packets next_id'
       Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      destruct net0 as
        [net_time net_state net_packets net_timers net_started net_next_id];
      simpl in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_net_handler_node_state_positive.
        {
          exact Hhandler.
        }
        {
          apply Hpositive.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hpositive.
      }
    }

    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_input_handler_node_state_positive.
        {
          exact Hhandler.
        }
        {
          apply Hpositive.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hpositive.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_input_handler_node_state_positive.
        {
          exact Hhandler.
        }
        {
          apply Hpositive.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hpositive.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_startup_handler_node_state_positive.
        {
          exact Hhandler.
        }
        {
          apply Hpositive.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hpositive.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_timer_handler_node_state_positive.
        {
          exact Hmedian.
        }
        {
          exact Hhandler.
        }
        {
          apply Hpositive.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hpositive.
      }
    }
    {
      apply Hpositive.
    }
    {
      apply Hpositive.
    }
  Qed.

  Lemma cadence_timed_step_star_state_positive
      (net net' : CadenceNetworkT) (tr : list CadenceEventT) :
    (forall pairs,
      cadence_acs_pairs_positive pairs ->
      cadence_quorum_size validators <= length pairs ->
      0 < acs_conductor_decision_first_slot conductor_config pairs) ->
    @timed_step_star CadenceTimedParamsT net net' tr ->
    cadence_network_state_positive net ->
    cadence_network_state_positive net'.
  Proof.
    intros Hmedian Hstar.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros Hpositive.
    {
      exact Hpositive.
    }
    {
      apply IH.
      eapply cadence_timed_step_state_positive.
      {
        exact Hmedian.
      }
      {
        exact Hstep.
      }
      {
        exact Hpositive.
      }
    }
  Qed.

  Lemma cadence_initialized_execution_state_positive
      (tr : list CadenceEventT) (net : CadenceNetworkT) :
    (forall pairs,
      cadence_acs_pairs_positive pairs ->
      cadence_quorum_size validators <= length pairs ->
      0 < acs_conductor_decision_first_slot conductor_config pairs) ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    cadence_network_state_positive net.
  Proof.
    intros Hmedian Hexec.
    unfold initialized_timed_execution in Hexec.
    eapply cadence_timed_step_star_state_positive.
    {
      exact Hmedian.
    }
    {
      exact Hexec.
    }
    {
      exact cadence_timed_init_network_state_positive.
    }
  Qed.

  Definition cadence_network_acs_delivered_origins_nodup
      (net : CadenceNetworkT) : Prop :=
    forall v : Validator,
      cadence_node_acs_delivered_origins_nodup (tn_state net v).

  Definition cadence_network_acs_observations_nodup
      (net : CadenceNetworkT) : Prop :=
    forall v : Validator,
      cadence_node_acs_observations_nodup (tn_state net v).

  Lemma cadence_timed_init_network_acs_nodup :
    cadence_network_acs_delivered_origins_nodup
      (@timed_init_network CadenceTimedParamsT).
  Proof.
    intros v.
    unfold timed_init_network.
    simpl.
    exact (cadence_initial_node_state_acs_nodup v).
  Qed.

  Lemma cadence_timed_init_network_acs_observations_nodup :
    cadence_network_acs_observations_nodup
      (@timed_init_network CadenceTimedParamsT).
  Proof.
    intros v.
    unfold timed_init_network.
    simpl.
    exact (cadence_initial_node_state_acs_observations_nodup v).
  Qed.

  Lemma cadence_net_handler_state_nodup
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_byzantine_net_handler
      now me src msg st =
      (outputs, st', sent) ->
    cadence_node_acs_delivered_origins_nodup st ->
    cadence_node_acs_delivered_origins_nodup st'.
  Proof.
    intros Hhandle Hnodup.
    unfold cadence_net_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           conductor_config acs_decision_delay
           now me src msg honest_state)
        as [[outputs0 honest_state'] sent0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hnodup.
      simpl.
      eapply cadence_honest_net_handler_state_nodup.
      {
        exact Hhonest.
      }
      {
        exact Hnodup.
      }
    }
    {
      destruct
        (cadence_byzantine_net_handler now me src msg byz_state)
        as [[outputs0 byz_state'] sent0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_input_handler_state_nodup
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      cadence_byzantine_input_handler
      me inp st =
      (outputs, st', sent) ->
    cadence_node_acs_delivered_origins_nodup st ->
    cadence_node_acs_delivered_origins_nodup st'.
  Proof.
    intros Hhandle Hnodup.
    unfold cadence_input_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           me inp honest_state)
        as [[outputs0 honest_state'] sent0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hnodup.
      simpl.
      eapply cadence_honest_input_handler_state_nodup.
      {
        exact Hhonest.
      }
      {
        exact Hnodup.
      }
    }
    {
      destruct
        (cadence_byzantine_input_handler me inp byz_state)
        as [[outputs0 byz_state'] sent0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_startup_handler_state_nodup
      (me : Validator)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_startup_handler
      validators conductor_config acs_decision_delay
      cadence_byzantine_startup_handler
      me st =
      (outputs, st', sent, timers) ->
    cadence_node_acs_delivered_origins_nodup st ->
    cadence_node_acs_delivered_origins_nodup st'.
  Proof.
    intros Hhandle Hnodup.
    unfold cadence_startup_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_startup_handler
           validators conductor_config acs_decision_delay me honest_state)
        as [[[outputs0 honest_state'] sent0] timers0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hnodup.
      simpl.
      eapply cadence_honest_startup_handler_state_nodup.
      {
        exact Hhonest.
      }
      {
        exact Hnodup.
      }
    }
    {
      destruct
        (cadence_byzantine_startup_handler me byz_state)
        as [[[outputs0 byz_state'] sent0] timers0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_timer_handler_state_nodup
      (now : LocalTime)
      (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_byzantine_timer_handler
      now me tm st =
      (outputs, st', sent, timers) ->
    cadence_node_acs_delivered_origins_nodup st ->
    cadence_node_acs_delivered_origins_nodup st'.
  Proof.
    intros Hhandle Hnodup.
    unfold cadence_timer_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_timer_handler
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
           valid_mvba_input
      try_fallback_metablock
           conductor_config acs_decision_delay
           now me tm honest_state)
        as [[[outputs0 honest_state'] sent0] timers0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hnodup.
      simpl.
      eapply cadence_honest_timer_handler_state_nodup.
      {
        exact Hhonest.
      }
      {
        exact Hnodup.
      }
    }
    {
      destruct
        (cadence_byzantine_timer_handler now me tm byz_state)
        as [[[outputs0 byz_state'] sent0] timers0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_net_handler_state_observations_nodup
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_byzantine_net_handler
      now me src msg st =
      (outputs, st', sent) ->
    cadence_node_acs_observations_nodup st ->
    cadence_node_acs_observations_nodup st'.
  Proof.
    intros Hhandle Hnodup.
    unfold cadence_net_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           conductor_config acs_decision_delay
           now me src msg honest_state)
        as [[outputs0 honest_state'] sent0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hnodup.
      simpl.
      eapply cadence_honest_net_handler_state_observations_nodup.
      {
        exact Hhonest.
      }
      {
        exact Hnodup.
      }
    }
    {
      destruct
        (cadence_byzantine_net_handler now me src msg byz_state)
        as [[outputs0 byz_state'] sent0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_input_handler_state_observations_nodup
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      cadence_byzantine_input_handler
      me inp st =
      (outputs, st', sent) ->
    cadence_node_acs_observations_nodup st ->
    cadence_node_acs_observations_nodup st'.
  Proof.
    intros Hhandle Hnodup.
    unfold cadence_input_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           me inp honest_state)
        as [[outputs0 honest_state'] sent0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hnodup.
      simpl.
      eapply cadence_honest_input_handler_state_observations_nodup.
      {
        exact Hhonest.
      }
      {
        exact Hnodup.
      }
    }
    {
      destruct
        (cadence_byzantine_input_handler me inp byz_state)
        as [[outputs0 byz_state'] sent0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_startup_handler_state_observations_nodup
      (me : Validator)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_startup_handler
      validators conductor_config acs_decision_delay
      cadence_byzantine_startup_handler
      me st =
      (outputs, st', sent, timers) ->
    cadence_node_acs_observations_nodup st ->
    cadence_node_acs_observations_nodup st'.
  Proof.
    intros Hhandle Hnodup.
    unfold cadence_startup_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_startup_handler
           validators conductor_config acs_decision_delay me honest_state)
        as [[[outputs0 honest_state'] sent0] timers0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hnodup.
      simpl.
      eapply cadence_honest_startup_handler_state_observations_nodup.
      {
        exact Hhonest.
      }
      {
        exact Hnodup.
      }
    }
    {
      destruct
        (cadence_byzantine_startup_handler me byz_state)
        as [[[outputs0 byz_state'] sent0] timers0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_timer_handler_state_observations_nodup
      (now : LocalTime)
      (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_byzantine_timer_handler
      now me tm st =
      (outputs, st', sent, timers) ->
    cadence_node_acs_observations_nodup st ->
    cadence_node_acs_observations_nodup st'.
  Proof.
    intros Hhandle Hnodup.
    unfold cadence_timer_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_timer_handler
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
           valid_mvba_input
      try_fallback_metablock
           conductor_config acs_decision_delay
           now me tm honest_state)
        as [[[outputs0 honest_state'] sent0] timers0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hnodup.
      simpl.
      eapply cadence_honest_timer_handler_state_observations_nodup.
      {
        exact Hhonest.
      }
      {
        exact Hnodup.
      }
    }
    {
      destruct
        (cadence_byzantine_timer_handler now me tm byz_state)
        as [[[outputs0 byz_state'] sent0] timers0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_net_handler_state_delivered_ready_quorums
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_byzantine_net_handler
      now me src msg st =
      (outputs, st', sent) ->
    cadence_node_acs_delivered_ready_quorums st ->
    cadence_node_acs_delivered_ready_quorums st'.
  Proof.
    intros Hhandle Hquorums.
    unfold cadence_net_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           conductor_config acs_decision_delay
           now me src msg honest_state)
        as [[outputs0 honest_state'] sent0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hquorums.
      simpl.
      eapply cadence_honest_net_handler_state_delivered_ready_quorums.
      {
        exact Hhonest.
      }
      {
        exact Hquorums.
      }
    }
    {
      destruct
        (cadence_byzantine_net_handler now me src msg byz_state)
        as [[outputs0 byz_state'] sent0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_input_handler_state_delivered_ready_quorums
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      cadence_byzantine_input_handler
      me inp st =
      (outputs, st', sent) ->
    cadence_node_acs_delivered_ready_quorums st ->
    cadence_node_acs_delivered_ready_quorums st'.
  Proof.
    intros Hhandle Hquorums.
    unfold cadence_input_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           me inp honest_state)
        as [[outputs0 honest_state'] sent0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hquorums.
      simpl.
      eapply cadence_honest_input_handler_state_delivered_ready_quorums.
      {
        exact Hhonest.
      }
      {
        exact Hquorums.
      }
    }
    {
      destruct
        (cadence_byzantine_input_handler me inp byz_state)
        as [[outputs0 byz_state'] sent0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_startup_handler_state_delivered_ready_quorums
      (me : Validator)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_startup_handler
      validators conductor_config acs_decision_delay
      cadence_byzantine_startup_handler
      me st =
      (outputs, st', sent, timers) ->
    cadence_node_acs_delivered_ready_quorums st ->
    cadence_node_acs_delivered_ready_quorums st'.
  Proof.
    intros Hhandle Hquorums.
    unfold cadence_startup_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_startup_handler
           validators conductor_config acs_decision_delay me honest_state)
        as [[[outputs0 honest_state'] sent0] timers0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hquorums.
      simpl.
      eapply cadence_honest_startup_handler_state_delivered_ready_quorums.
      {
        exact Hhonest.
      }
      {
        exact Hquorums.
      }
    }
    {
      destruct
        (cadence_byzantine_startup_handler me byz_state)
        as [[[outputs0 byz_state'] sent0] timers0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_timer_handler_state_delivered_ready_quorums
      (now : LocalTime)
      (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_byzantine_timer_handler
      now me tm st =
      (outputs, st', sent, timers) ->
    cadence_node_acs_delivered_ready_quorums st ->
    cadence_node_acs_delivered_ready_quorums st'.
  Proof.
    intros Hhandle Hquorums.
    unfold cadence_timer_handler in Hhandle.
    destruct st as [honest_state | byz_state].
    {
      destruct
        (cadence_honest_timer_handler
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
           valid_mvba_input
      try_fallback_metablock
           conductor_config acs_decision_delay
           now me tm honest_state)
        as [[[outputs0 honest_state'] sent0] timers0] eqn:Hhonest.
      inversion Hhandle; subst; clear Hhandle.
      simpl in Hquorums.
      simpl.
      eapply cadence_honest_timer_handler_state_delivered_ready_quorums.
      {
        exact Hhonest.
      }
      {
        exact Hquorums.
      }
    }
    {
      destruct
        (cadence_byzantine_timer_handler now me tm byz_state)
        as [[[outputs0 byz_state'] sent0] timers0].
      inversion Hhandle; subst; clear Hhandle.
      exact I.
    }
  Qed.

  Lemma cadence_timed_step_acs_nodup
      (net net' : CadenceNetworkT) (ev : CadenceEventT) :
    @timed_step CadenceTimedParamsT net net' ev ->
    cadence_network_acs_delivered_origins_nodup net ->
    cadence_network_acs_delivered_origins_nodup net'.
  Proof.
    intros Hstep Hnodup v.
    unfold cadence_network_acs_delivered_origins_nodup in Hnodup.
    destruct Hstep as
      [net0 event_time pre post p outputs d sent new_packets next_id'
       Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      destruct net0 as
        [net_time net_state net_packets net_timers net_started net_next_id];
      simpl in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_net_handler_state_nodup.
        {
          exact Hhandler.
        }
        {
          apply Hnodup.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hnodup.
      }
    }

    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_input_handler_state_nodup.
        {
          exact Hhandler.
        }
        {
          apply Hnodup.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hnodup.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_input_handler_state_nodup.
        {
          exact Hhandler.
        }
        {
          apply Hnodup.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hnodup.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_startup_handler_state_nodup.
        {
          exact Hhandler.
        }
        {
          apply Hnodup.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hnodup.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_timer_handler_state_nodup.
        {
          exact Hhandler.
        }
        {
          apply Hnodup.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hnodup.
      }
    }
    {
      apply Hnodup.
    }
    {
      apply Hnodup.
    }
  Qed.

  Lemma cadence_timed_step_acs_observations_nodup
      (net net' : CadenceNetworkT) (ev : CadenceEventT) :
    @timed_step CadenceTimedParamsT net net' ev ->
    cadence_network_acs_observations_nodup net ->
    cadence_network_acs_observations_nodup net'.
  Proof.
    intros Hstep Hnodup v.
    unfold cadence_network_acs_observations_nodup in Hnodup.
    destruct Hstep as
      [net0 event_time pre post p outputs d sent new_packets next_id'
       Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      destruct net0 as
        [net_time net_state net_packets net_timers net_started net_next_id];
      simpl in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_net_handler_state_observations_nodup.
        {
          exact Hhandler.
        }
        {
          apply Hnodup.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hnodup.
      }
    }

    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_input_handler_state_observations_nodup.
        {
          exact Hhandler.
        }
        {
          apply Hnodup.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hnodup.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_input_handler_state_observations_nodup.
        {
          exact Hhandler.
        }
        {
          apply Hnodup.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hnodup.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_startup_handler_state_observations_nodup.
        {
          exact Hhandler.
        }
        {
          apply Hnodup.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hnodup.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_timer_handler_state_observations_nodup.
        {
          exact Hhandler.
        }
        {
          apply Hnodup.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hnodup.
      }
    }
    {
      apply Hnodup.
    }
    {
      apply Hnodup.
    }
  Qed.

  Lemma cadence_timed_step_preserves_honest_state_shape_for_node
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st : CadenceLocalStateT) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    exists st' : CadenceLocalStateT,
      tn_state net' v = CadenceHonestNodeState st'.
  Proof.
    intros Hstep Hstate.
    destruct Hstep as
      [net0 event_time pre post p outputs d sent new_packets next_id'
       Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      destruct net0 as
        [net_time net_state net_packets net_timers net_started net_next_id];
      simpl in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        eapply cadence_net_handler_honest_state_shape in Hhandler.
        destruct Hhandler as [st' Hshape].
        exists st'.
        exact Hshape.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }

    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        eapply cadence_input_handler_honest_state_shape in Hhandler.
        destruct Hhandler as [st' Hshape].
        exists st'.
        exact Hshape.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        eapply cadence_input_handler_honest_state_shape in Hhandler.
        destruct Hhandler as [st' Hshape].
        exists st'.
        exact Hshape.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        eapply cadence_startup_handler_honest_state_shape in Hhandler.
        destruct Hhandler as [st' Hshape].
        exists st'.
        exact Hshape.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        eapply cadence_timer_handler_honest_state_shape in Hhandler.
        destruct Hhandler as [st' Hshape].
        exists st'.
        exact Hshape.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }
    {
      exists st.
      exact Hstate.
    }
    {
      exists st.
      exact Hstate.
    }
  Qed.

  Lemma cadence_timed_step_star_acs_nodup
      (net net' : CadenceNetworkT) (tr : list CadenceEventT) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    cadence_network_acs_delivered_origins_nodup net ->
    cadence_network_acs_delivered_origins_nodup net'.
  Proof.
    intros Hstar.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros Hnodup.
    {
      exact Hnodup.
    }
    {
      apply IH.
      eapply cadence_timed_step_acs_nodup.
      {
        exact Hstep.
      }
      {
        exact Hnodup.
      }
    }
  Qed.

  Lemma cadence_timed_step_star_acs_observations_nodup
      (net net' : CadenceNetworkT) (tr : list CadenceEventT) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    cadence_network_acs_observations_nodup net ->
    cadence_network_acs_observations_nodup net'.
  Proof.
    intros Hstar.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros Hnodup.
    {
      exact Hnodup.
    }
    {
      apply IH.
      eapply cadence_timed_step_acs_observations_nodup.
      {
        exact Hstep.
      }
      {
        exact Hnodup.
      }
    }
  Qed.

  Lemma cadence_initialized_execution_acs_nodup
      (tr : list CadenceEventT) (net : CadenceNetworkT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    cadence_network_acs_delivered_origins_nodup net.
  Proof.
    intros Hexec.
    unfold initialized_timed_execution in Hexec.
    eapply cadence_timed_step_star_acs_nodup.
    {
      exact Hexec.
    }
    {
      exact cadence_timed_init_network_acs_nodup.
    }
  Qed.

  Lemma cadence_initialized_execution_acs_observations_nodup
      (tr : list CadenceEventT) (net : CadenceNetworkT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    cadence_network_acs_observations_nodup net.
  Proof.
    intros Hexec.
    unfold initialized_timed_execution in Hexec.
    eapply cadence_timed_step_star_acs_observations_nodup.
    {
      exact Hexec.
    }
    {
      exact cadence_timed_init_network_acs_observations_nodup.
    }
  Qed.

  Definition cadence_network_acs_delivered_ready_quorums
      (net : CadenceNetworkT) : Prop :=
    forall v : Validator,
      cadence_node_acs_delivered_ready_quorums (tn_state net v).

  Lemma cadence_timed_init_network_acs_delivered_ready_quorums :
    cadence_network_acs_delivered_ready_quorums
      (@timed_init_network CadenceTimedParamsT).
  Proof.
    intros v.
    unfold timed_init_network.
    simpl.
    exact (cadence_initial_node_state_acs_delivered_ready_quorums v).
  Qed.

  Lemma cadence_timed_step_acs_delivered_ready_quorums
      (net net' : CadenceNetworkT) (ev : CadenceEventT) :
    @timed_step CadenceTimedParamsT net net' ev ->
    cadence_network_acs_delivered_ready_quorums net ->
    cadence_network_acs_delivered_ready_quorums net'.
  Proof.
    intros Hstep Hquorums v.
    unfold cadence_network_acs_delivered_ready_quorums in Hquorums.
    destruct Hstep as
      [net0 event_time pre post p outputs d sent new_packets next_id'
       Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      destruct net0 as
        [net_time net_state net_packets net_timers net_started net_next_id];
      simpl in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_net_handler_state_delivered_ready_quorums.
        {
          exact Hhandler.
        }
        {
          apply Hquorums.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hquorums.
      }
    }

    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_input_handler_state_delivered_ready_quorums.
        {
          exact Hhandler.
        }
        {
          apply Hquorums.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hquorums.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_input_handler_state_delivered_ready_quorums.
        {
          exact Hhandler.
        }
        {
          apply Hquorums.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hquorums.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_startup_handler_state_delivered_ready_quorums.
        {
          exact Hhandler.
        }
        {
          apply Hquorums.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hquorums.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        eapply cadence_timer_handler_state_delivered_ready_quorums.
        {
          exact Hhandler.
        }
        {
          apply Hquorums.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hquorums.
      }
    }
    {
      apply Hquorums.
    }
    {
      apply Hquorums.
    }
  Qed.

  Lemma cadence_timed_step_star_acs_delivered_ready_quorums
      (net net' : CadenceNetworkT) (tr : list CadenceEventT) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    cadence_network_acs_delivered_ready_quorums net ->
    cadence_network_acs_delivered_ready_quorums net'.
  Proof.
    intros Hstar.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros Hquorums.
    {
      exact Hquorums.
    }
    {
      apply IH.
      eapply cadence_timed_step_acs_delivered_ready_quorums.
      {
        exact Hstep.
      }
      {
        exact Hquorums.
      }
    }
  Qed.

  Lemma cadence_initialized_execution_acs_delivered_ready_quorums
      (tr : list CadenceEventT) (net : CadenceNetworkT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    cadence_network_acs_delivered_ready_quorums net.
  Proof.
    intros Hexec.
    unfold initialized_timed_execution in Hexec.
    eapply cadence_timed_step_star_acs_delivered_ready_quorums.
    {
      exact Hexec.
    }
    {
      exact cadence_timed_init_network_acs_delivered_ready_quorums.
    }
  Qed.

  Lemma cadence_timed_step_star_preserves_honest_state_shape_for_node
      (net net' : CadenceNetworkT) (tr : list CadenceEventT)
      (v : Validator) (st : CadenceLocalStateT) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    tn_state net v = CadenceHonestNodeState st ->
    exists st' : CadenceLocalStateT,
      tn_state net' v = CadenceHonestNodeState st'.
  Proof.
    intros Hstar.
    revert st.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st Hstate.
    {
      exists st.
      exact Hstate.
    }
    {
      destruct
        (cadence_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st)
           v Hstep Hstate)
        as [st2 Hstate2].
      eapply IH.
      exact Hstate2.
    }
  Qed.

  Lemma cadence_initialized_honest_state_shape
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    node_is_honest v = true ->
    exists st : CadenceLocalStateT,
      tn_state net v = CadenceHonestNodeState st.
  Proof.
    intros Hexec Hhonest.
    unfold initialized_timed_execution in Hexec.
    destruct
      (cadence_initial_honest_node_state_shape (v:=v) Hhonest)
      as [st0 Hstate0].
    eapply cadence_timed_step_star_preserves_honest_state_shape_for_node.
    {
      exact Hexec.
    }
    {
      exact Hstate0.
    }
  Qed.

  Lemma cadence_initialized_honest_event_pre_state
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    exists pre post net_before net_after st_before,
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before.
  Proof.
    intros Hexec Hin Hhonest.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT)
         net tr ev Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    destruct
      (cadence_initial_honest_node_state_shape (v:=v) Hhonest)
      as [initial_state Hinitial_state].
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before) (tr:=pre) (st:=initial_state)
         v Hprefix Hinitial_state)
      as [st_before Hstate_before].
    exists pre, post, net_before, net_after, st_before.
    repeat split.
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hstep.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hstate_before.
    }
  Qed.

  Lemma cadence_initialized_deliver_acs_init_ready_packet_pre_not_sent
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v sender : Validator)
      (delivered q : @timed_packet CadenceTimedParamsT)
      (outputs : list CadenceOutputT)
      (new_packets : list (@timed_packet CadenceTimedParamsT))
      (window first_slot : nat) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    te_kind ev = TimedEventDeliver delivered outputs new_packets ->
    tp_dst delivered = v ->
    tp_body delivered =
      @CMsgAcs Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        (CAcsMsgInit window sender first_slot) ->
    In q (event_sent_packets ev) ->
    tp_body q =
      @CMsgAcs Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        (CAcsMsgReady window sender first_slot v) ->
    exists pre post net_before net_after st_before,
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      cadence_acs_member_validator sender
        (cais_sent_readies
           (cadence_acs_lookup_instance
              window (cas_instances (cls_acs st_before)))) = false.
  Proof.
    intros Hexec Hin Hhonest Hkind Hdst Hbody Hsent Hready_body.
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) (v:=v)
         _ Hexec Hin Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htr [Hprefix [Hstep [Hsuffix Hstate_before]]]]]]]]].
    exists pre, post, net_before, net_after, st_before.
    repeat split.
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hstep.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hstate_before.
    }
    {
      eapply cadence_timed_step_honest_deliver_acs_init_ready_packet_pre_not_sent.
      {
        exact Hstep.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hkind.
      }
      {
        exact Hdst.
      }
      {
        exact Hbody.
      }
      {
        exact Hsent.
      }
      {
        exact Hready_body.
      }
    }
  Qed.

  Lemma cadence_initialized_deliver_acs_echo_ready_packet_pre_not_sent
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v origin echo_sender : Validator)
      (delivered q : @timed_packet CadenceTimedParamsT)
      (outputs : list CadenceOutputT)
      (new_packets : list (@timed_packet CadenceTimedParamsT))
      (window first_slot : nat) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    te_kind ev = TimedEventDeliver delivered outputs new_packets ->
    tp_dst delivered = v ->
    tp_body delivered =
      @CMsgAcs Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        (CAcsMsgEcho window origin first_slot echo_sender) ->
    In q (event_sent_packets ev) ->
    tp_body q =
      @CMsgAcs Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        (CAcsMsgReady window origin first_slot v) ->
    exists pre post net_before net_after st_before,
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      cadence_acs_member_validator origin
        (cais_sent_readies
           (cadence_acs_lookup_instance
              window (cas_instances (cls_acs st_before)))) = false.
  Proof.
    intros Hexec Hin Hhonest Hkind Hdst Hbody Hsent Hready_body.
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) (v:=v)
         _ Hexec Hin Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htr [Hprefix [Hstep [Hsuffix Hstate_before]]]]]]]]].
    exists pre, post, net_before, net_after, st_before.
    repeat split.
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hstep.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hstate_before.
    }
    {
      eapply cadence_timed_step_honest_deliver_acs_echo_ready_packet_pre_not_sent.
      {
        exact Hstep.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hkind.
      }
      {
        exact Hdst.
      }
      {
        exact Hbody.
      }
      {
        exact Hsent.
      }
      {
        exact Hready_body.
      }
    }
  Qed.

  Lemma cadence_initialized_deliver_acs_ready_ready_packet_pre_not_sent
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v origin ready_sender : Validator)
      (delivered q : @timed_packet CadenceTimedParamsT)
      (outputs : list CadenceOutputT)
      (new_packets : list (@timed_packet CadenceTimedParamsT))
      (window first_slot : nat) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    te_kind ev = TimedEventDeliver delivered outputs new_packets ->
    tp_dst delivered = v ->
    tp_body delivered =
      @CMsgAcs Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        (CAcsMsgReady window origin first_slot ready_sender) ->
    In q (event_sent_packets ev) ->
    tp_body q =
      @CMsgAcs Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert
        (CAcsMsgReady window origin first_slot v) ->
    exists pre post net_before net_after st_before,
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      cadence_acs_member_validator origin
        (cais_sent_readies
           (cadence_acs_lookup_instance
              window (cas_instances (cls_acs st_before)))) = false.
  Proof.
    intros Hexec Hin Hhonest Hkind Hdst Hbody Hsent Hready_body.
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) (v:=v)
         _ Hexec Hin Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htr [Hprefix [Hstep [Hsuffix Hstate_before]]]]]]]]].
    exists pre, post, net_before, net_after, st_before.
    repeat split.
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hstep.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hstate_before.
    }
    {
      eapply cadence_timed_step_honest_deliver_acs_ready_ready_packet_pre_not_sent.
      {
        exact Hstep.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hkind.
      }
      {
        exact Hdst.
      }
      {
        exact Hbody.
      }
      {
        exact Hsent.
      }
      {
        exact Hready_body.
      }
    }
  Qed.

  Lemma cadence_honest_acs_decide_timer_exposes_acs_decision
      (now : LocalTime)
      (me : Validator)
      (window : nat)
      (st : CadenceLocalStateT)
      (acs_outputs : list CadenceAcsOutputT)
      (acs' : CadenceAcsStateT)
      (pairs : list (Validator * nat))
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_acs_handle_decide_timer validators window (cls_acs st) =
      (acs_outputs, acs') ->
    In (CAcsOutputDecided window pairs) acs_outputs ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timers) ->
    In (COutputAcs (CAcsOutputDecided window pairs)) outputs.
  Proof.
    intros Hacs Hin Hhandler.
    simpl in Hhandler.
    rewrite Hacs in Hhandler.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timers0] eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    eapply cadence_finish_acs_step_preserves_acs_output.
    {
      exact Hin.
    }
    {
      exact Hfinish.
    }
  Qed.

  Lemma cadence_honest_acs_decide_timer_exposes_nodup_decision
      (now : LocalTime)
      (me : Validator)
      (window : nat)
      (st : CadenceLocalStateT)
      (acs_outputs : list CadenceAcsOutputT)
      (acs' : CadenceAcsStateT)
      (pairs : list (Validator * nat))
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_acs_handle_decide_timer validators window (cls_acs st) =
      (acs_outputs, acs') ->
    In (CAcsOutputDecided window pairs) acs_outputs ->
    cadence_local_acs_delivered_origins_nodup st ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timers) ->
    List.NoDup (List.map fst pairs).
  Proof.
    intros Hacs Hin Hnodup _Hhandler.
    unfold cadence_local_acs_delivered_origins_nodup in Hnodup.
    eapply cadence_acs_handle_decide_timer_outputs_nodup.
    {
      exact Hacs.
    }
    {
      exact Hin.
    }
    {
      exact Hnodup.
    }
  Qed.

  Lemma cadence_honest_timer_handler_acs_decision_output_nodup
      (now : LocalTime)
      (me : Validator)
      (window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (pairs : list (Validator * nat)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timers) ->
    cadence_local_acs_delivered_origins_nodup st ->
    In (COutputAcs (CAcsOutputDecided window pairs)) outputs ->
    List.NoDup (List.map fst pairs).
  Proof.
    intros Hhandler Hnodup Hout.
    simpl in Hhandler.
    destruct
      (cadence_acs_handle_decide_timer
         validators window (cls_acs st))
      as [acs_outputs acs'] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timers0] eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    assert
      (Hsource :
        In (CAcsOutputDecided window pairs) acs_outputs).
    {
      eapply cadence_finish_acs_step_acs_output_source.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
    unfold cadence_local_acs_delivered_origins_nodup in Hnodup.
    eapply cadence_acs_handle_decide_timer_outputs_nodup.
    {
      exact Hacs.
    }
    {
      exact Hsource.
    }
    {
      exact Hnodup.
    }
  Qed.

  Lemma cadence_honest_timer_handler_acs_decision_output_delivered
      (now : LocalTime)
      (me : Validator)
      (window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (pairs : list (Validator * nat)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timers) ->
    In (COutputAcs (CAcsOutputDecided window pairs)) outputs ->
    pairs =
      cais_delivered
        (cadence_acs_lookup_instance window (cas_instances (cls_acs st))).
  Proof.
    intros Hhandler Hout.
    simpl in Hhandler.
    destruct
      (cadence_acs_handle_decide_timer
         validators window (cls_acs st))
      as [acs_outputs acs'] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timers0] eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    assert
      (Hsource :
        In (CAcsOutputDecided window pairs) acs_outputs).
    {
      eapply cadence_finish_acs_step_acs_output_source.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
    eapply cadence_acs_handle_decide_timer_outputs_delivered.
    {
      exact Hacs.
    }
    {
      exact Hsource.
    }
  Qed.

  Lemma cadence_honest_timer_handler_acs_decision_feeds_conductor
      (now : LocalTime)
      (me : Validator)
      (window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (pairs : list (Validator * nat)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timers) ->
    In (COutputAcs (CAcsOutputDecided window pairs)) outputs ->
    exists conductor_outputs,
      acs_conductor_handle_input
        conductor_config
        (AcsCInputAcsDecided window pairs now)
        (cls_conductor st) =
        (conductor_outputs, cls_conductor st').
  Proof.
    intros Hhandler Hout.
    simpl in Hhandler.
    destruct
      (cadence_acs_handle_decide_timer
         validators window (cls_acs st))
      as [acs_outputs acs'] eqn:Htimer.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timers0] eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    assert
      (Hsource :
        In (CAcsOutputDecided window pairs) acs_outputs).
    {
      eapply cadence_finish_acs_step_acs_output_source.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
    assert
      (Hsingle :
        acs_outputs = [CAcsOutputDecided window pairs]).
    {
      eapply cadence_acs_handle_decide_timer_outputs_singleton.
      {
        exact Htimer.
      }
      {
        exact Hsource.
      }
    }
    unfold cadence_finish_acs_step in Hfinish.
    rewrite Hsingle in Hfinish.
    eapply cadence_finish_acs_step_singleton_feeds_conductor.
    exact Hfinish.
  Qed.

  Lemma cadence_honest_timer_handler_acs_decision_output_quorum
      (now : LocalTime)
      (me : Validator)
      (window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (pairs : list (Validator * nat)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timers) ->
    In (COutputAcs (CAcsOutputDecided window pairs)) outputs ->
    cadence_quorum_size validators <= length pairs.
  Proof.
    intros Hhandler Hout.
    simpl in Hhandler.
    destruct
      (cadence_acs_handle_decide_timer
         validators window (cls_acs st))
      as [acs_outputs acs'] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timers0] eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    assert
      (Hsource :
        In (CAcsOutputDecided window pairs) acs_outputs).
    {
      eapply cadence_finish_acs_step_acs_output_source.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
    eapply cadence_acs_handle_decide_timer_outputs_quorum.
    {
      exact Hacs.
    }
    {
      exact Hsource.
    }
  Qed.

  Lemma cadence_honest_timer_handler_acs_decision_output_delivered_any_window
      (now : LocalTime)
      (me : Validator)
      (timer_window output_window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (pairs : list (Validator * nat)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide timer_window) st =
      (outputs, st', sent, timers) ->
    In (COutputAcs (CAcsOutputDecided output_window pairs)) outputs ->
    output_window = timer_window /\
    pairs =
      cais_delivered
        (cadence_acs_lookup_instance
           timer_window (cas_instances (cls_acs st))).
  Proof.
    intros Hhandler Hout.
    simpl in Hhandler.
    destruct
      (cadence_acs_handle_decide_timer
         validators timer_window (cls_acs st))
      as [acs_outputs acs'] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timers0] eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    assert
      (Hsource :
        In (CAcsOutputDecided output_window pairs) acs_outputs).
    {
      eapply cadence_finish_acs_step_acs_output_source.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
    split.
    {
      eapply cadence_acs_handle_decide_timer_outputs_window.
      {
        exact Hacs.
      }
      {
        exact Hsource.
      }
    }
    {
      assert (Hwindow : output_window = timer_window).
      {
        eapply cadence_acs_handle_decide_timer_outputs_window.
        {
          exact Hacs.
        }
        {
          exact Hsource.
        }
      }
      subst output_window.
      eapply cadence_acs_handle_decide_timer_outputs_delivered.
      {
        exact Hacs.
      }
      {
        exact Hsource.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_acs_decision_output_nodup_any_window
      (now : LocalTime)
      (me : Validator)
      (timer_window output_window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (pairs : list (Validator * nat)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide timer_window) st =
      (outputs, st', sent, timers) ->
    cadence_local_acs_delivered_origins_nodup st ->
    In (COutputAcs (CAcsOutputDecided output_window pairs)) outputs ->
    List.NoDup (List.map fst pairs).
  Proof.
    intros Hhandler Hnodup Hout.
    simpl in Hhandler.
    destruct
      (cadence_acs_handle_decide_timer
         validators timer_window (cls_acs st))
      as [acs_outputs acs'] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timers0] eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    assert
      (Hsource :
        In (CAcsOutputDecided output_window pairs) acs_outputs).
    {
      eapply cadence_finish_acs_step_acs_output_source.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
    assert (Hwindow : output_window = timer_window).
    {
      eapply cadence_acs_handle_decide_timer_outputs_window.
      {
        exact Hacs.
      }
      {
        exact Hsource.
      }
    }
    subst output_window.
    unfold cadence_local_acs_delivered_origins_nodup in Hnodup.
    eapply cadence_acs_handle_decide_timer_outputs_nodup.
    {
      exact Hacs.
    }
    {
      exact Hsource.
    }
    {
      exact Hnodup.
    }
  Qed.

  Lemma cadence_honest_timer_handler_acs_decision_output_quorum_any_window
      (now : LocalTime)
      (me : Validator)
      (timer_window output_window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (pairs : list (Validator * nat)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide timer_window) st =
      (outputs, st', sent, timers) ->
    In (COutputAcs (CAcsOutputDecided output_window pairs)) outputs ->
    cadence_quorum_size validators <= length pairs.
  Proof.
    intros Hhandler Hout.
    simpl in Hhandler.
    destruct
      (cadence_acs_handle_decide_timer
         validators timer_window (cls_acs st))
      as [acs_outputs acs'] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timers0] eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    assert
      (Hsource :
        In (CAcsOutputDecided output_window pairs) acs_outputs).
    {
      eapply cadence_finish_acs_step_acs_output_source.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
    assert (Hwindow : output_window = timer_window).
    {
      eapply cadence_acs_handle_decide_timer_outputs_window.
      {
        exact Hacs.
      }
      {
        exact Hsource.
      }
    }
    subst output_window.
    eapply cadence_acs_handle_decide_timer_outputs_quorum.
    {
      exact Hacs.
    }
    {
      exact Hsource.
    }
  Qed.

  Lemma cadence_honest_timer_handler_acs_decision_output_window
      (now : LocalTime)
      (me : Validator)
      (timer_window output_window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (pairs : list (Validator * nat)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide timer_window) st =
      (outputs, st', sent, timers) ->
    In (COutputAcs (CAcsOutputDecided output_window pairs)) outputs ->
    output_window = timer_window.
  Proof.
    intros Hhandler Hout.
    simpl in Hhandler.
    destruct
      (cadence_acs_handle_decide_timer
         validators timer_window (cls_acs st))
      as [acs_outputs acs'] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timers0] eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    assert
      (Hsource :
        In (CAcsOutputDecided output_window pairs) acs_outputs).
    {
      eapply cadence_finish_acs_step_acs_output_source.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
    eapply cadence_acs_handle_decide_timer_outputs_window.
    {
      exact Hacs.
    }
    {
      exact Hsource.
    }
  Qed.

  Lemma cadence_timed_step_honest_event_acs_decision_output_is_timer
      (net net' : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (st : CadenceLocalStateT)
      (window : nat)
      (pairs : list (Validator * nat)) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    @event_timer CadenceTimedParamsT v (CTimerAcsDecide window) ev.
  Proof.
    intros Hstep Hstate Hout.
    destruct Hstep as
      [net0 event_time pre post p step_outputs d step_sent
       step_new_packets next_id' Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp step_outputs d step_sent step_new_packets
        next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time step_pre step_post scheduled step_outputs d step_sent
        step_timer_commands step_new_packets next_id'
        Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time step_pre step_post p Htime Hpackets
      | net0 event_time Htime ].
    {
      match type of Hout with
      | context[match ?commands with [] => _ | _ :: _ => _ end] =>
          destruct commands as [| step_timer_command step_timer_commands]
      end.
      all: simpl in Hout.
      all: destruct Hout as [Hdst Hout].
      all: rewrite Hdst in Hhandler.
      all: rewrite Hstate in Hhandler.
      all: simpl in Hhandler.
      all: destruct
        (cadence_honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           conductor_config acs_decision_delay
           (@local_time CadenceTimedParamsT v event_time)
           v (tp_src p) (tp_body p) st)
        as [[honest_outputs honest_state] honest_sent] eqn:Hhonest.
      all: inversion Hhandler; subst; clear Hhandler.
      all: exfalso.
      all: eapply cadence_honest_net_handler_no_acs_decision;
        [ exact Hhonest | exact Hout ].
    }
    {
      simpl in Hout.
      destruct Hout as [Hv Hout].
      subst h.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           v inp st)
        as [[honest_outputs honest_state] honest_sent] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_honest_input_handler_no_acs_decision.
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    {
      simpl in Hout.
      destruct Hout as [Hv Hout].
      subst h.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           v inp st)
        as [[honest_outputs honest_state] honest_sent] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_honest_input_handler_no_acs_decision.
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    {
      simpl in Hout.
      destruct Hout as [Hv Hout].
      subst h.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_route_conductor_outputs_no_acs_decision.
      {
        reflexivity.
      }
      {
        exact Hout.
      }
    }
    {
      simpl in Hout.
      destruct Hout as [Howner Hout].
      pose proof Howner as Howner_event.
      rewrite Howner in Hhandler.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      destruct (st_timer scheduled) as
        [chorus_timer | open_slot | timer_window].
      {
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (@local_time CadenceTimedParamsT v event_time)
             v (CTimerChorus chorus_timer) st)
          as [[[honest_outputs honest_state] honest_sent] honest_timers]
          eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        eapply cadence_honest_timer_handler_chorus_no_acs_decision.
        {
          exact Hhonest.
        }
        {
          exact Hout.
        }
      }
      {
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (@local_time CadenceTimedParamsT v event_time)
             v (CTimerOpenSlot open_slot) st)
          as [[[honest_outputs honest_state] honest_sent] honest_timers]
          eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        eapply cadence_honest_timer_handler_open_slot_no_acs_decision.
        {
          exact Hhonest.
        }
        {
          exact Hout.
        }
      }
      {
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (@local_time CadenceTimedParamsT v event_time)
             v (CTimerAcsDecide timer_window) st)
          as [[[honest_outputs honest_state] honest_sent] honest_timers]
          eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        pose proof
          (@cadence_honest_timer_handler_acs_decision_output_window
             (local_time (st_owner scheduled) event_time)
             (st_owner scheduled) timer_window window
             st honest_state step_outputs step_sent step_timer_commands
             pairs Hhonest Hout)
          as Hwindow.
        unfold event_timer.
        simpl.
        split.
        {
          exact Howner_event.
        }
        {
          subst window.
          reflexivity.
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

  Lemma cadence_timed_step_honest_event_acs_decision_output_nodup
      (net net' : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (st : CadenceLocalStateT)
      (window : nat)
      (pairs : list (Validator * nat)) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    cadence_local_acs_delivered_origins_nodup st ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    List.NoDup (List.map fst pairs).
  Proof.
    intros Hstep Hstate Hnodup Hout.
    destruct Hstep as
      [net0 event_time pre post p step_outputs d step_sent
       step_new_packets next_id' Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp step_outputs d step_sent step_new_packets
        next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time step_pre step_post scheduled step_outputs d step_sent
        step_timer_commands step_new_packets next_id'
        Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time step_pre step_post p Htime Hpackets
      | net0 event_time Htime ].
    {
      match type of Hout with
      | context[match ?commands with [] => _ | _ :: _ => _ end] =>
          destruct commands as [| step_timer_command step_timer_commands]
      end.
      all: simpl in Hout.
      all: destruct Hout as [Hdst Hout].
      all: rewrite Hdst in Hhandler.
      all: rewrite Hstate in Hhandler.
      all: simpl in Hhandler.
      all: destruct
        (cadence_honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           conductor_config acs_decision_delay
           (@local_time CadenceTimedParamsT v event_time)
           v (tp_src p) (tp_body p) st)
        as [[honest_outputs honest_state] honest_sent] eqn:Hhonest.
      all: inversion Hhandler; subst; clear Hhandler.
      all: exfalso.
      all: eapply cadence_honest_net_handler_no_acs_decision;
        [ exact Hhonest | exact Hout ].
    }
    {
      simpl in Hout.
      destruct Hout as [Hv Hout].
      subst h.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           v inp st)
        as [[honest_outputs honest_state] honest_sent] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_honest_input_handler_no_acs_decision.
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    {
      simpl in Hout.
      destruct Hout as [Hv Hout].
      subst h.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           v inp st)
        as [[honest_outputs honest_state] honest_sent] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_honest_input_handler_no_acs_decision.
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    {
      simpl in Hout.
      destruct Hout as [Hv Hout].
      subst h.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_route_conductor_outputs_no_acs_decision.
      {
        reflexivity.
      }
      {
        exact Hout.
      }
    }
    {
      simpl in Hout.
      destruct Hout as [Hv Hout].
      rewrite Hv in Hhandler.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      destruct (st_timer scheduled) as [chorus_timer | open_slot | timer_window].
      {
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (@local_time CadenceTimedParamsT v event_time)
             v (CTimerChorus chorus_timer) st)
          as [[[honest_outputs honest_state] honest_sent] honest_timers]
          eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        eapply cadence_honest_timer_handler_chorus_no_acs_decision.
        {
          exact Hhonest.
        }
        {
          exact Hout.
        }
      }
      {
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (@local_time CadenceTimedParamsT v event_time)
             v (CTimerOpenSlot open_slot) st)
          as [[[honest_outputs honest_state] honest_sent] honest_timers]
          eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        eapply cadence_honest_timer_handler_open_slot_no_acs_decision.
        {
          exact Hhonest.
        }
        {
          exact Hout.
        }
      }
      {
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (@local_time CadenceTimedParamsT v event_time)
             v (CTimerAcsDecide timer_window) st)
          as [[[honest_outputs honest_state] honest_sent] honest_timers]
          eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_honest_timer_handler_acs_decision_output_nodup_any_window.
        {
          exact Hhonest.
        }
        {
          exact Hnodup.
        }
        {
          exact Hout.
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

  Lemma cadence_timed_step_honest_event_acs_decision_output_delivered
      (net net' : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (st : CadenceLocalStateT)
      (window : nat)
      (pairs : list (Validator * nat)) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    pairs =
      cais_delivered
        (cadence_acs_lookup_instance window (cas_instances (cls_acs st))).
  Proof.
    intros Hstep Hstate Hout.
    assert
      (Htimer_event :
        @event_timer CadenceTimedParamsT
          v (CTimerAcsDecide window) ev).
    {
      eapply cadence_timed_step_honest_event_acs_decision_output_is_timer.
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hout.
      }
    }
    destruct Hstep as
      [net0 event_time pre post p step_outputs d step_sent
       step_new_packets next_id' Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp step_outputs d step_sent step_new_packets
        next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time step_pre step_post scheduled step_outputs d step_sent
        step_timer_commands step_new_packets next_id'
        Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time step_pre step_post p Htime Hpackets
      | net0 event_time Htime ];
      try solve [
        simpl in Htimer_event;
        repeat match type of Htimer_event with
        | context[match ?x with _ => _ end] => destruct x
        end;
        simpl in Htimer_event;
        contradiction
      ].
    destruct Htimer_event as [Howner Htimer].
    subst v.
    simpl in Hout.
    destruct Hout as [_ Hout].
    rewrite Hstate in Hhandler.
    simpl in Hhandler.
    destruct
      (cadence_honest_timer_handler
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries
         valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
         valid_mvba_input
      try_fallback_metablock
         conductor_config acs_decision_delay
         (@local_time CadenceTimedParamsT (st_owner scheduled) event_time)
         (st_owner scheduled) (st_timer scheduled) st)
      as [[[honest_outputs honest_state] honest_sent] honest_timers]
      eqn:Hhonest.
    inversion Hhandler; subst; clear Hhandler.
    rewrite Htimer in Hhonest.
    eapply cadence_honest_timer_handler_acs_decision_output_delivered.
    {
      exact Hhonest.
    }
    {
      exact Hout.
    }
  Qed.

  Lemma cadence_timed_step_honest_event_acs_decision_feeds_conductor
      (net net' : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (st : CadenceLocalStateT)
      (window : nat)
      (pairs : list (Validator * nat)) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists now outputs st_after sent timers conductor_outputs,
      now = @local_time CadenceTimedParamsT v (te_time ev) /\
      tn_state net' v = CadenceHonestNodeState st_after /\
      @cadence_honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry
        sign_fallback_slot sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_mvba_input
      try_fallback_metablock
        conductor_config acs_decision_delay
        now v (CTimerAcsDecide window) st =
        (outputs, st_after, sent, timers) /\
      In (COutputAcs (CAcsOutputDecided window pairs)) outputs /\
      acs_conductor_handle_input
        conductor_config
        (AcsCInputAcsDecided window pairs now)
        (cls_conductor st) =
        (conductor_outputs, cls_conductor st_after) /\
      (forall out,
        In out outputs ->
        @event_outputs CadenceTimedParamsT
          v out ev).
  Proof.
    intros Hstep Hstate Hout.
    assert
      (Htimer_event :
        @event_timer CadenceTimedParamsT
          v (CTimerAcsDecide window) ev).
    {
      eapply cadence_timed_step_honest_event_acs_decision_output_is_timer.
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
      {
        exact Hout.
      }
    }
    destruct Hstep as
      [net0 event_time pre post p step_outputs d step_sent
       step_new_packets next_id' Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp step_outputs d step_sent step_new_packets
        next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time step_pre step_post scheduled step_outputs d step_sent
        step_timer_commands step_new_packets next_id'
        Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time step_pre step_post p Htime Hpackets
      | net0 event_time Htime ];
      try solve [
        simpl in Htimer_event;
        repeat match type of Htimer_event with
        | context[match ?x with _ => _ end] => destruct x
        end;
        simpl in Htimer_event;
        contradiction
      ].
    destruct Htimer_event as [Howner Htimer].
    subst v.
    simpl in Hout.
    destruct Hout as [_ Hout].
    rewrite Hstate in Hhandler.
    simpl in Hhandler.
    rewrite Htimer in Hhandler.
    destruct
      (cadence_honest_timer_handler
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries
         valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
         valid_mvba_input
      try_fallback_metablock
         conductor_config acs_decision_delay
         (@local_time CadenceTimedParamsT (st_owner scheduled) event_time)
         (st_owner scheduled) (CTimerAcsDecide window) st)
      as [[[handler_outputs st_after] handler_sent] handler_timers]
      eqn:Hhonest.
    simpl in Hhandler.
    injection Hhandler as Houtputs Hstate_node Hsent Htimer_commands_eq.
    subst step_outputs d step_sent step_timer_commands.
    exists (@local_time CadenceTimedParamsT (st_owner scheduled) event_time).
    exists handler_outputs.
    exists st_after.
    exists handler_sent.
    exists handler_timers.
    assert
      (Hfeeds :
        exists conductor_outputs,
          acs_conductor_handle_input
            conductor_config
            (AcsCInputAcsDecided window pairs
               (@local_time CadenceTimedParamsT
                  (st_owner scheduled) event_time))
            (cls_conductor st) =
            (conductor_outputs, cls_conductor st_after)).
    {
      eapply cadence_honest_timer_handler_acs_decision_feeds_conductor.
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    destruct Hfeeds as [conductor_outputs Hconductor].
    exists conductor_outputs.
    split.
    {
      reflexivity.
    }
    split.
    {
      autorewrite with timed_network_state.
      reflexivity.
    }
    split.
    {
      exact Hhonest.
    }
    split.
    {
      exact Hout.
    }
    split.
    {
      exact Hconductor.
    }
    {
      intros output Houtput.
      simpl.
      split.
      {
        reflexivity.
      }
      {
        exact Houtput.
      }
    }
  Qed.

  Lemma cadence_timed_step_honest_event_acs_decision_output_quorum
      (net net' : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (st : CadenceLocalStateT)
      (window : nat)
      (pairs : list (Validator * nat)) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    cadence_quorum_size validators <= length pairs.
  Proof.
    intros Hstep Hstate Hout.
    destruct Hstep as
      [net0 event_time pre post p step_outputs d step_sent
       step_new_packets next_id' Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp step_outputs d step_sent step_new_packets
        next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time step_pre step_post scheduled step_outputs d step_sent
        step_timer_commands step_new_packets next_id'
        Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time step_pre step_post p Htime Hpackets
      | net0 event_time Htime ].
    {
      match type of Hout with
      | context[match ?commands with [] => _ | _ :: _ => _ end] =>
          destruct commands as [| step_timer_command step_timer_commands]
      end.
      all: simpl in Hout.
      all: destruct Hout as [Hdst Hout].
      all: rewrite Hdst in Hhandler.
      all: rewrite Hstate in Hhandler.
      all: simpl in Hhandler.
      all: destruct
        (cadence_honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           conductor_config acs_decision_delay
           (@local_time CadenceTimedParamsT v event_time)
           v (tp_src p) (tp_body p) st)
        as [[honest_outputs honest_state] honest_sent] eqn:Hhonest.
      all: inversion Hhandler; subst; clear Hhandler.
      all: exfalso.
      all: eapply cadence_honest_net_handler_no_acs_decision;
        [ exact Hhonest | exact Hout ].
    }
    {
      simpl in Hout.
      destruct Hout as [Hv Hout].
      subst h.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           v inp st)
        as [[honest_outputs honest_state] honest_sent] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_honest_input_handler_no_acs_decision.
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    {
      simpl in Hout.
      destruct Hout as [Hv Hout].
      subst h.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           v inp st)
        as [[honest_outputs honest_state] honest_sent] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_honest_input_handler_no_acs_decision.
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    {
      simpl in Hout.
      destruct Hout as [Hv Hout].
      subst h.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_route_conductor_outputs_no_acs_decision.
      {
        reflexivity.
      }
      {
        exact Hout.
      }
    }
    {
      simpl in Hout.
      destruct Hout as [Hv Hout].
      rewrite Hv in Hhandler.
      rewrite Hstate in Hhandler.
      simpl in Hhandler.
      destruct (st_timer scheduled) as [chorus_timer | open_slot | timer_window].
      {
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (@local_time CadenceTimedParamsT v event_time)
             v (CTimerChorus chorus_timer) st)
          as [[[honest_outputs honest_state] honest_sent] honest_timers]
          eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        eapply cadence_honest_timer_handler_chorus_no_acs_decision.
        {
          exact Hhonest.
        }
        {
          exact Hout.
        }
      }
      {
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (@local_time CadenceTimedParamsT v event_time)
             v (CTimerOpenSlot open_slot) st)
          as [[[honest_outputs honest_state] honest_sent] honest_timers]
          eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        eapply cadence_honest_timer_handler_open_slot_no_acs_decision.
        {
          exact Hhonest.
        }
        {
          exact Hout.
        }
      }
      {
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input
      try_fallback_metablock
             conductor_config acs_decision_delay
             (@local_time CadenceTimedParamsT v event_time)
             v (CTimerAcsDecide timer_window) st)
          as [[[honest_outputs honest_state] honest_sent] honest_timers]
          eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        eapply cadence_honest_timer_handler_acs_decision_output_quorum_any_window.
        {
          exact Hhonest.
        }
        {
          exact Hout.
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

  Lemma cadence_initialized_timer_event_acs_decision_output_nodup
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (outputs : list CadenceOutputT)
      (new_packets : list (@timed_packet CadenceTimedParamsT))
      (timer_commands : list (timer_command CadenceTimerT))
      (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    te_kind ev =
      @TimedEventTimer CadenceTimedParamsT
        v (CTimerAcsDecide window) outputs new_packets timer_commands ->
    In (COutputAcs (CAcsOutputDecided window pairs)) outputs ->
    List.NoDup (List.map fst pairs).
  Proof.
    intros Hexec Hin Hhonest Hkind Hout.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT)
         net tr ev Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    assert
      (Hprefix_nodup :
        cadence_network_acs_delivered_origins_nodup net_before).
    {
      eapply cadence_timed_step_star_acs_nodup.
      {
        exact Hprefix.
      }
      {
        exact cadence_timed_init_network_acs_nodup.
      }
    }
    destruct
      (cadence_initial_honest_node_state_shape (v:=v) Hhonest)
      as [initial_state Hinitial_state].
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before) (tr:=pre) (st:=initial_state)
         v Hprefix Hinitial_state)
      as [st_before Hstate_before].
    specialize (Hprefix_nodup v).
    rewrite Hstate_before in Hprefix_nodup.
    simpl in Hprefix_nodup.
    destruct Hstep as
      [net0 event_time step_pre step_post p step_outputs d sent
       step_new_packets next_id' Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp step_outputs d sent step_new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp step_outputs d sent step_timer_commands
        step_new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h step_outputs d sent step_timer_commands
        step_new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time step_pre step_post scheduled step_outputs d sent
        step_timer_commands step_new_packets next_id'
        Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time step_pre step_post p Htime Hpackets
      | net0 event_time Htime ];
      try solve [
        simpl in Hkind;
        repeat match type of Hkind with
        | context[match ?x with _ => _ end] => destruct x
        end;
        discriminate
      ].
    destruct net0 as
      [net_time net_state net_packets net_timers net_started net_next_id].
    simpl in *.
    inversion Hkind; subst; clear Hkind.
    rewrite Hstate_before in Hhandler.
    simpl in Hhandler.
    destruct
      (cadence_honest_timer_handler
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
         valid_mvba_input
      try_fallback_metablock
         conductor_config acs_decision_delay
         (@local_time CadenceTimedParamsT (st_owner scheduled) event_time)
         (st_owner scheduled) (st_timer scheduled) st_before)
      as [[[handler_outputs handler_state] handler_sent] handler_timers]
      eqn:Hhonest_handler.
    inversion Hhandler; subst; clear Hhandler.
    match goal with
    | Htimer :
        st_timer scheduled = CTimerAcsDecide window |- _ =>
        rewrite Htimer in Hhonest_handler
    end.
    eapply cadence_honest_timer_handler_acs_decision_output_nodup.
    {
      exact Hhonest_handler.
    }
    {
      exact Hprefix_nodup.
    }
    {
      exact Hout.
    }
  Qed.

  Lemma cadence_initialized_timer_event_acs_decision_output_quorum
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (outputs : list CadenceOutputT)
      (new_packets : list (@timed_packet CadenceTimedParamsT))
      (timer_commands : list (timer_command CadenceTimerT))
      (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    te_kind ev =
      @TimedEventTimer CadenceTimedParamsT
        v (CTimerAcsDecide window) outputs new_packets timer_commands ->
    In (COutputAcs (CAcsOutputDecided window pairs)) outputs ->
    cadence_quorum_size validators <= length pairs.
  Proof.
    intros Hexec Hin Hhonest Hkind Hout.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT)
         net tr ev Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    destruct
      (cadence_initial_honest_node_state_shape (v:=v) Hhonest)
      as [initial_state Hinitial_state].
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before) (tr:=pre) (st:=initial_state)
         v Hprefix Hinitial_state)
      as [st_before Hstate_before].
    destruct Hstep as
      [net0 event_time step_pre step_post p step_outputs d sent
       step_new_packets next_id' Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp step_outputs d sent step_new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp step_outputs d sent step_timer_commands
        step_new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h step_outputs d sent step_timer_commands
        step_new_packets next_id' Htime Hstarted Hhandler Htag
      | net0 event_time step_pre step_post scheduled step_outputs d sent
        step_timer_commands step_new_packets next_id'
        Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time step_pre step_post p Htime Hpackets
      | net0 event_time Htime ];
      try solve [
        simpl in Hkind;
        repeat match type of Hkind with
        | context[match ?x with _ => _ end] => destruct x
        end;
        discriminate
      ].
    destruct net0 as
      [net_time net_state net_packets net_timers net_started net_next_id].
    simpl in *.
    inversion Hkind; subst; clear Hkind.
    rewrite Hstate_before in Hhandler.
    simpl in Hhandler.
    destruct
      (cadence_honest_timer_handler
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
         valid_mvba_input
      try_fallback_metablock
         conductor_config acs_decision_delay
         (@local_time CadenceTimedParamsT (st_owner scheduled) event_time)
         (st_owner scheduled) (st_timer scheduled) st_before)
      as [[[handler_outputs handler_state] handler_sent] handler_timers]
      eqn:Hhonest_handler.
    inversion Hhandler; subst; clear Hhandler.
    match goal with
    | Htimer :
        st_timer scheduled = CTimerAcsDecide window |- _ =>
        rewrite Htimer in Hhonest_handler
    end.
    eapply cadence_honest_timer_handler_acs_decision_output_quorum.
    {
      exact Hhonest_handler.
    }
    {
      exact Hout.
    }
  Qed.

  Lemma cadence_initialized_event_acs_decision_output_is_timer
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    @event_timer CadenceTimedParamsT v (CTimerAcsDecide window) ev.
  Proof.
    intros Hexec Hin Hhonest Hout.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT)
         net tr ev Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    destruct
      (cadence_initial_honest_node_state_shape (v:=v) Hhonest)
      as [initial_state Hinitial_state].
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before) (tr:=pre) (st:=initial_state)
         v Hprefix Hinitial_state)
      as [st_before Hstate_before].
    eapply cadence_timed_step_honest_event_acs_decision_output_is_timer.
    {
      exact Hstep.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hout.
    }
  Qed.

  Lemma cadence_initialized_event_acs_decision_output_nodup
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    List.NoDup (List.map fst pairs).
  Proof.
    intros Hexec Hin Hhonest Hout.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT)
         net tr ev Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    assert
      (Hprefix_nodup :
        cadence_network_acs_delivered_origins_nodup net_before).
    {
      eapply cadence_timed_step_star_acs_nodup.
      {
        exact Hprefix.
      }
      {
        exact cadence_timed_init_network_acs_nodup.
      }
    }
    destruct
      (cadence_initial_honest_node_state_shape (v:=v) Hhonest)
      as [initial_state Hinitial_state].
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before) (tr:=pre) (st:=initial_state)
         v Hprefix Hinitial_state)
      as [st_before Hstate_before].
    specialize (Hprefix_nodup v).
    rewrite Hstate_before in Hprefix_nodup.
    simpl in Hprefix_nodup.
    eapply cadence_timed_step_honest_event_acs_decision_output_nodup.
    {
      exact Hstep.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hprefix_nodup.
    }
    {
      exact Hout.
    }
  Qed.

  Lemma cadence_initialized_event_acs_decision_output_delivered
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists pre post net_before net_after st_before,
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      pairs =
        cais_delivered
          (cadence_acs_lookup_instance
             window (cas_instances (cls_acs st_before))).
  Proof.
    intros Hexec Hin Hhonest Hout.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT)
         net tr ev Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    destruct
      (cadence_initial_honest_node_state_shape (v:=v) Hhonest)
      as [initial_state Hinitial_state].
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before) (tr:=pre) (st:=initial_state)
         v Hprefix Hinitial_state)
      as [st_before Hstate_before].
    exists pre, post, net_before, net_after, st_before.
    repeat split.
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hstep.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hstate_before.
    }
    {
      eapply cadence_timed_step_honest_event_acs_decision_output_delivered.
      {
        exact Hstep.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma cadence_initialized_event_acs_decision_output_ready_quorum_source
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat))
      (origin : Validator)
      (first_slot : nat) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    In (origin, first_slot) pairs ->
    exists pre post net_before net_after st_before,
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      pairs =
        cais_delivered
          (cadence_acs_lookup_instance
             window (cas_instances (cls_acs st_before))) /\
      cadence_quorum_size validators <=
      cadence_acs_observation_count
        origin first_slot
        (cais_readies
           (cadence_acs_lookup_instance
              window (cas_instances (cls_acs st_before)))).
  Proof.
    intros Hexec Hin Hhonest Hout Hpair.
    destruct
      (cadence_initialized_event_acs_decision_output_delivered
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Hexec Hin Hhonest Hout)
      as [pre [post [net_before [net_after [st_before
        [Htr [Hprefix [Hstep [Hsuffix
          [Hstate_before Hdelivered]]]]]]]]]].
    assert
      (Hnetwork_quorums :
        cadence_network_acs_delivered_ready_quorums net_before).
    {
      eapply cadence_timed_step_star_acs_delivered_ready_quorums.
      {
        exact Hprefix.
      }
      {
        exact cadence_timed_init_network_acs_delivered_ready_quorums.
      }
    }
    specialize (Hnetwork_quorums v).
    rewrite Hstate_before in Hnetwork_quorums.
    simpl in Hnetwork_quorums.
    exists pre, post, net_before, net_after, st_before.
    repeat split.
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hstep.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hdelivered.
    }
    {
      rewrite Hdelivered in Hpair.
      pose proof
        (cadence_acs_lookup_instance_delivered_ready_quorum
           (st:=cls_acs st_before)
           window Hnetwork_quorums)
        as Hinstance_quorums.
      exact (Hinstance_quorums origin first_slot Hpair).
    }
  Qed.

  Lemma cadence_initialized_event_acs_decision_feeds_conductor
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists pre post net_before net_after st_before
      now outputs st_after sent timers conductor_outputs,
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      tn_state net_after v = CadenceHonestNodeState st_after /\
      now = @local_time CadenceTimedParamsT v (te_time ev) /\
      @cadence_honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry
        sign_fallback_slot sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_mvba_input
      try_fallback_metablock
        conductor_config acs_decision_delay
        now v (CTimerAcsDecide window) st_before =
        (outputs, st_after, sent, timers) /\
      In (COutputAcs (CAcsOutputDecided window pairs)) outputs /\
      acs_conductor_handle_input
        conductor_config
        (AcsCInputAcsDecided window pairs now)
        (cls_conductor st_before) =
        (conductor_outputs, cls_conductor st_after) /\
      (forall out,
        In out outputs ->
        @event_outputs CadenceTimedParamsT
          v out ev).
  Proof.
    intros Hexec Hin Hhonest Hout.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT)
         net tr ev Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    destruct
      (cadence_initial_honest_node_state_shape (v:=v) Hhonest)
      as [initial_state Hinitial_state].
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before) (tr:=pre) (st:=initial_state)
         v Hprefix Hinitial_state)
      as [st_before Hstate_before].
    assert
      (Hfeed_step :
        exists now outputs st_after sent timers conductor_outputs,
          now = @local_time CadenceTimedParamsT v (te_time ev) /\
          tn_state net_after v = CadenceHonestNodeState st_after /\
          @cadence_honest_timer_handler
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _ _ _
            validators network_delta phase_gap clock_epsilon
            proposal_root proposal_chunk proposal_merkle_proof
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
            sign_proposal_root sign_entry sign_fallback_entry
            sign_fallback_slot sign_commit_entries
            valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
            valid_mvba_input
      try_fallback_metablock
            conductor_config acs_decision_delay
            now v (CTimerAcsDecide window) st_before =
            (outputs, st_after, sent, timers) /\
          In (COutputAcs (CAcsOutputDecided window pairs)) outputs /\
          acs_conductor_handle_input
            conductor_config
            (AcsCInputAcsDecided window pairs now)
            (cls_conductor st_before) =
            (conductor_outputs, cls_conductor st_after) /\
          (forall out,
            In out outputs ->
            @event_outputs CadenceTimedParamsT
              v out ev)).
    {
      eapply cadence_timed_step_honest_event_acs_decision_feeds_conductor.
      {
        exact Hstep.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hout.
      }
    }
    destruct Hfeed_step as [now Hfeeds].
    destruct Hfeeds as [outputs Hfeeds].
    destruct Hfeeds as [st_after Hfeeds].
    destruct Hfeeds as [sent Hfeeds].
    destruct Hfeeds as [timers Hfeeds].
    destruct Hfeeds as [conductor_outputs Hfeeds].
    destruct Hfeeds as
      [Hnow [Hstate_after
        [Hhandler [Houtput [Hconductor Houtput_source]]]]].
    exists pre, post, net_before, net_after, st_before.
    exists now, outputs, st_after, sent, timers, conductor_outputs.
    split.
    {
      exact Htr.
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
      exact Hstate_before.
    }
    split.
    {
      exact Hstate_after.
    }
    split.
    {
      exact Hnow.
    }
    split.
    {
      exact Hhandler.
    }
    split.
    {
      exact Houtput.
    }
    split.
    {
      exact Hconductor.
    }
    {
      exact Houtput_source.
    }
  Qed.

  Lemma cadence_initialized_event_acs_decision_output_quorum
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    cadence_quorum_size validators <= length pairs.
  Proof.
    intros Hexec Hin Hhonest Hout.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT)
         net tr ev Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    destruct
      (cadence_initial_honest_node_state_shape (v:=v) Hhonest)
      as [initial_state Hinitial_state].
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before) (tr:=pre) (st:=initial_state)
         v Hprefix Hinitial_state)
      as [st_before Hstate_before].
    eapply cadence_timed_step_honest_event_acs_decision_output_quorum.
    {
      exact Hstep.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hout.
    }
  Qed.

  Definition cadence_acs_decision_pairs_wf
      (pairs : list (Validator * nat)) : Prop :=
    cadence_acs_pairs_positive pairs /\
    List.NoDup (List.map fst pairs) /\
    cadence_quorum_size validators <= length pairs.

  Lemma cadence_initialized_event_acs_decision_output_positive
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    (forall decided_pairs,
      cadence_acs_pairs_positive decided_pairs ->
      cadence_quorum_size validators <= length decided_pairs ->
      0 <
        acs_conductor_decision_first_slot
          conductor_config decided_pairs) ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    cadence_acs_pairs_positive pairs.
  Proof.
    intros Hmedian Hexec Hin Hhonest Hout.
    destruct
      (cadence_initialized_event_acs_decision_output_delivered
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Hexec Hin Hhonest Hout)
      as [pre [post [net_before [net_after [st_before
        [Htr [Hprefix [_Hstep [_Hsuffix
          [Hstate_before Hdelivered]]]]]]]]]].
    subst tr.
    assert
      (Hnetwork_positive :
        cadence_network_state_positive net_before).
    {
      eapply cadence_timed_step_star_state_positive.
      {
        exact Hmedian.
      }
      {
        exact Hprefix.
      }
      {
        exact cadence_timed_init_network_state_positive.
      }
    }
    specialize (Hnetwork_positive v).
    rewrite Hstate_before in Hnetwork_positive.
    simpl in Hnetwork_positive.
    destruct Hnetwork_positive as [_Hpending Hacs_positive].
    rewrite Hdelivered.
    pose proof
      (cadence_acs_lookup_instance_positive
         window (cas_instances (cls_acs st_before)) Hacs_positive)
      as Hinstance_positive.
    unfold cadence_acs_instance_positive in Hinstance_positive.
    destruct Hinstance_positive as
      [_Hown [_Hechoes [_Hreadies Hdelivered_positive]]].
    exact Hdelivered_positive.
  Qed.

  Lemma cadence_initialized_event_acs_decision_output_wf
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    (forall decided_pairs,
      cadence_acs_pairs_positive decided_pairs ->
      cadence_quorum_size validators <= length decided_pairs ->
      0 <
        acs_conductor_decision_first_slot
          conductor_config decided_pairs) ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    cadence_acs_decision_pairs_wf pairs.
  Proof.
    intros Hmedian Hexec Hin Hhonest Hout.
    unfold cadence_acs_decision_pairs_wf.
    repeat split.
    {
      eapply cadence_initialized_event_acs_decision_output_positive.
      {
        exact Hmedian.
      }
      {
        exact Hexec.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    {
      eapply cadence_initialized_event_acs_decision_output_nodup.
      {
        exact Hexec.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    {
      eapply cadence_initialized_event_acs_decision_output_quorum.
      {
        exact Hexec.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma cadence_public_event_acs_decision_feeds_valid_conductor
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceOpenSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists pre post net_before net_after st_before
      now outputs st_after sent timers conductor_outputs,
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      now = @local_time CadenceTimedParamsT v (te_time ev) /\
      @cadence_honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry
        sign_fallback_slot sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_mvba_input
        try_fallback_metablock
        conductor_config acs_decision_delay
        now v (CTimerAcsDecide window) st_before =
        (outputs, st_after, sent, timers) /\
      In (COutputAcs (CAcsOutputDecided window pairs)) outputs /\
      acs_conductor_handle_input
        conductor_config
        (AcsCInputAcsDecided window pairs now)
        (cls_conductor st_before) =
        (conductor_outputs, cls_conductor st_after).
  Proof.
    intros _Henv Hexec Hin Hhonest Hout.
    destruct
      (cadence_initialized_event_acs_decision_feeds_conductor
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Hexec Hin Hhonest Hout)
      as
        (pre & post & net_before & net_after & st_before
         & now & outputs & st_after & sent & timers & conductor_outputs
         & Htr & Hprefix & Hstep & Hsuffix & Hstate & _Hstate_after & Hnow
         & Hhandler & Houtput & Hconductor & _Houtput_source).
    exists pre, post, net_before, net_after, st_before.
    exists now, outputs, st_after, sent, timers, conductor_outputs.
    repeat split; assumption.
  Qed.

  Lemma cadence_safety_environment_median_positive
      (tr : list CadenceEventT) :
    CadenceInternalSafetyEnvironment tr ->
    forall decided_pairs,
      cadence_acs_pairs_positive decided_pairs ->
      cadence_quorum_size validators <= length decided_pairs ->
      0 <
        acs_conductor_decision_first_slot
          conductor_config decided_pairs.
  Proof.
    intros Henv decided_pairs Hpositive Hquorum.
    eapply
      (cadence_conductor_median_positive
         (cadence_safety_conductor_implementation Henv)).
    {
      intros origin first_slot Hin.
      exact (Hpositive (origin, first_slot) Hin).
    }
    {
      exact Hquorum.
    }
  Qed.

  Lemma cadence_initialized_event_acs_decision_output_range_valid
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceInternalSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    acs_conductor_decision_range_valid
      conductor_config
      (@cadence_honest_node Validator node_is_honest)
      pairs.
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    eapply
      (cadence_conductor_median_range
         (cadence_safety_conductor_implementation Henv)).
    {
      intros origin first_slot Hpair.
      pose proof
        (cadence_initialized_event_acs_decision_output_positive
           (tr:=tr) (net:=net) (v:=v)
           ev window pairs
           (cadence_safety_environment_median_positive Henv)
           Hexec Hin Hhonest Hout)
        as Hpositive.
      exact (Hpositive (origin, first_slot) Hpair).
    }
    {
      eapply cadence_initialized_event_acs_decision_output_nodup.
      {
        exact Hexec.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    {
      eapply cadence_initialized_event_acs_decision_output_quorum.
      {
        exact Hexec.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma cadence_safety_event_acs_decision_feeds_valid_conductor
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceInternalSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists pre post net_before net_after st_before
      now outputs st_after sent timers conductor_outputs,
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      now = @local_time CadenceTimedParamsT v (te_time ev) /\
      @cadence_honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry
        sign_fallback_slot sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_mvba_input
      try_fallback_metablock
        conductor_config acs_decision_delay
        now v (CTimerAcsDecide window) st_before =
        (outputs, st_after, sent, timers) /\
      In (COutputAcs (CAcsOutputDecided window pairs)) outputs /\
      acs_conductor_handle_input
        conductor_config
        (AcsCInputAcsDecided window pairs now)
        (cls_conductor st_before) =
        (conductor_outputs, cls_conductor st_after) /\
      0 < acs_conductor_decision_first_slot conductor_config pairs /\
      acs_conductor_decision_range_valid
        conductor_config
        (@cadence_honest_node Validator node_is_honest)
        pairs.
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    assert
      (Hfeed_trace :
        exists pre post net_before net_after st_before
          now outputs st_after sent timers conductor_outputs,
          tr = pre ++ ev :: post /\
          @timed_step_star CadenceTimedParamsT
            (@timed_init_network CadenceTimedParamsT) net_before pre /\
          @timed_step CadenceTimedParamsT net_before net_after ev /\
          @timed_step_star CadenceTimedParamsT net_after net post /\
          tn_state net_before v = CadenceHonestNodeState st_before /\
          tn_state net_after v = CadenceHonestNodeState st_after /\
          now = @local_time CadenceTimedParamsT v (te_time ev) /\
          @cadence_honest_timer_handler
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _ _ _
            validators network_delta phase_gap clock_epsilon
            proposal_root proposal_chunk proposal_merkle_proof
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
            sign_proposal_root sign_entry sign_fallback_entry
            sign_fallback_slot sign_commit_entries
            valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
            valid_mvba_input
      try_fallback_metablock
            conductor_config acs_decision_delay
            now v (CTimerAcsDecide window) st_before =
            (outputs, st_after, sent, timers) /\
          In (COutputAcs (CAcsOutputDecided window pairs)) outputs /\
          acs_conductor_handle_input
            conductor_config
            (AcsCInputAcsDecided window pairs now)
            (cls_conductor st_before) =
            (conductor_outputs, cls_conductor st_after) /\
          (forall out,
            In out outputs ->
            @event_outputs CadenceTimedParamsT
              v out ev)).
    {
      eapply cadence_initialized_event_acs_decision_feeds_conductor.
      {
        exact Hexec.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    destruct Hfeed_trace as [pre Hfeeds].
    destruct Hfeeds as [post Hfeeds].
    destruct Hfeeds as [net_before Hfeeds].
    destruct Hfeeds as [net_after Hfeeds].
    destruct Hfeeds as [st_before Hfeeds].
    destruct Hfeeds as [now Hfeeds].
    destruct Hfeeds as [outputs Hfeeds].
    destruct Hfeeds as [st_after Hfeeds].
    destruct Hfeeds as [sent Hfeeds].
    destruct Hfeeds as [timers Hfeeds].
    destruct Hfeeds as [conductor_outputs Hfeeds].
    destruct Hfeeds as
      (Htr & Hprefix & Hstep & Hsuffix & Hstate & _Hstate_after & Hnow
       & Hhandler & Houtput & Hconductor & _Houtput_source).
    exists pre, post, net_before, net_after, st_before.
    exists now, outputs, st_after, sent, timers, conductor_outputs.
    split.
    {
      exact Htr.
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
      exact Hstate.
    }
    split.
    {
      exact Hnow.
    }
    split.
    {
      exact Hhandler.
    }
    split.
    {
      exact Houtput.
    }
    split.
    {
      exact Hconductor.
    }
    assert
      (Hpairs_positive : cadence_acs_pairs_positive pairs).
    {
      eapply cadence_initialized_event_acs_decision_output_positive.
      {
        exact (cadence_safety_environment_median_positive Henv).
      }
      {
        exact Hexec.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    assert
      (Hquorum : cadence_quorum_size validators <= length pairs).
    {
      eapply cadence_initialized_event_acs_decision_output_quorum.
      {
        exact Hexec.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    assert
      (Hpositive :
        0 < acs_conductor_decision_first_slot conductor_config pairs).
    {
      eapply cadence_safety_environment_median_positive.
      {
        exact Henv.
      }
      {
        exact Hpairs_positive.
      }
      {
        exact Hquorum.
      }
    }
    assert
      (Hrange :
        acs_conductor_decision_range_valid
          conductor_config
          (@cadence_honest_node Validator node_is_honest)
          pairs).
    {
      eapply cadence_initialized_event_acs_decision_output_range_valid.
      {
        exact Henv.
      }
      {
        exact Hexec.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    split.
    {
      exact Hpositive.
    }
    {
      exact Hrange.
    }
  Qed.

  Theorem cadence_safety_event_acs_decision_output_wf_and_range
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceInternalSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    cadence_acs_decision_pairs_wf pairs /\
    0 < acs_conductor_decision_first_slot conductor_config pairs /\
    acs_conductor_decision_range_valid
      conductor_config
      (@cadence_honest_node Validator node_is_honest)
      pairs.
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    assert
      (Hwf : cadence_acs_decision_pairs_wf pairs).
    {
      eapply cadence_initialized_event_acs_decision_output_wf.
      {
        exact (cadence_safety_environment_median_positive Henv).
      }
      {
        exact Hexec.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    unfold cadence_acs_decision_pairs_wf in Hwf.
    destruct Hwf as [Hpairs_positive [Hnodup Hquorum]].
    split.
    {
      unfold cadence_acs_decision_pairs_wf.
      split.
      {
        exact Hpairs_positive.
      }
      split.
      {
        exact Hnodup.
      }
      {
        exact Hquorum.
      }
    }
    split.
    {
      eapply cadence_safety_environment_median_positive.
      {
        exact Henv.
      }
      {
        exact Hpairs_positive.
      }
      {
        exact Hquorum.
      }
    }
    {
      eapply cadence_initialized_event_acs_decision_output_range_valid.
      {
        exact Henv.
      }
      {
        exact Hexec.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Theorem cadence_safety_event_acs_decision_induces_conductor_event
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceInternalSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists now conductor_event,
      now = @local_time CadenceTimedParamsT v (te_time ev) /\
      acs_event_input conductor_event =
        Some (AcsCInputAcsDecided window pairs now) /\
      acs_conductor_handle_input
        conductor_config
        (AcsCInputAcsDecided window pairs now)
        (acs_event_before conductor_event) =
        (acs_event_outputs conductor_event,
         acs_event_after conductor_event) /\
      0 < acs_conductor_decision_first_slot conductor_config pairs /\
      acs_conductor_decision_range_valid
        conductor_config
        (@cadence_honest_node Validator node_is_honest)
        pairs.
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    destruct
      (cadence_safety_event_acs_decision_feeds_valid_conductor
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Henv Hexec Hin Hhonest Hout)
      as (pre & post & net_before & net_after & st_before
        & now & outputs & st_after & sent & timers & conductor_outputs
        & _Htr & _Hprefix & _Hstep & _Hsuffix & _Hstate
        & Hnow & _Hhandler & _Hout & Hconductor
        & Hmedian_positive & Hrange).
    exists now.
    exists
      {|
        acs_event_before := cls_conductor st_before;
        acs_event_input := Some (AcsCInputAcsDecided window pairs now);
        acs_event_outputs := conductor_outputs;
        acs_event_after := cls_conductor st_after;
      |}.
    simpl.
    split.
    {
      exact Hnow.
    }
    split.
    {
      reflexivity.
    }
    split.
    {
      exact Hconductor.
    }
    split.
    {
      exact Hmedian_positive.
    }
    {
      exact Hrange.
    }
  Qed.

  Lemma cadence_median_halves_exceed_byzantine_bound n m :
    (2 * n) / 3 + 1 <= m ->
    n / 3 < S (m / 2) /\
    n / 3 < m - m / 2.
  Proof.
    intros Hquorum.
    pose proof (Nat.div_mod n 3) as Hn_div.
    pose proof (Nat.div_mod m 2) as Hm_div.
    assert (Hthree_nonzero : 3 <> 0) by lia.
    assert (Htwo_nonzero : 2 <> 0) by lia.
    specialize (Hn_div Hthree_nonzero).
    specialize (Hm_div Htwo_nonzero).
    pose proof (Nat.mod_upper_bound n 3 Hthree_nonzero) as Hn_mod.
    pose proof (Nat.mod_upper_bound m 2 Htwo_nonzero) as Hm_mod.
    pose proof (Nat.div_mod (2 * n) 3 Hthree_nonzero) as Htwon_div.
    pose proof (Nat.mod_upper_bound (2 * n) 3 Hthree_nonzero)
      as Htwon_mod.
    lia.
  Qed.

  Lemma cadence_acs_more_than_f_pairs_contains_honest_pair
      (pairs : list (Validator * nat)) :
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    List.NoDup (List.map fst pairs) ->
    length validators / 3 < length pairs ->
    exists origin first_slot,
      In (origin, first_slot) pairs /\
      node_is_honest origin = true.
  Proof.
    intros Hbyz_bound Hnodup Hlarge.
    destruct
      (existsb
         (fun pair => node_is_honest (fst pair)) pairs)
      eqn:Hexists.
    {
      apply existsb_exists in Hexists.
      destruct Hexists as [[origin first_slot] [Hin Hhonest]].
      simpl in Hhonest.
      exists origin, first_slot.
      split.
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
    }
    {
      assert
        (Hall_byz :
          forall origin,
            In origin (List.map fst pairs) ->
            node_is_honest origin = false).
      {
        intros origin Hin_origin.
        apply in_map_iff in Hin_origin.
        destruct Hin_origin as [[origin' first_slot] [Horigin Hin]].
        simpl in Horigin.
        subst origin'.
        destruct (node_is_honest origin) eqn:Hhonest.
        {
          assert
            (Hexists_true :
              existsb
                (fun pair => node_is_honest (fst pair)) pairs = true).
          {
            apply existsb_exists.
            exists (origin, first_slot).
            split.
            {
              exact Hin.
            }
            {
              simpl.
              exact Hhonest.
            }
          }
          rewrite Hexists_true in Hexists.
          discriminate.
        }
        {
          reflexivity.
        }
      }
      pose proof
        (Hbyz_bound (List.map fst pairs) Hnodup Hall_byz)
        as Hsmall.
      rewrite length_map in Hsmall.
      lia.
    }
  Qed.

  Lemma cadence_acs_quorum_contains_honest_pair
      (pairs : list (Validator * nat)) :
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    List.NoDup (List.map fst pairs) ->
    cadence_quorum_size validators <= length pairs ->
    exists origin first_slot,
      In (origin, first_slot) pairs /\
      node_is_honest origin = true.
  Proof.
    intros Hbyz_bound Hnodup Hquorum.
    eapply cadence_acs_more_than_f_pairs_contains_honest_pair; eauto.
    unfold cadence_quorum_size in Hquorum.
    pose proof
      (cadence_median_halves_exceed_byzantine_bound
         (length validators) (m:=length pairs) Hquorum)
      as [_ Hlarge].
    lia.
  Qed.

  Lemma cadence_acs_quorum_median_positive
      (pairs : list (Validator * nat)) :
    cadence_quorum_size validators <= length pairs ->
    (forall origin first_slot,
      In (origin, first_slot) pairs ->
      0 < first_slot) ->
    0 < acs_conductor_decision_first_slot conductor_config pairs.
  Proof.
    intros Hquorum Hpositive.
    unfold acs_conductor_decision_first_slot.
    apply acs_median_slot_number_positive.
    {
      destruct pairs as [| pair pairs].
      {
        unfold cadence_quorum_size in Hquorum.
        simpl in Hquorum.
        lia.
      }
      {
        discriminate.
      }
    }
    {
      intros slot_no Hin.
      apply in_map_iff in Hin.
      destruct Hin as [[origin first_slot] [Hslot Hin]].
      simpl in Hslot.
      subst first_slot.
      exact (Hpositive origin slot_no Hin).
    }
  Qed.

  Lemma cadence_acs_valid_decision_median_positive
      (tr : list CadenceEventT) cutoff window pairs :
    cadence_acs_decision_valid_by_time tr cutoff window pairs ->
    0 < acs_conductor_decision_first_slot conductor_config pairs.
  Proof.
    intros [_Hnodup [Hquorum Hvalid]].
    eapply cadence_acs_quorum_median_positive.
    {
      exact Hquorum.
    }
    {
      intros origin first_slot Hin.
      exact (proj1 (Hvalid origin first_slot Hin)).
    }
  Qed.

  Lemma cadence_acs_sorted_prefix_origins_nodup
      (pairs : list (Validator * nat)) (count : nat) :
    List.NoDup (List.map fst pairs) ->
    List.NoDup
      (List.map fst
         (firstn count (acs_conductor_sorted_pairs pairs))).
  Proof.
    intros Hnodup.
    assert
      (Hsorted_nodup :
        List.NoDup
          (List.map fst (acs_conductor_sorted_pairs pairs))).
    {
      eapply Permutation.Permutation_NoDup.
      {
        apply Permutation.Permutation_sym.
        apply Permutation.Permutation_map.
        apply acs_conductor_sorted_pairs_permutation.
      }
      {
        exact Hnodup.
      }
    }
    rewrite <- firstn_map.
    rewrite <- (firstn_skipn count (List.map fst (acs_conductor_sorted_pairs pairs)))
      in Hsorted_nodup.
    eapply NoDup_app_remove_r.
    exact Hsorted_nodup.
  Qed.

  Lemma cadence_acs_sorted_suffix_origins_nodup
      (pairs : list (Validator * nat)) (count : nat) :
    List.NoDup (List.map fst pairs) ->
    List.NoDup
      (List.map fst
         (skipn count (acs_conductor_sorted_pairs pairs))).
  Proof.
    intros Hnodup.
    assert
      (Hsorted_nodup :
        List.NoDup
          (List.map fst (acs_conductor_sorted_pairs pairs))).
    {
      eapply Permutation.Permutation_NoDup.
      {
        apply Permutation.Permutation_sym.
        apply Permutation.Permutation_map.
        apply acs_conductor_sorted_pairs_permutation.
      }
      {
        exact Hnodup.
      }
    }
    rewrite <- skipn_map.
    rewrite <- (firstn_skipn count (List.map fst (acs_conductor_sorted_pairs pairs)))
      in Hsorted_nodup.
    eapply NoDup_app_remove_l.
    exact Hsorted_nodup.
  Qed.

  Lemma cadence_acs_quorum_median_range
      (pairs : list (Validator * nat)) :
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    List.NoDup (List.map fst pairs) ->
    cadence_quorum_size validators <= length pairs ->
    acs_conductor_decision_range_valid
      conductor_config
      (@cadence_honest_node Validator node_is_honest)
      pairs.
  Proof.
    intros Hbyz_bound Hnodup Hquorum.
    pose proof
      (cadence_median_halves_exceed_byzantine_bound
         (length validators) (m:=length pairs)) as Hhalves.
    unfold cadence_quorum_size in Hquorum.
    specialize (Hhalves Hquorum).
    destruct Hhalves as [Hprefix_large Hsuffix_large].
    pose proof
      (Permutation.Permutation_length
         (acs_conductor_sorted_pairs_permutation pairs))
      as Hsorted_length.
    assert
      (Hpairs_nonempty : pairs <> []).
    {
      destruct pairs as [| pair rest].
      {
        simpl in Hquorum.
        lia.
      }
      {
        discriminate.
      }
    }
    assert
      (Hprefix_length :
        length
          (firstn
             (S (length pairs / 2))
             (acs_conductor_sorted_pairs pairs)) =
        S (length pairs / 2)).
    {
      rewrite length_firstn.
      rewrite Hsorted_length.
      pose proof (Nat.div_mod (length pairs) 2) as Hdiv.
      assert (Htwo_nonzero : 2 <> 0) by lia.
      specialize (Hdiv Htwo_nonzero).
      pose proof
        (Nat.mod_upper_bound (length pairs) 2 Htwo_nonzero) as Hmod.
      lia.
    }
    assert
      (Hsuffix_length :
        length
          (skipn
             (length pairs / 2)
             (acs_conductor_sorted_pairs pairs)) =
        length pairs - length pairs / 2).
    {
      rewrite length_skipn.
      rewrite Hsorted_length.
      reflexivity.
    }
    destruct
      (cadence_acs_more_than_f_pairs_contains_honest_pair
         (firstn
            (S (length pairs / 2))
            (acs_conductor_sorted_pairs pairs))
         Hbyz_bound
         (cadence_acs_sorted_prefix_origins_nodup
            pairs (S (length pairs / 2)) Hnodup))
      as [low_validator [low_slot [Hlow_in Hlow_honest]]].
    {
      rewrite Hprefix_length.
      exact Hprefix_large.
    }
    destruct
      (cadence_acs_more_than_f_pairs_contains_honest_pair
         (skipn
            (length pairs / 2)
            (acs_conductor_sorted_pairs pairs))
         Hbyz_bound
         (cadence_acs_sorted_suffix_origins_nodup
            pairs (length pairs / 2) Hnodup))
      as [high_validator [high_slot [Hhigh_in Hhigh_honest]]].
    {
      rewrite Hsuffix_length.
      exact Hsuffix_large.
    }
    exists low_validator, low_slot, high_validator, high_slot.
    repeat split.
    {
      eapply Permutation.Permutation_in.
      {
        apply acs_conductor_sorted_pairs_permutation.
      }
      {
        rewrite <-
          (firstn_skipn
             (S (length pairs / 2))
             (acs_conductor_sorted_pairs pairs)).
        apply in_or_app.
        left.
        exact Hlow_in.
      }
    }
    {
      exact Hlow_honest.
    }
    {
      eapply Permutation.Permutation_in.
      {
        apply acs_conductor_sorted_pairs_permutation.
      }
      {
        rewrite <-
          (firstn_skipn
             (length pairs / 2)
             (acs_conductor_sorted_pairs pairs)).
        apply in_or_app.
        right.
        exact Hhigh_in.
      }
    }
    {
      exact Hhigh_honest.
    }
    {
      unfold acs_conductor_decision_first_slot.
      exact
        (acs_conductor_sorted_pair_before_median
           (pairs:=pairs) (low_validator, low_slot)
           Hpairs_nonempty Hlow_in).
    }
    {
      unfold acs_conductor_decision_first_slot.
      exact
        (acs_conductor_sorted_pair_after_median
           (pairs:=pairs) (high_validator, high_slot)
           Hpairs_nonempty Hhigh_in).
    }
  Qed.

  Lemma cadence_acs_valid_decision_median_range
      (tr : list CadenceEventT) cutoff window pairs :
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    cadence_acs_decision_valid_by_time tr cutoff window pairs ->
    acs_conductor_decision_range_valid
      conductor_config
      (@cadence_honest_node Validator node_is_honest)
      pairs.
  Proof.
    intros Hbyz_bound [Hnodup [Hquorum _Hvalid]].
    eapply cadence_acs_quorum_median_range; eauto.
  Qed.

  Lemma cadence_public_safety_acs_decisions_positive
      (tr : list CadenceEventT) :
    CadenceOpenSafetyEnvironment tr ->
    cadence_acs_decisions_positive tr.
  Proof.
    intros Henv v ev window pairs Hhonest Hin Hout.
    eapply cadence_acs_valid_decision_median_positive.
    exact
      ((cadence_public_safety_acs_decisions_valid Henv)
         v ev window pairs Hhonest Hin Hout).
  Qed.

  Lemma cadence_public_safety_acs_decisions_range_valid
      (tr : list CadenceEventT) :
    CadenceOpenSafetyEnvironment tr ->
    cadence_acs_decisions_range_valid tr.
  Proof.
    intros Henv v ev window pairs Hhonest Hin Hout.
    eapply cadence_acs_valid_decision_median_range.
    {
      exact (cadence_public_safety_byzantine_bound Henv).
    }
    {
      exact
        ((cadence_public_safety_acs_decisions_valid Henv)
           v ev window pairs Hhonest Hin Hout).
    }
  Qed.

  Lemma cadence_public_safety_acs_decisions_agree
      (tr : list CadenceEventT) :
    CadenceOpenSafetyEnvironment tr ->
    cadence_acs_decisions_agree tr.
  Proof.
    intros Henv v1 v2 ev1 ev2 window pairs1 pairs2.
    intros Hhonest1 Hhonest2 Hin1 Hin2 Hout1 Hout2.
    pose proof
      ((cadence_public_safety_acs_decision_sets_agree Henv)
         v1 v2 ev1 ev2 window pairs1 pairs2
         Hhonest1 Hhonest2 Hin1 Hin2 Hout1 Hout2)
      as Hpermutation.
    unfold acs_conductor_decision_first_slot.
    apply acs_median_slot_number_permutation.
    apply Permutation.Permutation_map.
    exact Hpermutation.
  Qed.

  Lemma cadence_acs_quorum_senders_contains_honest
      (senders : list Validator) :
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    List.NoDup senders ->
    cadence_quorum_size validators <= length senders ->
    exists sender,
      In sender senders /\
      node_is_honest sender = true.
  Proof.
    intros Hbyz_bound Hnodup Hquorum.
    destruct (existsb node_is_honest senders) eqn:Hexists.
    {
      apply existsb_exists in Hexists.
      destruct Hexists as [sender [Hin Hhonest]].
      exists sender.
      split.
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
    }
    {
      assert
        (Hall_byz :
          forall sender,
            In sender senders ->
            node_is_honest sender = false).
      {
        intros sender Hin.
        destruct (node_is_honest sender) eqn:Hhonest.
        {
          assert
            (Hexists_true :
              existsb node_is_honest senders = true).
          {
            apply existsb_exists.
            exists sender.
            split.
            {
              exact Hin.
            }
            {
              exact Hhonest.
            }
          }
          rewrite Hexists_true in Hexists.
          discriminate.
        }
        {
          reflexivity.
        }
      }
      pose proof
        (Hbyz_bound senders Hnodup Hall_byz)
        as Hsmall.
      unfold cadence_quorum_size in Hquorum.
      assert
        (Hmono :
          length validators / 3 <=
          (2 * length validators) / 3).
      {
        apply Nat.div_le_mono.
        {
          lia.
        }
        {
          lia.
        }
      }
      lia.
    }
  Qed.

  Lemma cadence_initialized_event_acs_decision_output_contains_honest_pair
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    (forall byz,
      List.NoDup byz ->
      (forall v0, In v0 byz -> node_is_honest v0 = false) ->
      length byz <= length validators / 3) ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists origin first_slot,
      In (origin, first_slot) pairs /\
      node_is_honest origin = true.
  Proof.
    intros Hexec Hin Hhonest Hbyz_bound Hout.
    eapply cadence_acs_quorum_contains_honest_pair.
    {
      exact Hbyz_bound.
    }
    {
      eapply cadence_initialized_event_acs_decision_output_nodup.
      {
        exact Hexec.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
    {
      eapply cadence_initialized_event_acs_decision_output_quorum.
      {
        exact Hexec.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma cadence_safety_event_acs_decision_output_contains_honest_pair
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceInternalSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists origin first_slot,
      In (origin, first_slot) pairs /\
      node_is_honest origin = true.
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    eapply cadence_initialized_event_acs_decision_output_contains_honest_pair.
    {
      exact Hexec.
    }
    {
      exact Hin.
    }
    {
      exact Hhonest.
    }
    {
      exact (cadence_safety_byzantine_bound Henv).
    }
    {
      exact Hout.
    }
  Qed.

  Theorem cadence_safety_event_acs_decision_honest_origin_ready_quorum
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceInternalSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists origin first_slot pre post net_before net_after st_before,
      In (origin, first_slot) pairs /\
      node_is_honest origin = true /\
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      pairs =
        cais_delivered
          (cadence_acs_lookup_instance
             window (cas_instances (cls_acs st_before))) /\
      cadence_quorum_size validators <=
      cadence_acs_observation_count
        origin first_slot
        (cais_readies
           (cadence_acs_lookup_instance
              window (cas_instances (cls_acs st_before)))).
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    destruct
      (cadence_safety_event_acs_decision_output_contains_honest_pair
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Henv Hexec Hin Hhonest Hout)
      as [origin [first_slot [Hpair Horigin_honest]]].
    destruct
      (cadence_initialized_event_acs_decision_output_ready_quorum_source
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs origin first_slot
         Hexec Hin Hhonest Hout Hpair)
      as (pre & post & net_before & net_after & st_before
        & Htr & Hprefix & Hstep & Hsuffix
        & Hstate_before & Hdelivered & Hready_quorum).
    exists origin, first_slot, pre, post, net_before, net_after, st_before.
    repeat split.
    {
      exact Hpair.
    }
    {
      exact Horigin_honest.
    }
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hstep.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hdelivered.
    }
    {
      exact Hready_quorum.
    }
  Qed.

  Theorem cadence_safety_event_acs_decision_honest_origin_ready_senders
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceInternalSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists origin first_slot ready_senders pre post net_before net_after
      st_before,
      In (origin, first_slot) pairs /\
      node_is_honest origin = true /\
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      pairs =
        cais_delivered
          (cadence_acs_lookup_instance
             window (cas_instances (cls_acs st_before))) /\
      List.NoDup ready_senders /\
      cadence_quorum_size validators <= length ready_senders /\
      forall ready_sender,
        In ready_sender ready_senders ->
        In
          (mkCadenceAcsObservation origin first_slot ready_sender)
          (cais_readies
             (cadence_acs_lookup_instance
                window (cas_instances (cls_acs st_before)))).
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    destruct
      (cadence_safety_event_acs_decision_honest_origin_ready_quorum
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Henv Hexec Hin Hhonest Hout)
      as (origin & first_slot & pre & post & net_before & net_after
        & st_before & Hpair & Horigin_honest & Htr & Hprefix
        & Hstep & Hsuffix & Hstate_before & Hdelivered & Hready_quorum).
    assert
      (Hnetwork_observations :
        cadence_network_acs_observations_nodup net_before).
    {
      eapply cadence_timed_step_star_acs_observations_nodup.
      {
        exact Hprefix.
      }
      {
        exact cadence_timed_init_network_acs_observations_nodup.
      }
    }
    specialize (Hnetwork_observations v).
    rewrite Hstate_before in Hnetwork_observations.
    simpl in Hnetwork_observations.
    pose proof
      (cadence_acs_lookup_instance_observations_nodup
         window Hnetwork_observations)
      as [_Hechoes_nodup Hreadies_nodup].
    exists origin, first_slot.
    exists
      (cadence_acs_matching_observation_senders
         origin first_slot
         (cais_readies
            (cadence_acs_lookup_instance
               window (cas_instances (cls_acs st_before))))).
    exists pre, post, net_before, net_after, st_before.
    repeat split.
    {
      exact Hpair.
    }
    {
      exact Horigin_honest.
    }
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hstep.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hdelivered.
    }
    {
      apply cadence_acs_matching_observation_senders_nodup.
      exact Hreadies_nodup.
    }
    {
      rewrite cadence_acs_matching_observation_senders_length.
      exact Hready_quorum.
    }
    {
      intros ready_sender Hready_sender.
      apply cadence_acs_matching_observation_senders_spec.
      exact Hready_sender.
    }
  Qed.

  Theorem cadence_safety_event_acs_decision_honest_origin_ready_observation
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceInternalSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists origin first_slot ready_sender pre post net_before net_after
      st_before,
      In (origin, first_slot) pairs /\
      node_is_honest origin = true /\
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      pairs =
        cais_delivered
          (cadence_acs_lookup_instance
             window (cas_instances (cls_acs st_before))) /\
      In
        (mkCadenceAcsObservation origin first_slot ready_sender)
        (cais_readies
           (cadence_acs_lookup_instance
              window (cas_instances (cls_acs st_before)))).
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    destruct
      (cadence_safety_event_acs_decision_honest_origin_ready_quorum
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Henv Hexec Hin Hhonest Hout)
      as (origin & first_slot & pre & post & net_before & net_after
        & st_before & Hpair & Horigin_honest & Htr & Hprefix
        & Hstep & Hsuffix & Hstate_before & Hdelivered & Hready_quorum).
    assert
      (Hready_positive :
        0 <
        cadence_acs_observation_count
          origin first_slot
          (cais_readies
             (cadence_acs_lookup_instance
                window (cas_instances (cls_acs st_before))))).
    {
      unfold cadence_quorum_size in Hready_quorum.
      lia.
    }
    destruct
      (cadence_acs_observation_count_positive_exists
         origin first_slot
         (cais_readies
            (cadence_acs_lookup_instance
               window (cas_instances (cls_acs st_before))))
         Hready_positive)
      as [ready_sender Hready_observation].
    exists origin, first_slot, ready_sender.
    exists pre, post, net_before, net_after, st_before.
    repeat split.
    {
      exact Hpair.
    }
    {
      exact Horigin_honest.
    }
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hstep.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hdelivered.
    }
    {
      exact Hready_observation.
    }
  Qed.

  Theorem cadence_safety_event_acs_decision_honest_origin_honest_ready_observation
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceInternalSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists origin first_slot ready_sender pre post net_before net_after
      st_before,
      In (origin, first_slot) pairs /\
      node_is_honest origin = true /\
      node_is_honest ready_sender = true /\
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      pairs =
        cais_delivered
          (cadence_acs_lookup_instance
             window (cas_instances (cls_acs st_before))) /\
      In
        (mkCadenceAcsObservation origin first_slot ready_sender)
        (cais_readies
           (cadence_acs_lookup_instance
              window (cas_instances (cls_acs st_before)))).
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    destruct
      (cadence_safety_event_acs_decision_honest_origin_ready_senders
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Henv Hexec Hin Hhonest Hout)
      as (origin & first_slot & ready_senders & pre & post
        & net_before & net_after & st_before & Hpair & Horigin_honest
        & Htr & Hprefix & Hstep & Hsuffix & Hstate_before & Hdelivered
        & Hsenders_nodup & Hsenders_quorum & Hsender_observation).
    destruct
      (cadence_acs_quorum_senders_contains_honest
         (senders:=ready_senders)
         (cadence_safety_byzantine_bound Henv)
         Hsenders_nodup
         Hsenders_quorum)
      as [ready_sender [Hready_sender_in Hready_sender_honest]].
    exists origin, first_slot, ready_sender.
    exists pre, post, net_before, net_after, st_before.
    repeat split.
    {
      exact Hpair.
    }
    {
      exact Horigin_honest.
    }
    {
      exact Hready_sender_honest.
    }
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hstep.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hdelivered.
    }
    {
      exact (Hsender_observation ready_sender Hready_sender_in).
    }
  Qed.

  Theorem cadence_safety_event_acs_decision_conductor_event_with_ready_support
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceInternalSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists now conductor_event origin first_slot ready_sender
      pre post net_before net_after st_before,
      now = @local_time CadenceTimedParamsT v (te_time ev) /\
      acs_event_input conductor_event =
        Some (AcsCInputAcsDecided window pairs now) /\
      acs_conductor_handle_input
        conductor_config
        (AcsCInputAcsDecided window pairs now)
        (acs_event_before conductor_event) =
        (acs_event_outputs conductor_event,
         acs_event_after conductor_event) /\
      0 < acs_conductor_decision_first_slot conductor_config pairs /\
      acs_conductor_decision_range_valid
        conductor_config
        (@cadence_honest_node Validator node_is_honest)
        pairs /\
      In (origin, first_slot) pairs /\
      node_is_honest origin = true /\
      node_is_honest ready_sender = true /\
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      pairs =
        cais_delivered
          (cadence_acs_lookup_instance
             window (cas_instances (cls_acs st_before))) /\
      In
        (mkCadenceAcsObservation origin first_slot ready_sender)
        (cais_readies
           (cadence_acs_lookup_instance
              window (cas_instances (cls_acs st_before)))).
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    destruct
      (cadence_safety_event_acs_decision_induces_conductor_event
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Henv Hexec Hin Hhonest Hout)
      as (now & conductor_event & Hnow & Hinput & Hhandle
        & Hpositive & Hrange).
    destruct
      (cadence_safety_event_acs_decision_honest_origin_honest_ready_observation
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Henv Hexec Hin Hhonest Hout)
      as (origin & first_slot & ready_sender & pre & post
        & net_before & net_after & st_before & Hpair & Horigin_honest
        & Hready_sender_honest & Htr & Hprefix & Hstep & Hsuffix
        & Hstate_before & Hdelivered & Hready_observation).
    exists now, conductor_event, origin, first_slot, ready_sender.
    exists pre, post, net_before, net_after, st_before.
    split.
    {
      exact Hnow.
    }
    split.
    {
      exact Hinput.
    }
    split.
    {
      exact Hhandle.
    }
    split.
    {
      exact Hpositive.
    }
    split.
    {
      exact Hrange.
    }
    split.
    {
      exact Hpair.
    }
    split.
    {
      exact Horigin_honest.
    }
    split.
    {
      exact Hready_sender_honest.
    }
    split.
    {
      exact Htr.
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
      exact Hstate_before.
    }
    split.
    {
      exact Hdelivered.
    }
    {
      exact Hready_observation.
    }
  Qed.

  Lemma cadence_public_event_acs_decision_output_contains_honest_pair
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceOpenSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists origin first_slot,
      In (origin, first_slot) pairs /\
      node_is_honest origin = true.
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    eapply cadence_initialized_event_acs_decision_output_contains_honest_pair.
    {
      exact Hexec.
    }
    {
      exact Hin.
    }
    {
      exact Hhonest.
    }
    {
      exact (cadence_public_safety_byzantine_bound Henv).
    }
    {
      exact Hout.
    }
  Qed.

  Theorem cadence_public_event_acs_decision_honest_origin_ready_quorum
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceOpenSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists origin first_slot pre post net_before net_after st_before,
      In (origin, first_slot) pairs /\
      node_is_honest origin = true /\
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      pairs =
        cais_delivered
          (cadence_acs_lookup_instance
             window (cas_instances (cls_acs st_before))) /\
      cadence_quorum_size validators <=
      cadence_acs_observation_count
        origin first_slot
        (cais_readies
           (cadence_acs_lookup_instance
              window (cas_instances (cls_acs st_before)))).
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    destruct
      (cadence_public_event_acs_decision_output_contains_honest_pair
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Henv Hexec Hin Hhonest Hout)
      as [origin [first_slot [Hpair Horigin_honest]]].
    destruct
      (cadence_initialized_event_acs_decision_output_ready_quorum_source
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs origin first_slot
         Hexec Hin Hhonest Hout Hpair)
      as (pre & post & net_before & net_after & st_before
        & Htr & Hprefix & Hstep & Hsuffix
        & Hstate_before & Hdelivered & Hready_quorum).
    exists origin, first_slot, pre, post, net_before, net_after, st_before.
    repeat split.
    {
      exact Hpair.
    }
    {
      exact Horigin_honest.
    }
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hstep.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hdelivered.
    }
    {
      exact Hready_quorum.
    }
  Qed.

  Theorem cadence_public_event_acs_decision_honest_origin_ready_senders
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceOpenSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists origin first_slot ready_senders pre post net_before net_after
      st_before,
      In (origin, first_slot) pairs /\
      node_is_honest origin = true /\
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      pairs =
        cais_delivered
          (cadence_acs_lookup_instance
             window (cas_instances (cls_acs st_before))) /\
      List.NoDup ready_senders /\
      cadence_quorum_size validators <= length ready_senders /\
      forall ready_sender,
        In ready_sender ready_senders ->
        In
          (mkCadenceAcsObservation origin first_slot ready_sender)
          (cais_readies
             (cadence_acs_lookup_instance
                window (cas_instances (cls_acs st_before)))).
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    destruct
      (cadence_public_event_acs_decision_honest_origin_ready_quorum
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Henv Hexec Hin Hhonest Hout)
      as (origin & first_slot & pre & post & net_before & net_after
        & st_before & Hpair & Horigin_honest & Htr & Hprefix
        & Hstep & Hsuffix & Hstate_before & Hdelivered & Hready_quorum).
    assert
      (Hnetwork_observations :
        cadence_network_acs_observations_nodup net_before).
    {
      eapply cadence_timed_step_star_acs_observations_nodup.
      {
        exact Hprefix.
      }
      {
        exact cadence_timed_init_network_acs_observations_nodup.
      }
    }
    specialize (Hnetwork_observations v).
    rewrite Hstate_before in Hnetwork_observations.
    simpl in Hnetwork_observations.
    pose proof
      (cadence_acs_lookup_instance_observations_nodup
         window Hnetwork_observations)
      as [_Hechoes_nodup Hreadies_nodup].
    exists origin, first_slot.
    exists
      (cadence_acs_matching_observation_senders
         origin first_slot
         (cais_readies
            (cadence_acs_lookup_instance
               window (cas_instances (cls_acs st_before))))).
    exists pre, post, net_before, net_after, st_before.
    repeat split.
    {
      exact Hpair.
    }
    {
      exact Horigin_honest.
    }
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hstep.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hdelivered.
    }
    {
      apply cadence_acs_matching_observation_senders_nodup.
      exact Hreadies_nodup.
    }
    {
      rewrite cadence_acs_matching_observation_senders_length.
      exact Hready_quorum.
    }
    {
      intros ready_sender Hready_sender.
      apply cadence_acs_matching_observation_senders_spec.
      exact Hready_sender.
    }
  Qed.

  Theorem cadence_public_event_acs_decision_honest_origin_honest_ready_observation
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceOpenSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists origin first_slot ready_sender pre post net_before net_after
      st_before,
      In (origin, first_slot) pairs /\
      node_is_honest origin = true /\
      node_is_honest ready_sender = true /\
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      pairs =
        cais_delivered
          (cadence_acs_lookup_instance
             window (cas_instances (cls_acs st_before))) /\
      In
        (mkCadenceAcsObservation origin first_slot ready_sender)
        (cais_readies
           (cadence_acs_lookup_instance
              window (cas_instances (cls_acs st_before)))).
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    destruct
      (cadence_public_event_acs_decision_honest_origin_ready_senders
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Henv Hexec Hin Hhonest Hout)
      as (origin & first_slot & ready_senders & pre & post
        & net_before & net_after & st_before & Hpair & Horigin_honest
        & Htr & Hprefix & Hstep & Hsuffix & Hstate_before & Hdelivered
        & Hsenders_nodup & Hsenders_quorum & Hsender_observation).
    destruct
      (cadence_acs_quorum_senders_contains_honest
         (senders:=ready_senders)
         (cadence_public_safety_byzantine_bound Henv)
         Hsenders_nodup
         Hsenders_quorum)
      as [ready_sender [Hready_sender_in Hready_sender_honest]].
    exists origin, first_slot, ready_sender.
    exists pre, post, net_before, net_after, st_before.
    repeat split.
    {
      exact Hpair.
    }
    {
      exact Horigin_honest.
    }
    {
      exact Hready_sender_honest.
    }
    {
      exact Htr.
    }
    {
      exact Hprefix.
    }
    {
      exact Hstep.
    }
    {
      exact Hsuffix.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hdelivered.
    }
    {
      exact (Hsender_observation ready_sender Hready_sender_in).
    }
  Qed.

  Theorem cadence_public_event_acs_decision_conductor_event_with_ready_support
      (tr : list CadenceEventT)
      (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (window : nat)
      (pairs : list (Validator * nat)) :
    CadenceOpenSafetyEnvironment tr ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    In ev tr ->
    node_is_honest v = true ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    exists now conductor_event origin first_slot ready_sender
      pre post net_before net_after st_before,
      now = @local_time CadenceTimedParamsT v (te_time ev) /\
      acs_event_input conductor_event =
        Some (AcsCInputAcsDecided window pairs now) /\
      acs_conductor_handle_input
        conductor_config
        (AcsCInputAcsDecided window pairs now)
        (acs_event_before conductor_event) =
        (acs_event_outputs conductor_event,
         acs_event_after conductor_event) /\
      0 < acs_conductor_decision_first_slot conductor_config pairs /\
      acs_conductor_decision_range_valid
        conductor_config
        (@cadence_honest_node Validator node_is_honest)
        pairs /\
      In (origin, first_slot) pairs /\
      node_is_honest origin = true /\
      node_is_honest ready_sender = true /\
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      pairs =
        cais_delivered
          (cadence_acs_lookup_instance
             window (cas_instances (cls_acs st_before))) /\
      In
        (mkCadenceAcsObservation origin first_slot ready_sender)
        (cais_readies
           (cadence_acs_lookup_instance
              window (cas_instances (cls_acs st_before)))).
  Proof.
    intros Henv Hexec Hin Hhonest Hout.
    destruct
      (cadence_public_event_acs_decision_feeds_valid_conductor
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Henv Hexec Hin Hhonest Hout)
      as (pre & post & net_before & net_after & st_before
        & now & outputs & st_after & sent & timers & conductor_outputs
        & _Htr & _Hprefix & _Hstep & _Hsuffix & _Hstate
        & Hnow & _Hhandler & _Hout & Hconductor).
    pose proof Hhonest as Hhonest_prop.
    unfold cadence_honest_node in Hhonest_prop.
    pose proof
      ((cadence_public_safety_acs_decisions_positive Henv)
         v ev window pairs Hhonest_prop Hin Hout)
      as Hpositive.
    pose proof
      ((cadence_public_safety_acs_decisions_range_valid Henv)
         v ev window pairs Hhonest_prop Hin Hout)
      as Hrange.
    destruct
      (cadence_public_event_acs_decision_honest_origin_honest_ready_observation
         (tr:=tr) (net:=net) (v:=v)
         ev window pairs Henv Hexec Hin Hhonest Hout)
      as (origin & first_slot & ready_sender & pre_ready & post_ready
        & net_before_ready & net_after_ready & st_before_ready
        & Hpair & Horigin_honest & Hready_sender_honest
        & Htr_ready & Hprefix_ready & Hstep_ready & Hsuffix_ready
        & Hstate_before_ready & Hdelivered & Hready_observation).
    exists now.
    exists
      {|
        acs_event_before := cls_conductor st_before;
        acs_event_input := Some (AcsCInputAcsDecided window pairs now);
        acs_event_outputs := conductor_outputs;
        acs_event_after := cls_conductor st_after;
      |}.
    exists origin, first_slot, ready_sender.
    exists pre_ready, post_ready, net_before_ready, net_after_ready,
      st_before_ready.
    simpl.
    repeat split.
    {
      exact Hnow.
    }
    {
      exact Hconductor.
    }
    {
      exact Hpositive.
    }
    {
      exact Hrange.
    }
    {
      exact Hpair.
    }
    {
      exact Horigin_honest.
    }
    {
      exact Hready_sender_honest.
    }
    {
      exact Htr_ready.
    }
    {
      exact Hprefix_ready.
    }
    {
      exact Hstep_ready.
    }
    {
      exact Hsuffix_ready.
    }
    {
      exact Hstate_before_ready.
    }
    {
      exact Hdelivered.
    }
    {
      exact Hready_observation.
    }
  Qed.
End McpCadenceAcsProofs.
