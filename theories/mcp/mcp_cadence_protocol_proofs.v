(**
  Local proofs for the executable Cadence composition layer.

  The protocol file [mcp_cadence_protocol.v] defines one timed node containing
  Chorus/MCP, the ACS/median Conductor, and an executable ACS component.  This
  file proves the first composition facts used by later top-level safety and
  liveness proofs:

  - Conductor schedule-open outputs are routed to local open-slot timers.
  - Conductor ACS-propose outputs are routed to ACS decision timers.
  - Chorus outputs produced inside a Cadence step remain visible as Cadence
    outputs.
  - An open-slot timer invokes the Chorus open-slot handler and therefore emits
    the corresponding Chorus open output when the slot was not already open or
    resolved.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_proofs.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpCadenceProtocolProofs.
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
    @VoteMessage Validator Root Chunk MerkleProof Share Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let AcsConductorConfigT : Type := @AcsConductorConfig Validator.
  Let AcsConductorStateT : Type := @AcsConductorState Validator.
  Let AcsConductorOutputT : Type := @AcsConductorOutput Validator.
  Let CadenceAcsStateT : Type :=
    @CadenceAcsState Validator.
  Let CadenceOutputT : Type :=
    @CadenceOutput Validator Payload Root Sig.
  Let CadenceTimerT : Type := @CadenceTimer Validator.
  Let CadenceLocalStateT : Type :=
    @CadenceLocalState
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.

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
    SlotT -> list EntryT -> ProposalVector Validator Payload.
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

  Local Opaque cadence_acs_handle_input cadence_feed_acs_decisions.

  Lemma cadence_broadcast_length
      {Message : Type} (msg : Message) :
    length (cadence_broadcast validators msg) = length validators.
  Proof.
    unfold cadence_broadcast.
    rewrite List.length_map.
    reflexivity.
  Qed.

  Lemma wrap_mcp_sent_length
      (sent : list (Validator * @McpMessage Validator Root Chunk
        MerkleProof Share Sig FastCommitCert MvbaCert)) :
    length
      (@wrap_mcp_sent
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert sent) =
    length sent.
  Proof.
    unfold wrap_mcp_sent.
    rewrite List.length_map.
    reflexivity.
  Qed.

  Lemma wrap_acs_sent_length
      (sent : list (Validator * @CadenceAcsMessage Validator)) :
    length
      (@wrap_acs_sent
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert sent) =
    length sent.
  Proof.
    unfold wrap_acs_sent.
    rewrite List.length_map.
    reflexivity.
  Qed.

  Lemma cadence_acs_send_ready_sent_length_le
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : @CadenceAcsInstanceState Validator)
      (sent : list (Validator * @CadenceAcsMessage Validator)) :
    cadence_acs_send_ready validators me window origin first_slot instance =
      (instance', sent) ->
    length sent <= length validators.
  Proof.
    intros Hsend.
    unfold cadence_acs_send_ready in Hsend.
    destruct
      (cadence_acs_member_validator origin (cais_sent_readies instance)).
    {
      inversion Hsend; subst; clear Hsend.
      simpl.
      lia.
    }
    {
      inversion Hsend; subst; clear Hsend.
      rewrite cadence_broadcast_length.
      lia.
    }
  Qed.

  Lemma cadence_acs_apply_thresholds_sent_length_le
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : @CadenceAcsInstanceState Validator)
      (sent : list (Validator * @CadenceAcsMessage Validator)) :
    cadence_acs_apply_thresholds validators me window origin first_slot
      instance =
      (instance', sent) ->
    length sent <= 2 * length validators.
  Proof.
    intros Happly.
    unfold cadence_acs_apply_thresholds in Happly.
    destruct
      (bool_decide
         (cadence_quorum_size validators <=
          cadence_acs_observation_count
            origin first_slot (cais_echoes instance))).
    {
      destruct
        (cadence_acs_send_ready validators me window origin first_slot
           instance)
        as [instance1 sent_from_echo] eqn:Hsend_echo.
      assert (Hecho_len : length sent_from_echo <= length validators).
      {
        unfold cadence_acs_send_ready in Hsend_echo.
        destruct
          (cadence_acs_member_validator
             origin (cais_sent_readies instance));
          inversion Hsend_echo; subst; clear Hsend_echo;
          simpl; try rewrite cadence_broadcast_length; lia.
      }
      destruct
        (bool_decide
           (cadence_f_plus_one validators <=
            cadence_acs_observation_count
              origin first_slot (cais_readies instance1))).
      {
        destruct
          (cadence_acs_send_ready validators me window origin first_slot
             instance1)
          as [instance2 sent_from_ready] eqn:Hsend_ready.
        assert (Hready_len : length sent_from_ready <= length validators).
        {
          unfold cadence_acs_send_ready in Hsend_ready.
          destruct
            (cadence_acs_member_validator
               origin (cais_sent_readies instance1));
            inversion Hsend_ready; subst; clear Hsend_ready;
            simpl; try rewrite cadence_broadcast_length; lia.
        }
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance2)));
          inversion Happly; subst; clear Happly;
          try rewrite List.length_app; simpl; lia.
      }
      {
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance1)));
          inversion Happly; subst; clear Happly;
          try rewrite List.length_app; simpl; lia.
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
          (cadence_acs_send_ready validators me window origin first_slot
             instance)
          as [instance1 sent_from_ready] eqn:Hsend_ready.
        assert (Hready_len : length sent_from_ready <= length validators).
        {
          unfold cadence_acs_send_ready in Hsend_ready.
          destruct
            (cadence_acs_member_validator
               origin (cais_sent_readies instance));
            inversion Hsend_ready; subst; clear Hsend_ready;
            simpl; try rewrite cadence_broadcast_length; lia.
        }
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance1)));
          inversion Happly; subst; clear Happly;
          try rewrite List.length_app; simpl; lia.
      }
      {
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance)));
          inversion Happly; subst; clear Happly;
          try rewrite List.length_app; simpl; lia.
      }
    }
  Qed.

  Lemma cadence_acs_handle_input_sent_length_le
      (me : Validator)
      (inp : CadenceAcsInput)
      (st st' : @CadenceAcsState Validator)
      (outputs : list (@CadenceAcsOutput Validator))
      (sent : list (Validator * @CadenceAcsMessage Validator)) :
    cadence_acs_handle_input validators me inp st =
      (outputs, st', sent) ->
    length sent <= 4 * length validators.
  Proof.
    intros Hhandle.
    destruct inp as [window first_slot].
    cbn [cadence_acs_handle_input] in Hhandle.
    destruct (cadence_acs_valid_first_slot first_slot).
    2: {
      inversion Hhandle; subst; clear Hhandle.
      simpl.
      lia.
    }
    destruct
      (cais_own_estimate
         (cadence_acs_lookup_instance window (cas_instances st))).
    {
      inversion Hhandle; subst; clear Hhandle.
      simpl.
      lia.
    }
    destruct
      (cadence_acs_apply_thresholds
         validators me window me first_slot
         (cadence_acs_record_echo me first_slot me
            (cadence_acs_mark_echo_sent me
               (cadence_acs_mark_proposed first_slot
                  (cadence_acs_lookup_instance window (cas_instances st))))))
      as [instance' threshold_sent] eqn:Hthresholds.
    assert (Hthresholds_len :
      length threshold_sent <= 2 * length validators).
    {
      eapply cadence_acs_apply_thresholds_sent_length_le.
      exact Hthresholds.
    }
    inversion Hhandle; subst; clear Hhandle.
    repeat rewrite List.length_app.
    repeat rewrite cadence_broadcast_length.
    lia.
  Qed.

  Lemma cadence_acs_handle_message_sent_length_le
      (me src : Validator)
      (msg : @CadenceAcsMessage Validator)
      (st st' : @CadenceAcsState Validator)
      (outputs : list (@CadenceAcsOutput Validator))
      (sent : list (Validator * @CadenceAcsMessage Validator)) :
    cadence_acs_handle_message validators me src msg st =
      (outputs, st', sent) ->
    length sent <= 3 * length validators.
  Proof.
    intros Hhandle.
    destruct msg as [window sender first_slot
                    | window origin first_slot echo_sender
                    | window origin first_slot ready_sender];
      cbn [cadence_acs_handle_message] in Hhandle.
    {
      destruct (cadence_acs_valid_first_slot first_slot && _).
      2: {
        inversion Hhandle; subst; clear Hhandle.
        simpl.
        lia.
      }
      destruct
        (cadence_acs_member_validator
           sender
           (cais_sent_echoes
              (cadence_acs_lookup_instance window (cas_instances st)))).
      {
        inversion Hhandle; subst; clear Hhandle.
        simpl.
        lia.
      }
      destruct
        (cadence_acs_apply_thresholds
           validators me window sender first_slot
           (cadence_acs_record_echo sender first_slot me
              (cadence_acs_mark_echo_sent sender
                 (cadence_acs_lookup_instance window (cas_instances st)))))
        as [instance' threshold_sent] eqn:Hthresholds.
      assert (Hthresholds_len :
        length threshold_sent <= 2 * length validators).
      {
        eapply cadence_acs_apply_thresholds_sent_length_le.
        exact Hthresholds.
      }
      inversion Hhandle; subst; clear Hhandle.
      rewrite List.length_app.
      rewrite cadence_broadcast_length.
      lia.
    }
    {
      destruct (cadence_acs_valid_first_slot first_slot && _).
      2: {
        inversion Hhandle; subst; clear Hhandle.
        simpl.
        lia.
      }
      destruct
        (cadence_acs_apply_thresholds
           validators me window origin first_slot
           (cadence_acs_record_echo origin first_slot echo_sender
              (cadence_acs_lookup_instance window (cas_instances st))))
        as [instance' threshold_sent] eqn:Hthresholds.
      assert (Hthresholds_len :
        length threshold_sent <= 2 * length validators).
      {
        eapply cadence_acs_apply_thresholds_sent_length_le.
        exact Hthresholds.
      }
      inversion Hhandle; subst; clear Hhandle.
      lia.
    }
    {
      destruct (cadence_acs_valid_first_slot first_slot && _).
      2: {
        inversion Hhandle; subst; clear Hhandle.
        simpl.
        lia.
      }
      destruct
        (cadence_acs_apply_thresholds
           validators me window origin first_slot
           (cadence_acs_record_ready origin first_slot ready_sender
              (cadence_acs_lookup_instance window (cas_instances st))))
        as [instance' threshold_sent] eqn:Hthresholds.
      assert (Hthresholds_len :
        length threshold_sent <= 2 * length validators).
      {
        eapply cadence_acs_apply_thresholds_sent_length_le.
        exact Hthresholds.
      }
      inversion Hhandle; subst; clear Hhandle.
      lia.
    }
  Qed.

  Lemma acs_conductor_range_from_length
      (first count : nat) :
    length (acs_conductor_range_from first count) = count.
  Proof.
    revert first.
    induction count as [| count IH]; intros first; simpl.
    {
      reflexivity.
    }
    {
      rewrite IH.
      reflexivity.
    }
  Qed.

  Lemma acs_conductor_window_slots_length
      (cfg : AcsConductorConfigT) (first_slot : nat) :
    length (acs_conductor_window_slots cfg first_slot) =
    acs_conductor_window_size cfg.
  Proof.
    unfold acs_conductor_window_slots.
    rewrite acs_conductor_range_from_length.
    reflexivity.
  Qed.

  Lemma acs_conductor_schedule_window_outputs_length
      (cfg : AcsConductorConfigT) (now first_slot : nat) :
    length (acs_conductor_schedule_window_outputs cfg now first_slot) =
    acs_conductor_window_size cfg.
  Proof.
    unfold acs_conductor_schedule_window_outputs.
    rewrite List.length_map.
    apply acs_conductor_window_slots_length.
  Qed.

  Lemma acs_conductor_maybe_propose_outputs_length_le
      (cfg : AcsConductorConfigT)
      (now : LocalTime)
      (st st' : AcsConductorStateT)
      (outputs : list AcsConductorOutputT) :
    acs_conductor_maybe_propose cfg now st = (outputs, st') ->
    length outputs <= 1.
  Proof.
    intros Hhandle.
    unfold acs_conductor_maybe_propose in Hhandle.
    destruct
      (acs_conductor_ready cfg st &&
       negb
         (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st)));
      inversion Hhandle; subst; clear Hhandle; simpl; lia.
  Qed.

  Lemma acs_conductor_maybe_enter_decided_window_outputs_length_le
      (cfg : AcsConductorConfigT)
      (now : LocalTime)
      (window : nat)
      (pairs : list (Validator * nat))
      (st st' : AcsConductorStateT)
      (outputs : list AcsConductorOutputT) :
    acs_conductor_maybe_enter_decided_window cfg now window pairs st =
      (outputs, st') ->
    length outputs <= acs_conductor_window_size cfg.
  Proof.
    intros Hhandle.
    unfold acs_conductor_maybe_enter_decided_window in Hhandle.
    destruct
      (bool_decide (window = S (acs_current_window st)) &&
       acs_conductor_ready cfg st).
    {
      unfold acs_conductor_enter_window in Hhandle.
      inversion Hhandle; subst; clear Hhandle.
      rewrite acs_conductor_schedule_window_outputs_length.
      lia.
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      simpl.
      lia.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_pending_outputs_length_le
      (cfg : AcsConductorConfigT)
      (now : LocalTime)
      (st st' : AcsConductorStateT)
      (outputs : list AcsConductorOutputT) :
    acs_conductor_maybe_enter_pending cfg now st = (outputs, st') ->
    length outputs <= acs_conductor_window_size cfg.
  Proof.
    intros Hhandle.
    unfold acs_conductor_maybe_enter_pending in Hhandle.
    destruct
      (acs_conductor_lookup_decision
         (S (acs_current_window st)) (acs_pending_decisions st))
      as [pairs |].
    {
      eapply acs_conductor_maybe_enter_decided_window_outputs_length_le.
      exact Hhandle.
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      simpl.
      lia.
    }
  Qed.

  Lemma acs_conductor_after_completion_outputs_length_le
      (cfg : AcsConductorConfigT)
      (slot_no : nat)
      (now : LocalTime)
      (st st' : AcsConductorStateT)
      (outputs : list AcsConductorOutputT) :
    acs_conductor_after_completion cfg slot_no now st = (outputs, st') ->
    length outputs <= 1 + acs_conductor_window_size cfg.
  Proof.
    intros Hhandle.
    unfold acs_conductor_after_completion in Hhandle.
    destruct (acs_conductor_maybe_propose cfg now _) as [proposal_outputs proposed]
      eqn:Hpropose.
    destruct (acs_conductor_maybe_enter_pending cfg now proposed)
      as [entry_outputs entered] eqn:Henter.
    inversion Hhandle; subst; clear Hhandle.
    assert (Hproposal_len : length proposal_outputs <= 1).
    {
      eapply acs_conductor_maybe_propose_outputs_length_le.
      exact Hpropose.
    }
    assert
      (Hentry_len :
        length entry_outputs <= acs_conductor_window_size cfg).
    {
      eapply acs_conductor_maybe_enter_pending_outputs_length_le.
      exact Henter.
    }
    rewrite List.length_app.
    lia.
  Qed.

  Lemma acs_conductor_after_decision_outputs_length_le
      (cfg : AcsConductorConfigT)
      (window : nat)
      (pairs : list (Validator * nat))
      (now : LocalTime)
      (st st' : AcsConductorStateT)
      (outputs : list AcsConductorOutputT) :
    acs_conductor_after_decision cfg window pairs now st =
      (outputs, st') ->
    length outputs <= acs_conductor_window_size cfg.
  Proof.
    intros Hhandle.
    unfold acs_conductor_after_decision in Hhandle.
    eapply acs_conductor_maybe_enter_decided_window_outputs_length_le.
    exact Hhandle.
  Qed.

  Lemma acs_conductor_handle_input_outputs_length_le
      (cfg : AcsConductorConfigT)
      (inp : AcsConductorInput)
      (st st' : AcsConductorStateT)
      (outputs : list AcsConductorOutputT) :
    acs_conductor_handle_input cfg inp st = (outputs, st') ->
    length outputs <= 1 + acs_conductor_window_size cfg.
  Proof.
    intros Hhandle.
    destruct inp as [slot_no now | window pairs now];
      cbn [acs_conductor_handle_input] in Hhandle.
    {
      eapply acs_conductor_after_completion_outputs_length_le.
      exact Hhandle.
    }
    {
      assert
        (Hdecision_len :
          length outputs <= acs_conductor_window_size cfg).
      {
        eapply acs_conductor_after_decision_outputs_length_le.
        exact Hhandle.
      }
      lia.
    }
  Qed.

  Lemma cadence_route_conductor_outputs_sent_length_le
      (me : Validator) (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT) :
    length
      (@cr_sent
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay
            me now outputs conductor acs)) <=
    4 * length validators * length outputs.
  Proof.
    revert conductor acs.
    induction outputs as [| output rest IH]; intros conductor acs.
    {
      simpl.
      lia.
    }
    {
      destruct output as [scheduled_slot scheduled_not_before
                         | window first_slot].
      {
        cbn [cadence_route_conductor_outputs cr_sent length].
        pose proof (IH conductor acs) as IHrest.
        lia.
      }
      {
        cbn [cadence_route_conductor_outputs cr_sent].
        destruct
          (cadence_acs_handle_input validators me
             (CAcsInputPropose window first_slot) acs)
          as [[acs_outputs acs'] acs_sent] eqn:Hacs.
        destruct
          (cadence_feed_acs_decisions
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
        assert (Hacs_len : length acs_sent <= 4 * length validators).
        {
          eapply cadence_acs_handle_input_sent_length_le.
          exact Hacs.
        }
        cbn [cr_sent length].
        repeat rewrite List.length_app.
        rewrite wrap_acs_sent_length.
        repeat rewrite List.length_map.
        pose proof (IH conductor' acs') as IHrest.
        nia.
      }
    }
  Qed.

  Lemma cadence_route_conductor_schedule_open_map_sent_empty
      (me : Validator) (now : LocalTime)
      (slot_nos : list nat)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT) :
    @cr_sent
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert
      (cadence_route_conductor_outputs
         validators conductor_config acs_decision_delay
         me now
         (List.map
            (acs_conductor_schedule_open_output conductor_config now)
            slot_nos)
         conductor acs) = [].
  Proof.
    induction slot_nos as [| slot_no rest IH]; simpl.
    {
      reflexivity.
    }
    {
      cbn [acs_conductor_schedule_open_output
           cadence_route_conductor_outputs cr_sent].
      exact IH.
    }
  Qed.

  Lemma cadence_feed_chorus_completions_sent_length_le
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT) :
    length
      (@cr_sent
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_feed_chorus_completions
            validators conductor_config acs_decision_delay
            me now mcp_outputs conductor acs)) <=
    4 * length validators *
    (1 + acs_conductor_window_size conductor_config) *
    length mcp_outputs.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [| output rest IH]; intros conductor acs.
    {
      simpl.
      lia.
    }
    {
      destruct output as [finalized_vector
                         | current_log
                         | speculative_vector
                         | opened_slot
                         | completed_slot_no
                         | mvba_slot mvba_block].
      {
        cbn [cadence_feed_chorus_completions].
        pose proof (IH conductor acs) as IHrest.
        eapply Nat.le_trans.
        {
          exact IHrest.
        }
        {
          repeat apply Nat.mul_le_mono_l.
          simpl.
          lia.
        }
      }
      {
        cbn [cadence_feed_chorus_completions].
        pose proof (IH conductor acs) as IHrest.
        eapply Nat.le_trans.
        {
          exact IHrest.
        }
        {
          repeat apply Nat.mul_le_mono_l.
          simpl.
          lia.
        }
      }
      {
        cbn [cadence_feed_chorus_completions].
        pose proof (IH conductor acs) as IHrest.
        eapply Nat.le_trans.
        {
          exact IHrest.
        }
        {
          repeat apply Nat.mul_le_mono_l.
          simpl.
          lia.
        }
      }
      {
        cbn [cadence_feed_chorus_completions].
        pose proof (IH conductor acs) as IHrest.
        eapply Nat.le_trans.
        {
          exact IHrest.
        }
        {
          repeat apply Nat.mul_le_mono_l.
          simpl.
          lia.
        }
      }
      {
        cbn [cadence_feed_chorus_completions].
        destruct
          (acs_conductor_handle_input conductor_config
             (AcsCInputCompleted completed_slot_no now) conductor)
          as [conductor_outputs conductor'] eqn:Hconductor.
        set
          (routed_conductor :=
             cadence_route_conductor_outputs
               validators conductor_config acs_decision_delay
               me now conductor_outputs conductor' acs).
        set
          (routed_rest :=
             cadence_feed_chorus_completions
               validators conductor_config acs_decision_delay
               me now rest
               (@cr_conductor
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert routed_conductor)
               (@cr_acs
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert routed_conductor)).
        cbn [cr_sent length].
        rewrite List.length_app.
        assert
          (Hconductor_outputs_len :
            length conductor_outputs <=
            1 + acs_conductor_window_size conductor_config).
        {
          eapply acs_conductor_handle_input_outputs_length_le.
          exact Hconductor.
        }
        pose proof
          (cadence_route_conductor_outputs_sent_length_le
             me now conductor_outputs conductor' acs) as Hrouted.
        change
          (length
             (@cr_sent
                Validator Payload Root Chunk MerkleProof Share Sig
                FastCommitCert MvbaCert routed_conductor) <=
           4 * length validators * length conductor_outputs)%nat
          in Hrouted.
        pose proof
          (IH
             (@cr_conductor
                Validator Payload Root Chunk MerkleProof Share Sig
                FastCommitCert MvbaCert routed_conductor)
             (@cr_acs
                Validator Payload Root Chunk MerkleProof Share Sig
                FastCommitCert MvbaCert routed_conductor)) as IHrest.
        change
          (length
             (@cr_sent
                Validator Payload Root Chunk MerkleProof Share Sig
                FastCommitCert MvbaCert routed_rest) <=
           4 * length validators *
           (1 + acs_conductor_window_size conductor_config) *
           length rest)%nat
          in IHrest.
        nia.
      }
      {
        cbn [cadence_feed_chorus_completions].
        pose proof (IH conductor acs) as IHrest.
        eapply Nat.le_trans.
        {
          exact IHrest.
        }
        {
          repeat apply Nat.mul_le_mono_l.
          simpl.
          lia.
        }
      }
    }
  Qed.

  Fixpoint mcp_completed_output_count
      (mcp_outputs : list McpOutputT) : nat :=
    match mcp_outputs with
    | [] => 0
    | MOutputCompleted _ :: rest =>
        S (mcp_completed_output_count rest)
    | _ :: rest =>
        mcp_completed_output_count rest
    end.

  Lemma mcp_completed_output_count_le_length
      (mcp_outputs : list McpOutputT) :
    mcp_completed_output_count mcp_outputs <= length mcp_outputs.
  Proof.
    induction mcp_outputs as [| output rest IH].
    {
      simpl.
      lia.
    }
    {
      destruct output; simpl; lia.
    }
  Qed.

  Lemma mcp_completed_output_count_app
      (xs ys : list McpOutputT) :
    mcp_completed_output_count (xs ++ ys) =
    mcp_completed_output_count xs + mcp_completed_output_count ys.
  Proof.
    induction xs as [| x xs IH].
    {
      reflexivity.
    }
    {
      destruct x; simpl; lia.
    }
  Qed.

  Lemma mcp_outputs_without_logs_completed_output_count
      (mcp_outputs : list McpOutputT) :
    mcp_completed_output_count
      (mcp_outputs_without_logs mcp_outputs) =
    mcp_completed_output_count mcp_outputs.
  Proof.
    induction mcp_outputs as [| output rest IH].
    {
      reflexivity.
    }
    {
      destruct output; simpl; exact IH || f_equal; exact IH.
    }
  Qed.

  Lemma coalesce_prefix_open_outputs_completed_output_count
      (outputs rest_outputs : list McpOutputT) :
    mcp_completed_output_count
      (coalesce_prefix_open_outputs outputs rest_outputs) =
    mcp_completed_output_count outputs +
    mcp_completed_output_count rest_outputs.
  Proof.
    unfold coalesce_prefix_open_outputs.
    destruct (mcp_outputs_have_log rest_outputs).
    {
      rewrite mcp_completed_output_count_app.
      rewrite mcp_outputs_without_logs_completed_output_count.
      reflexivity.
    }
    {
      rewrite mcp_completed_output_count_app.
      reflexivity.
    }
  Qed.

  Lemma mcp_completed_output_count_zero_from_no_completed
      (mcp_outputs : list McpOutputT) :
    (forall slot_no, ~ In (MOutputCompleted slot_no) mcp_outputs) ->
    mcp_completed_output_count mcp_outputs = 0.
  Proof.
    induction mcp_outputs as [| output rest IH].
    {
      reflexivity.
    }
    {
      intros Hno.
      destruct output as [finalized_vector
                         | current_log
                         | speculative_vector
                         | opened_slot
                         | completed_slot_no
                         | mvba_slot mvba_block];
        simpl.
      all: try (apply IH; intros slot_no Hin;
                apply (Hno slot_no); right; exact Hin).
      exfalso.
      apply (Hno completed_slot_no).
      left.
      reflexivity.
    }
  Qed.

  Lemma honest_input_handler_completed_output_count_le_one
      (me : Validator) (inp : @McpInput Validator Payload Root Sig MvbaCert)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * @McpMessage
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    mcp_completed_output_count outs <= 1.
  Proof.
    destruct inp as [proposal|s|s mb cert]; simpl; intros Hhandler.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst; simpl; lia.
    }
    {
      destruct (slot_opened s st || slot_resolved s st).
      {
        inversion Hhandler; subst; simpl; lia.
      }
      destruct
        (finalization_certificate_for
           s
           (mls_finalization_certificates
              (add_open_slot s st))) as [retained|].
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate retained);
          inversion Hhandler; subst; simpl; lia.
      }
      inversion Hhandler; subst; simpl; lia.
    }
    {
      destruct
        (bool_decide
           (valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = s /\
            active_participating s st = true /\
            mss_mvba_invoked (get_slot_state s st) = true /\
            slot_finalized s st = false));
        inversion Hhandler; subst; simpl; lia.
    }
  Qed.

  Lemma cadence_feed_chorus_completions_sent_length_le_completed_count
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT) :
    length
      (@cr_sent
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_feed_chorus_completions
            validators conductor_config acs_decision_delay
            me now mcp_outputs conductor acs)) <=
    4 * length validators *
    (1 + acs_conductor_window_size conductor_config) *
    mcp_completed_output_count mcp_outputs.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [| output rest IH]; intros conductor acs.
    {
      simpl.
      lia.
    }
    {
      destruct output as [finalized_vector
                         | current_log
                         | speculative_vector
                         | opened_slot
                         | completed_slot_no
                         | mvba_slot mvba_block].
      {
        cbn [cadence_feed_chorus_completions
             mcp_completed_output_count].
        apply IH.
      }
      {
        cbn [cadence_feed_chorus_completions
             mcp_completed_output_count].
        apply IH.
      }
      {
        cbn [cadence_feed_chorus_completions
             mcp_completed_output_count].
        apply IH.
      }
      {
        cbn [cadence_feed_chorus_completions
             mcp_completed_output_count].
        apply IH.
      }
      {
        cbn [cadence_feed_chorus_completions
             mcp_completed_output_count].
        destruct
          (acs_conductor_handle_input conductor_config
             (AcsCInputCompleted completed_slot_no now) conductor)
          as [conductor_outputs conductor'] eqn:Hconductor.
        set
          (routed_conductor :=
             cadence_route_conductor_outputs
               validators conductor_config acs_decision_delay
               me now conductor_outputs conductor' acs).
        set
          (routed_rest :=
             cadence_feed_chorus_completions
               validators conductor_config acs_decision_delay
               me now rest
               (@cr_conductor
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert routed_conductor)
               (@cr_acs
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert routed_conductor)).
        cbn [cr_sent length].
        rewrite List.length_app.
        assert
          (Hconductor_outputs_len :
            length conductor_outputs <=
            1 + acs_conductor_window_size conductor_config).
        {
          eapply acs_conductor_handle_input_outputs_length_le.
          exact Hconductor.
        }
        pose proof
          (cadence_route_conductor_outputs_sent_length_le
             me now conductor_outputs conductor' acs) as Hrouted.
        change
          (length
             (@cr_sent
                Validator Payload Root Chunk MerkleProof Share Sig
                FastCommitCert MvbaCert routed_conductor) <=
           4 * length validators * length conductor_outputs)%nat
          in Hrouted.
        pose proof
          (IH
             (@cr_conductor
                Validator Payload Root Chunk MerkleProof Share Sig
                FastCommitCert MvbaCert routed_conductor)
             (@cr_acs
                Validator Payload Root Chunk MerkleProof Share Sig
                FastCommitCert MvbaCert routed_conductor)) as IHrest.
        change
          (length
             (@cr_sent
                Validator Payload Root Chunk MerkleProof Share Sig
                FastCommitCert MvbaCert routed_rest) <=
           4 * length validators *
           (1 + acs_conductor_window_size conductor_config) *
           mcp_completed_output_count rest)%nat
          in IHrest.
        nia.
      }
      {
        cbn [cadence_feed_chorus_completions
             mcp_completed_output_count].
        apply IH.
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_sent_length_le
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timer_commands) ->
    length sent <=
    4 * length validators *
    (1 + acs_conductor_window_size conductor_config) *
    length mcp_outputs.
  Proof.
    intros Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    set
      (routed :=
         cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay
           me now mcp_outputs conductor acs) in Hfinish |- *.
    inversion Hfinish; subst; clear Hfinish.
    subst routed.
    apply cadence_feed_chorus_completions_sent_length_le.
  Qed.

  Lemma cadence_finish_chorus_step_sent_length_le_completed_count
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timer_commands) ->
    length sent <=
    4 * length validators *
    (1 + acs_conductor_window_size conductor_config) *
    mcp_completed_output_count mcp_outputs.
  Proof.
    intros Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    set
      (routed :=
         cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay
           me now mcp_outputs conductor acs) in Hfinish |- *.
    inversion Hfinish; subst; clear Hfinish.
    subst routed.
    apply cadence_feed_chorus_completions_sent_length_le_completed_count.
  Qed.

  Lemma cadence_honest_input_handler_sent_length_le
      (me : Validator) (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    @cadence_honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate conductor_config acs_decision_delay
      me inp st = (outputs, st', sent) ->
    length sent <=
    length validators +
    4 * length validators *
      (1 + acs_conductor_window_size conductor_config).
  Proof.
    destruct inp as [proposal|now s mb cert]; intros Hhandler.
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate me
           (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      inversion Hhandler; subst; clear Hhandler.
      rewrite wrap_mcp_sent_length.
      pose proof
        (@honest_input_handler_sent_length_le
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ validators
           sign_fallback_entry sign_commit_entries recover_proposals
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st)) as Hsent.
      rewrite Hmcp in Hsent.
      simpl in Hsent.
      lia.
    }
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate me
           (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_state] routed_sent] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      rewrite List.length_app.
      rewrite wrap_mcp_sent_length.
      pose proof
        (@honest_input_handler_sent_length_le
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ validators
           sign_fallback_entry sign_commit_entries recover_proposals
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st)) as Hsent.
      rewrite Hmcp in Hsent.
      simpl in Hsent.
      pose proof
        (@honest_input_handler_completed_output_count_le_one
           me (MInputMvbaDecision s mb cert) (cls_chorus st)
           chorus' mcp_outputs mcp_sent Hmcp) as Hcompleted.
      pose proof
        (@cadence_finish_chorus_step_sent_length_le_completed_count
           me now mcp_outputs chorus' (cls_conductor st) (cls_acs st)
           outputs st' routed_sent timer_commands Hfinish)
        as Hrouted.
      assert
        (Hrouted_one :
          length routed_sent <=
          4 * length validators *
          (1 + acs_conductor_window_size conductor_config)).
      {
        eapply Nat.le_trans.
        {
          exact Hrouted.
        }
        {
          pose proof
            (Nat.mul_le_mono_l
               (mcp_completed_output_count mcp_outputs) 1
               (4 * length validators *
                (1 + acs_conductor_window_size conductor_config))
               Hcompleted) as Hmono.
          rewrite Nat.mul_1_r in Hmono.
          exact Hmono.
        }
      }
      lia.
    }
  Qed.

  Lemma cadence_honest_startup_handler_sent_empty
      (me : Validator) (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT)) :
    @cadence_honest_startup_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timer_commands) ->
    sent = [].
  Proof.
    unfold cadence_honest_startup_handler.
    unfold acs_conductor_startup.
    set (slots := acs_conductor_initial_window_slots conductor_config).
    intros Hhandler.
    set
      (routed :=
         cadence_route_conductor_outputs
           validators conductor_config acs_decision_delay me 0
           (List.map
              (acs_conductor_schedule_open_output conductor_config 0)
              slots)
           {|
             acs_current_window := 1;
             acs_scheduled_slots := slots;
             acs_completed_slots := [];
             acs_last_slots :=
               [(1, acs_conductor_window_size conductor_config)];
             acs_proposed_windows := [];
             acs_pending_decisions := [];
           |} (cls_acs st)) in Hhandler |- *.
    inversion Hhandler; subst; clear Hhandler.
    subst routed.
    apply cadence_route_conductor_schedule_open_map_sent_empty.
  Qed.

  Lemma cadence_honest_startup_handler_sent_length_le
      (me : Validator) (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT)) :
    @cadence_honest_startup_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timer_commands) ->
    length sent <= 0.
  Proof.
    intros Hhandler.
    rewrite (cadence_honest_startup_handler_sent_empty Hhandler).
    reflexivity.
  Qed.

  Lemma cadence_honest_net_handler_full_acs_sent_length_le
      (now : LocalTime) (me src : Validator)
      (acs_msg : @CadenceAcsMessage Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT)) :
    @cadence_honest_net_handler_full
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate
      try_fallback_metablock conductor_config acs_decision_delay
      now me src (CMsgAcs acs_msg) st =
      (outputs, st', sent, timer_commands) ->
    length sent <= 4 * length validators.
  Proof.
    cbn [cadence_honest_net_handler_full].
    destruct
      (cadence_acs_handle_message
         validators me src acs_msg (cls_acs st))
      as [[acs_outputs acs'] acs_sent] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config
         now acs_outputs (cls_chorus st) (cls_conductor st) acs')
      as [[cadence_outputs cadence_state] timer_commands0]
      eqn:Hfinish.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    rewrite wrap_acs_sent_length.
    pose proof
      (@cadence_acs_handle_message_sent_length_le
         me src acs_msg (cls_acs st) acs' acs_outputs acs_sent Hacs)
      as Hsent.
    lia.
  Qed.

  Lemma cadence_honest_timer_handler_acs_decide_sent_empty
      (now : LocalTime) (me : Validator) (window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate
      valid_mvba_input try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timer_commands) ->
    sent = [].
  Proof.
    cbn [cadence_honest_timer_handler].
    destruct
      (cadence_acs_handle_decide_timer validators window (cls_acs st))
      as [acs_outputs acs'] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[cadence_outputs cadence_state] timer_commands0]
      eqn:Hfinish.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    reflexivity.
  Qed.

  Lemma cadence_honest_timer_handler_acs_decide_sent_length_le
      (now : LocalTime) (me : Validator) (window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate
      valid_mvba_input try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timer_commands) ->
    length sent <= 0.
  Proof.
    intros Hhandler.
    rewrite
      (@cadence_honest_timer_handler_acs_decide_sent_empty
         now me window st st' outputs sent timer_commands Hhandler).
    reflexivity.
  Qed.

  Lemma cadence_open_chorus_slot_sent_length_le
      (me : Validator) (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * @McpMessage Validator Root Chunk
        MerkleProof Share Sig FastCommitCert MvbaCert))
      (timer_commands : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      validators network_delta phase_gap clock_epsilon recover_proposals
      sign_fallback_entry sign_commit_entries valid_fast_commit_certificate
      me s st =
      (outputs, st', sent, timer_commands) ->
    length sent <= length validators.
  Proof.
    unfold cadence_open_chorus_slot.
    destruct (slot_opened s st || slot_resolved s st).
    {
      intros Hopen.
      inversion Hopen; subst; simpl; lia.
    }
    destruct
      (finalization_certificate_for
         s
         (mls_finalization_certificates
            (open_slot_and_skip_lower s st))) as [retained|].
    {
      destruct
        (retained_finalization_certificate_valid
           validators sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate retained).
      {
        intros Hopen.
        inversion Hopen; subst; clear Hopen.
        unfold finalize_retained_certificate, broadcast.
        simpl.
        rewrite List.length_map.
        lia.
      }
      {
        intros Hopen.
        inversion Hopen; subst; simpl; lia.
      }
    }
    intros Hopen.
    inversion Hopen; subst; simpl; lia.
  Qed.

  Lemma cadence_open_chorus_slot_completed_output_count_le_one
      (me : Validator) (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * @McpMessage Validator Root Chunk
        MerkleProof Share Sig FastCommitCert MvbaCert))
      (timer_commands : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      validators network_delta phase_gap clock_epsilon recover_proposals
      sign_fallback_entry sign_commit_entries valid_fast_commit_certificate
      me s st =
      (outputs, st', sent, timer_commands) ->
    mcp_completed_output_count outputs <= 1.
  Proof.
    unfold cadence_open_chorus_slot.
    destruct (slot_opened s st || slot_resolved s st).
    {
      intros Hopen.
      inversion Hopen; subst; simpl; lia.
    }
    destruct
      (finalization_certificate_for
         s
         (mls_finalization_certificates
            (open_slot_and_skip_lower s st))) as [retained|].
    {
      destruct
        (retained_finalization_certificate_valid
           validators sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate retained).
      {
        intros Hopen.
        inversion Hopen; subst; clear Hopen.
        unfold finalize_retained_certificate, emit_finalization_outputs.
        simpl.
        lia.
      }
      {
        intros Hopen.
        inversion Hopen; subst; simpl; lia.
      }
    }
    intros Hopen.
    inversion Hopen; subst; simpl; lia.
  Qed.

  Lemma cadence_open_scheduled_prefix_sent_length_le
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * @McpMessage Validator Root Chunk
        MerkleProof Share Sig FastCommitCert MvbaCert))
      (timer_commands : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      validators network_delta phase_gap clock_epsilon recover_proposals
      sign_fallback_entry sign_commit_entries valid_fast_commit_certificate
      conductor_config
      me target_slot_no scheduled_slots st =
      (outputs, st', sent, timer_commands) ->
    length sent <= length scheduled_slots * length validators.
  Proof.
    revert st st' outputs sent timer_commands.
    induction scheduled_slots as [| slot_no rest IH];
      intros st st' outputs sent timer_commands Hprefix.
    {
      simpl in Hprefix.
      inversion Hprefix; reflexivity.
    }
    {
      cbn [cadence_open_scheduled_prefix] in Hprefix.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             validators network_delta phase_gap clock_epsilon
             recover_proposals sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate me
             (acs_slot_at conductor_config slot_no) st)
          as [[[outputs1 st1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             validators network_delta phase_gap clock_epsilon
             recover_proposals sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate conductor_config
             me target_slot_no rest st1)
          as [[[outputs2 st2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite List.length_app.
        pose proof
          (@cadence_open_chorus_slot_sent_length_le
             me (acs_slot_at conductor_config slot_no) st st1
             outputs1 sent1 timers1 Hopen) as Hsent1.
        pose proof (IH _ _ _ _ _ Hrest) as Hsent2.
        simpl.
        lia.
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             validators network_delta phase_gap clock_epsilon
             recover_proposals sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate conductor_config
             me target_slot_no rest st)
          as [[[outputs2 st2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        simpl.
        pose proof (IH _ _ _ _ _ Hrest) as Hsent.
        lia.
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_completed_output_count_le
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * @McpMessage Validator Root Chunk
        MerkleProof Share Sig FastCommitCert MvbaCert))
      (timer_commands : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      validators network_delta phase_gap clock_epsilon recover_proposals
      sign_fallback_entry sign_commit_entries valid_fast_commit_certificate
      conductor_config
      me target_slot_no scheduled_slots st =
      (outputs, st', sent, timer_commands) ->
    mcp_completed_output_count outputs <= length scheduled_slots.
  Proof.
    revert st st' outputs sent timer_commands.
    induction scheduled_slots as [| slot_no rest IH];
      intros st st' outputs sent timer_commands Hprefix.
    {
      simpl in Hprefix.
      inversion Hprefix; reflexivity.
    }
    {
      cbn [cadence_open_scheduled_prefix] in Hprefix.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             validators network_delta phase_gap clock_epsilon
             recover_proposals sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate me
             (acs_slot_at conductor_config slot_no) st)
          as [[[outputs1 st1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             validators network_delta phase_gap clock_epsilon
             recover_proposals sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate conductor_config
             me target_slot_no rest st1)
          as [[[outputs2 st2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_completed_output_count.
        pose proof
          (@cadence_open_chorus_slot_completed_output_count_le_one
             me (acs_slot_at conductor_config slot_no) st st1
             outputs1 sent1 timers1 Hopen) as Hcompleted1.
        pose proof (IH _ _ _ _ _ Hrest) as Hcompleted2.
        simpl.
        lia.
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             validators network_delta phase_gap clock_epsilon
             recover_proposals sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate conductor_config
             me target_slot_no rest st)
          as [[[outputs2 st2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_completed_output_count.
        simpl.
        pose proof (IH _ _ _ _ _ Hrest) as Hcompleted.
        lia.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_open_slot_sent_length_le
      (now : LocalTime) (me : Validator) (s : SlotT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate
      valid_mvba_input try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerOpenSlot s) st =
      (outputs, st', sent, timer_commands) ->
    length sent <=
      length (acs_scheduled_slots (cls_conductor st)) *
      length validators *
      (1 + 4 * (1 + acs_conductor_window_size conductor_config)).
  Proof.
    cbn [cadence_honest_timer_handler].
    destruct
      (cadence_open_scheduled_prefix
         validators network_delta phase_gap clock_epsilon recover_proposals
         sign_fallback_entry sign_commit_entries
         valid_fast_commit_certificate conductor_config
         me (slot_number s) (acs_scheduled_slots (cls_conductor st))
         (cls_chorus st))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
      eqn:Hopen.
    destruct
      (cadence_finish_chorus_step
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor st) (cls_acs st))
      as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
      eqn:Hfinish.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    rewrite List.length_app.
    rewrite wrap_mcp_sent_length.
    pose proof
      (@cadence_open_scheduled_prefix_sent_length_le
         me (slot_number s) (acs_scheduled_slots (cls_conductor st))
         (cls_chorus st) chorus' mcp_outputs mcp_sent mcp_timer_commands
         Hopen) as Hmcp_sent.
    pose proof
      (@cadence_open_scheduled_prefix_completed_output_count_le
         me (slot_number s) (acs_scheduled_slots (cls_conductor st))
         (cls_chorus st) chorus' mcp_outputs mcp_sent mcp_timer_commands
         Hopen) as Hcompleted.
    pose proof
      (@cadence_finish_chorus_step_sent_length_le_completed_count
         me now mcp_outputs chorus' (cls_conductor st) (cls_acs st)
         outputs st' routed_sent routed_timers Hfinish)
      as Hrouted.
    assert
      (Hrouted' :
        length routed_sent <=
        4 * length validators *
        (1 + acs_conductor_window_size conductor_config) *
        length (acs_scheduled_slots (cls_conductor st))).
    {
      eapply Nat.le_trans.
      {
        exact Hrouted.
      }
      apply Nat.mul_le_mono_l.
      exact Hcompleted.
    }
    nia.
  Qed.

  Lemma honest_timer_handler_completed_output_count_zero
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * @McpMessage Validator Root Chunk
        MerkleProof Share Sig FastCommitCert MvbaCert))
      (timer_commands : list (timer_command McpTimerT)) :
    @honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_mvba_input try_fast_commit_certificate try_fallback_metablock
      now me tm st = (outputs, st', sent, timer_commands) ->
    mcp_completed_output_count outputs = 0.
  Proof.
    destruct tm as [s|s|s|s]; cbn [honest_timer_handler
      slot_phase_timer_step] ; intros Hhandler.
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (@partition_slot_start_proposals
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof sign_proposal_root
           me now s st (mls_pending_proposals st))
        as [remaining sent_proposals] eqn:Hpartition.
      inversion Hhandler; subst; reflexivity.
    }
    all:
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase;
      inversion Hhandler; subst; clear Hhandler;
      apply mcp_completed_output_count_zero_from_no_completed;
      intros slot_no Hin;
      pose proof
        (@slot_phase_step_no_completed_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now s st slot_no) as Hno_completed;
      rewrite Hphase in Hno_completed;
      simpl in Hno_completed;
      exact (Hno_completed Hin).
  Qed.

  Lemma cadence_honest_timer_handler_chorus_sent_length_le
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT))
      (active_slot_bound : nat) :
    (forall s : SlotT,
      active_participating s (cls_chorus st) = true ->
      length (slot_proposers s) <= length validators) ->
    length
      (List.filter
         (pending_proposal_due_for_dissemination
            network_delta me now (cls_chorus st))
         (mls_pending_proposals (cls_chorus st))) <= active_slot_bound ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate
      valid_mvba_input try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerChorus tm) st =
      (outputs, st', sent, timer_commands) ->
    length sent <=
    (active_slot_bound + length validators + 9) * length validators.
  Proof.
    intros Hproposers Hdue Hhandler.
    cbn [cadence_honest_timer_handler] in Hhandler.
    destruct
      (@honest_timer_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators network_delta phase_gap
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_fast_metablock valid_mvba_input
         try_fast_commit_certificate try_fallback_metablock now me tm (cls_chorus st))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
      eqn:Hmcp.
    destruct
      (cadence_finish_chorus_step
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor st) (cls_acs st))
      as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
      eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    rewrite List.length_app.
    rewrite wrap_mcp_sent_length.
    pose proof
      (@honest_timer_handler_sent_length_le_with_active_due_bound
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators network_delta phase_gap
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
         valid_fast_metablock valid_mvba_input try_fast_commit_certificate try_fallback_metablock
         me now tm (cls_chorus st) active_slot_bound Hproposers Hdue)
      as Hmcp_sent_bound.
    rewrite Hmcp in Hmcp_sent_bound.
    simpl in Hmcp_sent_bound.
    pose proof
      (@honest_timer_handler_completed_output_count_zero
         now me tm (cls_chorus st) chorus' mcp_outputs mcp_sent
         mcp_timer_commands Hmcp) as Hcompleted_zero.
    pose proof
      (@cadence_finish_chorus_step_sent_length_le_completed_count
         me now mcp_outputs chorus' (cls_conductor st) (cls_acs st)
         outputs st' routed_sent routed_timers Hfinish)
      as Hrouted.
    rewrite Hcompleted_zero in Hrouted.
    rewrite Nat.mul_0_r in Hrouted.
    apply Nat.le_0_r in Hrouted.
    replace (length routed_sent) with 0 by (symmetry; exact Hrouted).
    rewrite Nat.add_0_r.
    exact Hmcp_sent_bound.
  Qed.

  Lemma cadence_route_conductor_outputs_schedule_open_timer
      (me : Validator) (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (s : SlotT) (not_before : LocalTime) :
    In (AcsCOutputScheduleOpen s not_before) outputs ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s))
      (@cr_timer_commands
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH]; simpl.
    {
      contradiction.
    }
    intros conductor acs.
    intros Hin.
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_slot].
    {
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead; subst; simpl.
        left; reflexivity.
      }
      {
        cbn [cadence_route_conductor_outputs cr_timer_commands].
        right.
        exact (IH conductor acs Htail).
      }
    }
    {
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead.
      }
      {
        cbn [cadence_route_conductor_outputs cr_timer_commands].
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_slot) acs)
          as [[acs_outputs acs'] acs_sent].
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers].
        remember
          (@cadence_route_conductor_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay me now
             rest conductor' acs') as routed_rest eqn:Hrouted.
        destruct routed_rest as
          [rest_outputs rest_conductor rest_acs rest_sent rest_timers].
        specialize (IH conductor' acs' Htail).
        rewrite <- Hrouted in IH.
        simpl in IH.
        simpl.
        apply in_cons.
        apply in_or_app.
        right.
        exact IH.
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_acs_propose_timer
      (me : Validator) (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (window first_slot : nat) :
    In (AcsCOutputAcsPropose window first_slot) outputs ->
    In (ScheduleTimerAt (now + acs_decision_delay)
          (CTimerAcsDecide window))
      (@cr_timer_commands
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH]; simpl.
    {
      contradiction.
    }
    intros conductor acs.
    intros Hin.
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_slot].
    {
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead.
      }
      {
        cbn [cadence_route_conductor_outputs cr_timer_commands].
        right.
        exact (IH conductor acs Htail).
      }
    }
    {
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead; subst.
        cbn [cadence_route_conductor_outputs cr_timer_commands].
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose window first_slot) acs)
          as [[acs_outputs acs'] acs_sent].
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers].
        simpl.
        left; reflexivity.
      }
      {
        cbn [cadence_route_conductor_outputs cr_timer_commands].
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_slot) acs)
          as [[acs_outputs acs'] acs_sent].
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers].
        remember
          (@cadence_route_conductor_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay me now
             rest conductor' acs') as routed_rest eqn:Hrouted.
        destruct routed_rest as
          [rest_outputs rest_conductor rest_acs rest_sent rest_timers].
        specialize (IH conductor' acs' Htail).
        rewrite <- Hrouted in IH.
        simpl in IH.
        simpl.
        apply in_cons.
        apply in_or_app.
        right.
        exact IH.
      }
    }
  Qed.

  Lemma cadence_route_schedule_open_timer_source
      (out : AcsConductorOutputT)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    @cadence_route_schedule_open
      Validator Payload Root Sig out =
      (outputs, timer_commands) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timer_commands ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs.
  Proof.
    intros Hroute Hin.
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_slot];
      simpl in Hroute;
      inversion Hroute; subst; clear Hroute.
    {
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin; subst.
        simpl.
        left.
        reflexivity.
      }
      {
        contradiction.
      }
    }
    {
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma cadence_route_schedule_open_output_timer
      (out : AcsConductorOutputT)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    @cadence_route_schedule_open
      Validator Payload Root Sig out =
      (outputs, timer_commands) ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timer_commands.
  Proof.
    intros Hroute Hin.
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_slot];
      simpl in Hroute;
      inversion Hroute; subst; clear Hroute.
    {
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin; subst.
        simpl.
        left.
        reflexivity.
      }
      {
        contradiction.
      }
    }
    {
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin.
      }
      {
        contradiction.
      }
    }
  Qed.

  Lemma cadence_route_conductor_schedule_outputs_open_timer_source
      (conductor_outputs : list AcsConductorOutputT)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    @cadence_route_conductor_schedule_outputs
      Validator Payload Root Sig conductor_outputs =
      (outputs, timer_commands) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timer_commands ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs.
  Proof.
    revert outputs timer_commands.
    induction conductor_outputs as [| out rest IH];
      intros outputs timer_commands Hroute Hin.
    {
      simpl in Hroute.
      inversion Hroute; subst; clear Hroute.
      simpl in Hin.
      contradiction.
    }
    simpl in Hroute.
    destruct
      (@cadence_route_schedule_open
         Validator Payload Root Sig out)
      as [outputs1 timers1] eqn:Hout.
    destruct
      (@cadence_route_conductor_schedule_outputs
         Validator Payload Root Sig rest)
      as [outputs2 timers2] eqn:Hrest.
    inversion Hroute; subst; clear Hroute.
    simpl in Hin.
    apply in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      apply in_app_iff.
      left.
      eapply cadence_route_schedule_open_timer_source.
      {
        exact Hout.
      }
      {
        exact Hin.
      }
    }
    {
      apply in_app_iff.
      right.
      eapply IH.
      {
        reflexivity.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_route_conductor_schedule_outputs_output_timer
      (conductor_outputs : list AcsConductorOutputT)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    @cadence_route_conductor_schedule_outputs
      Validator Payload Root Sig conductor_outputs =
      (outputs, timer_commands) ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timer_commands.
  Proof.
    revert outputs timer_commands.
    induction conductor_outputs as [| out rest IH];
      intros outputs timer_commands Hroute Hin.
    {
      simpl in Hroute.
      inversion Hroute; subst; clear Hroute.
      simpl in Hin.
      contradiction.
    }
    simpl in Hroute.
    destruct
      (@cadence_route_schedule_open
         Validator Payload Root Sig out)
      as [outputs1 timers1] eqn:Hout.
    destruct
      (@cadence_route_conductor_schedule_outputs
         Validator Payload Root Sig rest)
      as [outputs2 timers2] eqn:Hrest.
    inversion Hroute; subst; clear Hroute.
    simpl in Hin.
    apply in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      apply in_or_app.
      left.
      eapply cadence_route_schedule_open_output_timer.
      {
        exact Hout.
      }
      {
        exact Hin.
      }
    }
    {
      apply in_or_app.
      right.
      eapply IH.
      {
        reflexivity.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_route_conductor_schedule_outputs_contains_schedule_open
      (conductor_outputs : list AcsConductorOutputT)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    @cadence_route_conductor_schedule_outputs
      Validator Payload Root Sig conductor_outputs =
      (outputs, timer_commands) ->
    In (AcsCOutputScheduleOpen s not_before) conductor_outputs ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs /\
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timer_commands.
  Proof.
    revert outputs timer_commands.
    induction conductor_outputs as [| out rest IH];
      intros outputs timer_commands Hroute Hin.
    {
      simpl in Hin.
      contradiction.
    }
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_slot].
    {
      simpl in Hroute.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig rest)
        as [outputs2 timers2] eqn:Hrest.
      inversion Hroute; subst; clear Hroute.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin; subst; clear Hin.
        split.
        {
          simpl.
          left.
          reflexivity.
        }
        {
          simpl.
          left.
          reflexivity.
        }
      }
      {
        destruct (IH outputs2 timers2 eq_refl Hin) as [Hout2 Htimer2].
        split.
        {
          simpl.
          right.
          exact Hout2.
        }
        {
          simpl.
          right.
          exact Htimer2.
        }
      }
    }
    {
      simpl in Hroute.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig rest)
        as [outputs2 timers2] eqn:Hrest.
      inversion Hroute; subst; clear Hroute.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin.
      }
      {
        destruct (IH outputs2 timer_commands eq_refl Hin)
          as [Hout2 Htimer2].
        split.
        {
          simpl.
          right.
          exact Hout2.
        }
        {
          exact Htimer2.
        }
      }
    }
  Qed.

  Lemma cadence_route_conductor_schedule_window_prefix_open_timer
      (now first low high : nat)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT)) :
    In high (acs_conductor_window_slots conductor_config first) ->
    first <= low ->
    low <= high ->
    @cadence_route_conductor_schedule_outputs
      Validator Payload Root Sig
      (acs_conductor_schedule_window_outputs conductor_config now first) =
      (outputs, timer_commands) ->
    exists not_before,
      In
        (COutputConductor
          (AcsCOutputScheduleOpen
            (acs_slot_at conductor_config low) not_before))
        outputs /\
      In
        (ScheduleTimerAt not_before
          (CTimerOpenSlot (acs_slot_at conductor_config low)))
        timer_commands.
  Proof.
    intros Hhigh Hfirst Hle Hroute.
    destruct
      (@acs_conductor_schedule_window_outputs_prefix_closed
         Validator conductor_config now first low high
         Hhigh Hfirst Hle)
      as [not_before Hin_low].
    exists not_before.
    eapply cadence_route_conductor_schedule_outputs_contains_schedule_open.
    {
      exact Hroute.
    }
    {
      exact Hin_low.
    }
  Qed.

  Lemma cadence_route_conductor_outputs_contains_schedule_open
      (now : LocalTime) (me : Validator)
      (conductor_outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : @CadenceRoutingState
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert)
      (s : SlotT) (not_before : LocalTime) :
    @cadence_route_conductor_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me now
      conductor_outputs conductor acs = routed ->
    In (AcsCOutputScheduleOpen s not_before) conductor_outputs ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before))
      (cr_outputs routed) /\
    In (ScheduleTimerAt not_before (CTimerOpenSlot s))
      (cr_timer_commands routed).
  Proof.
    revert conductor acs routed.
    induction conductor_outputs as [| out rest IH];
      intros conductor acs routed Hroute Hin.
    {
      simpl in Hin.
      contradiction.
    }
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_slot].
    {
      simpl in Hroute.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest conductor acs) as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin; subst; clear Hin.
        split.
        {
          simpl.
          left.
          reflexivity.
        }
        {
          simpl.
          left.
          reflexivity.
        }
      }
      {
        destruct
          (IH conductor acs routed_rest (eq_sym Hrouted_rest) Hin)
          as [Hout2 Htimer2].
        split.
        {
          simpl.
          right.
          exact Hout2.
        }
        {
          simpl.
          right.
          exact Htimer2.
        }
      }
    }
    {
      simpl in Hroute.
      destruct
        (cadence_acs_handle_input
           validators me (CAcsInputPropose proposed_window proposed_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now acs_outputs
           conductor)
        as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest conductor' acs') as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin.
      }
      {
        destruct
          (IH conductor' acs' routed_rest (eq_sym Hrouted_rest) Hin)
          as [Hout2 Htimer2].
        split.
        {
          simpl.
          right.
          apply in_or_app.
          right.
          exact Hout2.
        }
        {
          simpl.
          right.
          apply in_or_app.
          right.
          exact Htimer2.
        }
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_schedule_window_prefix_open_timer
      (now : LocalTime) (me : Validator)
      (first low high : nat)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : @CadenceRoutingState
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert) :
    In high (acs_conductor_window_slots conductor_config first) ->
    first <= low ->
    low <= high ->
    @cadence_route_conductor_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me now
      (acs_conductor_schedule_window_outputs conductor_config now first)
      conductor acs = routed ->
    exists not_before,
      In
        (COutputConductor
          (AcsCOutputScheduleOpen
            (acs_slot_at conductor_config low) not_before))
        (cr_outputs routed) /\
      In
        (ScheduleTimerAt not_before
          (CTimerOpenSlot (acs_slot_at conductor_config low)))
        (cr_timer_commands routed).
  Proof.
    intros Hhigh Hfirst Hle Hroute.
    destruct
      (@acs_conductor_schedule_window_outputs_prefix_closed
         Validator conductor_config now first low high
         Hhigh Hfirst Hle)
      as [not_before Hin_low].
    exists not_before.
    eapply cadence_route_conductor_outputs_contains_schedule_open.
    {
      exact Hroute.
    }
    {
      exact Hin_low.
    }
  Qed.

  Lemma cadence_feed_acs_decisions_schedule_output_timer
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor : AcsConductorStateT)
      (outputs : list CadenceOutputT)
      (conductor' : AcsConductorStateT)
      (timer_commands : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    @cadence_feed_acs_decisions
      Validator Payload Root Sig conductor_config now acs_outputs conductor =
      (outputs, conductor', timer_commands) ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timer_commands.
  Proof.
    revert conductor outputs conductor' timer_commands.
    induction acs_outputs as [| acs_output rest IH];
      intros conductor outputs conductor' timer_commands Hfeed Hout.
    {
      cbn [cadence_feed_acs_decisions] in Hfeed.
      inversion Hfeed; subst; clear Hfeed.
      simpl in Hout.
      contradiction.
    }
    destruct acs_output as [window pairs].
    cbn [cadence_feed_acs_decisions] in Hfeed.
    destruct
      (acs_conductor_handle_input
         conductor_config (AcsCInputAcsDecided window pairs now) conductor)
      as [conductor_outputs conductor_after] eqn:Hconductor.
    destruct
      (@cadence_route_conductor_schedule_outputs
         Validator Payload Root Sig conductor_outputs)
      as [scheduled_outputs scheduled_timers] eqn:Hschedule.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config now rest
         conductor_after)
      as [[rest_outputs rest_conductor] rest_timers] eqn:Hrest.
    inversion Hfeed; subst; clear Hfeed.
    simpl in Hout.
      destruct Hout as [Hout | Hout].
      {
        discriminate Hout.
      }
    apply in_app_iff in Hout.
    destruct Hout as [Hout | Hout].
    {
      apply in_or_app.
      left.
      eapply cadence_route_conductor_schedule_outputs_output_timer.
      {
        exact Hschedule.
      }
      {
        exact Hout.
      }
    }
    {
      apply in_or_app.
      right.
      eapply IH.
      {
        exact Hrest.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma cadence_route_schedule_open_timer_input_source
      (out : AcsConductorOutputT)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    @cadence_route_schedule_open
      Validator Payload Root Sig out =
      (outputs, timer_commands) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timer_commands ->
    out = AcsCOutputScheduleOpen s not_before.
  Proof.
    intros Hroute Hin.
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_slot];
      simpl in Hroute;
      inversion Hroute; subst; clear Hroute.
    {
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin.
        reflexivity.
      }
      {
        contradiction.
      }
    }
    {
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma cadence_route_conductor_schedule_outputs_open_timer_input_source
      (conductor_outputs : list AcsConductorOutputT)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    @cadence_route_conductor_schedule_outputs
      Validator Payload Root Sig conductor_outputs =
      (outputs, timer_commands) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timer_commands ->
    In (AcsCOutputScheduleOpen s not_before) conductor_outputs.
  Proof.
    revert outputs timer_commands.
    induction conductor_outputs as [| out rest IH];
      intros outputs timer_commands Hroute Hin.
    {
      simpl in Hroute.
      inversion Hroute; subst; clear Hroute.
      simpl in Hin.
      contradiction.
    }
    simpl in Hroute.
    destruct
      (@cadence_route_schedule_open
         Validator Payload Root Sig out)
      as [outputs1 timers1] eqn:Hout.
    destruct
      (@cadence_route_conductor_schedule_outputs
         Validator Payload Root Sig rest)
      as [outputs2 timers2] eqn:Hrest.
    inversion Hroute; subst; clear Hroute.
    simpl in Hin.
    apply in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      left.
      eapply cadence_route_schedule_open_timer_input_source.
      {
        exact Hout.
      }
      {
        exact Hin.
      }
    }
    {
      right.
      eapply (IH outputs2 timers2).
      {
        reflexivity.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_route_conductor_schedule_outputs_open_timer_canonical
      (conductor_outputs : list AcsConductorOutputT)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    (forall s0 not_before0,
      In (AcsCOutputScheduleOpen s0 not_before0) conductor_outputs ->
      slot_in_schedule (acs_slot_at conductor_config) s0) ->
    @cadence_route_conductor_schedule_outputs
      Validator Payload Root Sig conductor_outputs =
      (outputs, timer_commands) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timer_commands ->
    slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    intros Hcanonical Hroute Hin.
    apply (Hcanonical s not_before).
    eapply cadence_route_conductor_schedule_outputs_open_timer_input_source.
    {
      exact Hroute.
    }
    {
      exact Hin.
    }
  Qed.

  Local Transparent cadence_feed_acs_decisions.

  Lemma acs_conductor_member_app_singleton
      (slot_no : nat) (slots : list nat) :
    acs_conductor_member slot_no (slots ++ [slot_no]) = true.
  Proof.
    induction slots as [| slot rest IH]; simpl.
    {
      case_bool_decide.
      {
        reflexivity.
      }
      {
        contradiction.
      }
    }
    {
      case_bool_decide.
      {
        reflexivity.
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma acs_conductor_member_add_slot_same
      (slot_no : nat) (slots : list nat) :
    acs_conductor_member
      slot_no (acs_conductor_add_slot slot_no slots) = true.
  Proof.
    unfold acs_conductor_add_slot.
    destruct (acs_conductor_member slot_no slots) eqn:Hmember.
    {
      exact Hmember.
    }
    {
      apply acs_conductor_member_app_singleton.
    }
  Qed.

  Lemma acs_conductor_member_app_preserved
      (slot_no : nat) (slots suffix : list nat) :
    acs_conductor_member slot_no slots = true ->
    acs_conductor_member slot_no (slots ++ suffix) = true.
  Proof.
    revert suffix.
    induction slots as [| slot rest IH]; intros suffix Hmember;
      simpl in *.
    {
      discriminate.
    }
    {
      case_bool_decide.
      {
        reflexivity.
      }
      {
        simpl in *.
        apply IH.
        exact Hmember.
      }
    }
  Qed.

  Lemma acs_conductor_member_add_slot_preserved
      (slot_no added_slot : nat) (slots : list nat) :
    acs_conductor_member slot_no slots = true ->
    acs_conductor_member
      slot_no (acs_conductor_add_slot added_slot slots) = true.
  Proof.
    intros Hmember.
    unfold acs_conductor_add_slot.
    destruct (acs_conductor_member added_slot slots).
    {
      exact Hmember.
    }
    {
      apply acs_conductor_member_app_preserved.
      exact Hmember.
    }
  Qed.

  Lemma acs_conductor_member_add_slots_preserved
      (slot_no : nat) (added_slots slots : list nat) :
    acs_conductor_member slot_no slots = true ->
    acs_conductor_member
      slot_no (acs_conductor_add_slots added_slots slots) = true.
  Proof.
    revert slots.
    induction added_slots as [| added_slot rest IH];
      intros slots Hmember.
    {
      exact Hmember.
    }
    {
      simpl.
      apply IH.
      apply acs_conductor_member_add_slot_preserved.
      exact Hmember.
    }
  Qed.

  Lemma acs_conductor_maybe_propose_completed_member_preserved
      (cfg : AcsConductorConfigT)
      (now : LocalTime)
      (st : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (st' : AcsConductorStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no (acs_completed_slots st) = true ->
    acs_conductor_maybe_propose cfg now st = (outputs, st') ->
    acs_conductor_member slot_no (acs_completed_slots st') = true.
  Proof.
    intros Hcompleted Hhandle.
    unfold acs_conductor_maybe_propose in Hhandle.
    destruct
      (acs_conductor_ready cfg st &&
       negb
         (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st))).
    {
      inversion Hhandle; subst; clear Hhandle.
      simpl.
      exact Hcompleted.
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      exact Hcompleted.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_decided_window_completed_member_preserved
      (cfg : AcsConductorConfigT)
      (now : LocalTime)
      (window : nat)
      (pairs : list (Validator * nat))
      (st : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (st' : AcsConductorStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no (acs_completed_slots st) = true ->
    acs_conductor_maybe_enter_decided_window cfg now window pairs st =
      (outputs, st') ->
    acs_conductor_member slot_no (acs_completed_slots st') = true.
  Proof.
    intros Hcompleted Hhandle.
    unfold acs_conductor_maybe_enter_decided_window in Hhandle.
    destruct
      (bool_decide (window = S (acs_current_window st)) &&
       acs_conductor_ready cfg st).
    {
      unfold acs_conductor_enter_window in Hhandle.
      inversion Hhandle; subst; clear Hhandle.
      simpl.
      exact Hcompleted.
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      exact Hcompleted.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_pending_completed_member_preserved
      (cfg : AcsConductorConfigT)
      (now : LocalTime)
      (st : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (st' : AcsConductorStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no (acs_completed_slots st) = true ->
    acs_conductor_maybe_enter_pending cfg now st = (outputs, st') ->
    acs_conductor_member slot_no (acs_completed_slots st') = true.
  Proof.
    intros Hcompleted Hhandle.
    unfold acs_conductor_maybe_enter_pending in Hhandle.
    destruct
      (acs_conductor_lookup_decision
         (S (acs_current_window st)) (acs_pending_decisions st))
      as [pairs |].
    {
      eapply
        acs_conductor_maybe_enter_decided_window_completed_member_preserved.
      {
        exact Hcompleted.
      }
      {
        exact Hhandle.
      }
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      exact Hcompleted.
    }
  Qed.

  Lemma acs_conductor_after_decision_completed_member_preserved
      (cfg : AcsConductorConfigT)
      (window : nat)
      (pairs : list (Validator * nat))
      (now : LocalTime)
      (st : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (st' : AcsConductorStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no (acs_completed_slots st) = true ->
    acs_conductor_after_decision cfg window pairs now st =
      (outputs, st') ->
    acs_conductor_member slot_no (acs_completed_slots st') = true.
  Proof.
    intros Hcompleted Hhandle.
    unfold acs_conductor_after_decision in Hhandle.
    set
      (recorded :=
        {|
          acs_current_window := acs_current_window st;
          acs_scheduled_slots := acs_scheduled_slots st;
          acs_completed_slots := acs_completed_slots st;
          acs_last_slots := acs_last_slots st;
          acs_proposed_windows := acs_proposed_windows st;
          acs_pending_decisions :=
            (window, pairs) :: acs_pending_decisions st;
        |})
      in Hhandle.
    eapply
      (@acs_conductor_maybe_enter_decided_window_completed_member_preserved
         cfg now window pairs recorded outputs st' slot_no).
    {
      subst recorded.
      simpl.
      exact Hcompleted.
    }
    {
      exact Hhandle.
    }
  Qed.

  Lemma cadence_feed_acs_decisions_completed_member_preserved
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor : AcsConductorStateT)
      (outputs : list CadenceOutputT)
      (conductor' : AcsConductorStateT)
      (timer_commands : list (timer_command CadenceTimerT))
      (slot_no : nat) :
    acs_conductor_member slot_no
      (acs_completed_slots conductor) = true ->
    @cadence_feed_acs_decisions
      Validator Payload Root Sig conductor_config now acs_outputs conductor =
      (outputs, conductor', timer_commands) ->
    acs_conductor_member slot_no
      (acs_completed_slots conductor') = true.
  Proof.
    revert conductor outputs conductor' timer_commands.
    induction acs_outputs as [| acs_output rest IH];
      intros conductor outputs conductor' timer_commands
        Hcompleted Hfeed.
    {
      simpl in Hfeed.
      inversion Hfeed; subst; clear Hfeed.
      exact Hcompleted.
    }
    {
      destruct acs_output as [window pairs].
      simpl in Hfeed.
      destruct
        (acs_conductor_after_decision
           conductor_config window pairs now conductor)
        as [conductor_outputs conductor_after_decision]
        eqn:Hdecision.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig conductor_outputs)
        as [scheduled_outputs scheduled_timers].
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now rest
           conductor_after_decision)
        as [[rest_outputs conductor_after_rest] rest_timers]
        eqn:Hrest.
      inversion Hfeed; subst; clear Hfeed.
      eapply IH.
      {
        eapply acs_conductor_after_decision_completed_member_preserved.
        {
          exact Hcompleted.
        }
        {
          exact Hdecision.
        }
      }
      {
        exact Hrest.
      }
    }
  Qed.

  Lemma acs_conductor_maybe_propose_scheduled_member_preserved
      (cfg : AcsConductorConfigT)
      (now : LocalTime)
      (st : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (st' : AcsConductorStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no (acs_scheduled_slots st) = true ->
    acs_conductor_maybe_propose cfg now st = (outputs, st') ->
    acs_conductor_member slot_no (acs_scheduled_slots st') = true.
  Proof.
    intros Hscheduled Hhandle.
    unfold acs_conductor_maybe_propose in Hhandle.
    destruct
      (acs_conductor_ready cfg st &&
       negb
         (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st))).
    {
      inversion Hhandle; subst; clear Hhandle.
      exact Hscheduled.
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      exact Hscheduled.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_decided_window_scheduled_member_preserved
      (cfg : AcsConductorConfigT)
      (now : LocalTime)
      (window : nat)
      (pairs : list (Validator * nat))
      (st : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (st' : AcsConductorStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no (acs_scheduled_slots st) = true ->
    acs_conductor_maybe_enter_decided_window cfg now window pairs st =
      (outputs, st') ->
    acs_conductor_member slot_no (acs_scheduled_slots st') = true.
  Proof.
    intros Hscheduled Hhandle.
    unfold acs_conductor_maybe_enter_decided_window in Hhandle.
    destruct
      (bool_decide (window = S (acs_current_window st)) &&
       acs_conductor_ready cfg st).
    {
      unfold acs_conductor_enter_window in Hhandle.
      inversion Hhandle; subst; clear Hhandle.
      simpl.
      apply acs_conductor_member_add_slots_preserved.
      exact Hscheduled.
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      exact Hscheduled.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_pending_scheduled_member_preserved
      (cfg : AcsConductorConfigT)
      (now : LocalTime)
      (st : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (st' : AcsConductorStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no (acs_scheduled_slots st) = true ->
    acs_conductor_maybe_enter_pending cfg now st = (outputs, st') ->
    acs_conductor_member slot_no (acs_scheduled_slots st') = true.
  Proof.
    intros Hscheduled Hhandle.
    unfold acs_conductor_maybe_enter_pending in Hhandle.
    destruct
      (acs_conductor_lookup_decision
         (S (acs_current_window st)) (acs_pending_decisions st))
      as [pairs |].
    {
      eapply
        acs_conductor_maybe_enter_decided_window_scheduled_member_preserved.
      {
        exact Hscheduled.
      }
      {
        exact Hhandle.
      }
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      exact Hscheduled.
    }
  Qed.

  Lemma acs_conductor_after_completion_scheduled_member_preserved
      (cfg : AcsConductorConfigT)
      (slot_completed : nat)
      (now : LocalTime)
      (st : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (st' : AcsConductorStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no (acs_scheduled_slots st) = true ->
    acs_conductor_after_completion cfg slot_completed now st =
      (outputs, st') ->
    acs_conductor_member slot_no (acs_scheduled_slots st') = true.
  Proof.
    intros Hscheduled Hhandle.
    unfold acs_conductor_after_completion in Hhandle.
    set
      (marked :=
        {|
          acs_current_window := acs_current_window st;
          acs_scheduled_slots := acs_scheduled_slots st;
          acs_completed_slots :=
            acs_conductor_add_slot
              slot_completed (acs_completed_slots st);
          acs_last_slots := acs_last_slots st;
          acs_proposed_windows := acs_proposed_windows st;
          acs_pending_decisions := acs_pending_decisions st;
        |})
      in *.
    destruct (acs_conductor_maybe_propose cfg now marked)
      as [proposal_outputs proposed] eqn:Hpropose.
    destruct (acs_conductor_maybe_enter_pending cfg now proposed)
      as [entry_outputs entered] eqn:Henter.
    inversion Hhandle; subst; clear Hhandle.
    eapply acs_conductor_maybe_enter_pending_scheduled_member_preserved.
    {
      eapply
        (@acs_conductor_maybe_propose_scheduled_member_preserved
           cfg now marked proposal_outputs proposed slot_no).
      {
        subst marked.
        exact Hscheduled.
      }
      {
        exact Hpropose.
      }
    }
    {
      exact Henter.
    }
  Qed.

  Lemma acs_conductor_after_decision_scheduled_member_preserved
      (cfg : AcsConductorConfigT)
      (window : nat)
      (pairs : list (Validator * nat))
      (now : LocalTime)
      (st : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (st' : AcsConductorStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no (acs_scheduled_slots st) = true ->
    acs_conductor_after_decision cfg window pairs now st =
      (outputs, st') ->
    acs_conductor_member slot_no (acs_scheduled_slots st') = true.
  Proof.
    intros Hscheduled Hhandle.
    unfold acs_conductor_after_decision in Hhandle.
    set
      (recorded :=
        {|
          acs_current_window := acs_current_window st;
          acs_scheduled_slots := acs_scheduled_slots st;
          acs_completed_slots := acs_completed_slots st;
          acs_last_slots := acs_last_slots st;
          acs_proposed_windows := acs_proposed_windows st;
          acs_pending_decisions :=
            (window, pairs) :: acs_pending_decisions st;
        |})
      in Hhandle.
    eapply
      (@acs_conductor_maybe_enter_decided_window_scheduled_member_preserved
         cfg now window pairs recorded outputs st' slot_no).
    {
      subst recorded.
      exact Hscheduled.
    }
    {
      exact Hhandle.
    }
  Qed.

  Lemma cadence_feed_acs_decisions_scheduled_member_preserved
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor : AcsConductorStateT)
      (outputs : list CadenceOutputT)
      (conductor' : AcsConductorStateT)
      (timer_commands : list (timer_command CadenceTimerT))
      (slot_no : nat) :
    acs_conductor_member slot_no
      (acs_scheduled_slots conductor) = true ->
    @cadence_feed_acs_decisions
      Validator Payload Root Sig conductor_config now acs_outputs conductor =
      (outputs, conductor', timer_commands) ->
    acs_conductor_member slot_no
      (acs_scheduled_slots conductor') = true.
  Proof.
    revert conductor outputs conductor' timer_commands.
    induction acs_outputs as [| acs_output rest IH];
      intros conductor outputs conductor' timer_commands
        Hscheduled Hfeed.
    {
      simpl in Hfeed.
      inversion Hfeed; subst; clear Hfeed.
      exact Hscheduled.
    }
    {
      destruct acs_output as [window pairs].
      simpl in Hfeed.
      destruct
        (acs_conductor_after_decision
           conductor_config window pairs now conductor)
        as [conductor_outputs conductor_after_decision]
        eqn:Hdecision.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig conductor_outputs)
        as [scheduled_outputs scheduled_timers].
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now rest
           conductor_after_decision)
        as [[rest_outputs conductor_after_rest] rest_timers]
        eqn:Hrest.
      inversion Hfeed; subst; clear Hfeed.
      eapply IH.
      {
        eapply acs_conductor_after_decision_scheduled_member_preserved.
        {
          exact Hscheduled.
        }
        {
          exact Hdecision.
        }
      }
      {
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_feed_acs_decisions_open_timer_source
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor : AcsConductorStateT)
      (outputs : list CadenceOutputT)
      (conductor' : AcsConductorStateT)
      (timer_commands : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    @cadence_feed_acs_decisions
      Validator Payload Root Sig conductor_config now acs_outputs conductor =
      (outputs, conductor', timer_commands) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timer_commands ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs.
  Proof.
    revert conductor outputs conductor' timer_commands.
    induction acs_outputs as [| acs_output rest IH];
      intros conductor outputs conductor' timer_commands Hfeed Hin.
    {
      simpl in Hfeed.
      inversion Hfeed; subst; clear Hfeed.
      simpl in Hin.
      contradiction.
    }
    destruct acs_output as [window pairs].
    simpl in Hfeed.
    destruct
      (acs_conductor_after_decision
         conductor_config window pairs now conductor)
      as [conductor_outputs conductor_after_decision] eqn:Hconductor.
    destruct
      (@cadence_route_conductor_schedule_outputs
         Validator Payload Root Sig conductor_outputs)
      as [scheduled_outputs scheduled_timers] eqn:Hschedules.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config now rest
         conductor_after_decision)
      as [[rest_outputs conductor_after_rest] rest_timers] eqn:Hrest.
    assert
      (Houtputs :
        outputs =
        COutputAcs (CAcsOutputDecided window pairs) ::
        scheduled_outputs ++ rest_outputs).
    {
      inversion Hfeed.
      reflexivity.
    }
    assert
      (Htimers : timer_commands = scheduled_timers ++ rest_timers).
    {
      inversion Hfeed.
      reflexivity.
    }
    rewrite Houtputs.
    rewrite Htimers in Hin.
    clear Hfeed Houtputs Htimers.
    apply in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      simpl.
      right.
      apply in_app_iff.
      left.
      eapply cadence_route_conductor_schedule_outputs_open_timer_source.
      {
        exact Hschedules.
      }
      {
        exact Hin.
      }
    }
    {
      simpl.
      right.
      apply in_app_iff.
      right.
      eapply IH.
      {
        exact Hrest.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Definition cadence_acs_outputs_positive_first_slots
      (acs_outputs : list (@CadenceAcsOutput Validator)) : Prop :=
    forall window pairs,
      In (CAcsOutputDecided window pairs) acs_outputs ->
      0 < acs_conductor_decision_first_slot conductor_config pairs.

  Lemma cadence_acs_outputs_positive_first_slots_tail
      (window : nat) (pairs : list (Validator * nat))
      (rest : list (@CadenceAcsOutput Validator)) :
    cadence_acs_outputs_positive_first_slots
      (CAcsOutputDecided window pairs :: rest) ->
    cadence_acs_outputs_positive_first_slots rest.
  Proof.
    intros Hpositive rest_window rest_pairs Hin.
    apply (Hpositive rest_window rest_pairs).
    right.
    exact Hin.
  Qed.

  Definition cadence_acs_pairs_positive
      (pairs : list (Validator * nat)) : Prop :=
    forall pair,
      In pair pairs ->
      0 < snd pair.

  Definition cadence_acs_median_preserves_positive : Prop :=
    forall pairs,
      cadence_acs_pairs_positive pairs ->
      cadence_quorum_size validators <= length pairs ->
      0 < acs_conductor_decision_first_slot conductor_config pairs.

  Definition cadence_acs_observations_positive
      (observations : list (@CadenceAcsObservation Validator)) : Prop :=
    forall obs,
      In obs observations ->
      0 < cao_first_slot obs.

  Definition cadence_acs_instance_positive
      (instance : @CadenceAcsInstanceState Validator) : Prop :=
    match cais_own_estimate instance with
    | Some first_slot => 0 < first_slot
    | None => True
    end /\
    cadence_acs_observations_positive (cais_echoes instance) /\
    cadence_acs_observations_positive (cais_readies instance) /\
    cadence_acs_pairs_positive (cais_delivered instance).

  Definition cadence_acs_state_positive
      (st : @CadenceAcsState Validator) : Prop :=
    forall window instance,
      In (window, instance) (cas_instances st) ->
      cadence_acs_instance_positive instance.

  Lemma cadence_acs_empty_instance_positive :
    cadence_acs_instance_positive
      (@cadence_acs_empty_instance Validator).
  Proof.
    unfold cadence_acs_instance_positive.
    simpl.
    repeat split;
      intros item Hin;
      contradiction.
  Qed.

  Lemma cadence_acs_lookup_instance_positive
      (window : nat)
      (instances : list (nat * @CadenceAcsInstanceState Validator)) :
    (forall window0 instance,
      In (window0, instance) instances ->
      cadence_acs_instance_positive instance) ->
    cadence_acs_instance_positive
      (cadence_acs_lookup_instance window instances).
  Proof.
    induction instances as [| [head_window head_instance] rest IH];
      intros Hpositive.
    {
      simpl.
      apply cadence_acs_empty_instance_positive.
    }
    {
      simpl.
      case_bool_decide.
      {
        apply Hpositive with (window0 := head_window).
        left.
        reflexivity.
      }
      {
        apply IH.
        intros window0 instance Hin.
        apply Hpositive with (window0 := window0).
        right.
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_acs_record_observation_positive
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (observations : list (@CadenceAcsObservation Validator)) :
    0 < first_slot ->
    cadence_acs_observations_positive observations ->
    cadence_acs_observations_positive
      (cadence_acs_record_observation
         origin first_slot sender observations).
  Proof.
    intros Hfirst Hpositive obs Hin.
    unfold cadence_acs_record_observation in Hin.
    destruct
      (cadence_acs_observation_seen
         origin first_slot sender observations).
    {
      exact (Hpositive obs Hin).
    }
    {
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        subst obs.
        exact Hfirst.
      }
      {
        exact (Hpositive obs Hin).
      }
    }
  Qed.

  Lemma cadence_acs_mark_proposed_positive
      (first_slot : nat)
      (instance : @CadenceAcsInstanceState Validator) :
    0 < first_slot ->
    cadence_acs_instance_positive instance ->
    cadence_acs_instance_positive
      (cadence_acs_mark_proposed first_slot instance).
  Proof.
    intros Hfirst Hpositive.
    unfold cadence_acs_instance_positive in *.
    simpl.
    destruct Hpositive as [_ [Hechoes [Hreadies Hdelivered]]].
    repeat split; assumption.
  Qed.

  Lemma cadence_acs_mark_echo_sent_positive
      (origin : Validator)
      (instance : @CadenceAcsInstanceState Validator) :
    cadence_acs_instance_positive instance ->
    cadence_acs_instance_positive
      (cadence_acs_mark_echo_sent origin instance).
  Proof.
    intros Hpositive.
    unfold cadence_acs_mark_echo_sent.
    destruct (cadence_acs_member_validator origin (cais_sent_echoes instance));
      exact Hpositive.
  Qed.

  Lemma cadence_acs_record_echo_positive
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (instance : @CadenceAcsInstanceState Validator) :
    0 < first_slot ->
    cadence_acs_instance_positive instance ->
    cadence_acs_instance_positive
      (cadence_acs_record_echo origin first_slot sender instance).
  Proof.
    intros Hfirst Hpositive.
    unfold cadence_acs_instance_positive in *.
    simpl.
    destruct Hpositive as [Hestimate [Hechoes [Hreadies Hdelivered]]].
    repeat split; try assumption.
    eapply cadence_acs_record_observation_positive;
      eauto.
  Qed.

  Lemma cadence_acs_mark_ready_sent_positive
      (origin : Validator)
      (instance : @CadenceAcsInstanceState Validator) :
    cadence_acs_instance_positive instance ->
    cadence_acs_instance_positive
      (cadence_acs_mark_ready_sent origin instance).
  Proof.
    intros Hpositive.
    exact Hpositive.
  Qed.

  Lemma cadence_acs_record_ready_positive
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (instance : @CadenceAcsInstanceState Validator) :
    0 < first_slot ->
    cadence_acs_instance_positive instance ->
    cadence_acs_instance_positive
      (cadence_acs_record_ready origin first_slot sender instance).
  Proof.
    intros Hfirst Hpositive.
    unfold cadence_acs_instance_positive in *.
    simpl.
    destruct Hpositive as [Hestimate [Hechoes [Hreadies Hdelivered]]].
    repeat split; try assumption.
    eapply cadence_acs_record_observation_positive;
      eauto.
  Qed.

  Lemma cadence_acs_mark_delivered_positive
      (origin : Validator) (first_slot : nat)
      (instance : @CadenceAcsInstanceState Validator) :
    0 < first_slot ->
    cadence_acs_instance_positive instance ->
    cadence_acs_instance_positive
      (cadence_acs_mark_delivered origin first_slot instance).
  Proof.
    intros Hfirst Hpositive.
    unfold cadence_acs_mark_delivered.
    destruct (cadence_acs_delivered_origin origin (cais_delivered instance)).
    {
      exact Hpositive.
    }
    {
      unfold cadence_acs_instance_positive in *.
      simpl.
      destruct Hpositive as [Hestimate [Hechoes [Hreadies Hdelivered]]].
      repeat split; try assumption.
      intros pair Hin.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        subst pair.
        simpl.
        exact Hfirst.
      }
      {
        exact (Hdelivered pair Hin).
      }
    }
  Qed.

  Lemma cadence_acs_send_ready_positive
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : @CadenceAcsInstanceState Validator)
      (sent : list (Validator * @CadenceAcsMessage Validator)) :
    0 < first_slot ->
    cadence_acs_instance_positive instance ->
    cadence_acs_send_ready validators me window origin first_slot instance =
      (instance', sent) ->
    cadence_acs_instance_positive instance'.
  Proof.
    intros Hfirst Hpositive Hsend.
    unfold cadence_acs_send_ready in Hsend.
    destruct
      (cadence_acs_member_validator origin (cais_sent_readies instance)).
    {
      inversion Hsend; subst; clear Hsend.
      exact Hpositive.
    }
    {
      inversion Hsend; subst; clear Hsend.
      apply cadence_acs_record_ready_positive.
      {
        exact Hfirst.
      }
      {
        apply cadence_acs_mark_ready_sent_positive.
        exact Hpositive.
      }
    }
  Qed.

  Lemma cadence_acs_apply_thresholds_positive
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat)
      (instance instance' : @CadenceAcsInstanceState Validator)
      (sent : list (Validator * @CadenceAcsMessage Validator)) :
    0 < first_slot ->
    cadence_acs_instance_positive instance ->
    cadence_acs_apply_thresholds
      validators me window origin first_slot instance =
      (instance', sent) ->
    cadence_acs_instance_positive instance'.
  Proof.
    intros Hfirst Hpositive Happly.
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
      pose proof
        (cadence_acs_send_ready_positive
           me window origin
           (first_slot:=first_slot) (instance:=instance)
           (instance':=instance1) (sent:=sent1)
           Hfirst Hpositive Hsend_echo) as Hpositive1.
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
        pose proof
          (cadence_acs_send_ready_positive
             me window origin
             (first_slot:=first_slot) (instance:=instance1)
             (instance':=instance2) (sent:=sent2)
             Hfirst Hpositive1 Hsend_ready) as Hpositive2.
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance2))).
        {
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_positive;
            assumption.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hpositive2.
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
          apply cadence_acs_mark_delivered_positive;
            assumption.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hpositive1.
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
        pose proof
          (cadence_acs_send_ready_positive
             me window origin
             (first_slot:=first_slot) (instance:=instance)
             (instance':=instance1) (sent:=sent1)
             Hfirst Hpositive Hsend_ready) as Hpositive1.
        destruct
          (bool_decide
             (cadence_quorum_size validators <=
              cadence_acs_observation_count
                origin first_slot (cais_readies instance1))).
        {
          inversion Happly; subst; clear Happly.
          apply cadence_acs_mark_delivered_positive;
            assumption.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hpositive1.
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
          apply cadence_acs_mark_delivered_positive;
            assumption.
        }
        {
          inversion Happly; subst; clear Happly.
          exact Hpositive.
        }
      }
    }
  Qed.

  Lemma cadence_acs_mark_decided_positive
      (instance : @CadenceAcsInstanceState Validator) :
    cadence_acs_instance_positive instance ->
    cadence_acs_instance_positive (cadence_acs_mark_decided instance).
  Proof.
    intros Hpositive.
    exact Hpositive.
  Qed.

  Lemma cadence_acs_maybe_decide_instance_positive
      (window : nat)
      (instance instance' : @CadenceAcsInstanceState Validator)
      (outputs : list (@CadenceAcsOutput Validator)) :
    cadence_acs_instance_positive instance ->
    cadence_acs_maybe_decide validators window instance =
      (outputs, instance') ->
    cadence_acs_instance_positive instance'.
  Proof.
    intros Hpositive Hdecide.
    unfold cadence_acs_maybe_decide in Hdecide.
    destruct
      (bool_decide
         (cais_decided instance = false /\
          cadence_quorum_size validators <=
          length (cais_delivered instance))).
    {
      inversion Hdecide; subst; clear Hdecide.
      apply cadence_acs_mark_decided_positive.
      exact Hpositive.
    }
    {
      inversion Hdecide; subst; clear Hdecide.
      exact Hpositive.
    }
  Qed.

  Lemma cadence_acs_put_instance_state_positive
      (window : nat)
      (instance : @CadenceAcsInstanceState Validator)
      (st : @CadenceAcsState Validator) :
    cadence_acs_instance_positive instance ->
    cadence_acs_state_positive st ->
    cadence_acs_state_positive
      (cadence_acs_put_instance window instance st).
  Proof.
    intros Hinstance Hstate window0 instance0 Hin.
    simpl in Hin.
    destruct Hin as [Hin | Hin].
    {
      inversion Hin; subst; clear Hin.
      exact Hinstance.
    }
    {
      exact (Hstate window0 instance0 Hin).
    }
  Qed.

  Lemma cadence_acs_handle_input_state_positive
      (me : Validator)
      (inp : CadenceAcsInput)
      (st st' : @CadenceAcsState Validator)
      (outputs : list (@CadenceAcsOutput Validator))
      (sent : list (Validator * @CadenceAcsMessage Validator)) :
    cadence_acs_state_positive st ->
    cadence_acs_handle_input validators me inp st =
      (outputs, st', sent) ->
    cadence_acs_state_positive st'.
  Proof.
    intros Hstate Hhandle.
    destruct inp as [window first_slot].
    cbn [cadence_acs_handle_input] in Hhandle.
    destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
    2: {
      inversion Hhandle; subst; clear Hhandle.
      exact Hstate.
    }
    unfold cadence_acs_valid_first_slot in Hvalid.
    apply bool_decide_eq_true_1 in Hvalid.
    destruct
      (cais_own_estimate
         (cadence_acs_lookup_instance window (cas_instances st)))
      as [existing |] eqn:Hestimate.
    {
      inversion Hhandle; subst; clear Hhandle.
      exact Hstate.
    }
    destruct
      (cadence_acs_apply_thresholds
         validators me window me first_slot
         (cadence_acs_record_echo me first_slot me
            (cadence_acs_mark_echo_sent me
               (cadence_acs_mark_proposed first_slot
                  (cadence_acs_lookup_instance window (cas_instances st))))))
      as [instance' threshold_sent] eqn:Hthresholds.
    inversion Hhandle; subst; clear Hhandle.
    apply cadence_acs_put_instance_state_positive.
    {
      eapply cadence_acs_apply_thresholds_positive.
      {
        exact Hvalid.
      }
      {
        apply cadence_acs_record_echo_positive.
        {
          exact Hvalid.
        }
        apply cadence_acs_mark_echo_sent_positive.
        apply cadence_acs_mark_proposed_positive.
        {
          exact Hvalid.
        }
        apply cadence_acs_lookup_instance_positive.
        exact Hstate.
      }
      {
        exact Hthresholds.
      }
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_acs_handle_message_state_positive
      (me src : Validator)
      (msg : @CadenceAcsMessage Validator)
      (st st' : @CadenceAcsState Validator)
      (outputs : list (@CadenceAcsOutput Validator))
      (sent : list (Validator * @CadenceAcsMessage Validator)) :
    cadence_acs_state_positive st ->
    cadence_acs_handle_message validators me src msg st =
      (outputs, st', sent) ->
    cadence_acs_state_positive st'.
  Proof.
    intros Hstate Hhandle.
    destruct msg as [window sender first_slot
                    | window origin first_slot echo_sender
                    | window origin first_slot ready_sender];
      cbn [cadence_acs_handle_message] in Hhandle.
    {
      destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      unfold cadence_acs_valid_first_slot in Hvalid.
      apply bool_decide_eq_true_1 in Hvalid.
      destruct (bool_decide (src = sender)).
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      destruct
        (cadence_acs_member_validator
           sender
           (cais_sent_echoes
              (cadence_acs_lookup_instance window (cas_instances st)))).
      {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      destruct
        (cadence_acs_apply_thresholds
           validators me window sender first_slot
           (cadence_acs_record_echo sender first_slot me
              (cadence_acs_mark_echo_sent sender
                 (cadence_acs_lookup_instance window (cas_instances st)))))
        as [instance' threshold_sent] eqn:Hthresholds.
      inversion Hhandle; subst; clear Hhandle.
      apply cadence_acs_put_instance_state_positive.
      {
        eapply cadence_acs_apply_thresholds_positive.
        {
          exact Hvalid.
        }
        {
          apply cadence_acs_record_echo_positive.
          {
            exact Hvalid.
          }
          apply cadence_acs_mark_echo_sent_positive.
          apply cadence_acs_lookup_instance_positive.
          exact Hstate.
        }
        {
          exact Hthresholds.
        }
      }
      {
        exact Hstate.
      }
    }
    {
      destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      unfold cadence_acs_valid_first_slot in Hvalid.
      apply bool_decide_eq_true_1 in Hvalid.
      destruct (bool_decide (src = echo_sender)).
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      destruct
        (cadence_acs_apply_thresholds
           validators me window origin first_slot
           (cadence_acs_record_echo origin first_slot echo_sender
              (cadence_acs_lookup_instance window (cas_instances st))))
        as [instance' threshold_sent] eqn:Hthresholds.
      inversion Hhandle; subst; clear Hhandle.
      apply cadence_acs_put_instance_state_positive.
      {
        eapply cadence_acs_apply_thresholds_positive.
        {
          exact Hvalid.
        }
        {
          apply cadence_acs_record_echo_positive.
          {
            exact Hvalid.
          }
          apply cadence_acs_lookup_instance_positive.
          exact Hstate.
        }
        {
          exact Hthresholds.
        }
      }
      {
        exact Hstate.
      }
    }
    {
      destruct (cadence_acs_valid_first_slot first_slot) eqn:Hvalid.
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      unfold cadence_acs_valid_first_slot in Hvalid.
      apply bool_decide_eq_true_1 in Hvalid.
      destruct (bool_decide (src = ready_sender)).
      2: {
        inversion Hhandle; subst; clear Hhandle.
        exact Hstate.
      }
      destruct
        (cadence_acs_apply_thresholds
           validators me window origin first_slot
           (cadence_acs_record_ready origin first_slot ready_sender
              (cadence_acs_lookup_instance window (cas_instances st))))
        as [instance' threshold_sent] eqn:Hthresholds.
      inversion Hhandle; subst; clear Hhandle.
      apply cadence_acs_put_instance_state_positive.
      {
        eapply cadence_acs_apply_thresholds_positive.
        {
          exact Hvalid.
        }
        {
          apply cadence_acs_record_ready_positive.
          {
            exact Hvalid.
          }
          apply cadence_acs_lookup_instance_positive.
          exact Hstate.
        }
        {
          exact Hthresholds.
        }
      }
      {
        exact Hstate.
      }
    }
  Qed.

  Lemma cadence_acs_handle_decide_timer_state_positive
      (window : nat)
      (st st' : @CadenceAcsState Validator)
      (outputs : list (@CadenceAcsOutput Validator)) :
    cadence_acs_state_positive st ->
    cadence_acs_handle_decide_timer validators window st =
      (outputs, st') ->
    cadence_acs_state_positive st'.
  Proof.
    intros Hstate Hhandle.
    unfold cadence_acs_handle_decide_timer in Hhandle.
    destruct
      (cadence_acs_maybe_decide
         validators window
         (cadence_acs_lookup_instance window (cas_instances st)))
      as [outputs0 instance'] eqn:Hdecide.
    inversion Hhandle; subst; clear Hhandle.
    apply cadence_acs_put_instance_state_positive.
    {
      eapply cadence_acs_maybe_decide_instance_positive.
      {
        apply cadence_acs_lookup_instance_positive.
        exact Hstate.
      }
      {
        exact Hdecide.
      }
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_acs_maybe_decide_outputs_positive
      (window : nat)
      (instance : @CadenceAcsInstanceState Validator)
      (outputs : list (@CadenceAcsOutput Validator))
      (instance' : @CadenceAcsInstanceState Validator) :
    cadence_acs_median_preserves_positive ->
    cadence_acs_instance_positive instance ->
    cadence_acs_maybe_decide validators window instance =
      (outputs, instance') ->
    cadence_acs_outputs_positive_first_slots outputs.
  Proof.
    intros Hmedian Hinstance Hdecide.
    unfold cadence_acs_maybe_decide in Hdecide.
    case_bool_decide.
    {
      inversion Hdecide; subst; clear Hdecide.
      intros output_window pairs Hin.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin.
        subst pairs.
        destruct Hinstance as [_ [_ [_ Hdelivered]]].
        eapply Hmedian.
        {
          exact Hdelivered.
        }
        {
          match goal with
          | Hready : _ /\ _ |- _ =>
              destruct Hready as [_ Hlength];
              exact Hlength
          end.
        }
      }
      {
        contradiction.
      }
    }
    {
      inversion Hdecide; subst; clear Hdecide.
      intros output_window pairs Hin.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma cadence_acs_handle_decide_timer_outputs_positive
      (window : nat)
      (st : @CadenceAcsState Validator)
      (outputs : list (@CadenceAcsOutput Validator))
      (st' : @CadenceAcsState Validator) :
    cadence_acs_median_preserves_positive ->
    cadence_acs_state_positive st ->
    cadence_acs_handle_decide_timer validators window st =
      (outputs, st') ->
    cadence_acs_outputs_positive_first_slots outputs.
  Proof.
    intros Hmedian Hstate Hhandler.
    unfold cadence_acs_handle_decide_timer in Hhandler.
    remember
      (cadence_acs_lookup_instance window (cas_instances st))
      as instance eqn:Hlookup.
    assert (Hinstance : cadence_acs_instance_positive instance).
    {
      rewrite Hlookup.
      apply cadence_acs_lookup_instance_positive.
      exact Hstate.
    }
    destruct
      (cadence_acs_maybe_decide validators window instance)
      as [outputs0 instance'] eqn:Hdecide.
    inversion Hhandler; subst; clear Hhandler.
    eapply cadence_acs_maybe_decide_outputs_positive.
    {
      exact Hmedian.
    }
    {
      exact Hinstance.
    }
    {
      exact Hdecide.
    }
  Qed.

  Lemma acs_conductor_after_decision_schedule_open_canonical
      (cfg : AcsConductorConfigT)
      (window : nat)
      (pairs : list (Validator * nat))
      (now : LocalTime)
      (st : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (st' : AcsConductorStateT)
      (s : SlotT)
      (not_before : LocalTime) :
    acs_conductor_config_wf cfg ->
    0 < acs_conductor_decision_first_slot cfg pairs ->
    acs_conductor_after_decision cfg window pairs now st =
      (outputs, st') ->
    In (AcsCOutputScheduleOpen s not_before) outputs ->
    slot_in_schedule (acs_slot_at cfg) s.
  Proof.
    intros Hcfg Hpositive Hhandle Hout.
    unfold acs_conductor_after_decision in Hhandle.
    unfold acs_conductor_maybe_enter_decided_window in Hhandle.
    destruct
      (bool_decide
        (window =
         S
           (acs_current_window
             {|
               acs_current_window := acs_current_window st;
               acs_scheduled_slots := acs_scheduled_slots st;
               acs_completed_slots := acs_completed_slots st;
               acs_last_slots := acs_last_slots st;
               acs_proposed_windows := acs_proposed_windows st;
               acs_pending_decisions :=
                 (window, pairs) :: acs_pending_decisions st;
             |})) &&
       acs_conductor_ready cfg
         {|
           acs_current_window := acs_current_window st;
           acs_scheduled_slots := acs_scheduled_slots st;
           acs_completed_slots := acs_completed_slots st;
           acs_last_slots := acs_last_slots st;
           acs_proposed_windows := acs_proposed_windows st;
           acs_pending_decisions :=
             (window, pairs) :: acs_pending_decisions st;
         |}).
    {
      unfold acs_conductor_enter_window in Hhandle.
      inversion Hhandle.
      subst outputs st'.
      eapply acs_conductor_schedule_window_outputs_canonical.
      {
        exact Hcfg.
      }
      {
        exact Hpositive.
      }
      {
        exact Hout.
      }
    }
    {
      inversion Hhandle.
      subst outputs st'.
      contradiction.
    }
  Qed.

  Lemma cadence_feed_acs_decisions_open_timer_canonical
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor : AcsConductorStateT)
      (outputs : list CadenceOutputT)
      (conductor' : AcsConductorStateT)
      (timer_commands : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    acs_conductor_config_wf conductor_config ->
    acs_conductor_pending_decisions_positive conductor_config conductor ->
    cadence_acs_outputs_positive_first_slots acs_outputs ->
    @cadence_feed_acs_decisions
      Validator Payload Root Sig conductor_config now acs_outputs conductor =
      (outputs, conductor', timer_commands) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timer_commands ->
    slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    revert conductor outputs conductor' timer_commands.
    induction acs_outputs as [| acs_output rest IH];
      intros conductor outputs conductor' timer_commands
        Hcfg Hpending Hpositive Hfeed Hin.
    {
      simpl in Hfeed.
      inversion Hfeed; subst; clear Hfeed.
      simpl in Hin.
      contradiction.
    }
    destruct acs_output as [window pairs].
    simpl in Hfeed.
    destruct
      (acs_conductor_after_decision
         conductor_config window pairs now conductor)
      as [conductor_outputs conductor_after_decision] eqn:Hconductor.
    destruct
      (@cadence_route_conductor_schedule_outputs
         Validator Payload Root Sig conductor_outputs)
      as [scheduled_outputs scheduled_timers] eqn:Hschedules.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config now rest
         conductor_after_decision)
      as [[rest_outputs conductor_after_rest] rest_timers] eqn:Hrest.
    assert
      (Htimers : timer_commands = scheduled_timers ++ rest_timers).
    {
      inversion Hfeed.
      reflexivity.
    }
    rewrite Htimers in Hin.
    clear Hfeed Htimers.
    apply in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      eapply cadence_route_conductor_schedule_outputs_open_timer_canonical.
      {
        intros scheduled_slot scheduled_not_before Hscheduled.
        eapply acs_conductor_after_decision_schedule_open_canonical.
        {
          exact Hcfg.
        }
        {
          apply (Hpositive window pairs).
          left.
          reflexivity.
        }
        {
          exact Hconductor.
        }
        {
          exact Hscheduled.
        }
      }
      {
        exact Hschedules.
      }
      {
        exact Hin.
      }
    }
    {
      eapply IH.
      {
        exact Hcfg.
      }
      {
        eapply acs_conductor_after_decision_pending_positive.
        {
          exact Hpending.
        }
        {
          apply (Hpositive window pairs).
          left.
          reflexivity.
        }
        {
          exact Hconductor.
        }
      }
      {
        eapply cadence_acs_outputs_positive_first_slots_tail.
        exact Hpositive.
      }
      {
        exact Hrest.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_open_timer_source
      (me : Validator) (now : LocalTime)
      (conductor_outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : @CadenceRoutingState
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert)
      (s : SlotT) (not_before : LocalTime) :
    @cadence_route_conductor_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me now
      conductor_outputs conductor acs = routed ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s))
      (cr_timer_commands routed) ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before))
      (cr_outputs routed).
  Proof.
    revert conductor acs routed.
    induction conductor_outputs as [| out rest IH];
      intros conductor acs routed Hroute Hin.
    {
      simpl in Hroute.
      subst routed.
      simpl in Hin.
      contradiction.
    }
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_slot].
    {
      simpl in Hroute.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest conductor acs) as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin; subst.
        simpl.
        left.
        reflexivity.
      }
      {
        simpl.
        right.
        eapply IH.
        {
          symmetry.
          exact Hrouted_rest.
        }
        {
          exact Hin.
        }
      }
    }
    {
      simpl in Hroute.
      destruct
        (cadence_acs_handle_input
           validators me
           (CAcsInputPropose proposed_window proposed_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now acs_outputs
           conductor)
        as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest conductor' acs') as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl in Hin.
      destruct Hin as [Hin_head | Hin_tail].
      {
        inversion Hin_head.
      }
      apply in_app_iff in Hin_tail.
      destruct Hin_tail as [Hin_decision | Hin_rest].
      {
        simpl.
        right.
        apply in_app_iff.
        left.
        eapply cadence_feed_acs_decisions_open_timer_source.
        {
          exact Hdecisions.
        }
        {
          exact Hin_decision.
        }
      }
      {
        simpl.
        right.
        apply in_app_iff.
        right.
        eapply IH.
        {
          symmetry.
          exact Hrouted_rest.
        }
        {
          exact Hin_rest.
        }
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_schedule_output_timer
      (me : Validator) (now : LocalTime)
      (conductor_outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : @CadenceRoutingState
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert)
      (s : SlotT) (not_before : LocalTime) :
    @cadence_route_conductor_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me now
      conductor_outputs conductor acs = routed ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before))
      (cr_outputs routed) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s))
      (cr_timer_commands routed).
  Proof.
    revert conductor acs routed.
    induction conductor_outputs as [| out rest IH];
      intros conductor acs routed Hroute Hout.
    {
      simpl in Hroute.
      subst routed.
      simpl in Hout.
      contradiction.
    }
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_slot].
    {
      simpl in Hroute.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest conductor acs) as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl in Hout.
      destruct Hout as [Hout | Hout].
      {
        inversion Hout; subst.
        simpl.
        left.
        reflexivity.
      }
      {
        simpl.
        right.
        eapply IH.
        {
          symmetry.
          exact Hrouted_rest.
        }
        {
          exact Hout.
        }
      }
    }
    {
      simpl in Hroute.
      destruct
        (cadence_acs_handle_input
           validators me
           (CAcsInputPropose proposed_window proposed_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now acs_outputs
           conductor)
        as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest conductor' acs') as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl in Hout.
      destruct Hout as [Hout_head | Hout_tail].
      {
        discriminate Hout_head.
      }
      apply in_app_iff in Hout_tail.
      destruct Hout_tail as [Hout_decision | Hout_rest].
      {
        simpl.
        right.
        apply in_or_app.
        left.
        eapply cadence_feed_acs_decisions_schedule_output_timer.
        {
          exact Hdecisions.
        }
        {
          exact Hout_decision.
        }
      }
      {
        simpl.
        right.
        apply in_or_app.
        right.
        eapply IH.
        {
          symmetry.
          exact Hrouted_rest.
        }
        {
          exact Hout_rest.
        }
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_completed_member_preserved
      (me : Validator)
      (now : LocalTime)
      (conductor_outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no
      (acs_completed_slots conductor) = true ->
    acs_conductor_member slot_no
      (acs_completed_slots
         (cr_conductor
            (@cadence_route_conductor_outputs
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               conductor_outputs conductor acs))) = true.
  Proof.
    revert conductor acs.
    induction conductor_outputs as [| output rest IH];
      intros conductor acs Hcompleted.
    {
      simpl.
      exact Hcompleted.
    }
    {
      destruct output as [scheduled_slot scheduled_not_before
                         | proposed_window proposed_slot].
      {
        simpl.
        apply IH.
        exact Hcompleted.
      }
      {
        simpl.
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_slot) acs)
          as [[acs_outputs acs'] acs_sent].
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig conductor_config now acs_outputs
             conductor)
          as [[decision_outputs conductor'] decision_timers] eqn:Hfeed.
        apply IH.
        eapply cadence_feed_acs_decisions_completed_member_preserved.
        {
          exact Hcompleted.
        }
        {
          exact Hfeed.
        }
      }
    }
  Qed.

  Lemma acs_conductor_after_completion_records_completed_member
      (cfg : AcsConductorConfigT)
      (slot_no : nat)
      (now : LocalTime)
      (st : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (st' : AcsConductorStateT) :
    acs_conductor_after_completion cfg slot_no now st = (outputs, st') ->
    acs_conductor_member slot_no
      (acs_completed_slots st') = true.
  Proof.
    intros Hhandle.
    unfold acs_conductor_after_completion in Hhandle.
    set
      (marked :=
        {|
          acs_current_window := acs_current_window st;
          acs_scheduled_slots := acs_scheduled_slots st;
          acs_completed_slots :=
            acs_conductor_add_slot slot_no (acs_completed_slots st);
          acs_last_slots := acs_last_slots st;
          acs_proposed_windows := acs_proposed_windows st;
          acs_pending_decisions := acs_pending_decisions st;
        |})
      in *.
    destruct
      (acs_conductor_maybe_propose cfg now marked)
      as [proposal_outputs proposed] eqn:Hpropose.
    destruct
      (acs_conductor_maybe_enter_pending cfg now proposed)
      as [entry_outputs entered] eqn:Henter.
    inversion Hhandle; subst; clear Hhandle.
    eapply
      (@acs_conductor_maybe_enter_pending_completed_member_preserved
         cfg now proposed entry_outputs st' slot_no).
    {
      eapply
        (@acs_conductor_maybe_propose_completed_member_preserved
           cfg now marked proposal_outputs proposed slot_no).
      {
        subst marked.
        simpl.
        apply acs_conductor_member_add_slot_same.
      }
      {
        exact Hpropose.
      }
    }
    {
      exact Henter.
    }
  Qed.

  Lemma acs_conductor_after_completion_completed_member_preserved
      (cfg : AcsConductorConfigT)
      (completed_slot : nat)
      (now : LocalTime)
      (st : AcsConductorStateT)
      (outputs : list AcsConductorOutputT)
      (st' : AcsConductorStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no (acs_completed_slots st) = true ->
    acs_conductor_after_completion cfg completed_slot now st =
      (outputs, st') ->
    acs_conductor_member slot_no
      (acs_completed_slots st') = true.
  Proof.
    intros Hcompleted Hhandle.
    unfold acs_conductor_after_completion in Hhandle.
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
      (acs_conductor_maybe_propose cfg now marked)
      as [proposal_outputs proposed] eqn:Hpropose.
    destruct
      (acs_conductor_maybe_enter_pending cfg now proposed)
      as [entry_outputs entered] eqn:Henter.
    inversion Hhandle; subst; clear Hhandle.
    eapply
      (@acs_conductor_maybe_enter_pending_completed_member_preserved
         cfg now proposed entry_outputs st' slot_no).
    {
      eapply
        (@acs_conductor_maybe_propose_completed_member_preserved
           cfg now marked proposal_outputs proposed slot_no).
      {
        subst marked.
        simpl.
        apply acs_conductor_member_add_slot_preserved.
        exact Hcompleted.
      }
      {
        exact Hpropose.
      }
    }
    {
      exact Henter.
    }
  Qed.

  Lemma cadence_route_conductor_outputs_schedule_only_source
      (me : Validator)
      (now : LocalTime)
      (slot_nos : list nat)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (s : SlotT)
      (not_before : LocalTime) :
    In (COutputConductor (AcsCOutputScheduleOpen s not_before))
      (@cr_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            (List.map
               (acs_conductor_schedule_open_output
                  conductor_config now)
               slot_nos)
            conductor acs)) ->
    In (AcsCOutputScheduleOpen s not_before)
      (List.map
         (acs_conductor_schedule_open_output conductor_config now)
         slot_nos).
  Proof.
    revert conductor acs.
    induction slot_nos as [| slot_no rest IH];
      intros conductor acs Hin.
    {
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        left.
        inversion Hhead.
        reflexivity.
      }
      {
        right.
        exact (IH conductor acs Htail).
      }
    }
  Qed.

  Lemma cadence_honest_startup_handler_schedule_open_canonical
      (me : Validator)
      (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT)
      (not_before : LocalTime) :
    acs_conductor_config_wf conductor_config ->
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs ->
    slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    intros Hcfg Hhandler Hout.
    unfold cadence_honest_startup_handler in Hhandler.
    unfold acs_conductor_startup in Hhandler.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         (List.map
            (acs_conductor_schedule_open_output conductor_config 0)
            (acs_conductor_initial_window_slots conductor_config))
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
         (cls_acs st)) as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent
       routed_timers].
    inversion Hhandler; subst; clear Hhandler.
    assert
      (Hroute_out :
        In (COutputConductor (AcsCOutputScheduleOpen s not_before))
          (@cr_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert
             (cadence_route_conductor_outputs
                validators conductor_config acs_decision_delay me 0
                (List.map
                   (acs_conductor_schedule_open_output conductor_config 0)
                   (acs_conductor_initial_window_slots conductor_config))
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
                (cls_acs st)))).
    {
      rewrite <- Hrouted.
      simpl.
      exact Hout.
    }
    pose proof
      (cadence_route_conductor_outputs_schedule_only_source
         me 0
         (acs_conductor_initial_window_slots conductor_config)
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
         (cls_acs st) s not_before Hroute_out)
      as Hsource.
    apply in_map_iff in Hsource.
    destruct Hsource as [slot_no [Hscheduled HinSlot]].
    unfold acs_conductor_schedule_open_output in Hscheduled.
    inversion Hscheduled.
    subst s.
    eapply acs_conductor_slot_at_in_schedule.
    {
      exact Hcfg.
    }
    {
      unfold acs_conductor_initial_window_slots in HinSlot.
      unfold acs_conductor_window_slots in HinSlot.
      apply acs_conductor_range_from_in_bounds in HinSlot.
      lia.
    }
  Qed.

  Lemma wrap_mcp_timer_commands_no_open_slot
      (commands : list (timer_command McpTimerT))
      (s : SlotT) (not_before : LocalTime) :
    ~ In (ScheduleTimerAt not_before (CTimerOpenSlot s))
        (wrap_mcp_timer_commands commands).
  Proof.
    unfold wrap_mcp_timer_commands.
    rewrite in_map_iff.
    intros [command [Hcommand _]].
    destruct command as [deadline payload].
    simpl in Hcommand.
    inversion Hcommand.
  Qed.

  Lemma cadence_feed_chorus_completions_singleton_completed
      (me : Validator) (now : LocalTime)
      (slot_no : nat)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT) :
    exists conductor_outputs conductor_after routed,
      acs_conductor_handle_input
        conductor_config
        (AcsCInputCompleted slot_no now)
        conductor =
        (conductor_outputs, conductor_after) /\
      @cadence_route_conductor_outputs
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators conductor_config acs_decision_delay me now
        conductor_outputs conductor_after acs = routed /\
      @cadence_feed_chorus_completions
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators conductor_config acs_decision_delay me now
        [MOutputCompleted slot_no] conductor acs = routed.
  Proof.
    cbn [cadence_feed_chorus_completions].
    destruct
      (acs_conductor_handle_input
         conductor_config (AcsCInputCompleted slot_no now) conductor)
      as [conductor_outputs conductor_after] eqn:Hconductor.
    exists conductor_outputs, conductor_after.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         conductor_outputs conductor_after acs) as routed eqn:Hrouted.
    exists routed.
    split.
    {
      reflexivity.
    }
    split.
    {
      reflexivity.
    }
    {
      destruct routed as
        [routed_outputs routed_conductor routed_acs routed_sent
         routed_timer_commands].
      simpl.
      rewrite !app_nil_r.
      reflexivity.
    }
  Qed.

  Lemma cadence_finish_chorus_step_singleton_completed_feeds_conductor
      (me : Validator) (now : LocalTime)
      (slot_no : nat)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      [MOutputCompleted slot_no] chorus conductor acs =
      (outputs, st', sent, timers) ->
    exists conductor_outputs conductor_after routed,
      acs_conductor_handle_input
        conductor_config
        (AcsCInputCompleted slot_no now)
        conductor =
        (conductor_outputs, conductor_after) /\
      @cadence_route_conductor_outputs
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators conductor_config acs_decision_delay me now
        conductor_outputs conductor_after acs = routed /\
      cls_conductor st' = cr_conductor routed /\
      cls_acs st' = cr_acs routed.
  Proof.
    intros Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    destruct
      (cadence_feed_chorus_completions_singleton_completed
         me now slot_no conductor acs)
      as [conductor_outputs [conductor_after [routed
           [Hconductor [Hrouted Hfeed]]]]].
    rewrite Hfeed in Hfinish.
    exists conductor_outputs, conductor_after.
    exists routed.
    split.
    {
      exact Hconductor.
    }
    split.
    {
      exact Hrouted.
    }
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent
       routed_timer_commands].
    inversion Hfinish; subst; clear Hfinish.
    split; reflexivity.
  Qed.

  Lemma cadence_feed_chorus_completions_singleton_completed_records_slot
      (me : Validator) (now : LocalTime)
      (slot_no : nat)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT) :
    acs_conductor_member slot_no
      (acs_completed_slots
         (cr_conductor
            (@cadence_feed_chorus_completions
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               [MOutputCompleted slot_no] conductor acs))) = true.
  Proof.
    destruct
      (cadence_feed_chorus_completions_singleton_completed
         me now slot_no conductor acs)
      as [conductor_outputs [conductor_after [routed
           [Hconductor [Hrouted Hfeed]]]]].
    rewrite Hfeed.
    rewrite <- Hrouted.
    eapply cadence_route_conductor_outputs_completed_member_preserved.
    eapply acs_conductor_after_completion_records_completed_member.
    exact Hconductor.
  Qed.

  Lemma cadence_finish_chorus_step_singleton_completed_records_slot
      (me : Validator) (now : LocalTime)
      (slot_no : nat)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      [MOutputCompleted slot_no] chorus conductor acs =
      (outputs, st', sent, timers) ->
    acs_conductor_member slot_no
      (acs_completed_slots (cls_conductor st')) = true.
  Proof.
    intros Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    pose proof
      (cadence_feed_chorus_completions_singleton_completed_records_slot
         me now slot_no conductor acs) as Hrecorded.
    destruct
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         [MOutputCompleted slot_no] conductor acs)
      as [routed_outputs routed_conductor routed_acs routed_sent
          routed_timers].
    simpl in Hrecorded.
    inversion Hfinish; subst; clear Hfinish.
    exact Hrecorded.
  Qed.

  Lemma cadence_feed_chorus_completions_completed_member_preserved
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (slot_no : nat) :
    acs_conductor_member slot_no
      (acs_completed_slots conductor) = true ->
    acs_conductor_member slot_no
      (acs_completed_slots
         (cr_conductor
            (@cadence_feed_chorus_completions
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               mcp_outputs conductor acs))) = true.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [| out rest IH]; intros conductor acs Hmember.
    {
      simpl.
      exact Hmember.
    }
    {
      destruct out as
        [pv | log | pv | s | completed_slot | s mb];
        simpl;
        try (apply IH; exact Hmember).
      destruct
        (acs_conductor_after_completion
           conductor_config completed_slot now conductor)
        as [conductor_outputs conductor_after] eqn:Hhandle.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           conductor_outputs conductor_after acs)
        as routed eqn:Hrouted.
      simpl.
      apply IH.
      subst routed.
      eapply cadence_route_conductor_outputs_completed_member_preserved.
      eapply acs_conductor_after_completion_completed_member_preserved.
      {
        exact Hmember.
      }
      {
        exact Hhandle.
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_completed_output_records_slot
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (slot_no : nat) :
    In (MOutputCompleted slot_no) mcp_outputs ->
    acs_conductor_member slot_no
      (acs_completed_slots
         (cr_conductor
            (@cadence_feed_chorus_completions
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               mcp_outputs conductor acs))) = true.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [| out rest IH]; intros conductor acs Hin.
    {
      contradiction.
    }
    {
      destruct out as
        [finalized_vector
        | current_log
        | speculative_vector
        | opened_slot
        | completed_slot
        | mvba_slot mvba_block].
      {
        simpl in Hin.
        destruct Hin as [Hhead | Htail].
        {
          discriminate Hhead.
        }
        {
          apply IH.
          exact Htail.
        }
      }
      {
        simpl in Hin.
        destruct Hin as [Hhead | Htail].
        {
          discriminate Hhead.
        }
        {
          apply IH.
          exact Htail.
        }
      }
      {
        simpl in Hin.
        destruct Hin as [Hhead | Htail].
        {
          discriminate Hhead.
        }
        {
          apply IH.
          exact Htail.
        }
      }
      {
        simpl in Hin.
        destruct Hin as [Hhead | Htail].
        {
          discriminate Hhead.
        }
        {
          apply IH.
          exact Htail.
        }
      }
      {
        simpl.
        simpl in Hin.
        destruct Hin as [Hhead | Htail].
        {
          inversion Hhead; subst completed_slot; clear Hhead.
          destruct
            (acs_conductor_after_completion
               conductor_config slot_no now conductor)
            as [conductor_outputs conductor_after] eqn:Hhandle.
          remember
            (@cadence_route_conductor_outputs
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               conductor_outputs conductor_after acs)
            as routed eqn:Hrouted.
          simpl.
          apply cadence_feed_chorus_completions_completed_member_preserved.
          subst routed.
          eapply cadence_route_conductor_outputs_completed_member_preserved.
          eapply acs_conductor_after_completion_records_completed_member.
          exact Hhandle.
        }
        {
          destruct
            (acs_conductor_after_completion
               conductor_config completed_slot now conductor)
            as [conductor_outputs conductor_after].
          remember
            (@cadence_route_conductor_outputs
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               conductor_outputs conductor_after acs)
            as routed.
          simpl.
          apply IH.
          exact Htail.
        }
      }
      {
        simpl in Hin.
        destruct Hin as [Hhead | Htail].
        {
          discriminate Hhead.
        }
        {
          apply IH.
          exact Htail.
        }
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_completed_output_records_slot
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (slot_no : nat) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    In (MOutputCompleted slot_no) mcp_outputs ->
    acs_conductor_member slot_no
      (acs_completed_slots (cls_conductor st')) = true.
  Proof.
    intros Hfinish Hin.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent
       routed_timers].
    inversion Hfinish; subst; clear Hfinish.
    simpl.
    pose proof
      (cadence_feed_chorus_completions_completed_output_records_slot
         me now mcp_outputs conductor acs slot_no Hin) as Hrecorded.
    rewrite <- Hrouted in Hrecorded.
    simpl in Hrecorded.
    exact Hrecorded.
  Qed.

  Lemma cadence_feed_chorus_completions_open_timer_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : @CadenceRoutingState
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert)
      (s : SlotT) (not_before : LocalTime) :
    @cadence_feed_chorus_completions
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me now
      mcp_outputs conductor acs = routed ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s))
      (cr_timer_commands routed) ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before))
      (cr_outputs routed).
  Proof.
    revert conductor acs routed.
    induction mcp_outputs as [| mcp_output rest IH];
      intros conductor acs routed Hroute Hin.
    {
      simpl in Hroute.
      subst routed.
      simpl in Hin.
      contradiction.
    }
    destruct mcp_output; simpl in Hroute.
    {
      eapply IH; eauto.
    }
    {
      eapply IH; eauto.
    }
    {
      eapply IH; eauto.
    }
    {
      eapply IH; eauto.
    }
    {
      destruct
        (acs_conductor_after_completion
           conductor_config completed_vector_slot now
           conductor)
        as [conductor_outputs conductor'] eqn:Hconductor.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           conductor_outputs conductor' acs) as routed_conductor
        eqn:Hrouted_conductor.
      remember
        (@cadence_feed_chorus_completions
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now rest
           (cr_conductor routed_conductor) (cr_acs routed_conductor))
        as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl in Hin.
      apply in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      {
        apply in_app_iff.
        left.
        eapply cadence_route_conductor_outputs_open_timer_source.
        {
          symmetry.
          exact Hrouted_conductor.
        }
        {
          exact Hin.
        }
      }
      {
        apply in_app_iff.
        right.
        eapply IH.
        {
          symmetry.
          exact Hrouted_rest.
        }
        {
          exact Hin.
        }
      }
    }
    {
      eapply IH; eauto.
    }
  Qed.

  Lemma cadence_finish_chorus_step_open_timer_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now mcp_outputs
      chorus conductor acs =
      (outputs, st', sent, timers) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs.
  Proof.
    intros Hfinish Hin.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs) as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent routed_timers].
    inversion Hfinish; subst; clear Hfinish.
    apply in_or_app.
    right.
    eapply
      (@cadence_feed_chorus_completions_open_timer_source
         me now mcp_outputs conductor acs
         {|
           cr_outputs := routed_outputs;
           cr_conductor := routed_conductor;
           cr_acs := routed_acs;
           cr_sent := sent;
           cr_timer_commands := timers;
         |}
         s not_before).
    {
      symmetry.
      exact Hrouted.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_feed_chorus_completions_schedule_output_timer
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : @CadenceRoutingState
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert)
      (s : SlotT) (not_before : LocalTime) :
    @cadence_feed_chorus_completions
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me now
      mcp_outputs conductor acs = routed ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before))
      (cr_outputs routed) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s))
      (cr_timer_commands routed).
  Proof.
    revert conductor acs routed.
    induction mcp_outputs as [| mcp_output rest IH];
      intros conductor acs routed Hroute Hout.
    {
      simpl in Hroute.
      subst routed.
      simpl in Hout.
      contradiction.
    }
    destruct mcp_output; simpl in Hroute.
    {
      eapply IH; eauto.
    }
    {
      eapply IH; eauto.
    }
    {
      eapply IH; eauto.
    }
    {
      eapply IH; eauto.
    }
    {
      destruct
        (acs_conductor_after_completion
           conductor_config completed_vector_slot now conductor)
        as [conductor_outputs conductor'] eqn:Hconductor.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           conductor_outputs conductor' acs) as routed_conductor
        eqn:Hrouted_conductor.
      remember
        (@cadence_feed_chorus_completions
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now rest
           (cr_conductor routed_conductor) (cr_acs routed_conductor))
        as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl in Hout.
      apply in_app_iff in Hout.
      destruct Hout as [Hout | Hout].
      {
        apply in_or_app.
        left.
        eapply cadence_route_conductor_outputs_schedule_output_timer.
        {
          symmetry.
          exact Hrouted_conductor.
        }
        {
          exact Hout.
        }
      }
      {
        apply in_or_app.
        right.
        eapply IH.
        {
          symmetry.
          exact Hrouted_rest.
        }
        {
          exact Hout.
        }
      }
    }
    {
      eapply IH; eauto.
    }
  Qed.

  Lemma cadence_finish_chorus_step_schedule_output_timer
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now mcp_outputs
      chorus conductor acs =
      (outputs, st', sent, timers) ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers.
  Proof.
    intros Hfinish Hout.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs) as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent routed_timers].
    inversion Hfinish; subst; clear Hfinish.
    apply in_app_iff in Hout.
    destruct Hout as [Hout | Hout].
    {
      apply in_map_iff in Hout.
      destruct Hout as [mcp_output [Hout _]].
      discriminate Hout.
    }
    {
      eapply
        (@cadence_feed_chorus_completions_schedule_output_timer
           me now mcp_outputs conductor acs
           {|
             cr_outputs := routed_outputs;
             cr_conductor := routed_conductor;
             cr_acs := routed_acs;
             cr_sent := sent;
             cr_timer_commands := timers;
           |}
           s not_before).
      {
        symmetry.
        exact Hrouted.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Definition cadence_local_state_positive
      (st : CadenceLocalStateT) : Prop :=
    acs_conductor_pending_decisions_positive
      conductor_config (cls_conductor st) /\
    cadence_acs_state_positive (cls_acs st).

  Lemma cadence_acs_init_state_positive :
    cadence_acs_state_positive (@cadence_acs_init Validator).
  Proof.
    intros window instance Hin.
    simpl in Hin.
    contradiction.
  Qed.

  Lemma cadence_initial_local_state_positive :
    cadence_local_state_positive
      (@cadence_initial_local_state
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert).
  Proof.
    unfold cadence_local_state_positive.
    split.
    {
      apply acs_conductor_pending_decisions_empty_positive.
      reflexivity.
    }
    {
      apply cadence_acs_init_state_positive.
    }
  Qed.

  Lemma cadence_acs_handle_input_outputs_positive
      (me : Validator)
      (inp : CadenceAcsInput)
      (st st' : @CadenceAcsState Validator)
      (outputs : list (@CadenceAcsOutput Validator))
      (sent : list (Validator * @CadenceAcsMessage Validator)) :
    cadence_acs_handle_input validators me inp st =
      (outputs, st', sent) ->
    cadence_acs_outputs_positive_first_slots outputs.
  Proof.
    intros Hhandle window pairs Hin.
    destruct inp as [proposed_window proposed_first_slot].
    cbn [cadence_acs_handle_input] in Hhandle.
    destruct (cadence_acs_valid_first_slot proposed_first_slot).
    2: {
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
    destruct
      (cais_own_estimate
         (cadence_acs_lookup_instance proposed_window (cas_instances st))).
    {
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
    destruct
      (cadence_acs_apply_thresholds
         validators me proposed_window me proposed_first_slot
         (cadence_acs_record_echo me proposed_first_slot me
            (cadence_acs_mark_echo_sent me
               (cadence_acs_mark_proposed proposed_first_slot
                  (cadence_acs_lookup_instance
                     proposed_window (cas_instances st))))))
      as [instance' threshold_sent].
    inversion Hhandle; subst; clear Hhandle.
    contradiction.
  Qed.

  Lemma cadence_acs_handle_message_outputs_positive
      (me src : Validator)
      (msg : @CadenceAcsMessage Validator)
      (st st' : @CadenceAcsState Validator)
      (outputs : list (@CadenceAcsOutput Validator))
      (sent : list (Validator * @CadenceAcsMessage Validator)) :
    cadence_acs_handle_message validators me src msg st =
      (outputs, st', sent) ->
    cadence_acs_outputs_positive_first_slots outputs.
  Proof.
    intros Hhandle window pairs Hin.
    destruct msg as [msg_window sender first_slot
                    | msg_window origin first_slot echo_sender
                    | msg_window origin first_slot ready_sender];
      cbn [cadence_acs_handle_message] in Hhandle;
      destruct (cadence_acs_valid_first_slot first_slot && _).
    {
      destruct
        (cadence_acs_member_validator
           sender
           (cais_sent_echoes
              (cadence_acs_lookup_instance msg_window (cas_instances st)))).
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
          as [instance' threshold_sent].
        inversion Hhandle; subst; clear Hhandle.
        contradiction.
      }
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
    {
      destruct
        (cadence_acs_apply_thresholds
           validators me msg_window origin first_slot
           (cadence_acs_record_echo origin first_slot echo_sender
              (cadence_acs_lookup_instance msg_window (cas_instances st))))
        as [instance' threshold_sent].
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
    {
      destruct
        (cadence_acs_apply_thresholds
           validators me msg_window origin first_slot
           (cadence_acs_record_ready origin first_slot ready_sender
              (cadence_acs_lookup_instance msg_window (cas_instances st))))
        as [instance' threshold_sent].
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
    {
      inversion Hhandle; subst; clear Hhandle.
      contradiction.
    }
  Qed.

  Lemma cadence_feed_acs_decisions_pending_positive
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor conductor' : AcsConductorStateT)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT)) :
    acs_conductor_pending_decisions_positive conductor_config conductor ->
    cadence_acs_outputs_positive_first_slots acs_outputs ->
    @cadence_feed_acs_decisions
      Validator Payload Root Sig conductor_config now acs_outputs conductor =
      (outputs, conductor', timer_commands) ->
    acs_conductor_pending_decisions_positive
      conductor_config conductor'.
  Proof.
    revert conductor outputs conductor' timer_commands.
    induction acs_outputs as [| acs_output rest IH];
      intros conductor outputs conductor' timer_commands
        Hpending Hpositive Hfeed.
    {
      simpl in Hfeed.
      inversion Hfeed; subst; clear Hfeed.
      exact Hpending.
    }
    {
      destruct acs_output as [window pairs].
      simpl in Hfeed.
      destruct
        (acs_conductor_after_decision
           conductor_config window pairs now conductor)
        as [conductor_outputs conductor_after_decision] eqn:Hdecision.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig conductor_outputs)
        as [scheduled_outputs scheduled_timers].
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now rest
           conductor_after_decision)
        as [[rest_outputs conductor_after_rest] rest_timers] eqn:Hrest.
      inversion Hfeed; subst; clear Hfeed.
      eapply IH.
      {
        eapply acs_conductor_after_decision_pending_positive.
        {
          exact Hpending.
        }
        {
          apply (Hpositive window pairs).
          left.
          reflexivity.
        }
        {
          exact Hdecision.
        }
      }
      {
        eapply cadence_acs_outputs_positive_first_slots_tail.
        exact Hpositive.
      }
      {
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_finish_acs_step_state_positive
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    acs_conductor_pending_decisions_positive conductor_config conductor ->
    cadence_acs_state_positive acs ->
    cadence_acs_outputs_positive_first_slots acs_outputs ->
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    cadence_local_state_positive st'.
  Proof.
    intros Hpending Hacs Hpositive Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config now acs_outputs
         conductor)
      as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
    inversion Hfinish; subst; clear Hfinish.
    split.
    {
      eapply cadence_feed_acs_decisions_pending_positive.
      {
        exact Hpending.
      }
      {
        exact Hpositive.
      }
      {
        exact Hdecisions.
      }
    }
    {
      exact Hacs.
    }
  Qed.

  Lemma cadence_route_conductor_outputs_state_positive
      (me : Validator)
      (now : LocalTime)
      (conductor_outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : @CadenceRoutingState
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert) :
    acs_conductor_pending_decisions_positive conductor_config conductor ->
    cadence_acs_state_positive acs ->
    @cadence_route_conductor_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me now
      conductor_outputs conductor acs = routed ->
    acs_conductor_pending_decisions_positive
      conductor_config (cr_conductor routed) /\
    cadence_acs_state_positive (cr_acs routed).
  Proof.
    revert conductor acs routed.
    induction conductor_outputs as [| conductor_output rest IH];
      intros conductor acs routed Hpending Hacs Hroute.
    {
      simpl in Hroute.
      subst routed.
      simpl.
      split; assumption.
    }
    destruct conductor_output as [scheduled_slot scheduled_not_before
                                 | proposed_window proposed_slot].
    {
      simpl in Hroute.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest conductor acs) as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl.
      eapply IH.
      {
        exact Hpending.
      }
      {
        exact Hacs.
      }
      {
        symmetry.
        exact Hrouted_rest.
      }
    }
    {
      simpl in Hroute.
      destruct
        (cadence_acs_handle_input
           validators me
           (CAcsInputPropose proposed_window proposed_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs_input.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig
           conductor_config now acs_outputs conductor)
        as [[decision_outputs conductor'] decision_timers]
        eqn:Hdecisions.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest conductor' acs') as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl.
      eapply IH.
      {
        eapply cadence_feed_acs_decisions_pending_positive.
        {
          exact Hpending.
        }
        {
          eapply cadence_acs_handle_input_outputs_positive.
          exact Hacs_input.
        }
        {
          exact Hdecisions.
        }
      }
      {
        eapply cadence_acs_handle_input_state_positive.
        {
          exact Hacs.
        }
        {
          exact Hacs_input.
        }
      }
      {
        symmetry.
        exact Hrouted_rest.
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_state_positive
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : @CadenceRoutingState
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert) :
    acs_conductor_pending_decisions_positive conductor_config conductor ->
    cadence_acs_state_positive acs ->
    @cadence_feed_chorus_completions
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me now
      mcp_outputs conductor acs = routed ->
    acs_conductor_pending_decisions_positive
      conductor_config (cr_conductor routed) /\
    cadence_acs_state_positive (cr_acs routed).
  Proof.
    revert conductor acs routed.
    induction mcp_outputs as [| mcp_output rest IH];
      intros conductor acs routed Hpending Hacs Hroute.
    {
      simpl in Hroute.
      subst routed.
      simpl.
      split; assumption.
    }
    destruct mcp_output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block].
    {
      simpl in Hroute.
      eapply IH; eauto.
    }
    {
      simpl in Hroute.
      eapply IH; eauto.
    }
    {
      simpl in Hroute.
      eapply IH; eauto.
    }
    {
      simpl in Hroute.
      eapply IH; eauto.
    }
    {
      simpl in Hroute.
      pose proof Hroute as Hroute_result.
      destruct
        (acs_conductor_handle_input
           conductor_config (AcsCInputCompleted completed_slot now)
           conductor)
        as [conductor_outputs conductor'] eqn:Hconductor.
      change
        (acs_conductor_after_completion
           conductor_config completed_slot now conductor =
         (conductor_outputs, conductor'))
        in Hconductor.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           conductor_outputs conductor' acs) as routed_conductor
        eqn:Hrouted_conductor.
      remember
        (@cadence_feed_chorus_completions
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest (cr_conductor routed_conductor)
           (cr_acs routed_conductor)) as routed_rest
        eqn:Hrouted_rest.
      assert
        (Hconductor_pending :
          acs_conductor_pending_decisions_positive
            conductor_config conductor').
      {
        eapply acs_conductor_after_completion_pending_positive.
        {
          exact Hpending.
        }
        {
          exact Hconductor.
        }
      }
      pose proof
        (@cadence_route_conductor_outputs_state_positive
           me now conductor_outputs conductor' acs routed_conductor
           Hconductor_pending Hacs
           (eq_sym Hrouted_conductor))
        as [Hrouted_pending Hrouted_acs].
      pose proof
        (IH (cr_conductor routed_conductor)
           (cr_acs routed_conductor)
           routed_rest
           Hrouted_pending Hrouted_acs
           (eq_sym Hrouted_rest))
        as [Hrest_pending Hrest_acs].
      inversion Hroute_result; subst routed; clear Hroute_result.
      rewrite Hconductor.
      rewrite <- Hrouted_conductor.
      rewrite <- Hrouted_rest.
      simpl.
      split.
      {
        exact Hrest_pending.
      }
      {
        exact Hrest_acs.
      }
    }
    {
      simpl in Hroute.
      eapply IH; eauto.
    }
  Qed.

  Lemma cadence_finish_chorus_step_state_positive
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    acs_conductor_pending_decisions_positive conductor_config conductor ->
    cadence_acs_state_positive acs ->
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now mcp_outputs
      chorus conductor acs =
      (outputs, st', sent, timers) ->
    cadence_local_state_positive st'.
  Proof.
    intros Hpending Hacs Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    destruct
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timers] eqn:Hrouted.
    inversion Hfinish; subst; clear Hfinish.
    pose proof
      (@cadence_feed_chorus_completions_state_positive
         me now mcp_outputs conductor acs
         {|
           cr_outputs := routed_outputs;
           cr_conductor := routed_conductor;
           cr_acs := routed_acs;
           cr_sent := sent;
           cr_timer_commands := timers;
         |}
         Hpending Hacs Hrouted)
      as [Hrouted_pending Hrouted_acs].
    split.
    {
      exact Hrouted_pending.
    }
    {
      exact Hrouted_acs.
    }
  Qed.

  Lemma cadence_honest_net_handler_state_positive
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_local_state_positive st ->
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st =
      (outputs, st', sent) ->
    cadence_local_state_positive st'.
  Proof.
    intros [Hpending Hacs] Hhandler.
    destruct msg as [chorus_msg | acs_msg].
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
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
        (cadence_finish_chorus_step
           (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] timers] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_finish_chorus_step in Hfinish.
      destruct
        (@cadence_feed_chorus_completions
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent0 routed_timers] eqn:Hrouted.
      inversion Hfinish; subst; clear Hfinish.
      pose proof
        (@cadence_feed_chorus_completions_state_positive
           me now mcp_outputs (cls_conductor st) (cls_acs st)
           {|
             cr_outputs := routed_outputs;
             cr_conductor := routed_conductor;
             cr_acs := routed_acs;
             cr_sent := routed_sent;
             cr_timer_commands := timers;
           |}
           Hpending Hacs Hrouted)
        as [Hrouted_pending Hrouted_acs].
      split; assumption.
    }
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (cadence_acs_handle_message
           validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs_handler.
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs (cls_chorus st)
           (cls_conductor st) acs')
        as [[outputs0 st0] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_state_positive.
      {
        exact Hpending.
      }
      {
        eapply cadence_acs_handle_message_state_positive.
        {
          exact Hacs.
        }
        {
          exact Hacs_handler.
        }
      }
      {
        eapply cadence_acs_handle_message_outputs_positive.
        exact Hacs_handler.
      }
      {
        exact Hfinish.
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_state_positive
      (me : Validator)
      (inp : CadenceInput)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_local_state_positive st ->
    cadence_honest_input_handler
      validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_local_state_positive st'.
  Proof.
    intros [Hpending Hacs] Hhandler.
    destruct inp as [proposal | now s mb cert].
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (honest_input_handler
           validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst; clear Hhandler.
      split; assumption.
    }
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (honest_input_handler
           validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (cadence_finish_chorus_step
           (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] timers] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_state_positive.
      {
        exact Hpending.
      }
      {
        exact Hacs.
      }
      {
        exact Hfinish.
      }
    }
  Qed.

  Lemma cadence_honest_startup_handler_state_positive
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_local_state_positive st ->
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_local_state_positive st'.
  Proof.
    intros [_ Hacs] Hhandler.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'] eqn:Hstartup.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
        validators conductor_config acs_decision_delay me 0
        conductor_outputs conductor' (cls_acs st)) as routed
      eqn:Hrouted.
    assert
      (Hstartup_pending :
        acs_conductor_pending_decisions_positive
          conductor_config conductor').
    {
      destruct conductor' as
        [current_window scheduled_slots completed_slots last_slots
         proposed_windows pending_decisions].
      simpl in *.
      unfold acs_conductor_pending_decisions_positive.
      intros window pairs Hlookup.
      unfold acs_conductor_startup in Hstartup.
      inversion Hstartup; subst; clear Hstartup.
      simpl in Hlookup.
      discriminate.
    }
    pose proof
      (@cadence_route_conductor_outputs_state_positive
         me 0 conductor_outputs conductor' (cls_acs st) routed
         Hstartup_pending Hacs (eq_sym Hrouted))
      as [Hrouted_pending Hrouted_acs].
    inversion Hhandler; subst; clear Hhandler.
    split.
    {
      exact Hrouted_pending.
    }
    {
      exact Hrouted_acs.
    }
  Qed.

  Lemma cadence_honest_timer_handler_state_positive
      (now : LocalTime)
      (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_acs_median_preserves_positive ->
    cadence_local_state_positive st ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate
      valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st =
      (outputs, st', sent, timers) ->
    cadence_local_state_positive st'.
  Proof.
    intros Hmedian [Hpending Hacs] Hhandler.
    destruct tm as [chorus_timer | open_slot | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_mvba_input
           try_fast_commit_certificate try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timers].
      destruct
        (cadence_finish_chorus_step
           (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_state_positive.
      {
        exact Hpending.
      }
      {
        exact Hacs.
      }
      {
        exact Hfinish.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate conductor_config
           me (slot_number open_slot)
           (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (cadence_finish_chorus_step
           (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish;
        inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_state_positive.
      {
        exact Hpending.
      }
      {
        exact Hacs.
      }
      {
        exact Hfinish.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (@cadence_acs_handle_decide_timer
           Validator validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs_timer.
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs (cls_chorus st)
           (cls_conductor st) acs')
        as [[outputs0 st0] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_state_positive.
      {
        exact Hpending.
      }
      {
        eapply cadence_acs_handle_decide_timer_state_positive.
        {
          exact Hacs.
        }
        {
          exact Hacs_timer.
        }
      }
      {
        eapply cadence_acs_handle_decide_timer_outputs_positive.
        {
          exact Hmedian.
        }
        {
          exact Hacs.
        }
        {
          exact Hacs_timer.
        }
      }
      {
        exact Hfinish.
      }
    }
  Qed.

  Lemma cadence_finish_acs_step_open_timer_source
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs.
  Proof.
    intros Hfinish Hin.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config now acs_outputs
         conductor)
      as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
    inversion Hfinish; subst; clear Hfinish.
    eapply cadence_feed_acs_decisions_open_timer_source.
    {
      exact Hdecisions.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_finish_acs_step_schedule_output_timer
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers.
  Proof.
    intros Hfinish Hout.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
    inversion Hfinish; subst; clear Hfinish.
    eapply cadence_feed_acs_decisions_schedule_output_timer.
    {
      exact Hdecisions.
    }
    {
      exact Hout.
    }
  Qed.

  Lemma cadence_honest_net_handler_full_schedule_output_timer
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    cadence_honest_net_handler_full
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st =
      (outputs, st', sent, timers) ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers.
  Proof.
    intros Hhandler Hout.
    destruct msg as [chorus_msg | acs_msg].
    {
      cbn [cadence_honest_net_handler_full] in Hhandler.
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs_h st_h] routed_sent] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_schedule_output_timer.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
    {
      cbn [cadence_honest_net_handler_full] in Hhandler.
      destruct
        (@cadence_acs_handle_message
           Validator _ validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs_handler.
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs (cls_chorus st)
           (cls_conductor st) acs')
        as [[outputs_h st_h] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_schedule_output_timer.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_schedule_output_timer
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    @cadence_honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st = (outputs, st', sent) ->
    @cadence_honest_input_timer_commands
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st = timers ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers.
  Proof.
    destruct inp as [proposal | now decided_slot mb cert];
      intros Hhandler Htimers Hout.
    {
      cbn [cadence_honest_input_handler
           cadence_honest_input_timer_commands
           cadence_honest_input_handler_full] in Hhandler, Htimers.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate me
           (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      apply in_map_iff in Hout.
      destruct Hout as [mcp_output [Hout _]].
      discriminate Hout.
    }
    {
      cbn [cadence_honest_input_handler
           cadence_honest_input_timer_commands
           cadence_honest_input_handler_full] in Hhandler, Htimers.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate me
           (MInputMvbaDecision decided_slot mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_honest_input_timer_commands,
        cadence_honest_input_handler_full.
      rewrite Hmcp.
      rewrite Hfinish.
      eapply cadence_finish_chorus_step_schedule_output_timer.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma cadence_honest_startup_handler_schedule_output_timer
      (me : Validator)
      (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers.
  Proof.
    intros Hhandler Hout.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'] eqn:Hstartup.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st)) as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent routed_timers].
    inversion Hhandler; subst; clear Hhandler.
    exact
      (cadence_route_conductor_outputs_schedule_output_timer
         me 0 conductor_outputs conductor' (cls_acs st)
         (routed :=
            {|
              cr_outputs := outputs;
              cr_conductor := routed_conductor;
              cr_acs := routed_acs;
              cr_sent := sent;
              cr_timer_commands := timers;
            |})
         s not_before (eq_sym Hrouted) Hout).
  Qed.

  Lemma cadence_honest_timer_handler_schedule_output_timer
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate
      valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st =
      (outputs, st', sent, timers) ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers.
  Proof.
    intros Hhandler Hout.
    destruct tm as [chorus_timer | open_slot | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_mvba_input
           try_fast_commit_certificate try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hmcp.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      apply in_or_app.
      right.
      eapply cadence_finish_chorus_step_schedule_output_timer.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate conductor_config
           me (slot_number open_slot)
           (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      apply in_or_app.
      right.
      eapply cadence_finish_chorus_step_schedule_output_timer.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (@cadence_acs_handle_decide_timer
           Validator validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs (cls_chorus st)
           (cls_conductor st) acs')
        as [[outputs0 st0] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_schedule_output_timer.
      {
        exact Hfinish.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma cadence_honest_net_handler_full_open_timer_source
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    cadence_honest_net_handler_full
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st =
      (outputs, st', sent, timers) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs.
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg].
    {
      simpl in Hhandler.
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs_h st_h] routed_sent] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      apply in_or_app.
      right.
      eapply cadence_feed_chorus_completions_open_timer_source.
      {
        reflexivity.
      }
      {
        exact Hin.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (@cadence_acs_handle_message
           Validator _ validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now acs_outputs
           (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
      unfold cadence_finish_acs_step in Hhandler.
      rewrite Hdecisions in Hhandler.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_feed_acs_decisions_open_timer_source.
      {
        exact Hdecisions.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_finish_acs_step_open_timer_canonical
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    acs_conductor_config_wf conductor_config ->
    acs_conductor_pending_decisions_positive conductor_config conductor ->
    cadence_acs_outputs_positive_first_slots acs_outputs ->
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
    slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    intros Hcfg Hpending Hpositive Hfinish Hin.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config now acs_outputs
         conductor)
      as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
    inversion Hfinish; subst; clear Hfinish.
    eapply cadence_feed_acs_decisions_open_timer_canonical.
    {
      exact Hcfg.
    }
    {
      exact Hpending.
    }
    {
      exact Hpositive.
    }
    {
      exact Hdecisions.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_honest_input_handler_open_timer_source
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    @cadence_honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st = (outputs, st', sent) ->
    @cadence_honest_input_timer_commands
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st = timers ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs.
  Proof.
    destruct inp as [proposal | now decided_slot mb cert];
      intros Hhandler Htimers Hin.
    {
      cbn [cadence_honest_input_handler
           cadence_honest_input_timer_commands
           cadence_honest_input_handler_full] in Hhandler, Htimers.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate me
           (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_honest_input_timer_commands,
        cadence_honest_input_handler_full in Hin.
      rewrite Hmcp in Hin.
      simpl in Hin.
      contradiction.
    }
    {
      cbn [cadence_honest_input_handler
           cadence_honest_input_timer_commands
           cadence_honest_input_handler_full] in Hhandler, Htimers.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators recover_proposals sign_fallback_entry sign_commit_entries valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate me
           (MInputMvbaDecision decided_slot mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_honest_input_timer_commands,
        cadence_honest_input_handler_full in Hin.
      rewrite Hmcp in Hin.
      rewrite Hfinish in Hin.
      eapply cadence_finish_chorus_step_open_timer_source.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_startup_handler_open_timer_source
      (me : Validator)
      (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs.
  Proof.
    intros Hhandler Hin.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'] eqn:Hstartup.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st)) as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent routed_timers].
    inversion Hhandler; subst; clear Hhandler.
    eapply
      (@cadence_route_conductor_outputs_open_timer_source
         me 0 conductor_outputs conductor' (cls_acs st)
         {|
           cr_outputs := outputs;
           cr_conductor := routed_conductor;
           cr_acs := routed_acs;
           cr_sent := sent;
           cr_timer_commands := timers;
         |}
         s not_before).
    {
      symmetry.
      exact Hrouted.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_honest_startup_handler_open_timer_canonical
      (me : Validator)
      (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    acs_conductor_config_wf conductor_config ->
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
    slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    intros Hcfg Hhandler Hin.
    eapply cadence_honest_startup_handler_schedule_open_canonical.
    {
      exact Hcfg.
    }
    {
      exact Hhandler.
    }
    {
      eapply cadence_honest_startup_handler_open_timer_source.
      {
        exact Hhandler.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_open_timer_source
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate
      valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st =
      (outputs, st', sent, timers) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
    In (COutputConductor (AcsCOutputScheduleOpen s not_before)) outputs.
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | open_slot | window].
    {
      simpl in Hhandler.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_mvba_input
           try_fast_commit_certificate try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hmcp.
      inversion Hhandler; subst; clear Hhandler.
      apply in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      {
        exfalso.
        eapply wrap_mcp_timer_commands_no_open_slot.
        exact Hin.
      }
      {
        apply in_or_app.
        right.
        eapply cadence_feed_chorus_completions_open_timer_source.
        {
          reflexivity.
        }
        {
          exact Hin.
        }
      }
    }
    {
      simpl in Hhandler.
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate conductor_config
           me (slot_number open_slot)
           (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (cadence_finish_chorus_step
           (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      apply in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      {
        exfalso.
        eapply wrap_mcp_timer_commands_no_open_slot.
        exact Hin.
      }
      {
        apply in_or_app.
        right.
        eapply cadence_feed_chorus_completions_open_timer_source.
        {
          reflexivity.
        }
        {
          exact Hin.
        }
      }
    }
    {
      simpl in Hhandler.
      destruct
        (@cadence_acs_handle_decide_timer
           Validator validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs (cls_chorus st)
           (cls_conductor st) acs')
        as [[outputs0 st0] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_open_timer_source.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_acs_decide_open_timer_canonical
      (now : LocalTime) (me : Validator)
      (window : nat)
      (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    acs_conductor_config_wf conductor_config ->
    acs_conductor_pending_decisions_positive
      conductor_config (cls_conductor st) ->
    cadence_acs_median_preserves_positive ->
    cadence_acs_state_positive (cls_acs st) ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate
      valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timers) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
    slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    intros Hcfg Hpending Hmedian Hacs_positive Hhandler Hin.
    simpl in Hhandler.
    destruct
      (@cadence_acs_handle_decide_timer
         Validator validators window (cls_acs st))
      as [acs_outputs acs'] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs (cls_chorus st)
         (cls_conductor st) acs')
      as [[outputs0 st0] timer_commands] eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    eapply cadence_finish_acs_step_open_timer_canonical.
    {
      exact Hcfg.
    }
    {
      exact Hpending.
    }
    {
      eapply cadence_acs_handle_decide_timer_outputs_positive.
      {
        exact Hmedian.
      }
      {
        exact Hacs_positive.
      }
      {
        exact Hacs.
      }
    }
    {
      exact Hfinish.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_route_conductor_outputs_open_timer_canonical
      (me : Validator) (now : LocalTime)
      (conductor_outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : @CadenceRoutingState
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert)
      (s : SlotT) (not_before : LocalTime) :
    acs_conductor_config_wf conductor_config ->
    acs_conductor_pending_decisions_positive conductor_config conductor ->
    cadence_acs_state_positive acs ->
    (forall s0 not_before0,
      In (AcsCOutputScheduleOpen s0 not_before0) conductor_outputs ->
      slot_in_schedule (acs_slot_at conductor_config) s0) ->
    @cadence_route_conductor_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me now
      conductor_outputs conductor acs = routed ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s))
      (cr_timer_commands routed) ->
    slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    revert conductor acs routed.
    induction conductor_outputs as [| out rest IH];
      intros conductor acs routed Hcfg Hpending Hacs Hcanonical Hroute Hin.
    {
      simpl in Hroute.
      subst routed.
      simpl in Hin.
      contradiction.
    }
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_slot].
    {
      simpl in Hroute.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest conductor acs) as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin; subst; clear Hin.
        eapply Hcanonical.
        left.
        reflexivity.
      }
      {
        eapply IH.
        {
          exact Hcfg.
        }
        {
          exact Hpending.
        }
        {
          exact Hacs.
        }
        {
          intros s0 not_before0 Hin0.
          eapply Hcanonical.
          right.
          exact Hin0.
        }
        {
          symmetry.
          exact Hrouted_rest.
        }
        {
          exact Hin.
        }
      }
    }
    {
      simpl in Hroute.
      destruct
        (cadence_acs_handle_input
           validators me
           (CAcsInputPropose proposed_window proposed_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs_input.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now acs_outputs
           conductor)
        as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest conductor' acs') as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl in Hin.
      destruct Hin as [Hin_head | Hin_tail].
      {
        inversion Hin_head.
      }
      apply in_app_iff in Hin_tail.
      destruct Hin_tail as [Hin_decision | Hin_rest].
      {
        eapply cadence_feed_acs_decisions_open_timer_canonical.
        {
          exact Hcfg.
        }
        {
          exact Hpending.
        }
        {
          eapply cadence_acs_handle_input_outputs_positive.
          exact Hacs_input.
        }
        {
          exact Hdecisions.
        }
        {
          exact Hin_decision.
        }
      }
      {
        eapply IH.
        {
          exact Hcfg.
        }
        {
          eapply cadence_feed_acs_decisions_pending_positive.
          {
            exact Hpending.
          }
          {
            eapply cadence_acs_handle_input_outputs_positive.
            exact Hacs_input.
          }
          {
            exact Hdecisions.
          }
        }
        {
          eapply cadence_acs_handle_input_state_positive.
          {
            exact Hacs.
          }
          {
            exact Hacs_input.
          }
        }
        {
          intros s0 not_before0 Hin0.
          eapply Hcanonical.
          right.
          exact Hin0.
        }
        {
          symmetry.
          exact Hrouted_rest.
        }
        {
          exact Hin_rest.
        }
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_open_timer_canonical
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (routed : @CadenceRoutingState
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert)
      (s : SlotT) (not_before : LocalTime) :
    acs_conductor_config_wf conductor_config ->
    acs_conductor_pending_decisions_positive conductor_config conductor ->
    cadence_acs_state_positive acs ->
    @cadence_feed_chorus_completions
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me now
      mcp_outputs conductor acs = routed ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s))
      (cr_timer_commands routed) ->
    slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    revert conductor acs routed.
    induction mcp_outputs as [| mcp_output rest IH];
      intros conductor acs routed Hcfg Hpending Hacs Hroute Hin.
    {
      simpl in Hroute.
      subst routed.
      simpl in Hin.
      contradiction.
    }
    destruct mcp_output; simpl in Hroute.
    {
      eapply IH; eauto.
    }
    {
      eapply IH; eauto.
    }
    {
      eapply IH; eauto.
    }
    {
      eapply IH; eauto.
    }
    {
      destruct
        (acs_conductor_after_completion
           conductor_config completed_vector_slot now
           conductor)
        as [conductor_outputs conductor'] eqn:Hconductor.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           conductor_outputs conductor' acs) as routed_conductor
        eqn:Hrouted_conductor.
      remember
        (@cadence_feed_chorus_completions
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now rest
           (cr_conductor routed_conductor) (cr_acs routed_conductor))
        as routed_rest eqn:Hrouted_rest.
      subst routed.
      simpl in Hin.
      apply in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      {
        eapply cadence_route_conductor_outputs_open_timer_canonical.
        {
          exact Hcfg.
        }
        {
          eapply acs_conductor_after_completion_pending_positive.
          {
            exact Hpending.
          }
          {
            exact Hconductor.
          }
        }
        {
          exact Hacs.
        }
        {
          intros s0 not_before0 Hout.
          eapply
            (@acs_conductor_handle_input_schedule_open_canonical
               Validator conductor_config
               (AcsCInputCompleted completed_vector_slot now)
               conductor conductor_outputs conductor'
               s0 not_before0).
          {
            exact Hcfg.
          }
          {
            exact Hpending.
          }
          {
            exact I.
          }
          {
            exact Hconductor.
          }
          {
            exact Hout.
          }
        }
        {
          symmetry.
          exact Hrouted_conductor.
        }
        {
          exact Hin.
        }
      }
      {
        pose proof
          (@cadence_route_conductor_outputs_state_positive
             me now conductor_outputs conductor' acs routed_conductor)
          as Hpositive_routed.
        assert
          (Hpending_conductor' :
            acs_conductor_pending_decisions_positive
              conductor_config conductor').
        {
          eapply acs_conductor_after_completion_pending_positive.
          {
            exact Hpending.
          }
          {
            exact Hconductor.
          }
        }
        specialize
          (Hpositive_routed
             Hpending_conductor' Hacs (eq_sym Hrouted_conductor)).
        destruct Hpositive_routed as [Hrouted_pending Hrouted_acs].
        eapply IH.
        {
          exact Hcfg.
        }
        {
          exact Hrouted_pending.
        }
        {
          exact Hrouted_acs.
        }
        {
          symmetry.
          exact Hrouted_rest.
        }
        {
          exact Hin.
        }
      }
    }
    {
      eapply IH; eauto.
    }
  Qed.

  Lemma cadence_finish_chorus_step_open_timer_canonical
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    acs_conductor_config_wf conductor_config ->
    acs_conductor_pending_decisions_positive conductor_config conductor ->
    cadence_acs_state_positive acs ->
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now mcp_outputs
      chorus conductor acs =
      (outputs, st', sent, timers) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
    slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    intros Hcfg Hpending Hacs Hfinish Hin.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs) as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent routed_timers].
    inversion Hfinish; subst; clear Hfinish.
    eapply cadence_feed_chorus_completions_open_timer_canonical.
    {
      exact Hcfg.
    }
    {
      exact Hpending.
    }
    {
      exact Hacs.
    }
    {
      symmetry.
      exact Hrouted.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_honest_net_handler_full_open_timer_canonical
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    acs_conductor_config_wf conductor_config ->
    cadence_local_state_positive st ->
    cadence_honest_net_handler_full
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st =
      (outputs, st', sent, timers) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
    slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    intros Hcfg [Hpending Hacs] Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg].
    {
      simpl in Hhandler.
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs_h st_h] routed_sent] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_feed_chorus_completions_open_timer_canonical.
      {
        exact Hcfg.
      }
      {
        exact Hpending.
      }
      {
        exact Hacs.
      }
      {
        reflexivity.
      }
      {
        exact Hin.
      }
    }
    {
      simpl in Hhandler.
      destruct
        (@cadence_acs_handle_message
           Validator _ validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs_handler.
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs (cls_chorus st)
           (cls_conductor st) acs')
        as [[outputs_h st_h] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_open_timer_canonical.
      {
        exact Hcfg.
      }
      {
        exact Hpending.
      }
      {
        eapply cadence_acs_handle_message_outputs_positive.
        exact Hacs_handler.
      }
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_open_timer_canonical
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (s : SlotT) (not_before : LocalTime) :
    acs_conductor_config_wf conductor_config ->
    cadence_acs_median_preserves_positive ->
    cadence_local_state_positive st ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate
      valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st =
      (outputs, st', sent, timers) ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s)) timers ->
    slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    intros Hcfg Hmedian [Hpending Hacs] Hhandler Hin.
    destruct tm as [chorus_timer | open_slot | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_mvba_input
           try_fast_commit_certificate try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      apply in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      {
        exfalso.
        eapply wrap_mcp_timer_commands_no_open_slot.
        exact Hin.
      }
      {
        eapply cadence_finish_chorus_step_open_timer_canonical.
        {
          exact Hcfg.
        }
        {
          exact Hpending.
        }
        {
          exact Hacs.
        }
        {
          exact Hfinish.
        }
        {
          exact Hin.
        }
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate conductor_config
           me (slot_number open_slot)
           (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (cadence_finish_chorus_step
           (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[outputs0 st0] routed_sent] routed_timers] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      apply in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      {
        exfalso.
        eapply wrap_mcp_timer_commands_no_open_slot.
        exact Hin.
      }
      {
        eapply cadence_finish_chorus_step_open_timer_canonical.
        {
          exact Hcfg.
        }
        {
          exact Hpending.
        }
        {
          exact Hacs.
        }
        {
          exact Hfinish.
        }
        {
          exact Hin.
        }
      }
    }
    {
      eapply cadence_honest_timer_handler_acs_decide_open_timer_canonical.
      {
        exact Hcfg.
      }
      {
        exact Hpending.
      }
      {
        exact Hmedian.
      }
      {
        exact Hacs.
      }
      {
        exact Hhandler.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_preserves_mcp_output
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (out : McpOutputT)
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    In out mcp_outputs ->
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now mcp_outputs
      chorus conductor acs =
      (cadence_outputs, st', sent, timers) ->
    In (COutputChorus out) cadence_outputs.
  Proof.
    intros Hin Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    destruct
      (cadence_feed_chorus_completions
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timers].
    inversion Hfinish; subst; clear Hfinish.
    apply in_or_app.
    left.
    apply in_map.
    exact Hin.
  Qed.

End McpCadenceProtocolProofs.
