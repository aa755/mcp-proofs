(**
  Liveness of the executable Cadence/Conductor--Chorus composition.

  This file connects the composed handlers to the standalone Chorus liveness
  proof.  The first layer below derives local timer facts from real Conductor
  outputs in a Cadence execution.  Later layers derive Conductor recovery and
  slot opening from ACS callbacks, project each recovered slot to standalone
  Chorus, and transfer bounded-time finalization and visible-log progress back
  to Cadence.

  Most names in these HTML files are hyperlinks to their definitions.
*)

From Stdlib Require Import
  Arith Bool Classical ClassicalDescription List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_periodic_config.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_acs_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_trace_observations.
Require Import monad.proofs.consensus.mcp.mcp_cadence_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_cadence_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_chorus_projection.
Require Import monad.proofs.consensus.mcp.mcp_cadence_chorus_projection_proofs.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section GenericRecurringTimerFairness.
  Context {timed_params : TimedParams}.
  #[local] Existing Instance timed_protocol_params.
  #[local] Existing Instance timed_environment_params.

  Let EventT : Type := @timed_event timed_params.

  Lemma timed_event_list_latest
      (events : list EventT) :
    events <> [] ->
    exists latest,
      In latest events /\
      forall ev,
        In ev events ->
        te_time ev <= te_time latest.
  Proof.
    induction events as [|ev rest IH].
    {
      intros Hnonempty.
      exfalso.
      exact (Hnonempty eq_refl).
    }
    destruct rest as [|next rest'].
    {
      intros _.
      exists ev.
      split.
      {
        left.
        reflexivity.
      }
      {
        intros ev' Hin.
        simpl in Hin.
        destruct Hin as [Heq | []].
        subst ev'.
        lia.
      }
    }
    intros _.
    assert (Hrest_nonempty : next :: rest' <> []) by discriminate.
    destruct (IH Hrest_nonempty) as [latest [Hlatest_in Hlatest_max]].
    destruct (Nat.leb (te_time ev) (te_time latest))
      eqn:Hchoose_rest.
    {
      apply Nat.leb_le in Hchoose_rest.
      exists latest.
      split.
      {
        simpl.
        right.
        exact Hlatest_in.
      }
      {
        intros ev' Hin.
        simpl in Hin.
        destruct Hin as [Heq | Hin_rest].
        {
          subst ev'.
          exact Hchoose_rest.
        }
        {
          apply Hlatest_max.
          exact Hin_rest.
        }
      }
    }
    {
      apply Nat.leb_gt in Hchoose_rest.
      exists ev.
      split.
      {
        simpl.
        left.
        reflexivity.
      }
      {
        intros ev' Hin.
        simpl in Hin.
        destruct Hin as [Heq | Hin_rest].
        {
          subst ev'.
          lia.
        }
        {
          pose proof (Hlatest_max ev' Hin_rest) as Htime.
          lia.
        }
      }
    }
  Qed.

  Lemma timed_step_timer_event_from_pending_due
      (net net' : @timed_network timed_params)
      (ev : EventT)
      (h : name)
      (tm : timer_payload) :
    timed_step net net' ev ->
    event_timer h tm ev ->
    exists scheduled,
      In scheduled (tn_timers net) /\
      st_owner scheduled = h /\
      st_timer scheduled = tm /\
      st_deadline scheduled <= local_time h (te_time ev).
  Proof.
    intros Hstep Htimer.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h' inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h' inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h' outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ].
    {
      simpl in Htimer.
      destruct timer_commands; contradiction.
    }
    all: simpl in Htimer; try contradiction.
    destruct Htimer as [Howner Htm].
    subst h tm.
    exists scheduled.
    split.
    {
      rewrite Htimers.
      apply in_app_iff.
      right.
      simpl.
      left.
      reflexivity.
    }
    split.
    {
      reflexivity.
    }
    split.
    {
      reflexivity.
    }
    {
      change
        (st_deadline scheduled <=
          local_time (st_owner scheduled) event_time).
      exact Hhandler.
    }
  Qed.

  Lemma initialized_timer_event_scheduled_before_due
      (tr : list EventT)
      (net : @timed_network timed_params)
      (ev_fire : EventT)
      (h : name)
      (tm : timer_payload) :
    initialized_timed_execution tr net ->
    In ev_fire tr ->
    event_timer h tm ev_fire ->
    exists deadline ev_sched,
      In ev_sched tr /\
      event_schedules_timer h deadline tm ev_sched /\
      te_time ev_sched < te_time ev_fire /\
      deadline <= local_time h (te_time ev_fire).
  Proof.
    intros Hexec Hin_fire Htimer.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         timed_params
         (@timed_init_network timed_params) net tr ev_fire
         Hexec Hin_fire)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep _Hsuffix]]]]]]].
    destruct
      (@timed_step_timer_event_from_pending_due
         net_before net_after ev_fire h tm Hstep Htimer)
      as [scheduled
        [Hin_pending [Howner [Htm Hdeadline_due]]]].
    destruct
      (@timed_step_star_timers_post_source
         timed_params
         (@timed_init_network timed_params) net_before pre
         scheduled Hprefix Hin_pending)
      as [Hin_initial | [ev_sched [Hin_sched Hscheduled]]].
    {
      unfold timed_init_network in Hin_initial.
      simpl in Hin_initial.
      contradiction.
    }
    {
      exists (st_deadline scheduled), ev_sched.
      repeat split.
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_sched.
      }
      {
        rewrite Howner in Hscheduled.
        rewrite Htm in Hscheduled.
        exact Hscheduled.
      }
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             timed_params
             (@timed_init_network timed_params)
             net_before pre ev_sched Hprefix Hin_sched)
          as [_ Hschedule_time].
        destruct (timed_step_time Hstep) as [Hstep_time _].
        lia.
      }
      {
        exact Hdeadline_due.
      }
    }
  Qed.
End GenericRecurringTimerFairness.

Section McpCadenceLivenessProofs.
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

  Let SlotT : Type := @Slot Validator.
  Let ProposalT : Type := @Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Share Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpInputT : Type :=
    @McpInput Validator Payload Root Sig MvbaCert.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpLocalStateT : Type :=
    @McpLocalState
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let CadenceOutputT : Type := @CadenceOutput Validator Payload Root Sig.
  Let CadenceTimerT : Type := @CadenceTimer Validator.
  Let CadenceLocalStateT : Type :=
    @CadenceLocalState
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.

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
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator ->
    list VoteMessageT -> list ChunkMessageT -> option (Root * Sig).

  Variable sign_proposal_root : Validator -> SlotT -> Root -> Sig.
  Variable sign_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.
  Variable sign_commit_entries :
    Validator -> SlotT -> list EntryT -> Sig.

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

  Variable conductor_config : @AcsConductorConfig Validator.
  Variable acs_decision_delay : LocalTime.
  Variable cadence_byzantine_init : Validator -> CadenceByzantineData.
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

  Definition cadence_schedule_outputs_after_slot_start
      (outputs : list CadenceOutputT) : Prop :=
    forall s deadline,
      In
        (COutputConductor (AcsCOutputScheduleOpen s deadline))
        outputs ->
      slot_start (acs_conductor_network_delta conductor_config) s +
        acs_conductor_clock_epsilon conductor_config <= deadline.

  Definition conductor_schedule_outputs_after_slot_start
      (outputs : list (@AcsConductorOutput Validator)) : Prop :=
    forall s deadline,
      In (AcsCOutputScheduleOpen s deadline) outputs ->
      slot_start (acs_conductor_network_delta conductor_config) s +
        acs_conductor_clock_epsilon conductor_config <= deadline.

  Lemma cadence_route_conductor_schedule_outputs_after_slot_start
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (outputs : list CadenceOutputT)
      (timers : list (timer_command CadenceTimerT)) :
    conductor_schedule_outputs_after_slot_start conductor_outputs ->
    @cadence_route_conductor_schedule_outputs
      Validator Payload Root Sig conductor_outputs =
      (outputs, timers) ->
    cadence_schedule_outputs_after_slot_start outputs.
  Proof.
    intros Hafter Hroute s deadline Hin.
    pose proof
      (cadence_route_conductor_schedule_outputs_conductor_output_source_local
         conductor_outputs
         (cadence_outputs:=outputs) (timers:=timers)
         (AcsCOutputScheduleOpen s deadline)
         Hroute Hin)
      as Hsource.
    exact (Hafter s deadline Hsource).
  Qed.

  Lemma cadence_feed_acs_decisions_after_slot_start
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list CadenceOutputT)
      (timers : list (timer_command CadenceTimerT)) :
    @cadence_feed_acs_decisions
      Validator Payload Root Sig conductor_config
      now acs_outputs conductor =
      (outputs, conductor', timers) ->
    cadence_schedule_outputs_after_slot_start outputs.
  Proof.
    revert conductor outputs conductor' timers.
    induction acs_outputs as [|acs_output rest IH];
      intros conductor outputs conductor' timers Hfeed.
    {
      simpl in Hfeed.
      inversion Hfeed; subst.
      intros s deadline Hin.
      contradiction.
    }
    {
      destruct acs_output as [window pairs].
      simpl in Hfeed.
      destruct
        (acs_conductor_after_decision
           conductor_config window pairs now conductor)
        as [conductor_outputs conductor_after] eqn:Hdecision.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig conductor_outputs)
        as [scheduled_outputs scheduled_timers] eqn:Hrouted.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config
           now rest conductor_after)
        as [[rest_outputs conductor_after_rest] rest_timers]
        eqn:Hrest.
      inversion Hfeed; subst outputs conductor' timers; clear Hfeed.
      intros s deadline Hin.
      simpl in Hin.
      destruct Hin as [Hdecision_output | Hin].
      {
        discriminate Hdecision_output.
      }
      apply in_app_iff in Hin.
      destruct Hin as [Hin_scheduled | Hin_rest].
      {
        assert
          (Hsource :
            In
              (AcsCOutputScheduleOpen s deadline)
              conductor_outputs).
        {
          eapply
            cadence_route_conductor_schedule_outputs_conductor_output_source_local.
          {
            exact Hrouted.
          }
          {
            exact Hin_scheduled.
          }
        }
        eapply
          acs_conductor_handle_input_schedule_open_after_slot_start.
        {
          change
            (acs_conductor_handle_input
               conductor_config
               (AcsCInputAcsDecided window pairs now)
               conductor =
             (conductor_outputs, conductor_after))
            in Hdecision.
          exact Hdecision.
        }
        {
          exact Hsource.
        }
      }
      {
        exact
          ((IH conductor_after rest_outputs conductor_after_rest
              rest_timers Hrest)
             s deadline Hin_rest).
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_after_slot_start
      (me : Validator)
      (now : LocalTime)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (routed :
        @CadenceRoutingState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert) :
    conductor_schedule_outputs_after_slot_start conductor_outputs ->
    @cadence_route_conductor_outputs
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config
      acs_decision_delay me now conductor_outputs conductor acs =
      routed ->
    cadence_schedule_outputs_after_slot_start (cr_outputs routed).
  Proof.
    revert conductor acs routed.
    induction conductor_outputs as [|conductor_output rest IH];
      intros conductor acs routed Hafter Hroute.
    {
      simpl in Hroute.
      subst routed.
      intros s deadline Hin.
      contradiction.
    }
    assert
      (Hafter_rest :
        conductor_schedule_outputs_after_slot_start rest).
    {
      intros s deadline Hin.
      apply Hafter.
      simpl.
      right.
      exact Hin.
    }
    destruct conductor_output as [s0 deadline0 | window first_slot].
    {
      cbn [cadence_route_conductor_outputs] in Hroute.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config
           acs_decision_delay me now rest conductor acs)
        as routed_rest eqn:Hrouted_rest.
      inversion Hroute; subst routed.
      intros s deadline Hin.
      simpl in Hin.
      destruct Hin as [Hhead | Hin_rest].
      {
        inversion Hhead; subst s deadline.
        apply Hafter.
        simpl.
        left.
        reflexivity.
      }
      {
        exact
          ((IH conductor acs routed_rest Hafter_rest
              (eq_sym Hrouted_rest))
             s deadline Hin_rest).
      }
    }
    {
      cbn [cadence_route_conductor_outputs] in Hroute.
      destruct
        (cadence_acs_handle_input
           validators me
           (CAcsInputPropose window first_slot) acs)
        as [[acs_outputs acs_after] acs_sent] eqn:Hacs.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config
           now acs_outputs conductor)
        as [[decision_outputs conductor_after] decision_timers]
        eqn:Hdecisions.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config
           acs_decision_delay me now rest conductor_after acs_after)
        as routed_rest eqn:Hrouted_rest.
      inversion Hroute; subst routed.
      intros s deadline Hin.
      simpl in Hin.
      destruct Hin as [Hhead | Hin].
      {
        discriminate Hhead.
      }
      apply in_app_iff in Hin.
      destruct Hin as [Hin_decision | Hin_rest].
      {
        exact
          ((cadence_feed_acs_decisions_after_slot_start
              now acs_outputs conductor Hdecisions)
             s deadline Hin_decision).
      }
      {
        exact
          ((IH conductor_after acs_after routed_rest Hafter_rest
              (eq_sym Hrouted_rest))
             s deadline Hin_rest).
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_after_slot_start
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (routed :
        @CadenceRoutingState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert) :
    @cadence_feed_chorus_completions
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config
      acs_decision_delay me now mcp_outputs conductor acs =
      routed ->
    cadence_schedule_outputs_after_slot_start (cr_outputs routed).
  Proof.
    revert conductor acs routed.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs routed Hfeed.
    {
      simpl in Hfeed.
      subst routed.
      intros s deadline Hin.
      contradiction.
    }
    destruct mcp_output as
      [proposal_vector | log | proposal_vector | opened |
       completed_slot | mvba_slot metablock];
      cbn [cadence_feed_chorus_completions acs_conductor_handle_input]
        in Hfeed;
      try (eapply IH; exact Hfeed).
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config
         acs_decision_delay me now conductor_outputs conductor_after acs)
      as routed_conductor eqn:Hrouted_conductor.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config
         acs_decision_delay me now rest
         (cr_conductor routed_conductor) (cr_acs routed_conductor))
      as routed_rest eqn:Hrouted_rest.
    inversion Hfeed; subst routed.
    intros s deadline Hin.
    simpl in Hin.
    apply in_app_iff in Hin.
    destruct Hin as [Hin_conductor | Hin_rest].
    {
      eapply
        (cadence_route_conductor_outputs_after_slot_start
           me now conductor_after acs).
      {
        intros s0 deadline0 Hin0.
        eapply
          acs_conductor_handle_input_schedule_open_after_slot_start.
        {
          change
            (acs_conductor_handle_input
               conductor_config
               (AcsCInputCompleted completed_slot now)
               conductor =
             (conductor_outputs, conductor_after))
            in Hcompletion.
          exact Hcompletion.
        }
        {
          exact Hin0.
        }
      }
      {
        exact (eq_sym Hrouted_conductor).
      }
      {
        exact Hin_conductor.
      }
    }
    {
      exact
        ((IH (cr_conductor routed_conductor)
            (cr_acs routed_conductor) routed_rest
            (eq_sym Hrouted_rest))
           s deadline Hin_rest).
    }
  Qed.

  Lemma cadence_finish_chorus_step_after_slot_start
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    @cadence_finish_chorus_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config
      acs_decision_delay me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    cadence_schedule_outputs_after_slot_start outputs.
  Proof.
    intros Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config
         acs_decision_delay me now mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers.
    intros s deadline Hin.
    simpl in Hin.
    apply in_app_iff in Hin.
    destruct Hin as [Hin_chorus | Hin_routed].
    {
      apply in_map_iff in Hin_chorus.
      destruct Hin_chorus as [mcp_output [Houtput _]].
      discriminate Houtput.
    }
    {
      eapply
        (cadence_feed_chorus_completions_after_slot_start
           me now mcp_outputs conductor acs).
      {
        exact (eq_sym Hrouted).
      }
      {
        exact Hin_routed.
      }
    }
  Qed.

  Lemma cadence_finish_acs_step_after_slot_start
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    cadence_schedule_outputs_after_slot_start outputs.
  Proof.
    intros Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig conductor_config
         now acs_outputs conductor)
      as [[decision_outputs conductor_after] timer_commands]
      eqn:Hdecisions.
    inversion Hfinish; subst outputs st' timers.
    eapply cadence_feed_acs_decisions_after_slot_start.
    exact Hdecisions.
  Qed.

  Lemma cadence_honest_net_handler_after_slot_start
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
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st =
      (outputs, st', sent) ->
    cadence_schedule_outputs_after_slot_start outputs.
  Proof.
    intros Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus_after] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus_after (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_after] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent.
      eapply cadence_finish_chorus_step_after_slot_start.
      exact Hfinish.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs_after] acs_sent] eqn:Hacs.
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs_after)
        as [[cadence_outputs cadence_after] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent.
      eapply cadence_finish_acs_step_after_slot_start.
      exact Hfinish.
    }
  Qed.

  Lemma cadence_honest_input_handler_after_slot_start
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_schedule_outputs_after_slot_start outputs.
  Proof.
    intros Hhandler.
    destruct inp as [proposal | now mvba_slot metablock certificate];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus_after] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst outputs st' sent.
      intros s deadline Hin.
      apply in_map_iff in Hin.
      destruct Hin as [mcp_output [Houtput _]].
      discriminate Houtput.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision mvba_slot metablock certificate)
           (cls_chorus st))
        as [[mcp_outputs chorus_after] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus_after (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_after] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent.
      eapply cadence_finish_chorus_step_after_slot_start.
      exact Hfinish.
    }
  Qed.

  Lemma cadence_honest_startup_handler_after_slot_start
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_schedule_outputs_after_slot_start outputs.
  Proof.
    intros Hhandler.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor_after] eqn:Hstartup.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor_after (cls_acs st))
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent routed_timers].
    inversion Hhandler; subst outputs st' sent timers.
    eapply
      (cadence_route_conductor_outputs_after_slot_start
         me 0 conductor_after (cls_acs st)
         (routed:=
           {|
             cr_outputs := routed_outputs;
             cr_conductor := routed_conductor;
             cr_acs := routed_acs;
             cr_sent := routed_sent;
             cr_timer_commands := routed_timers;
           |})).
    {
      intros s deadline Hin.
      eapply acs_conductor_startup_schedule_open_after_slot_start.
      unfold
        mcp_conductor_acs_theorem_statements.acs_conductor_event_output,
        mcp_conductor_acs_theorem_statements.acs_conductor_startup_event.
      rewrite Hstartup.
      simpl.
      exact Hin.
    }
    {
      exact (eq_sym Hrouted).
    }
  Qed.

  Lemma cadence_honest_timer_handler_after_slot_start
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
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st =
      (outputs, st', sent, timers) ->
    cadence_schedule_outputs_after_slot_start outputs.
  Proof.
    intros Hhandler.
    destruct tm as [chorus_timer | opened_slot | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus_after] mcp_sent] mcp_timers] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus_after (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_after] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers.
      eapply cadence_finish_chorus_step_after_slot_start.
      exact Hfinish.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number opened_slot)
           (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus_after] mcp_sent] mcp_timers] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus_after (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_after] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers.
      eapply cadence_finish_chorus_step_after_slot_start.
      exact Hfinish.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs_after] eqn:Hacs.
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs_after)
        as [[cadence_outputs cadence_after] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers.
      eapply cadence_finish_acs_step_after_slot_start.
      exact Hfinish.
    }
  Qed.

  Lemma cadence_timed_step_honest_schedule_output_after_slot_start
      (net net' : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (st : CadenceLocalStateT)
      (s : SlotT)
      (deadline : LocalTime) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadenceTimedParamsT
      v (COutputConductor (AcsCOutputScheduleOpen s deadline)) ev ->
    slot_start (acs_conductor_network_delta conductor_config) s +
      acs_conductor_clock_epsilon conductor_config <= deadline.
  Proof.
    intros Hstep Hstate Hout.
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
        new_packets next_id' Htime Htimers Hstarted_owner
        Hdeadline_due Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      cbn
        [net_handlers input_handlers input_timer_commands startup_handler
         handle_timer local_time environment_local_time
         timed_protocol_params timed_environment_params
         CadenceTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *;
      autorewrite with timed_network_state in *;
      simpl in Hout.
    {
      match type of Hout with
      | context[match ?computed_commands with [] => _ | _ :: _ => _ end] =>
          destruct computed_commands as [| timer_command0 timer_commands0]
            eqn:Htimer_commands_shape
      end.
      all: simpl in Hout.
      all: destruct Hout as [Hdst Hout].
      all: subst v.
      all: rewrite Hstate in Hhandler.
      all: cbn in Hhandler.
      all: cbv beta iota zeta delta [cadence_honest_net_handler]
        in Hhandler.
      all: remember
        (cadence_honest_net_handler_full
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
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st)
        as full_result eqn:Hfull_result.
      all: destruct full_result as [[[outputs_h st_h] sent_h] timers_h].
      all: cbn in Hhandler.
      all: inversion Hhandler; subst.
      all:
        assert
          (Hhonest :
            cadence_honest_net_handler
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
              (local_clock (tp_dst p) event_time)
              (tp_dst p) (tp_src p) (tp_body p) st =
            (outputs, st_h, sent));
        [ unfold cadence_honest_net_handler;
          rewrite <- Hfull_result;
          reflexivity
        | pose proof
            (cadence_honest_net_handler_after_slot_start
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st Hhonest)
            as Hafter;
          exact (Hafter s deadline Hout) ].
    }
    {
      destruct Hout as [Heq Hout].
      subst h.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      remember
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           v inp st)
        as input_result eqn:Hhonest.
      destruct input_result as [[outputs_h st_h] sent_h].
      cbn in Hhandler.
      inversion Hhandler; subst.
      assert
        (Hhonest_handler :
          cadence_honest_input_handler
            validators decrypt_share recover_proposals fast_certificate_shares
            sign_fallback_entry sign_commit_entries
            valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
            conductor_config acs_decision_delay
            v inp st =
          (outputs, st_h, sent)).
      {
        rewrite <- Hhonest.
        reflexivity.
      }
      pose proof
        (cadence_honest_input_handler_after_slot_start
           v inp st Hhonest_handler)
        as Hafter.
      exact (Hafter s deadline Hout).
    }
    {
      destruct Hout as [Heq Hout].
      subst h.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      remember
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           v inp st)
        as input_result eqn:Hhonest.
      destruct input_result as [[outputs_h st_h] sent_h].
      cbn in Hhandler.
      inversion Hhandler; subst.
      assert
        (Hhonest_handler :
          cadence_honest_input_handler
            validators decrypt_share recover_proposals fast_certificate_shares
            sign_fallback_entry sign_commit_entries
            valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
            conductor_config acs_decision_delay
            v inp st =
          (outputs, st_h, sent)).
      {
        rewrite <- Hhonest.
        reflexivity.
      }
      pose proof
        (cadence_honest_input_handler_after_slot_start
           v inp st Hhonest_handler)
        as Hafter.
      exact (Hafter s deadline Hout).
    }
    {
      destruct Hout as [Heq Hout].
      subst h.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      remember
        (cadence_route_conductor_outputs
           validators conductor_config acs_decision_delay v 0
           (map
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
           (cls_acs st))
        as routed eqn:Hrouted.
      destruct routed as
        [routed_outputs routed_conductor routed_acs routed_sent routed_timers].
      cbn in Hhandler.
      inversion Hhandler; subst.
      assert
        (Hhonest_handler :
          cadence_honest_startup_handler
            validators conductor_config acs_decision_delay v st =
          (outputs,
           {|
             cls_chorus := cls_chorus st;
             cls_conductor := routed_conductor;
             cls_acs := routed_acs;
           |},
           sent, timer_commands)).
      {
        unfold cadence_honest_startup_handler.
        cbn [acs_conductor_startup].
        rewrite <- Hrouted.
        reflexivity.
      }
      pose proof
        (cadence_honest_startup_handler_after_slot_start Hhonest_handler)
        as Hafter.
      exact (Hafter s deadline Hout).
    }
    {
      destruct Hout as [Howner Hout].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@cadence_honest_timer_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           try_fallback_metablock
           conductor_config acs_decision_delay
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st)
        as [[[outputs_h st_h] sent_h] timers_h] eqn:Hhonest.
      inversion Hhandler; subst.
      pose proof
        (cadence_honest_timer_handler_after_slot_start
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st Hhonest)
        as Hafter.
      exact (Hafter s deadline Hout).
    }
    {
      contradiction.
    }
    {
      contradiction.
    }
  Qed.

  (**
    A real honest Conductor schedule output in an initialized Cadence trace
    schedules the matching local open-slot timer in that same event.

    The handler-level direction is
    [cadence_timed_step_honest_schedule_output_schedules_open_timer].  This
    lemma supplies its execution-prefix and honest-state-shape premises.
  *)
  Lemma cadence_honest_schedule_output_schedules_open_timer
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator) (s : SlotT) (deadline : LocalTime) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    node_is_honest v = true ->
    In ev tr ->
    @event_outputs CadenceTimedParamsT
      v (COutputConductor (AcsCOutputScheduleOpen s deadline)) ev ->
    @event_schedules_timer CadenceTimedParamsT
      v deadline (CTimerOpenSlot s) ev.
  Proof.
    intros Hexec Hhonest Hin Houtput.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT) net tr ev
         Hexec Hin)
      as [prefix [suffix [net_before [net_after
        [_Htrace [Hprefix [Hstep _Hsuffix]]]]]]].
    assert
      (Hinitial :
        tn_state (@timed_init_network CadenceTimedParamsT) v =
        CadenceHonestNodeState
          (@cadence_initial_local_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert)).
    {
      replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert
             CadenceByzantineData
             node_is_honest cadence_byzantine_init v)
        by reflexivity.
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before) (tr:=prefix)
         (st:=cadence_initial_local_state) v Hprefix Hinitial)
      as [st_before Hstate_before].
    eapply cadence_timed_step_honest_schedule_output_schedules_open_timer.
    {
      exact Hstep.
    }
    {
      exact Hstate_before.
    }
    {
      exact Houtput.
    }
  Qed.

  Lemma cadence_honest_schedule_output_after_slot_start
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator) (s : SlotT) (deadline : LocalTime) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    node_is_honest v = true ->
    In ev tr ->
    @event_outputs CadenceTimedParamsT
      v (COutputConductor (AcsCOutputScheduleOpen s deadline)) ev ->
    slot_start (acs_conductor_network_delta conductor_config) s +
      acs_conductor_clock_epsilon conductor_config <= deadline.
  Proof.
    intros Hexec Hhonest Hin Houtput.
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) ev v
         Hexec Hin Hhonest)
      as [pre [post [net_before [net_after [st_before
        [_Htr [_Hprefix [Hstep [_Hsuffix Hstate_before]]]]]]]]].
    eapply cadence_timed_step_honest_schedule_output_after_slot_start.
    {
      exact Hstep.
    }
    {
      exact Hstate_before.
    }
    {
      exact Houtput.
    }
  Qed.

  Lemma cadence_open_slot_timer_firing_has_prior_conductor_output_due
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (ev_fire : CadenceEventT)
      (v : Validator) (s : SlotT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    node_is_honest v = true ->
    In ev_fire tr ->
    cadence_open_slot_timer_event v s ev_fire ->
    exists deadline ev_sched,
      In ev_sched tr /\
      @event_schedules_timer
        CadenceTimedParamsT v deadline (CTimerOpenSlot s) ev_sched /\
      @event_outputs
        CadenceTimedParamsT v
        (COutputConductor (AcsCOutputScheduleOpen s deadline))
        ev_sched /\
      te_time ev_sched < te_time ev_fire /\
      deadline <= local_clock v (te_time ev_fire).
  Proof.
    intros Hexec Hhonest Hin_fire Htimer_fire.
    assert
      (Htimer :
        @event_timer CadenceTimedParamsT
          v (CTimerOpenSlot s) ev_fire).
    {
      change
        (@event_timer CadenceTimedParamsT
          v (CTimerOpenSlot s) ev_fire)
        in Htimer_fire.
      exact Htimer_fire.
    }
    destruct
      (@initialized_timer_event_scheduled_before_due
         CadenceTimedParamsT tr net ev_fire
         v (CTimerOpenSlot s) Hexec Hin_fire Htimer)
      as [deadline [ev_sched
        [Hin_sched [Hscheduled [Hbefore Hdeadline_due]]]]].
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) ev_sched v
         Hexec Hin_sched Hhonest)
      as [pre [post [net_before [net_after [st_before
        [_Htr [_Hprefix [Hstep [_Hsuffix Hstate_before]]]]]]]]].
    exists deadline, ev_sched.
    repeat split.
    {
      exact Hin_sched.
    }
    {
      exact Hscheduled.
    }
    {
      eapply cadence_timed_step_honest_open_timer_schedule_outputs_conductor.
      {
        exact Hstep.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hscheduled.
      }
    }
    {
      exact Hbefore.
    }
    {
      exact Hdeadline_due.
    }
  Qed.

  (**
    Generic bounded-skew adapter for a scheduled one-shot timer.

    At global time [max(schedule_time, local_deadline) + clock_epsilon],
    bounded skew guarantees that the owner's local clock has reached the local
    deadline.  If this timer instance already fired, that earlier event is the
    witness; otherwise [bounded_local_timer_fairness] supplies a firing within
    [timer_lag].
  *)
  Lemma cadence_scheduled_timer_fires_with_bounded_skew
      (Eligible : Validator -> Prop)
      (tr : list CadenceEventT) (end_time : GlobalTime)
      (clock_skew timer_lag : nat)
      (v : Validator) (deadline : LocalTime) (tm : CadenceTimerT)
      (ev_sched : CadenceEventT) :
    @bounded_clock_skew CadenceTimedParamsT Eligible clock_skew ->
    @bounded_local_timer_fairness
      CadenceTimedParamsT timer_lag tr end_time ->
    Eligible v ->
    In ev_sched tr ->
    @event_schedules_timer CadenceTimedParamsT
      v deadline tm ev_sched ->
    Nat.max (te_time ev_sched) deadline + clock_skew + timer_lag <=
      end_time ->
    exists ev_fire,
      In ev_fire tr /\
      @event_timer CadenceTimedParamsT v tm ev_fire /\
      te_time ev_fire <=
        Nat.max (te_time ev_sched) deadline + clock_skew + timer_lag.
  Proof.
    intros Hskew Hfair Heligible Hin_sched Hscheduled Hend.
    set
      (due_time :=
        Nat.max (te_time ev_sched) deadline + clock_skew).
    destruct
      (classic
         (@timer_fired_after_schedule_before
            CadenceTimedParamsT v tm due_time ev_sched tr))
      as [Hfired | Hnot_fired].
    {
      destruct Hfired as
        [ev_fire [Hin_fire [Htimer [_Hafter Hbefore]]]].
      exists ev_fire.
      repeat split; try assumption.
      subst due_time.
      lia.
    }
    {
      assert (Hsched_due : te_time ev_sched <= due_time).
      {
        subst due_time.
        lia.
      }
      assert
        (Hlocal_due :
          deadline <= @local_time CadenceTimedParamsT v due_time).
      {
        destruct (Hskew v due_time Heligible) as [_Hfast Hslow].
        subst due_time.
        lia.
      }
      destruct
        (Hfair
           v deadline tm ev_sched due_time
           Hin_sched Hscheduled Hsched_due Hlocal_due Hnot_fired Hend)
        as [ev_fire [Hin_fire [Htimer [_Hdue Hbefore]]]].
      exists ev_fire.
      repeat split; try assumption.
    }
  Qed.

  (**
    A fair firing of a Conductor-scheduled open timer reaches the executable
    slot-opening branch unless that validator has already marked the slot
    opened, completed, or skipped.

    The conclusion exposes the real execution split and the honest local state
    immediately before the firing.  In particular, the final disjunction is a
    fact about that state or the output of that exact [timed_step]; it is not a
    trace-level assumption that the slot opens.
  *)
  Lemma cadence_scheduled_slot_timer_reaches_open_or_prior_mark
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (clock_skew timer_lag : nat)
      (v : Validator) (slot_no : nat) (deadline : LocalTime)
      (ev_sched : CadenceEventT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @bounded_clock_skew
      CadenceTimedParamsT
      (@cadence_honest_node Validator node_is_honest) clock_skew ->
    @bounded_local_timer_fairness
      CadenceTimedParamsT timer_lag tr (tn_time net) ->
    node_is_honest v = true ->
    0 < slot_no ->
    In ev_sched tr ->
    @event_outputs CadenceTimedParamsT
      v
      (COutputConductor
         (AcsCOutputScheduleOpen
            (acs_slot_at conductor_config slot_no) deadline))
      ev_sched ->
    Nat.max (te_time ev_sched) deadline + clock_skew + timer_lag <=
      tn_time net ->
    exists
      (pre post : list CadenceEventT)
      (net_before net_after : CadenceNetworkT)
      (ev_fire : CadenceEventT) (st_before : CadenceLocalStateT),
      tr = pre ++ ev_fire :: post /\
      @timed_step_star CadenceTimedParamsT
        (@timed_init_network CadenceTimedParamsT) net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev_fire /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      @event_timer CadenceTimedParamsT
        v (CTimerOpenSlot (acs_slot_at conductor_config slot_no)) ev_fire /\
      te_time ev_fire <=
        Nat.max (te_time ev_sched) deadline + clock_skew + timer_lag /\
      (slot_number_opened
         slot_no (mls_open_slots (cls_chorus st_before)) = true \/
       slot_number_completed
         slot_no (mls_completed_slots (cls_chorus st_before)) = true \/
       slot_number_skipped
         slot_no (mls_skipped_slots (cls_chorus st_before)) = true \/
       @event_outputs CadenceTimedParamsT
         v
         (COutputChorus
            (MOutputOpened (acs_slot_at conductor_config slot_no)))
         ev_fire).
  Proof.
    intros Hexec Hsafety Hskew Hfair Hhonest Hslot_positive
      Hin_sched Hschedule_output Hend.
    assert
      (Hschedules :
        @event_schedules_timer CadenceTimedParamsT
          v deadline
          (CTimerOpenSlot (acs_slot_at conductor_config slot_no))
          ev_sched).
    {
      eapply cadence_honest_schedule_output_schedules_open_timer;
        eauto.
    }
    destruct
      (cadence_scheduled_timer_fires_with_bounded_skew
         (Eligible:=@cadence_honest_node Validator node_is_honest)
         (tr:=tr) (end_time:=tn_time net)
         (clock_skew:=clock_skew) (timer_lag:=timer_lag)
         (v:=v) (deadline:=deadline)
         (tm:=CTimerOpenSlot (acs_slot_at conductor_config slot_no))
         (ev_sched:=ev_sched)
         Hskew Hfair Hhonest Hin_sched Hschedules Hend)
      as [ev_fire [Hin_fire [Htimer_fire Hfire_time]]].
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT) net tr ev_fire
         Hexec Hin_fire)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    assert
      (Hopen_timer :
        cadence_open_slot_timer_event
          v (acs_slot_at conductor_config slot_no) ev_fire).
    {
      exact Htimer_fire.
    }
    destruct
      (cadence_open_slot_timer_firing_has_prior_conductor_output
         (tr:=tr) (net:=net)
         ev_fire v (acs_slot_at conductor_config slot_no)
         Hexec Hhonest Hin_fire Hopen_timer)
      as [prior_deadline [ev_prior
        [Hin_prior [_Hschedules_prior
          [Hschedule_prior Hprior_time]]]]].
    assert (Hin_prior_prefix : In ev_prior pre).
    {
      eapply cadence_event_strictly_before_split_in_prefix.
      {
        exact Htr.
      }
      {
        exact Hstep.
      }
      {
        exact Hsuffix.
      }
      {
        exact Hin_prior.
      }
      {
        exact Hprior_time.
      }
    }
    destruct
      (cadence_public_schedule_output_member_before_event
         (tr:=tr) (pre_event:=pre) (post_event:=post)
         (net:=net) (net_before_event:=net_before)
         (net_after_event:=net_after)
         (v:=v) (ev_event:=ev_fire)
         ev_prior (slot_no:=slot_no) prior_deadline
         Hexec Hsafety Hhonest Htr Hprefix Hstep Hsuffix
         Hin_prior_prefix Hschedule_prior Hslot_positive)
      as [st_member [Hstate_member Hmember]].
    assert
      (Hinit_state :
        tn_state (@timed_init_network CadenceTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert
             CadenceByzantineData
             node_is_honest cadence_byzantine_init v)
        by reflexivity.
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    assert
      (Hinitial_positive :
        cadence_local_state_positive conductor_config
          (@cadence_initial_local_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert)).
    {
      unfold cadence_local_state_positive.
      split.
      {
        apply acs_conductor_pending_decisions_empty_positive.
        reflexivity.
      }
      {
        intros window instance Hin_instance.
        simpl in Hin_instance.
        contradiction.
      }
    }
    assert
      (Hinitial_scheduled :
        cadence_scheduled_slots_positive
          (@cadence_initial_local_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert)).
    {
      unfold cadence_scheduled_slots_positive.
      unfold acs_conductor_scheduled_slots_positive.
      intros scheduled_slot Hin_scheduled.
      simpl in Hin_scheduled.
      contradiction.
    }
    destruct
      (cadence_timed_step_star_honest_scheduled_positive_from_public_trace
         (tr:=pre) (full_tr:=tr)
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before) (v:=v)
         (st:=@cadence_initial_local_state
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert)
         Hsafety
         (fun ev Hin =>
            let Hfull :=
              cadence_prefix_events_in_full pre post ev_fire ev Hin in
            eq_rect _ (fun tr0 => In ev tr0) Hfull _ (eq_sym Htr))
         Hhonest Hprefix Hinit_state Hinitial_positive Hinitial_scheduled)
      as [st_before [Hstate_before
        [_Hpositive_before Hscheduled_positive]]].
    rewrite Hstate_member in Hstate_before.
    inversion Hstate_before; subst st_before.
    exists pre, post, net_before, net_after, ev_fire, st_member.
    repeat split; try assumption.
    destruct
      (slot_number_opened
         slot_no (mls_open_slots (cls_chorus st_member)))
      eqn:Hopened.
    {
      left.
      reflexivity.
    }
    destruct
      (slot_number_completed
         slot_no (mls_completed_slots (cls_chorus st_member)))
      eqn:Hcompleted.
    {
      right.
      left.
      reflexivity.
    }
    destruct
      (slot_number_skipped
         slot_no (mls_skipped_slots (cls_chorus st_member)))
      eqn:Hskipped.
    {
      right.
      right.
      left.
      reflexivity.
    }
    right.
    right.
    right.
    eapply cadence_timed_step_open_slot_timer_outputs_scheduled_target.
    {
      intros scheduled_slot_no Hin_scheduled.
      destruct
        (cadence_conductor_safety_schedule_wf Hsafety)
        as [Hnumbers _].
      eapply Hnumbers.
      eapply Hscheduled_positive.
      exact Hin_scheduled.
    }
    {
      exact Hstep.
    }
    {
      exact Hstate_member.
    }
    {
      exact Htimer_fire.
    }
    {
      apply cadence_acs_conductor_member_true_in_early.
      exact Hmember.
    }
    {
      exact Hopened.
    }
    {
      exact Hcompleted.
    }
    {
      exact Hskipped.
    }
  Qed.

  (**
    The executable honest startup handler schedules every slot in Conductor's
    initial window.  Both the public schedule output and the absolute timer
    command come from [cadence_route_conductor_outputs]; neither is supplied by
    the environment.
  *)
  Lemma cadence_honest_startup_handler_schedules_initial_slot
      (me : Validator) (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (slot_no : nat) :
    In slot_no
      (acs_conductor_initial_window_slots conductor_config) ->
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    In
      (COutputConductor
         (AcsCOutputScheduleOpen
            (acs_slot_at conductor_config slot_no)
            (acs_conductor_schedule_time conductor_config 0 slot_no)))
      outputs /\
    In
      (ScheduleTimerAt
         (acs_conductor_schedule_time conductor_config 0 slot_no)
         (CTimerOpenSlot (acs_slot_at conductor_config slot_no)))
      timers.
  Proof.
    intros Hin_slot Hhandler.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'] eqn:Hstartup.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent routed_timers].
    inversion Hhandler; subst; clear Hhandler.
    eapply
      (cadence_route_conductor_outputs_contains_schedule_open
         validators conductor_config acs_decision_delay
         0 me conductor_outputs conductor' (cls_acs st)
         (routed:=
            {|
              cr_outputs := outputs;
              cr_conductor := routed_conductor;
              cr_acs := routed_acs;
              cr_sent := sent;
              cr_timer_commands := timers;
            |})
         (acs_slot_at conductor_config slot_no)
         (acs_conductor_schedule_time conductor_config 0 slot_no)).
    {
      symmetry.
      exact Hrouted.
    }
    {
      unfold acs_conductor_startup in Hstartup.
      inversion Hstartup; subst conductor_outputs conductor'; clear Hstartup.
      unfold acs_conductor_schedule_open_output.
      exact
        (in_map
           (fun initial_slot_no =>
              AcsCOutputScheduleOpen
                (acs_slot_at conductor_config initial_slot_no)
                (acs_conductor_schedule_time
                   conductor_config 0 initial_slot_no))
           (acs_conductor_initial_window_slots conductor_config)
           slot_no Hin_slot).
    }
  Qed.

  (**
    Trace-level startup base case.  If an honest validator's startup event
    occurs in an initialized execution, every initial-window slot is visibly
    scheduled and its open timer is installed by that same event.
  *)
  Lemma cadence_honest_startup_event_schedules_initial_slot
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (ev : CadenceEventT) (v : Validator) (slot_no : nat) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    node_is_honest v = true ->
    In ev tr ->
    @event_startup CadenceTimedParamsT v ev ->
    In slot_no
      (acs_conductor_initial_window_slots conductor_config) ->
    @event_outputs CadenceTimedParamsT
      v
      (COutputConductor
         (AcsCOutputScheduleOpen
            (acs_slot_at conductor_config slot_no)
            (acs_conductor_schedule_time conductor_config 0 slot_no)))
      ev /\
    @event_schedules_timer CadenceTimedParamsT
      v
      (acs_conductor_schedule_time conductor_config 0 slot_no)
      (CTimerOpenSlot (acs_slot_at conductor_config slot_no))
      ev.
  Proof.
    intros Hexec Hhonest Hin Hstartup Hin_slot.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [_Htr [_Hprefix [Hstep _Hsuffix]]]]]]].
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id'
        Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p
        Htime Hpackets
      | net0 event_time Htime ];
      unfold event_startup in Hstartup;
      simpl in Hstartup;
      try contradiction.
    {
      destruct timer_commands; contradiction.
    }
    {
      subst h.
      assert
        (Hinitial_state :
          tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState
            (@cadence_initial_local_state
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert)).
      {
        replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
          with
            (@cadence_initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net0) (tr:=pre) (st:=cadence_initial_local_state)
           v _Hprefix Hinitial_state)
        as [st_before Hstate_before].
      change
        (cadence_startup_handler
           validators conductor_config acs_decision_delay
           cadence_byzantine_startup_handler
           v (tn_state net0 v) =
         (outputs, d, sent, timer_commands))
        in Hhandler.
      assert
        (Hhandler_honest :
          cadence_startup_handler
            validators conductor_config acs_decision_delay
            cadence_byzantine_startup_handler
            v (CadenceHonestNodeState st_before) =
          (outputs, d, sent, timer_commands)).
      {
        rewrite <- Hstate_before.
        exact Hhandler.
      }
      clear Hhandler.
      rename Hhandler_honest into Hhandler.
      cbn [cadence_startup_handler] in Hhandler.
      destruct
        (@cadence_honest_startup_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           v st_before)
        as [[[honest_outputs honest_state] honest_sent] honest_timers]
        eqn:Hhonest_handler.
      inversion Hhandler; subst outputs d sent timer_commands; clear Hhandler.
      destruct
        (cadence_honest_startup_handler_schedules_initial_slot
           (me:=v) (st:=st_before)
           (st':=honest_state) (outputs:=honest_outputs)
           (sent:=honest_sent) (timers:=honest_timers)
           slot_no Hin_slot Hhonest_handler)
        as [Houtput Htimer].
      split.
      {
        simpl.
        split; [reflexivity|exact Houtput].
      }
      {
        exists honest_timers.
        split.
        {
          simpl.
          split; reflexivity.
        }
        {
          exact Htimer.
        }
      }
    }
  Qed.

  (**
    Every initial-window timer reaches a public Chorus resolution observation
    by the generic bounded-skew firing bound.

    The disjunction is intentionally trace-level.  If the timer finds the slot
    already opened, completed, or skipped in local state, the corresponding
    earlier public output is reconstructed from the executable state-source
    invariants.  Otherwise the firing itself emits the opening.  No slot
    progress is assumed by this lemma.
  *)
  Lemma cadence_initial_window_slot_reaches_resolution_by_time
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (GST clock_skew timer_lag observation_time : nat)
      (v : Validator) (slot_no : nat) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @bounded_clock_skew
      CadenceTimedParamsT
      (@cadence_honest_node Validator node_is_honest) clock_skew ->
    @bounded_local_timer_fairness
      CadenceTimedParamsT timer_lag tr (tn_time net) ->
    @startup_by
      CadenceTimedParamsT
      (@cadence_honest_node Validator node_is_honest)
      (fun _ => GST) tr ->
    node_is_honest v = true ->
    0 < slot_no ->
    In slot_no
      (acs_conductor_initial_window_slots conductor_config) ->
    Nat.max GST
      (acs_conductor_schedule_time conductor_config 0 slot_no) +
      clock_skew + timer_lag <= observation_time ->
    observation_time <= tn_time net ->
    cadence_slot_number_opened_by_time
      tr observation_time v slot_no \/
    cadence_slot_completed_by_time
      tr observation_time v slot_no \/
    cadence_slot_skipped_by_time
      tr observation_time v slot_no.
  Proof.
    intros Hexec Hsafety Hskew Hfair Hstartup Hhonest Hpositive
      Hinitial Hbound Hend.
    destruct (Hstartup v Hhonest)
      as [ev_sched [Hin_sched [Hstartup_event Hstartup_time]]].
    destruct
      (cadence_honest_startup_event_schedules_initial_slot
         (tr:=tr) (net:=net) (v:=v) ev_sched slot_no
         Hexec Hhonest Hin_sched Hstartup_event Hinitial)
      as [Hschedule_output _Hschedules_timer].
    set
      (deadline :=
        acs_conductor_schedule_time conductor_config 0 slot_no).
    assert
      (Hmax :
        Nat.max (te_time ev_sched) deadline <= Nat.max GST deadline).
    {
      apply Nat.max_lub.
      {
        eapply Nat.le_trans.
        {
          exact Hstartup_time.
        }
        {
          apply Nat.le_max_l.
        }
      }
      {
        apply Nat.le_max_r.
      }
    }
    assert
      (Htimer_end :
        Nat.max (te_time ev_sched) deadline +
          clock_skew + timer_lag <= tn_time net).
    {
      subst deadline.
      lia.
    }
    destruct
      (cadence_scheduled_slot_timer_reaches_open_or_prior_mark
         (tr:=tr) (net:=net)
         (clock_skew:=clock_skew) (timer_lag:=timer_lag)
         (v:=v) (slot_no:=slot_no) deadline ev_sched
         Hexec Hsafety Hskew Hfair Hhonest Hpositive
         Hin_sched Hschedule_output Htimer_end)
      as
        (pre & post & net_before & net_after & ev_fire & st_before
         & Htr & Hprefix & Hstep & Hsuffix & Hstate_before
         & Htimer & Hfire_time & Hreached).
    assert
      (Hfire_observed : te_time ev_fire <= observation_time).
    {
      subst deadline.
      lia.
    }
    assert
      (Hinit_state :
        tn_state (@timed_init_network CadenceTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert
             CadenceByzantineData
             node_is_honest cadence_byzantine_init v)
        by reflexivity.
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct Hreached as
      [Hopened | [Hcompleted | [Hskipped | Hopened_now]]].
    {
      left.
      destruct
        (cadence_timed_step_star_opened_slots_source_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) (st':=st_before)
           v Hprefix Hinit_state Hstate_before slot_no Hopened)
        as [Hinitial_opened
           | [ev_opened [opened
                [Hin_opened [Hopened_number Hopened_output]]]]].
      {
        cbn in Hinitial_opened.
        discriminate.
      }
      exists opened.
      split.
      {
        exact Hopened_number.
      }
      exists ev_opened.
      split.
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_opened.
      }
      split.
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             CadenceTimedParamsT
             (@timed_init_network CadenceTimedParamsT)
             net_before pre ev_opened Hprefix Hin_opened)
          as [_ Hopened_before].
        destruct (timed_step_time Hstep) as [Hbefore_fire _].
        eapply Nat.le_trans.
        {
          exact Hopened_before.
        }
        eapply Nat.le_trans.
        {
          apply Nat.lt_le_incl.
          exact Hbefore_fire.
        }
        {
          exact Hfire_observed.
        }
      }
      {
        exact Hopened_output.
      }
    }
    {
      right.
      left.
      destruct
        (cadence_timed_step_star_completed_slots_source_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) (st':=st_before)
           v Hprefix Hinit_state Hstate_before slot_no Hcompleted)
        as [Hinitial_completed
           | [ev_completed [Hin_completed Hcompleted_output]]].
      {
        cbn in Hinitial_completed.
        discriminate.
      }
      exists ev_completed.
      split.
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_completed.
      }
      split.
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             CadenceTimedParamsT
             (@timed_init_network CadenceTimedParamsT)
             net_before pre ev_completed Hprefix Hin_completed)
          as [_ Hcompleted_before].
        destruct (timed_step_time Hstep) as [Hbefore_fire _].
        eapply Nat.le_trans.
        {
          exact Hcompleted_before.
        }
        eapply Nat.le_trans.
        {
          apply Nat.lt_le_incl.
          exact Hbefore_fire.
        }
        {
          exact Hfire_observed.
        }
      }
      {
        exact Hcompleted_output.
      }
    }
    {
      right.
      right.
      destruct
        (cadence_timed_step_star_skipped_slots_source_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) (st':=st_before)
           v Hprefix Hinit_state Hstate_before slot_no Hskipped)
        as [Hinitial_skipped | Hskipped_source].
      {
        cbn in Hinitial_skipped.
        discriminate.
      }
      destruct Hskipped_source as
        (pre_open & post_open & ev_opened
         & net_before_open & net_after_open & st_before_open & opened
         & Hpre & Hprefix_open & Hstep_open & Hsuffix_open
         & Hstate_before_open & _Hnot_skipped_before
         & st_after_open & Hstate_after_open & Hskipped_after
         & Hlt & Hnot_opened & Hnot_completed & Hopened_output).
      assert
        (Htr_open :
          tr = pre_open ++ ev_opened :: (post_open ++ ev_fire :: post)).
      {
        rewrite Htr, Hpre.
        rewrite <- app_assoc.
        reflexivity.
      }
      assert
        (Hsuffix_open_full :
          @timed_step_star CadenceTimedParamsT
            net_after_open net (post_open ++ ev_fire :: post)).
      {
        eapply cadence_timed_step_star_app.
        {
          exact Hsuffix_open.
        }
        {
          econstructor.
          {
            exact Hstep.
          }
          {
            exact Hsuffix.
          }
        }
      }
      assert (Hin_opened_pre : In ev_opened pre).
      {
        rewrite Hpre.
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      assert (Hopened_time : te_time ev_opened <= observation_time).
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             CadenceTimedParamsT
             (@timed_init_network CadenceTimedParamsT)
             net_before pre ev_opened Hprefix Hin_opened_pre)
          as [_ Hopened_before].
        destruct (timed_step_time Hstep) as [Hbefore_fire _].
        eapply Nat.le_trans.
        {
          exact Hopened_before.
        }
        eapply Nat.le_trans.
        {
          apply Nat.lt_le_incl.
          exact Hbefore_fire.
        }
        {
          exact Hfire_observed.
        }
      }
      eapply cadence_skipped_observation_by_time.
      {
        exact Hhonest.
      }
      {
        exact Htr_open.
      }
      {
        exact Hprefix_open.
      }
      {
        exact Hstep_open.
      }
      {
        exact Hsuffix_open_full.
      }
      {
        exact Hopened_time.
      }
      {
        exact Hstate_before_open.
      }
      {
        exact Hstate_after_open.
      }
      {
        exact Hskipped_after.
      }
      {
        exact Hlt.
      }
      {
        exact Hnot_opened.
      }
      {
        exact Hnot_completed.
      }
      {
        exact Hopened_output.
      }
    }
    {
      left.
      exists (acs_slot_at conductor_config slot_no).
      split.
      {
        destruct
          (cadence_conductor_safety_schedule_wf Hsafety)
          as [Hnumbers _].
        apply Hnumbers.
        exact Hpositive.
      }
      exists ev_fire.
      split.
      {
        rewrite Htr.
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      split.
      {
        exact Hfire_observed.
      }
      {
        exact Hopened_now.
      }
    }
  Qed.

  (**
    A slot in Conductor's initial window cannot be classified as skipped by an
    honest Cadence node.  Initial-window membership remains in every honest
    Conductor history, and the executable higher-slot timer opens the whole
    scheduled prefix.  Hence the handler event that would first add the slot
    to the skipped set would also have to open it.
  *)
  Lemma cadence_initial_window_slot_not_skipped
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (t slot_no : nat) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    node_is_honest v = true ->
    In slot_no
      (acs_conductor_initial_window_slots conductor_config) ->
    ~ cadence_slot_skipped_by_time tr t v slot_no.
  Proof.
    intros Hexec Hsafety Hhonest Hinitial Hskipped.
    assert (Hpositive : 1 <= slot_no).
    {
      eapply acs_conductor_window_slots_positive
        with (first:=1).
      {
        lia.
      }
      {
        unfold acs_conductor_initial_window_slots in Hinitial.
        exact Hinitial.
      }
    }
    pose proof
      (cadence_public_acs_decisions_nonoverlap_holds Hexec Hsafety)
      as Hnonoverlap.
    eapply
      (cadence_public_skipped_observation_reached_prefix_conflict
         (tr:=tr) (net:=net) (v:=v)
         (t_skip:=t) (slot_no:=slot_no)).
    {
      exact Hexec.
    }
    {
      exact Hsafety.
    }
    {
      exact Hhonest.
    }
    {
      exact Hpositive.
    }
    {
      exact Hskipped.
    }
    intros pre_open post_open ev_opened opened
      net_before_open net_after_open st_before_open st_after_open
      Htr Hprefix_open Hopen_step _Hsuffix_open
      Hstate_before_open _Hstate_after_open
      _Hnot_skipped_before _Hskipped_after _Hlt
      _Hnot_opened _Hnot_completed Hout_opened.
    assert
      (Hnetwork_history :
        cadence_network_public_history tr net_before_open).
    {
      eapply cadence_timed_step_star_network_public_history.
      {
        exact Hsafety.
      }
      {
        intros ev Hin.
        rewrite Htr.
        eapply cadence_prefix_events_in_full.
        exact Hin.
      }
      {
        exact Hprefix_open.
      }
      {
        intros v0 st0 _Hhonest0 Hstarted0 _Hstate0.
        simpl in Hstarted0.
        contradiction.
      }
    }
    assert (Hstarted : In v (tn_started net_before_open)).
    {
      eapply cadence_timed_step_opened_output_started_before; eauto.
    }
    pose proof
      (Hnetwork_history
         v st_before_open Hhonest Hstarted Hstate_before_open)
      as Hhistory.
    eapply cadence_public_history_scheduled_slots_reached.
    {
      exact Hhistory.
    }
    {
      exact Hnonoverlap.
    }
    {
      eapply cadence_public_history_initial_window_scheduled.
      {
        exact Hhistory.
      }
      {
        exact Hinitial.
      }
    }
  Qed.

  (**
    Consequently, by the bounded timer-firing horizon every honest node has
    either visibly opened an initial-window slot or already completed it.
    This is the executable base case used to bootstrap the later
    Conductor--Chorus window induction.
  *)
  Lemma cadence_initial_window_slot_opened_or_completed_by_time
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (GST clock_skew timer_lag observation_time : nat)
      (v : Validator) (slot_no : nat) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @bounded_clock_skew
      CadenceTimedParamsT
      (@cadence_honest_node Validator node_is_honest) clock_skew ->
    @bounded_local_timer_fairness
      CadenceTimedParamsT timer_lag tr (tn_time net) ->
    @startup_by
      CadenceTimedParamsT
      (@cadence_honest_node Validator node_is_honest)
      (fun _ => GST) tr ->
    node_is_honest v = true ->
    0 < slot_no ->
    In slot_no
      (acs_conductor_initial_window_slots conductor_config) ->
    Nat.max GST
      (acs_conductor_schedule_time conductor_config 0 slot_no) +
      clock_skew + timer_lag <= observation_time ->
    observation_time <= tn_time net ->
    cadence_slot_number_opened_by_time
      tr observation_time v slot_no \/
    cadence_slot_completed_by_time
      tr observation_time v slot_no.
  Proof.
    intros Hexec Hsafety Hskew Hfair Hstartup Hhonest Hpositive
      Hinitial Hbound Hend.
    destruct
      (cadence_initial_window_slot_reaches_resolution_by_time
         (tr:=tr) (net:=net)
         (GST:=GST) (clock_skew:=clock_skew)
         (timer_lag:=timer_lag) (observation_time:=observation_time)
         (v:=v) (slot_no:=slot_no)
         Hexec Hsafety Hskew Hfair Hstartup Hhonest Hpositive
         Hinitial Hbound Hend)
      as [Hopened | [Hcompleted | Hskipped]].
    {
      left.
      exact Hopened.
    }
    {
      right.
      exact Hcompleted.
    }
    {
      exfalso.
      eapply cadence_initial_window_slot_not_skipped; eauto.
    }
  Qed.

  (**
    An opening observed only by slot number is the canonical slot selected by
    the executable Conductor schedule.  The timer source identifies the
    concrete scheduled slot, while schedule well-formedness identifies that
    slot with [acs_slot_at conductor_config slot_no].
  *)
  Lemma cadence_slot_number_opened_as_canonical_by_time
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (t : GlobalTime) (slot_no : nat) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    node_is_honest v = true ->
    cadence_slot_number_opened_by_time tr t v slot_no ->
    cadence_slot_opened_by_time
      tr t v (acs_slot_at conductor_config slot_no).
  Proof using Type.
    intros Hexec Hsafety Hhonest Hopened.
    destruct
      (cadence_public_opened_observation_exact_schedule_source
         (tr:=tr) (net:=net) (v:=v) (t:=t) (slot_no:=slot_no)
         Hexec Hhonest Hopened)
      as [opened [ev_fire [deadline [ev_sched
        [Hopened_number
          [Hin_fire [Hfire_time [Hopened_output
            [Hin_sched [Hschedule_output _Hsched_before]]]]]]]]]].
    assert
      (Htrace_source :
        cadence_schedule_trace_source tr v opened).
    {
      eapply cadence_public_schedule_output_trace_source; eauto.
    }
    destruct
      (cadence_schedule_trace_source_slot_number_window_source
         (Validator:=Validator) (Payload:=Payload)
         (Root:=Root) (Chunk:=Chunk) (MerkleProof:=MerkleProof)
         (Share:=Share) (Sig:=Sig)
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
         (CadenceByzantineData:=CadenceByzantineData)
         (tr:=tr) (v:=v) (s:=opened) (slot_no:=slot_no)
         Hsafety Hhonest Htrace_source Hopened_number)
      as [first_slot [_Hin_window Hcanonical]].
    subst opened.
    exists ev_fire.
    repeat split; assumption.
  Qed.

  (**
    Every honest validator has opened each initial-window slot by the timer
    horizon.  If the earlier timer lemma finds the slot already completed, the
    completion-source invariant supplies its prior opening; in either branch
    the preceding lemma recovers the exact canonical slot.
  *)
  Lemma cadence_initial_window_slot_opened_by_time
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (GST clock_skew timer_lag observation_time : nat)
      (v : Validator) (slot_no : nat) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @bounded_clock_skew
      CadenceTimedParamsT
      (@cadence_honest_node Validator node_is_honest) clock_skew ->
    @bounded_local_timer_fairness
      CadenceTimedParamsT timer_lag tr (tn_time net) ->
    @startup_by
      CadenceTimedParamsT
      (@cadence_honest_node Validator node_is_honest)
      (fun _ => GST) tr ->
    node_is_honest v = true ->
    0 < slot_no ->
    In slot_no
      (acs_conductor_initial_window_slots conductor_config) ->
    Nat.max GST
      (acs_conductor_schedule_time conductor_config 0 slot_no) +
      clock_skew + timer_lag <= observation_time ->
    observation_time <= tn_time net ->
    cadence_slot_opened_by_time
      tr observation_time v (acs_slot_at conductor_config slot_no).
  Proof using Type.
    intros Hexec Hsafety Hskew Hfair Hstartup Hhonest Hpositive
      Hinitial Hbound Hend.
    destruct
      (cadence_initial_window_slot_opened_or_completed_by_time
         (tr:=tr) (net:=net)
         (GST:=GST) (clock_skew:=clock_skew)
         (timer_lag:=timer_lag) (observation_time:=observation_time)
         (v:=v) (slot_no:=slot_no)
         Hexec Hsafety Hskew Hfair Hstartup Hhonest Hpositive
         Hinitial Hbound Hend)
      as [Hopened | Hcompleted].
    {
      eapply cadence_slot_number_opened_as_canonical_by_time; eauto.
    }
    {
      eapply cadence_slot_number_opened_as_canonical_by_time; eauto.
      eapply cadence_completed_observation_implies_opened_by_time; eauto.
    }
  Qed.

  Lemma cadence_open_chorus_slot_opened_schedules_mvba
      (me : Validator) (s : SlotT)
      (chorus chorus' : @McpLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list
        (Validator *
         @McpMessage Validator Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    cadence_open_chorus_slot
      validators network_delta phase_gap clock_epsilon
      recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate me s chorus =
      (outputs, chorus', sent, timer_commands) ->
    In (MOutputOpened s) outputs ->
    In
      (ScheduleTimerAt
         (slot_deadline s + 2 * phase_gap + clock_epsilon)
         (MTimerMvba s))
      timer_commands.
  Proof.
    unfold cadence_open_chorus_slot.
    destruct (slot_opened s chorus || slot_resolved s chorus).
    {
      intros Hhandler Hopened.
      inversion Hhandler; subst.
      simpl in Hopened.
      contradiction.
    }
    {
      destruct
        (honest_open_slot_handler (MvbaCert:=MvbaCert)
           validators recover_proposals fast_certificate_shares sign_fallback_entry
           sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate me s chorus)
        as [[open_outputs open_state] open_sent].
      intros Hhandler _Hopened.
      inversion Hhandler; subst.
      simpl.
      auto.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_opened_schedules_mvba
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat) (opened : SlotT)
      (chorus chorus' : @McpLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list
        (Validator *
         @McpMessage Validator Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    cadence_open_scheduled_prefix
      validators network_delta phase_gap clock_epsilon
      recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timer_commands) ->
    In (MOutputOpened opened) outputs ->
    In
      (ScheduleTimerAt
         (slot_deadline opened + 2 * phase_gap + clock_epsilon)
         (MTimerMvba opened))
      timer_commands.
  Proof.
    revert chorus chorus' outputs sent timer_commands.
    induction scheduled_slots as [|scheduled_slot_no rest IH];
      intros chorus chorus' outputs sent timer_commands Hprefix Hopened.
    {
      simpl in Hprefix.
      inversion Hprefix; subst.
      simpl in Hopened.
      contradiction.
    }
    cbn [cadence_open_scheduled_prefix] in Hprefix.
    destruct (bool_decide (scheduled_slot_no <= target_slot_no)).
    {
      destruct
        (cadence_open_chorus_slot
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate me
           (acs_slot_at conductor_config scheduled_slot_no) chorus)
        as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me target_slot_no rest chorus1)
        as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
      inversion Hprefix; subst; clear Hprefix.
      unfold coalesce_prefix_open_outputs in Hopened.
      destruct (mcp_outputs_have_log outputs2) eqn:Hhas_log in Hopened.
      {
        apply in_app_or in Hopened.
        destruct Hopened as [Hopened1 | Hopened2].
        {
          apply mcp_outputs_without_logs_opened_inv in Hopened1.
          apply in_or_app.
          left.
          assert
            (Hopened_eq :
              opened = acs_slot_at conductor_config scheduled_slot_no).
          {
            eapply cadence_open_chorus_slot_opened_output_eq;
              try exact Hopen; eassumption.
          }
          subst opened.
          eapply cadence_open_chorus_slot_opened_schedules_mvba; eauto.
        }
        {
          apply in_or_app.
          right.
          eapply IH; eauto.
        }
      }
      {
        apply in_app_or in Hopened.
        destruct Hopened as [Hopened1 | Hopened2].
        {
          apply in_or_app.
          left.
          assert
            (Hopened_eq :
              opened = acs_slot_at conductor_config scheduled_slot_no).
          {
            eapply cadence_open_chorus_slot_opened_output_eq;
              try exact Hopen; eassumption.
          }
          subst opened.
          eapply cadence_open_chorus_slot_opened_schedules_mvba; eauto.
        }
        {
          apply in_or_app.
          right.
          eapply IH; eauto.
        }
      }
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me target_slot_no rest chorus)
        as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
      inversion Hprefix; subst; clear Hprefix.
      unfold coalesce_prefix_open_outputs in Hopened.
      destruct (mcp_outputs_have_log outputs2);
        simpl in Hopened.
      all: eapply IH; eauto.
    }
  Qed.

  Lemma cadence_honest_open_timer_opened_schedules_mvba
      (now : LocalTime) (me : Validator) (fired opened : SlotT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerOpenSlot fired) st =
      (outputs, st', sent, timer_commands) ->
    In (COutputChorus (MOutputOpened opened)) outputs ->
    In
      (ScheduleTimerAt
         (slot_deadline opened + 2 * phase_gap + clock_epsilon)
         (CTimerChorus (MTimerMvba opened)))
      timer_commands.
  Proof.
    intros Hhandler Hopened.
    cbn [cadence_honest_timer_handler] in Hhandler.
    destruct
      (cadence_open_scheduled_prefix
         validators network_delta phase_gap clock_epsilon
         recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate conductor_config
         me (slot_number fired)
         (acs_scheduled_slots (cls_conductor st))
         (cls_chorus st))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
      eqn:Hopen.
    destruct
      (cadence_finish_chorus_step
         validators conductor_config acs_decision_delay me now
         mcp_outputs chorus' (cls_conductor st) (cls_acs st))
      as [[[cadence_outputs st_final] routed_sent] routed_timers]
      eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    assert (Hmcp_opened : In (MOutputOpened opened) mcp_outputs).
    {
      eapply cadence_finish_chorus_step_chorus_output_inv; eauto.
    }
    apply in_or_app.
    left.
    unfold wrap_mcp_timer_commands.
    change
      (In
         (wrap_mcp_timer_command
            (ScheduleTimerAt
               (slot_deadline opened + 2 * phase_gap + clock_epsilon)
               (MTimerMvba opened)))
         (List.map wrap_mcp_timer_command mcp_timer_commands)).
    apply in_map.
    eapply cadence_open_scheduled_prefix_opened_schedules_mvba; eauto.
  Qed.

  Lemma cadence_liveness_finish_chorus_step_chorus
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT) (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT) (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs = (outputs, st', sent, commands) ->
    cls_chorus st' = chorus.
  Proof using Type.
    intros Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    destruct
      (cadence_feed_chorus_completions
         validators conductor_config acs_decision_delay
         me now mcp_outputs conductor acs).
    inversion Hfinish.
    reflexivity.
  Qed.

  Lemma cadence_liveness_finish_acs_step_chorus
      (now : LocalTime) (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT) (st' : CadenceLocalStateT)
      (commands : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step conductor_config now
      acs_outputs chorus conductor acs = (outputs, st', commands) ->
    cls_chorus st' = chorus.
  Proof using Type.
    intros Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (cadence_feed_acs_decisions conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_commands].
    inversion Hfinish.
    reflexivity.
  Qed.

  Lemma cadence_liveness_open_chorus_slot_as_input
      (me : Validator) (opened : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      validators network_delta phase_gap clock_epsilon
      recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate me opened st =
      (outputs, st', sent, commands) ->
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      me (MInputOpenSlot opened) st = (outputs, st', sent).
  Proof using Type decrypt_share valid_mvba_input valid_mvba_certificate.
    intros Hopen.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened opened st || slot_resolved opened st)
      eqn:Hresolved.
    {
      inversion Hopen; subst; clear Hopen.
      cbn [honest_input_handler].
      unfold honest_open_slot_handler.
      rewrite Hresolved.
      reflexivity.
    }
    destruct
      (honest_open_slot_handler (MvbaCert:=MvbaCert)
         validators recover_proposals fast_certificate_shares sign_fallback_entry
         sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate me opened st)
      as [[open_outputs open_state] open_sent] eqn:Hhandler.
    inversion Hopen; subst; clear Hopen.
    cbn [honest_input_handler].
    exact Hhandler.
  Qed.

  Lemma cadence_liveness_honest_open_input_slot_state_transition
      (me : Validator) (opened target : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      me (MInputOpenSlot opened) st = (outputs, st', sent) ->
    get_slot_state target st' = get_slot_state target st \/
    get_slot_state target st' =
      mark_slot_finalized (get_slot_state target st).
  Proof using Type.
    intros Hhandler.
    cbn [honest_input_handler] in Hhandler.
    unfold honest_open_slot_handler in Hhandler.
    destruct (slot_opened opened st || slot_resolved opened st).
    {
      inversion Hhandler; subst; clear Hhandler.
      left.
      reflexivity.
    }
    set (opened_state := open_slot_and_skip_lower opened st).
    fold opened_state in Hhandler.
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         opened opened_state (mls_finalization_certificates opened_state))
      as [retained |] eqn:Hretained.
    {
      destruct
        (retained_finalization_certificate_valid
           validators sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate retained)
        eqn:Hvalid.
      {
        destruct
          (retained_finalization_recovery_ready
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate
             retained opened_state) eqn:Hready.
        {
          destruct
            (@finalize_retained_certificate
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators recover_proposals fast_certificate_shares retained opened_state)
            as [[finalization_outputs finalization_state] finalization_sent]
            eqn:Hfinalize.
          inversion Hhandler; subst; clear Hhandler.
          destruct
            (mcp_liveness_finalize_retained_certificate_slot_state_transition
               validators recover_proposals fast_certificate_shares
               retained opened_state Hfinalize target)
            as [Hsame | Hmarked].
          {
            left.
            etransitivity; [exact Hsame |].
            subst opened_state.
            apply mcp_liveness_open_slot_and_skip_lower_get_slot_state.
          }
          {
            right.
            rewrite Hmarked.
            subst opened_state.
            rewrite mcp_liveness_open_slot_and_skip_lower_get_slot_state.
            reflexivity.
          }
        }
        inversion Hhandler; subst; clear Hhandler.
        left.
        subst opened_state.
        apply mcp_liveness_open_slot_and_skip_lower_get_slot_state.
      }
      inversion Hhandler; subst; clear Hhandler.
      left.
      subst opened_state.
      apply mcp_liveness_open_slot_and_skip_lower_get_slot_state.
    }
    inversion Hhandler; subst; clear Hhandler.
    left.
    subst opened_state.
    apply mcp_liveness_open_slot_and_skip_lower_get_slot_state.
  Qed.

  Lemma cadence_liveness_open_chorus_slot_slot_state_transition
      (me : Validator) (opened target : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      validators network_delta phase_gap clock_epsilon
      recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate me opened st =
      (outputs, st', sent, commands) ->
    get_slot_state target st' = get_slot_state target st \/
    get_slot_state target st' =
      mark_slot_finalized (get_slot_state target st).
  Proof using Type decrypt_share valid_mvba_input valid_mvba_certificate.
    intros Hopen.
    eapply cadence_liveness_honest_open_input_slot_state_transition.
    eapply cadence_liveness_open_chorus_slot_as_input.
    exact Hopen.
  Qed.

  Lemma cadence_liveness_mark_slot_finalized_idempotent
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mark_slot_finalized (mark_slot_finalized slot_state) =
      mark_slot_finalized slot_state.
  Proof using Type.
    destruct slot_state.
    reflexivity.
  Qed.

  Lemma cadence_liveness_open_scheduled_prefix_slot_state_transition
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat) (target : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      validators network_delta phase_gap clock_epsilon
      recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate conductor_config
      me target_slot_no scheduled_slots st =
      (outputs, st', sent, commands) ->
    get_slot_state target st' = get_slot_state target st \/
    get_slot_state target st' =
      mark_slot_finalized (get_slot_state target st).
  Proof using Type decrypt_share valid_mvba_input valid_mvba_certificate.
    revert st st' outputs sent commands.
    induction scheduled_slots as [|slot_no rest IH];
      intros st st' outputs sent commands Hopen.
    {
      inversion Hopen.
      left.
      reflexivity.
    }
    {
      simpl in Hopen.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             validators network_delta phase_gap clock_epsilon
             recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate me
             (acs_slot_at conductor_config slot_no) st)
          as [[[first_outputs first_state] first_sent] first_commands]
          eqn:Hfirst.
        destruct
          (cadence_open_scheduled_prefix
             validators network_delta phase_gap clock_epsilon
             recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate conductor_config
             me target_slot_no rest first_state)
          as [[[rest_outputs rest_state] rest_sent] rest_commands]
          eqn:Hrest.
        inversion Hopen; subst; clear Hopen.
        destruct
          (@cadence_liveness_open_chorus_slot_slot_state_transition
             me (acs_slot_at conductor_config slot_no) target
             st first_state first_outputs first_sent first_commands Hfirst)
          as [Hfirst_state | Hfirst_state];
          destruct
            (IH first_state st'
               rest_outputs rest_sent rest_commands Hrest)
            as [Hrest_state | Hrest_state].
        {
          left.
          rewrite Hrest_state, Hfirst_state.
          reflexivity.
        }
        {
          right.
          rewrite Hrest_state, Hfirst_state.
          reflexivity.
        }
        {
          right.
          rewrite Hrest_state, Hfirst_state.
          reflexivity.
        }
        {
          right.
          rewrite Hrest_state, Hfirst_state.
          apply cadence_liveness_mark_slot_finalized_idempotent.
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             validators network_delta phase_gap clock_epsilon
             recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate conductor_config
             me target_slot_no rest st)
          as [[[rest_outputs rest_state] rest_sent] rest_commands]
          eqn:Hrest.
        inversion Hopen; subst; clear Hopen.
        eapply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_liveness_honest_net_handler_preserves_own_vote_reflected
      (now : LocalTime) (me src : Validator) (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (target_slot : SlotT) :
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
      now me src msg st = (outputs, st', sent) ->
    own_vote_reflected me (get_slot_state target_slot (cls_chorus st)) ->
    own_vote_reflected me (get_slot_state target_slot (cls_chorus st')).
  Proof using Type.
    intros Hhandler Hreflected.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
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
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      eapply mcp_liveness_honest_net_handler_preserves_own_vote_reflected.
      {
        exact Hchorus.
      }
      {
        exact Hreflected.
      }
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hreflected.
    }
  Qed.

  Lemma cadence_liveness_honest_input_handler_preserves_own_vote_reflected
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (target_slot : SlotT) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    own_vote_reflected me (get_slot_state target_slot (cls_chorus st)) ->
    own_vote_reflected me (get_slot_state target_slot (cls_chorus st')).
  Proof using Type.
    intros Hhandler Hreflected.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      eapply mcp_liveness_honest_input_handler_preserves_own_vote_reflected.
      {
        exact Hchorus.
      }
      {
        exact Hreflected.
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      eapply mcp_liveness_honest_input_handler_preserves_own_vote_reflected.
      {
        exact Hchorus.
      }
      {
        exact Hreflected.
      }
    }
  Qed.

  Lemma cadence_liveness_honest_startup_handler_preserves_own_vote_reflected
      (me : Validator) (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (target_slot : SlotT) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    own_vote_reflected me (get_slot_state target_slot (cls_chorus st)) ->
    own_vote_reflected me (get_slot_state target_slot (cls_chorus st')).
  Proof using Type.
    intros Hhandler Hreflected.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    exact Hreflected.
  Qed.

  Lemma cadence_liveness_honest_timer_handler_preserves_own_vote_reflected
      (now : LocalTime) (me : Validator) (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (target_slot : SlotT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    own_vote_reflected me (get_slot_state target_slot (cls_chorus st)) ->
    own_vote_reflected me (get_slot_state target_slot (cls_chorus st')).
  Proof using Type valid_mvba_certificate.
    intros Hhandler Hreflected.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      eapply mcp_liveness_honest_timer_handler_preserves_own_vote_reflected.
      {
        exact Hchorus.
      }
      {
        exact Hreflected.
      }
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hopen.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      destruct
        (@cadence_liveness_open_scheduled_prefix_slot_state_transition
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           target_slot (cls_chorus st) chorus'
           mcp_outputs mcp_sent mcp_timer_commands Hopen)
        as [Hslot_state | Hslot_state].
      {
        rewrite Hslot_state.
        exact Hreflected.
      }
      {
        rewrite Hslot_state.
        apply mcp_liveness_mark_slot_finalized_preserves_own_vote_reflected.
        exact Hreflected.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hreflected.
    }
  Qed.

  Lemma cadence_liveness_timed_step_preserves_own_vote_reflected
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (target_slot : SlotT) :
    @timed_step CadenceTimedParamsT net net' ev ->
    (exists st,
      tn_state net v = CadenceHonestNodeState st /\
      own_vote_reflected
        v (get_slot_state target_slot (cls_chorus st))) ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      own_vote_reflected
        v (get_slot_state target_slot (cls_chorus st')).
  Proof using Type.
    intros Hstep (st & Hstate & Hreflected).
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
         CadenceTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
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
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          reflexivity.
        }
        {
          eapply
            cadence_liveness_honest_net_handler_preserves_own_vote_reflected.
          {
            exact Hhonest.
          }
          {
            exact Hreflected.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
          (cadence_honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
             conductor_config acs_decision_delay h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          reflexivity.
        }
        {
          eapply
            cadence_liveness_honest_input_handler_preserves_own_vote_reflected.
          {
            exact Hhonest.
          }
          {
            exact Hreflected.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
          (cadence_honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
             conductor_config acs_decision_delay h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          reflexivity.
        }
        {
          eapply
            cadence_liveness_honest_input_handler_preserves_own_vote_reflected.
          {
            exact Hhonest.
          }
          {
            exact Hreflected.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
        eexists.
        split.
        {
          reflexivity.
        }
        {
          exact Hreflected.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          reflexivity.
        }
        {
          eapply
            cadence_liveness_honest_timer_handler_preserves_own_vote_reflected.
          {
            exact Hhonest.
          }
          {
            exact Hreflected.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
      }
    }
    all:
      exists st;
      split; assumption.
  Qed.

  Lemma cadence_liveness_timed_step_star_preserves_own_vote_reflected
      (net net' : CadenceNetworkT) (tr : list CadenceEventT)
      (v : Validator) (target_slot : SlotT) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    (exists st,
      tn_state net v = CadenceHonestNodeState st /\
      own_vote_reflected
        v (get_slot_state target_slot (cls_chorus st))) ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      own_vote_reflected
        v (get_slot_state target_slot (cls_chorus st')).
  Proof.
    intros Hstar Hreflected.
    induction Hstar as [net0 | net1 net2 net3 ev rest Hstep Hsuffix IH].
    {
      exact Hreflected.
    }
    {
      apply IH.
      eapply cadence_liveness_timed_step_preserves_own_vote_reflected.
      {
        exact Hstep.
      }
      {
        exact Hreflected.
      }
    }
  Qed.

  Lemma cadence_liveness_initial_own_vote_reflected
      (v : Validator) (s : SlotT) :
    own_vote_reflected v
      (get_slot_state s
        (cls_chorus
          (@cadence_initial_local_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert))).
  Proof.
    unfold own_vote_reflected.
    simpl.
    discriminate.
  Qed.

  Lemma cadence_liveness_initialized_own_vote_reflected
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (s : SlotT) (st : CadenceLocalStateT) :
    @cadence_honest_node Validator node_is_honest v ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    tn_state net v = CadenceHonestNodeState st ->
    own_vote_reflected v
      (get_slot_state s (cls_chorus st)).
  Proof.
    intros Hhonest Hexec Hstate.
    destruct
      (cadence_liveness_timed_step_star_preserves_own_vote_reflected
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net) (tr:=tr) (v:=v) s Hexec)
      as [st' [Hstate' Hreflected]].
    {
      exists
        (@cadence_initial_local_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert).
      split.
      {
        change
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert CadenceByzantineData
             node_is_honest cadence_byzantine_init v =
           CadenceHonestNodeState cadence_initial_local_state).
        unfold cadence_initial_node_state.
        unfold cadence_honest_node in Hhonest.
        rewrite Hhonest.
        reflexivity.
      }
      {
        apply cadence_liveness_initial_own_vote_reflected.
      }
    }
    rewrite Hstate in Hstate'.
    inversion Hstate'; subst st'.
    exact Hreflected.
  Qed.

  Lemma cadence_liveness_honest_timer_event_split_with_state
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (tm : CadenceTimerT) (ev : CadenceEventT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    @cadence_honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer CadenceTimedParamsT v tm ev ->
    exists pre post net_before net_after st_before outputs st_after sent
           timer_commands new_packets next_id next_id',
      tr = pre ++ ev :: post /\
      @timed_step_star
        CadenceTimedParamsT (@timed_init_network CadenceTimedParamsT)
        net_before pre /\
      @timed_step CadenceTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceTimedParamsT net_after net post /\
      tn_state net_before v = CadenceHonestNodeState st_before /\
      tn_state net_after v = CadenceHonestNodeState st_after /\
      te_kind ev =
        @TimedEventTimer CadenceTimedParamsT
          v tm outputs new_packets timer_commands /\
      @cadence_honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry
        sign_fallback_slot sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input
        try_fallback_metablock
        conductor_config acs_decision_delay
        (local_clock v (te_time ev)) v tm st_before =
        (outputs, st_after, sent, timer_commands) /\
      @tag_packets_from CadenceTimedParamsT
        (te_time ev) next_id v sent =
        (new_packets, next_id').
  Proof.
    intros Hexec Hhonest Hin Htimer.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network CadenceTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert CadenceByzantineData
             node_is_honest cadence_byzantine_init v)
        by reflexivity.
      unfold cadence_initial_node_state.
      unfold cadence_honest_node in Hhonest.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before) (tr:=pre)
         v (st:=cadence_initial_local_state)
         Hprefix Hinit_state)
      as [st_before Hstate_before].
    pose proof Hstep as Hstep_event.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Htimer.
    {
      destruct timer_commands; contradiction.
    }
    all: try contradiction.
    {
      destruct Htimer as [Howner Htm].
      subst v tm.
      replace (tn_state net0 (st_owner scheduled))
        with
          (@CadenceHonestNodeState
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert CadenceByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      destruct
        (@cadence_honest_timer_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           try_fallback_metablock
           conductor_config acs_decision_delay
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st_before)
        as [[[outputs' st_after] sent'] timer_commands']
        eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      exists pre, post, net0.
      eexists.
      exists st_before, outputs, st_after, sent, timer_commands,
        new_packets, (tn_next_id net0), next_id'.
      split; [ reflexivity | ].
      split; [ exact Hprefix | ].
      split; [ exact Hstep_event | ].
      split; [ exact Hsuffix | ].
      split; [ exact Hstate_before | ].
      split.
      {
        autorewrite with timed_network_state.
        reflexivity.
      }
      split; [ reflexivity | ].
      split; [ exact Hhonest_handler | exact Htag ].
    }
  Qed.

  (**
    An honest visible slot opening schedules the inner Chorus retry timer in
    the same executable event.  This bridges Conductor's wrapped open timer to
    the generic recurring-timer argument without assuming an external Chorus
    open input.
  *)
  Lemma cadence_opened_observation_schedules_mvba
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (t : GlobalTime) (slot_no : nat) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @cadence_honest_node Validator node_is_honest v ->
    cadence_slot_number_opened_by_time tr t v slot_no ->
    exists opened ev,
      slot_number opened = slot_no /\
      cadence_slot_opened_by_time tr t v opened /\
      In ev tr /\
      te_time ev <= t /\
      @event_schedules_timer CadenceTimedParamsT
        v
        (slot_deadline opened + 2 * phase_gap + clock_epsilon)
        (CTimerChorus (MTimerMvba opened))
        ev.
  Proof.
    intros Hexec Hsafety Hhonest Hopened_by_time.
    destruct
      (cadence_public_opened_observation_timer_source
         (tr:=tr) (net:=net) (v:=v) (t:=t) (slot_no:=slot_no)
         Hexec Hsafety Hhonest Hopened_by_time)
      as
        (opened & ev & fired & Hslot & Hin & Htime & Hopened
         & Htimer & _Hfired_after).
    destruct
      (cadence_liveness_honest_timer_event_split_with_state
         (tr:=tr) (net:=net) (v:=v)
         (CTimerOpenSlot fired) ev
         Hexec Hhonest Hin Htimer)
      as
        (pre & post & net_before & net_after & st_before & outputs
         & st_after & sent & timer_commands & new_packets
         & _next_id & _next_id'
         & Htr & Hprefix & Hstep & Hsuffix & Hstate_before
         & Hstate_after & Hkind & Hhandler & _Htag).
    assert
      (Hopened_outputs :
        In (COutputChorus (MOutputOpened opened)) outputs).
    {
      destruct ev as [event_time event_kind].
      cbn in Hkind, Hopened.
      subst event_kind.
      exact (proj2 Hopened).
    }
    assert
      (Hscheduled :
        In
          (ScheduleTimerAt
             (slot_deadline opened + 2 * phase_gap + clock_epsilon)
             (CTimerChorus (MTimerMvba opened)))
          timer_commands).
    {
      eapply cadence_honest_open_timer_opened_schedules_mvba; eauto.
    }
    exists opened, ev.
    split.
    {
      exact Hslot.
    }
    split.
    {
      exists ev.
      repeat split; assumption.
    }
    split.
    {
      exact Hin.
    }
    split.
    {
      exact Htime.
    }
    unfold event_schedules_timer.
    exists timer_commands.
    split.
    {
      unfold event_timer_commands.
      rewrite Hkind.
      split; reflexivity.
    }
    {
      exact Hscheduled.
    }
  Qed.

  Lemma cadence_liveness_completed_state_reflected_by_later_time
      (tr pre_later post_later : list CadenceEventT)
      (ev_later : CadenceEventT)
      (net_before_later net_after_later : CadenceNetworkT)
      (v : Validator) (slot_no : nat) (st_later : CadenceLocalStateT) :
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      CadenceTimedParamsT (@timed_init_network CadenceTimedParamsT)
      net_before_later pre_later ->
    @timed_step CadenceTimedParamsT
      net_before_later net_after_later ev_later ->
    node_is_honest v = true ->
    tn_state net_before_later v = CadenceHonestNodeState st_later ->
    slot_number_completed
      slot_no (mls_completed_slots (cls_chorus st_later)) = true ->
    cadence_slot_completed_by_time tr (te_time ev_later) v slot_no.
  Proof.
    intros Htr Hprefix Hlater_step Hhonest Hstate Hcompleted.
    assert
      (Hinit_state :
        tn_state (@timed_init_network CadenceTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert CadenceByzantineData
             node_is_honest cadence_byzantine_init v)
        by reflexivity.
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (cadence_timed_step_star_completed_slots_source_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before_later) (tr:=pre_later)
         (st:=cadence_initial_local_state) (st':=st_later)
         v Hprefix Hinit_state Hstate slot_no Hcompleted)
      as [Hcompleted_initial
         | [ev_completed [Hin_completed Hout_completed]]].
    {
      cbn in Hcompleted_initial.
      discriminate.
    }
    exists ev_completed.
    split.
    {
      rewrite Htr.
      apply in_app_iff.
      left.
      exact Hin_completed.
    }
    split.
    {
      pose proof
        (@event_time_in_timed_step_star_bounds
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT)
           net_before_later pre_later ev_completed
           Hprefix Hin_completed)
        as [_ Hcompleted_time].
      destruct (timed_step_time Hlater_step) as [Hlater_time _].
      eapply Nat.le_trans.
      {
        exact Hcompleted_time.
      }
      {
        apply Nat.lt_le_incl.
        exact Hlater_time.
      }
    }
    unfold cadence_chorus_event_outputs, cadence_event_outputs.
    exact Hout_completed.
  Qed.

  Lemma cadence_liveness_skipped_state_reflected_by_later_time
      (tr pre_later post_later : list CadenceEventT)
      (ev_later : CadenceEventT)
      (net_before_later net_after_later net_final : CadenceNetworkT)
      (v : Validator) (slot_no : nat) (st_later : CadenceLocalStateT) :
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      CadenceTimedParamsT (@timed_init_network CadenceTimedParamsT)
      net_before_later pre_later ->
    @timed_step CadenceTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star CadenceTimedParamsT
      net_after_later net_final post_later ->
    node_is_honest v = true ->
    tn_state net_before_later v = CadenceHonestNodeState st_later ->
    slot_number_skipped
      slot_no (mls_skipped_slots (cls_chorus st_later)) = true ->
    cadence_slot_skipped_by_time tr (te_time ev_later) v slot_no.
  Proof.
    intros Htr Hprefix Hlater_step Hsuffix Hhonest Hstate Hskipped.
    assert
      (Hinit_state :
        tn_state (@timed_init_network CadenceTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert CadenceByzantineData
             node_is_honest cadence_byzantine_init v)
        by reflexivity.
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (cadence_timed_step_star_skipped_slots_source_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before_later) (tr:=pre_later)
         (st:=cadence_initial_local_state) (st':=st_later)
         v Hprefix Hinit_state Hstate slot_no Hskipped)
      as [Hskipped_initial | Hsource].
    {
      cbn in Hskipped_initial.
      discriminate.
    }
    destruct Hsource as
      (pre_open & post_open & ev_open & net_before_open & net_after_open
       & st_before_open & opened & Hpre_later & Hprefix_open & Hstep_open
       & Hsuffix_open & Hstate_before_open & _Hnot_skipped_before
       & st_after_open & Hstate_after_open & Hskipped_after_open
       & Hlt & Hnot_opened & Hnot_completed & Hout_opened).
    assert
      (Htr_open :
        tr =
          pre_open ++ ev_open :: (post_open ++ ev_later :: post_later)).
    {
      rewrite Htr, Hpre_later.
      rewrite <- app_assoc.
      reflexivity.
    }
    assert
      (Hsuffix_open_final :
        @timed_step_star CadenceTimedParamsT
          net_after_open net_final
          (post_open ++ ev_later :: post_later)).
    {
      eapply cadence_timed_step_star_app.
      {
        exact Hsuffix_open.
      }
      {
        econstructor.
        {
          exact Hlater_step.
        }
        {
          exact Hsuffix.
        }
      }
    }
    assert (Hin_open_pre : In ev_open pre_later).
    {
      rewrite Hpre_later.
      apply in_app_iff.
      right.
      simpl.
      left.
      reflexivity.
    }
    assert (Hopen_time : te_time ev_open <= te_time ev_later).
    {
      pose proof
        (@event_time_in_timed_step_star_bounds
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT)
           net_before_later pre_later ev_open
           Hprefix Hin_open_pre)
        as [_ Hopen_before].
      destruct (timed_step_time Hlater_step) as [Hlater_time _].
      eapply Nat.le_trans.
      {
        exact Hopen_before.
      }
      {
        apply Nat.lt_le_incl.
        exact Hlater_time.
      }
    }
    eapply cadence_skipped_observation_by_time.
    {
      exact Hhonest.
    }
    {
      exact Htr_open.
    }
    {
      exact Hprefix_open.
    }
    {
      exact Hstep_open.
    }
    {
      exact Hsuffix_open_final.
    }
    {
      exact Hopen_time.
    }
    {
      exact Hstate_before_open.
    }
    {
      exact Hstate_after_open.
    }
    {
      exact Hskipped_after_open.
    }
    {
      exact Hlt.
    }
    {
      exact Hnot_opened.
    }
    {
      exact Hnot_completed.
    }
    {
      exact Hout_opened.
    }
  Qed.

  Lemma cadence_liveness_completed_state_false_from_no_completed_by_later_time
      (tr pre_later post_later : list CadenceEventT)
      (ev_later : CadenceEventT)
      (net_before_later net_after_later : CadenceNetworkT)
      (v : Validator) (slot_no : nat) (st_later : CadenceLocalStateT) :
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      CadenceTimedParamsT (@timed_init_network CadenceTimedParamsT)
      net_before_later pre_later ->
    @timed_step CadenceTimedParamsT
      net_before_later net_after_later ev_later ->
    node_is_honest v = true ->
    tn_state net_before_later v = CadenceHonestNodeState st_later ->
    ~ cadence_slot_completed_by_time tr (te_time ev_later) v slot_no ->
    slot_number_completed
      slot_no (mls_completed_slots (cls_chorus st_later)) = false.
  Proof.
    intros Htr Hprefix Hlater_step Hhonest Hstate Hno_completed.
    destruct
      (slot_number_completed
         slot_no (mls_completed_slots (cls_chorus st_later)))
      eqn:Hcompleted.
    {
      exfalso.
      apply Hno_completed.
      eapply cadence_liveness_completed_state_reflected_by_later_time;
        eauto.
    }
    {
      reflexivity.
    }
  Qed.

  Lemma cadence_liveness_skipped_state_false_from_no_skipped_by_later_time
      (tr pre_later post_later : list CadenceEventT)
      (ev_later : CadenceEventT)
      (net_before_later net_after_later net_final : CadenceNetworkT)
      (v : Validator) (slot_no : nat) (st_later : CadenceLocalStateT) :
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      CadenceTimedParamsT (@timed_init_network CadenceTimedParamsT)
      net_before_later pre_later ->
    @timed_step CadenceTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star CadenceTimedParamsT
      net_after_later net_final post_later ->
    node_is_honest v = true ->
    tn_state net_before_later v = CadenceHonestNodeState st_later ->
    ~ cadence_slot_skipped_by_time tr (te_time ev_later) v slot_no ->
    slot_number_skipped
      slot_no (mls_skipped_slots (cls_chorus st_later)) = false.
  Proof.
    intros Htr Hprefix Hlater_step Hsuffix Hhonest Hstate Hno_skipped.
    destruct
      (slot_number_skipped
         slot_no (mls_skipped_slots (cls_chorus st_later)))
      eqn:Hskipped.
    {
      exfalso.
      apply Hno_skipped.
      eapply cadence_liveness_skipped_state_reflected_by_later_time;
        eauto.
    }
    {
      reflexivity.
    }
  Qed.

  Lemma cadence_projection_honest_slot_state
      (source_trace : list CadenceEventT) (watched_slot : SlotT)
      (source : CadenceNetworkT) :
    forall target v source_local,
      cadence_network_projects
        (source_trace:=source_trace) (watched_slot:=watched_slot)
        [] source target ->
      node_is_honest v = true ->
      tn_state source v = CadenceHonestNodeState source_local ->
      exists target_local,
        tn_state target v = McpHonestState target_local /\
        get_slot_state watched_slot (cls_chorus source_local) =
        get_slot_state watched_slot target_local.
  Proof.
    intros target v source_local Hprojects Hhonest Hstate.
    pose proof (cadence_projected_states Hprojects v) as Hnode.
    replace (tn_state source v)
      with
        (@CadenceHonestNodeState
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert CadenceByzantineData source_local)
      in Hnode by (symmetry; exact Hstate).
    inversion Hnode; subst; try congruence.
    exists target0.
    split.
    {
      reflexivity.
    }
    {
      assert
        (Hsource_eq :
          @CadenceHonestNodeState
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert CadenceByzantineData source0 =
          @CadenceHonestNodeState
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert CadenceByzantineData source_local).
      {
        etransitivity.
        {
          exact H.
        }
        {
          exact Hstate.
        }
      }
      inversion Hsource_eq; subst source0.
      exact (cadence_projected_slot_state H2).
    }
  Qed.

  Definition own_slot_vote_reflected
      (me : Validator) (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) : Prop :=
    mss_own_vote_sent slot_state = true ->
    exists vote : VoteMessageT,
      vote_message_slot vote = s /\
      vote_message_voter vote = me /\
      vote_seen vote (mss_votes slot_state) = true.

  Lemma cadence_liveness_mark_slot_finalized_preserves_own_slot_vote
      (me : Validator) (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    own_slot_vote_reflected me s slot_state ->
    own_slot_vote_reflected me s (mark_slot_finalized slot_state).
  Proof using Type.
    intros Hreflected Hsent.
    unfold mark_slot_finalized in Hsent |- *.
    simpl in Hsent |- *.
    apply Hreflected.
    exact Hsent.
  Qed.

  Lemma cadence_liveness_inner_net_handler_preserves_own_slot_vote
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (s : SlotT) :
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    own_slot_vote_reflected me s (get_slot_state s st) ->
    own_slot_vote_reflected me s (get_slot_state s st').
  Proof using Type validators_all.
    intros Hhandler Hreflected Hvoted_after.
    destruct (mss_own_vote_sent (get_slot_state s st)) eqn:Hvoted_before.
    {
      destruct (Hreflected Hvoted_before)
        as (vote & Hslot & Hvoter & Hseen).
      exists vote.
      split; [ exact Hslot | ].
      split; [ exact Hvoter | ].
      eapply mcp_liveness_honest_net_handler_preserves_vote_seen.
      {
        exact Hhandler.
      }
      {
        exact Hseen.
      }
    }
    {
      destruct
        (mcp_liveness_honest_net_handler_false_to_true_sends_vote_from_voter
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
           now me src me msg st
           (st':=st') (outs:=outputs) (sent:=sent) s
           Hhandler (validators_all me) Hvoted_before Hvoted_after)
        as (vote & slot_state & _Hvote & Hslot & Hvoter
            & _Hsent & _Hdeadline & Hseen).
      exists vote.
      repeat split; assumption.
    }
  Qed.

  Lemma cadence_liveness_inner_input_handler_preserves_own_slot_vote
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (s : SlotT) :
    honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    own_slot_vote_reflected me s (get_slot_state s st) ->
    own_slot_vote_reflected me s (get_slot_state s st').
  Proof using Type.
    intros Hhandler Hreflected Hvoted_after.
    pose proof
      (mcp_liveness_honest_input_handler_preserves_own_vote_sent
         validators decrypt_share recover_proposals fast_certificate_shares
         sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
         me inp st (st':=st') (outs:=outputs) (sent:=sent) s Hhandler)
      as Hpreserved.
    rewrite Hpreserved in Hvoted_after.
    destruct (Hreflected Hvoted_after)
      as (vote & Hslot & Hvoter & Hseen).
    exists vote.
    split; [ exact Hslot | ].
    split; [ exact Hvoter | ].
    eapply mcp_liveness_honest_input_handler_preserves_vote_seen.
    {
      exact Hhandler.
    }
    {
      exact Hseen.
    }
  Qed.

  Lemma cadence_liveness_inner_timer_handler_preserves_own_slot_vote
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT))
      (s : SlotT) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot
      valid_fast_metablock valid_mvba_input
      try_fallback_metablock
      now me tm st = (outputs, st', sent, commands) ->
    own_slot_vote_reflected me s (get_slot_state s st) ->
    own_slot_vote_reflected me s (get_slot_state s st').
  Proof using Type validators_all.
    intros Hhandler Hreflected Hvoted_after.
    destruct (mss_own_vote_sent (get_slot_state s st)) eqn:Hvoted_before.
    {
      destruct (Hreflected Hvoted_before)
        as (vote & Hslot & Hvoter & Hseen).
      exists vote.
      split; [ exact Hslot | ].
      split; [ exact Hvoter | ].
      eapply mcp_liveness_honest_timer_handler_preserves_vote_seen.
      {
        exact Hhandler.
      }
      {
        exact Hseen.
      }
    }
    {
      destruct
        (mcp_liveness_honest_timer_handler_false_to_true_sends_own_vote
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me me tm st
           (st':=st') (outs:=outputs) (sent:=sent)
           (timer_commands:=commands) s
           Hhandler (validators_all me) Hvoted_before Hvoted_after)
        as (_Hsent & _Hdeadline & Hseen).
      exists (vote_message_for decrypt_share sign_entry me s
        (get_slot_state s st)).
      repeat split; try reflexivity.
      exact Hseen.
    }
  Qed.

  Lemma cadence_liveness_honest_net_handler_preserves_own_slot_vote
      (now : LocalTime) (me src : Validator) (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (target_slot : SlotT) :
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
      now me src msg st = (outputs, st', sent) ->
    own_slot_vote_reflected
      me target_slot (get_slot_state target_slot (cls_chorus st)) ->
    own_slot_vote_reflected
      me target_slot (get_slot_state target_slot (cls_chorus st')).
  Proof using Type validators_all.
    intros Hhandler Hreflected.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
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
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      eapply cadence_liveness_inner_net_handler_preserves_own_slot_vote.
      {
        exact Hchorus.
      }
      {
        exact Hreflected.
      }
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hreflected.
    }
  Qed.

  Lemma cadence_liveness_honest_input_handler_preserves_own_slot_vote
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (target_slot : SlotT) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    own_slot_vote_reflected
      me target_slot (get_slot_state target_slot (cls_chorus st)) ->
    own_slot_vote_reflected
      me target_slot (get_slot_state target_slot (cls_chorus st')).
  Proof using Type.
    intros Hhandler Hreflected.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      eapply cadence_liveness_inner_input_handler_preserves_own_slot_vote.
      {
        exact Hchorus.
      }
      {
        exact Hreflected.
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      eapply cadence_liveness_inner_input_handler_preserves_own_slot_vote.
      {
        exact Hchorus.
      }
      {
        exact Hreflected.
      }
    }
  Qed.

  Lemma cadence_liveness_honest_startup_handler_preserves_own_slot_vote
      (me : Validator) (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (target_slot : SlotT) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    own_slot_vote_reflected
      me target_slot (get_slot_state target_slot (cls_chorus st)) ->
    own_slot_vote_reflected
      me target_slot (get_slot_state target_slot (cls_chorus st')).
  Proof using Type.
    intros Hhandler Hreflected.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    exact Hreflected.
  Qed.

  Lemma cadence_liveness_honest_timer_handler_preserves_own_slot_vote
      (now : LocalTime) (me : Validator) (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (target_slot : SlotT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    own_slot_vote_reflected
      me target_slot (get_slot_state target_slot (cls_chorus st)) ->
    own_slot_vote_reflected
      me target_slot (get_slot_state target_slot (cls_chorus st')).
  Proof using Type validators_all valid_mvba_certificate.
    intros Hhandler Hreflected.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      eapply cadence_liveness_inner_timer_handler_preserves_own_slot_vote.
      {
        exact Hchorus.
      }
      {
        exact Hreflected.
      }
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hopen.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      destruct
        (@cadence_liveness_open_scheduled_prefix_slot_state_transition
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           target_slot (cls_chorus st) chorus'
           mcp_outputs mcp_sent mcp_timer_commands Hopen)
        as [Hslot_state | Hslot_state].
      {
        rewrite Hslot_state.
        exact Hreflected.
      }
      {
        rewrite Hslot_state.
        apply cadence_liveness_mark_slot_finalized_preserves_own_slot_vote.
        exact Hreflected.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hreflected.
    }
  Qed.

  Lemma cadence_liveness_timed_step_preserves_own_slot_vote
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (target_slot : SlotT) :
    @timed_step CadenceTimedParamsT net net' ev ->
    (exists st,
      tn_state net v = CadenceHonestNodeState st /\
      own_slot_vote_reflected
        v target_slot
        (get_slot_state target_slot (cls_chorus st))) ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      own_slot_vote_reflected
        v target_slot
        (get_slot_state target_slot (cls_chorus st')).
  Proof using Type validators_all.
    intros Hstep (st & Hstate & Hreflected).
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
         CadenceTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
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
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          reflexivity.
        }
        {
          eapply cadence_liveness_honest_net_handler_preserves_own_slot_vote.
          {
            exact Hhonest.
          }
          {
            exact Hreflected.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
          (cadence_honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
             conductor_config acs_decision_delay h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          reflexivity.
        }
        {
          eapply cadence_liveness_honest_input_handler_preserves_own_slot_vote.
          {
            exact Hhonest.
          }
          {
            exact Hreflected.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
          (cadence_honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
             conductor_config acs_decision_delay h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          reflexivity.
        }
        {
          eapply cadence_liveness_honest_input_handler_preserves_own_slot_vote.
          {
            exact Hhonest.
          }
          {
            exact Hreflected.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
        eexists.
        split.
        {
          reflexivity.
        }
        {
          exact Hreflected.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          reflexivity.
        }
        {
          eapply cadence_liveness_honest_timer_handler_preserves_own_slot_vote.
          {
            exact Hhonest.
          }
          {
            exact Hreflected.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
      }
    }
    all:
      exists st;
      split; assumption.
  Qed.

  Lemma cadence_liveness_timed_step_star_preserves_own_slot_vote
      (net net' : CadenceNetworkT) (tr : list CadenceEventT)
      (v : Validator) (target_slot : SlotT) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    (exists st,
      tn_state net v = CadenceHonestNodeState st /\
      own_slot_vote_reflected
        v target_slot
        (get_slot_state target_slot (cls_chorus st))) ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      own_slot_vote_reflected
        v target_slot
        (get_slot_state target_slot (cls_chorus st')).
  Proof using Type validators_all.
    intros Hstar Hreflected.
    induction Hstar as [net0 | net1 net2 net3 ev rest Hstep Hsuffix IH].
    {
      exact Hreflected.
    }
    {
      apply IH.
      eapply cadence_liveness_timed_step_preserves_own_slot_vote.
      {
        exact Hstep.
      }
      {
        exact Hreflected.
      }
    }
  Qed.

  Lemma cadence_liveness_initial_own_slot_vote_reflected
      (v : Validator) (s : SlotT) :
    own_slot_vote_reflected v s
      (get_slot_state s
        (cls_chorus
          (@cadence_initial_local_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert))).
  Proof using Type.
    unfold own_slot_vote_reflected.
    simpl.
    discriminate.
  Qed.

  Lemma cadence_liveness_initialized_own_slot_vote_reflected
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (s : SlotT) (st : CadenceLocalStateT) :
    @cadence_honest_node Validator node_is_honest v ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    tn_state net v = CadenceHonestNodeState st ->
    own_slot_vote_reflected v s
      (get_slot_state s (cls_chorus st)).
  Proof using Type validators_all.
    intros Hhonest Hexec Hstate.
    destruct
      (cadence_liveness_timed_step_star_preserves_own_slot_vote
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net) (tr:=tr) (v:=v) (target_slot:=s) Hexec)
      as [st' [Hstate' Hreflected]].
    {
      exists
        (@cadence_initial_local_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert).
      split.
      {
        change
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert CadenceByzantineData
             node_is_honest cadence_byzantine_init v =
           CadenceHonestNodeState cadence_initial_local_state).
        unfold cadence_initial_node_state.
        unfold cadence_honest_node in Hhonest.
        rewrite Hhonest.
        reflexivity.
      }
      {
        apply cadence_liveness_initial_own_slot_vote_reflected.
      }
    }
    rewrite Hstate in Hstate'.
    inversion Hstate'; subst st'.
    exact Hreflected.
  Qed.


  Definition cadence_liveness_finalized_slots_completed_state
      (st : CadenceLocalStateT) : Prop :=
    mcp_liveness_finalized_slots_completed_state (cls_chorus st).

  Lemma cadence_liveness_open_chorus_slot_finalized_slots_completed_state
      (me : Validator) (opened : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      validators network_delta phase_gap clock_epsilon
      recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate me opened st =
      (outputs, st', sent, commands) ->
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type decrypt_share valid_mvba_input valid_mvba_certificate.
    intros Hopen Hstate.
    eapply
      (mcp_liveness_honest_input_handler_finalized_slots_completed_state
         validators decrypt_share recover_proposals fast_certificate_shares
         sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
         me (MInputOpenSlot opened)).
    {
      eapply cadence_liveness_open_chorus_slot_as_input.
      exact Hopen.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma
    cadence_liveness_open_scheduled_prefix_finalized_slots_completed_state
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      validators network_delta phase_gap clock_epsilon
      recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate conductor_config
      me target_slot_no scheduled_slots st =
      (outputs, st', sent, commands) ->
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type decrypt_share valid_mvba_input valid_mvba_certificate.
    revert st st' outputs sent commands.
    induction scheduled_slots as [|slot_no rest IH];
      intros st st' outputs sent commands Hopen Hstate.
    {
      inversion Hopen; subst.
      exact Hstate.
    }
    {
      simpl in Hopen.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             validators network_delta phase_gap clock_epsilon
             recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate me
             (acs_slot_at conductor_config slot_no) st)
          as [[[first_outputs first_state] first_sent] first_commands]
          eqn:Hfirst.
        destruct
          (cadence_open_scheduled_prefix
             validators network_delta phase_gap clock_epsilon
             recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate conductor_config
             me target_slot_no rest first_state)
          as [[[rest_outputs rest_state] rest_sent] rest_commands]
          eqn:Hrest.
        inversion Hopen; subst; clear Hopen.
        eapply IH.
        {
          exact Hrest.
        }
        {
          eapply
            cadence_liveness_open_chorus_slot_finalized_slots_completed_state.
          {
            exact Hfirst.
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
             recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate conductor_config
             me target_slot_no rest st)
          as [[[rest_outputs rest_state] rest_sent] rest_commands]
          eqn:Hrest.
        inversion Hopen; subst; clear Hopen.
        eapply IH; eauto.
      }
    }
  Qed.

  Lemma
    cadence_liveness_honest_net_handler_finalized_slots_completed_state
      (now : LocalTime) (me src : Validator) (msg : CadenceMessageT)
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
      now me src msg st = (outputs, st', sent) ->
    cadence_liveness_finalized_slots_completed_state st ->
    cadence_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    intros Hhandler Hstate.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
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
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_liveness_finalized_slots_completed_state in *.
      simpl.
      eapply mcp_liveness_honest_net_handler_finalized_slots_completed_state.
      {
        exact Hchorus.
      }
      {
        exact Hstate.
      }
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hstate.
    }
  Qed.

  Lemma
    cadence_liveness_honest_input_handler_finalized_slots_completed_state
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_liveness_finalized_slots_completed_state st ->
    cadence_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    intros Hhandler Hstate.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_liveness_finalized_slots_completed_state in *.
      simpl.
      eapply mcp_liveness_honest_input_handler_finalized_slots_completed_state;
        eauto.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_liveness_finalized_slots_completed_state in *.
      simpl.
      eapply mcp_liveness_honest_input_handler_finalized_slots_completed_state;
        eauto.
    }
  Qed.

  Lemma
    cadence_liveness_honest_startup_handler_finalized_slots_completed_state
      (me : Validator) (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_liveness_finalized_slots_completed_state st ->
    cadence_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    intros Hhandler Hstate.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    exact Hstate.
  Qed.

  Lemma
    cadence_liveness_honest_timer_handler_finalized_slots_completed_state
      (now : LocalTime) (me : Validator) (tm : CadenceTimerT)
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
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_liveness_finalized_slots_completed_state st ->
    cadence_liveness_finalized_slots_completed_state st'.
  Proof using Type valid_mvba_certificate.
    intros Hhandler Hstate.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
           try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_liveness_finalized_slots_completed_state in *.
      simpl.
      eapply mcp_liveness_honest_timer_handler_finalized_slots_completed_state;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hopen.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_liveness_finalized_slots_completed_state in *.
      simpl.
      eapply
        cadence_liveness_open_scheduled_prefix_finalized_slots_completed_state;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hstate.
    }
  Qed.

  Lemma cadence_liveness_timed_step_preserves_finalized_slots_completed_state
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) :
    @timed_step CadenceTimedParamsT net net' ev ->
    (exists st,
      tn_state net v = CadenceHonestNodeState st /\
      cadence_liveness_finalized_slots_completed_state st) ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      cadence_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    intros Hstep (st & Hstate & Hinv).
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
         CadenceTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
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
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          reflexivity.
        }
        {
          eapply
            cadence_liveness_honest_net_handler_finalized_slots_completed_state;
            eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
          (cadence_honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
             conductor_config acs_decision_delay h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          reflexivity.
        }
        {
          eapply
            cadence_liveness_honest_input_handler_finalized_slots_completed_state;
            eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
          (cadence_honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
             conductor_config acs_decision_delay h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          reflexivity.
        }
        {
          eapply
            cadence_liveness_honest_input_handler_finalized_slots_completed_state;
            eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
        eexists.
        split.
        {
          reflexivity.
        }
        {
          exact Hinv.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          reflexivity.
        }
        {
          eapply
            cadence_liveness_honest_timer_handler_finalized_slots_completed_state;
            eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
      }
    }
    all:
      exists st;
      split; assumption.
  Qed.

  Lemma
    cadence_liveness_timed_step_star_preserves_finalized_slots_completed_state
      (net net' : CadenceNetworkT) (tr : list CadenceEventT)
      (v : Validator) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    (exists st,
      tn_state net v = CadenceHonestNodeState st /\
      cadence_liveness_finalized_slots_completed_state st) ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      cadence_liveness_finalized_slots_completed_state st'.
  Proof using Type.
    intros Hstar Hinv.
    induction Hstar as [net0 | net1 net2 net3 ev rest Hstep Hsuffix IH].
    {
      exact Hinv.
    }
    {
      apply IH.
      eapply
        cadence_liveness_timed_step_preserves_finalized_slots_completed_state;
        eauto.
    }
  Qed.

  Lemma cadence_liveness_initialized_finalized_slots_completed_state
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) :
    @cadence_honest_node Validator node_is_honest v ->
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    exists st,
      tn_state net v = CadenceHonestNodeState st /\
      cadence_liveness_finalized_slots_completed_state st.
  Proof using Type.
    intros Hhonest Hexec.
    eapply
      cadence_liveness_timed_step_star_preserves_finalized_slots_completed_state.
    {
      exact Hexec.
    }
    {
      exists
        (@cadence_initial_local_state
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert).
      split.
      {
        change
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert CadenceByzantineData
             node_is_honest cadence_byzantine_init v =
           CadenceHonestNodeState cadence_initial_local_state).
        unfold cadence_initial_node_state.
        unfold cadence_honest_node in Hhonest.
        rewrite Hhonest.
        reflexivity.
      }
      {
        unfold cadence_liveness_finalized_slots_completed_state.
        simpl.
        apply mcp_liveness_initial_finalized_slots_completed_state.
      }
    }
  Qed.

  Lemma cadence_liveness_scheduled_same_number_eq
      (s opened : SlotT) :
    slot_in_schedule (acs_slot_at conductor_config) s ->
    slot_in_schedule (acs_slot_at conductor_config) opened ->
    slot_number opened = slot_number s ->
    opened = s.
  Proof using Type.
    unfold slot_in_schedule.
    intros [_ Hs] [_ Hopened] Hnumber.
    rewrite <- Hopened.
    rewrite Hnumber.
    exact Hs.
  Qed.

  Lemma cadence_liveness_opened_output_reflected_in_later_state_exact
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (s : SlotT)
      (ev_open ev_later : CadenceEventT)
      (pre_later post_later : list CadenceEventT)
      (net_before_later net_after_later : CadenceNetworkT)
      (st_later : CadenceLocalStateT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @cadence_honest_node Validator node_is_honest v ->
    In ev_open tr ->
    @event_outputs CadenceTimedParamsT
      v (COutputChorus (MOutputOpened s)) ev_open ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      CadenceTimedParamsT (@timed_init_network CadenceTimedParamsT)
      net_before_later pre_later ->
    @timed_step CadenceTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star CadenceTimedParamsT
      net_after_later net post_later ->
    tn_state net_before_later v = CadenceHonestNodeState st_later ->
    te_time ev_open < te_time ev_later ->
    slot_opened s (cls_chorus st_later) = true.
  Proof using Type.
    intros Hexec Henv Hhonest Hopen_in Hopen_output Htr Hprefix
      Hlater_step Hsuffix Hstate_later Hbefore.
    pose proof Hhonest as Hhonest_bool.
    unfold cadence_honest_node in Hhonest_bool.
    assert (Hopen_in_prefix : In ev_open pre_later).
    {
      eapply cadence_event_strictly_before_split_in_prefix.
      {
        exact Htr.
      }
      {
        exact Hlater_step.
      }
      {
        exact Hsuffix.
      }
      {
        exact Hopen_in.
      }
      {
        exact Hbefore.
      }
    }
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT)
         net_before_later pre_later ev_open Hprefix Hopen_in_prefix)
      as [pre_open [post_open [net_before_open [net_after_open
        [Hprefix_split [Hprefix_before [Hopen_step Hprefix_after]]]]]]].
    assert
      (Hinitial_state :
        tn_state (@timed_init_network CadenceTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert CadenceByzantineData
             node_is_honest cadence_byzantine_init v)
        by reflexivity.
      unfold cadence_initial_node_state.
      rewrite Hhonest_bool.
      reflexivity.
    }
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before_open) (tr:=pre_open)
         (st:=cadence_initial_local_state) v
         Hprefix_before Hinitial_state)
      as [st_before_open Hstate_before_open].
    destruct
      (cadence_timed_step_opened_output_matches_post_state
         (net:=net_before_open) (net':=net_after_open) (ev:=ev_open)
         v (st:=st_before_open) s
         Hopen_step Hstate_before_open Hopen_output)
      as [st_after_open [Hstate_after_open Hopened_after_number]].
    pose proof
      (cadence_timed_step_star_opened_slots_preserved_for_node
         (net:=net_after_open) (net':=net_before_later) (tr:=post_open)
         v (st:=st_after_open) (st':=st_later)
         Hprefix_after Hstate_after_open Hstate_later)
      as Hopened_preserved.
    pose proof
      (Hopened_preserved
         (slot_number s) Hopened_after_number)
      as Hopened_later_number.
    unfold slot_number_opened in Hopened_later_number.
    apply List.existsb_exists in Hopened_later_number.
    destruct Hopened_later_number as
      [opened [Hin_opened Hopened_number]].
    apply decidable.bool_decide_eq_true_1 in Hopened_number.
    destruct
      (projection_timed_step_star_exact_opened_slots_source_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before_later) (tr:=pre_later)
         (st:=cadence_initial_local_state) (st':=st_later)
         v Hprefix Hinitial_state Hstate_later opened Hin_opened)
      as [Hin_initial | [ev_opened [Hin_opened_event Hout_opened_event]]].
    {
      simpl in Hin_initial.
      contradiction.
    }
    assert
      (Hs_opened_by_time :
        cadence_slot_opened_by_time tr (tn_time net) v s).
    {
      exists ev_open.
      repeat split.
      {
        exact Hopen_in.
      }
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             CadenceTimedParamsT
             (@timed_init_network CadenceTimedParamsT)
             net tr ev_open Hexec Hopen_in)
          as [_ Hupper].
        exact Hupper.
      }
      {
        exact Hopen_output.
      }
    }
    assert
      (Hopened_by_time :
        cadence_slot_opened_by_time tr (tn_time net) v opened).
    {
      exists ev_opened.
      repeat split.
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_opened_event.
      }
      {
        assert (Hin_opened_full : In ev_opened tr).
        {
          rewrite Htr.
          apply in_app_iff.
          left.
          exact Hin_opened_event.
        }
        pose proof
          (@event_time_in_timed_step_star_bounds
             CadenceTimedParamsT
             (@timed_init_network CadenceTimedParamsT)
             net tr ev_opened Hexec Hin_opened_full)
          as [_ Hupper].
        exact Hupper.
      }
      {
        exact Hout_opened_event.
      }
    }
    pose proof
      (cadence_public_opened_observation_in_schedule
         (tr:=tr) (net:=net) (v:=v) (t:=tn_time net)
         (opened:=s) Hexec Henv Hhonest Hs_opened_by_time)
      as Hs_scheduled.
    pose proof
      (cadence_public_opened_observation_in_schedule
         (tr:=tr) (net:=net) (v:=v) (t:=tn_time net)
         (opened:=opened) Hexec Henv Hhonest Hopened_by_time)
      as Hopened_scheduled.
    assert (Heq_opened : opened = s).
    {
      eapply cadence_liveness_scheduled_same_number_eq.
      {
        exact Hs_scheduled.
      }
      {
        exact Hopened_scheduled.
      }
      {
        exact Hopened_number.
      }
    }
    subst opened.
    exact
      (projection_in_open_slots_slot_opened
         s (cls_chorus st_later) Hin_opened).
  Qed.

  Lemma cadence_liveness_open_unresolved_state_active_by_later_time
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (s : SlotT) (cutoff : GlobalTime)
      (ev_later : CadenceEventT)
      (pre_later post_later : list CadenceEventT)
      (net_before_later net_after_later : CadenceNetworkT)
      (st_later : CadenceLocalStateT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @cadence_honest_node Validator node_is_honest v ->
    cadence_slot_opened_by_time tr cutoff v s ->
    cutoff < te_time ev_later ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      CadenceTimedParamsT (@timed_init_network CadenceTimedParamsT)
      net_before_later pre_later ->
    @timed_step CadenceTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star CadenceTimedParamsT
      net_after_later net post_later ->
    tn_state net_before_later v = CadenceHonestNodeState st_later ->
    ~ cadence_slot_completed_by_time
        tr (te_time ev_later) v (slot_number s) ->
    ~ cadence_slot_skipped_by_time
        tr (te_time ev_later) v (slot_number s) ->
    active_participating s (cls_chorus st_later) = true.
  Proof using Type.
    intros Hexec Henv Hhonest Hopened Hcutoff Htr Hprefix
      Hlater_step Hsuffix Hstate_later Hnot_completed Hnot_skipped.
    pose proof Hhonest as Hhonest_bool.
    unfold cadence_honest_node in Hhonest_bool.
    destruct Hopened as [ev_open [Hopen_in [Hopen_time Hopen_output]]].
    assert
      (Hopened_later :
        slot_opened s (cls_chorus st_later) = true).
    {
      eapply cadence_liveness_opened_output_reflected_in_later_state_exact.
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
        exact Hopen_in.
      }
      {
        exact Hopen_output.
      }
      {
        exact Htr.
      }
      {
        exact Hprefix.
      }
      {
        exact Hlater_step.
      }
      {
        exact Hsuffix.
      }
      {
        exact Hstate_later.
      }
      {
        exact (Nat.le_lt_trans _ _ _ Hopen_time Hcutoff).
      }
    }
    assert
      (Hcompleted_later :
        slot_number_completed
          (slot_number s)
          (mls_completed_slots (cls_chorus st_later)) = false).
    {
      eapply
        cadence_liveness_completed_state_false_from_no_completed_by_later_time.
      {
        exact Htr.
      }
      {
        exact Hprefix.
      }
      {
        exact Hlater_step.
      }
      {
        exact Hhonest_bool.
      }
      {
        exact Hstate_later.
      }
      {
        exact Hnot_completed.
      }
    }
    assert
      (Hskipped_later :
        slot_number_skipped
          (slot_number s)
          (mls_skipped_slots (cls_chorus st_later)) = false).
    {
      eapply
        cadence_liveness_skipped_state_false_from_no_skipped_by_later_time.
      {
        exact Htr.
      }
      {
        exact Hprefix.
      }
      {
        exact Hlater_step.
      }
      {
        exact Hsuffix.
      }
      {
        exact Hhonest_bool.
      }
      {
        exact Hstate_later.
      }
      {
        exact Hnot_skipped.
      }
    }
    destruct
      (cadence_liveness_initialized_finalized_slots_completed_state
         (tr:=pre_later) (net:=net_before_later) (v:=v)
         Hhonest Hprefix)
      as [st_invariant [Hstate_invariant Hfinalized_completed]].
    rewrite Hstate_later in Hstate_invariant.
    inversion Hstate_invariant; subst st_invariant.
    assert
      (Hnot_finalized :
        slot_finalized s (cls_chorus st_later) = false).
    {
      destruct (slot_finalized s (cls_chorus st_later))
        eqn:Hfinalized.
      {
        pose proof (Hfinalized_completed s Hfinalized) as Hcompleted.
        rewrite Hcompleted_later in Hcompleted.
        discriminate.
      }
      {
        reflexivity.
      }
    }
    eapply mcp_liveness_active_participating_from_components.
    {
      exact Hopened_later.
    }
    {
      exact Hnot_finalized.
    }
    {
      exact Hskipped_later.
    }
  Qed.


  (**
    The public liveness environment determines every Conductor implementation
    obligation except the finite search for the first slot whose start has not
    passed.  Median positivity and range follow from the concrete median,
    quorum size, and public Byzantine bound.  The final periodic construction
    discharges [first_slot_oracle_correct] with
    [periodic_conductor_config_first_slot_oracle_correct].
  *)
  Lemma cadence_public_liveness_conductor_implementation
      (GST ell conductor_open_lag timer_lag mvba_latency
       slot_period : nat)
      (watched_slots : list SlotT)
      (tr : list CadenceEventT) (net : CadenceNetworkT) :
    @acs_conductor_first_slot_oracle_correct
      Validator conductor_config ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    @CadenceConductorImplementationObligations
      Validator validators node_is_honest
      network_delta clock_epsilon conductor_config.
  Proof using Type.
    intros Hfirst_slot Henv.
    pose proof
      (cadence_public_liveness_slot_schedule Henv)
      as Hschedule.
    constructor.
    {
      exact (cadence_public_slot_schedule_config_wf Hschedule).
    }
    {
      constructor.
      {
        exact (cadence_public_slot_schedule_config_wf Hschedule).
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
      exact
        (cadence_public_slot_schedule_network_delta_matches Hschedule).
    }
    {
      exact
        (cadence_public_slot_schedule_clock_epsilon_matches Hschedule).
    }
    {
      exact Hfirst_slot.
    }
    {
      intros pairs Hpositive Hquorum.
      eapply cadence_acs_quorum_median_positive.
      {
        exact Hquorum.
      }
      {
        exact Hpositive.
      }
    }
    {
      intros pairs Hpositive Hnodup Hquorum.
      eapply cadence_acs_quorum_median_range.
      {
        exact (cadence_public_liveness_honest_quorum Henv).
      }
      {
        exact Hnodup.
      }
      {
        exact Hquorum.
      }
    }
  Qed.

  (**
    An honest opening of any canonical scheduled slot is not globally early.

    This executable timer fact is independent of whether the slot appears in
    the finite [watched_slots] list used by the public liveness conclusion.
    The watched-list wrapper below derives [cadence_slot_in_schedule s] from
    the public environment.
  *)
  Lemma cadence_public_liveness_no_early_open_scheduled
      (GST ell conductor_open_lag timer_lag mvba_latency
       slot_period : nat)
      (watched_slots : list SlotT)
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (s : SlotT) (v : Validator) (ev : CadenceEventT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    cadence_slot_in_schedule conductor_config s ->
    @cadence_honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_outputs CadenceTimedParamsT
      v (COutputChorus (MOutputOpened s)) ev ->
    slot_start network_delta s <= te_time ev.
  Proof using Type.
    intros Hexec Henv Hs_scheduled Hhonest Hin_ev Hopened.
    pose proof Hhonest as Hhonest_bool.
    unfold cadence_honest_node in Hhonest_bool.
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor.
    assert
      (Hopened_by_time :
        cadence_slot_number_opened_by_time
          tr (te_time ev) v (slot_number s)).
    {
      exists s.
      split.
      {
        reflexivity.
      }
      {
        exists ev.
        repeat split.
        {
          exact Hin_ev.
        }
        {
          reflexivity.
        }
        {
          exact Hopened.
        }
      }
    }
    destruct
      (cadence_public_opened_observation_timer_source
         (tr:=tr) (net:=net) (v:=v)
         (t:=te_time ev) (slot_no:=slot_number s)
         Hexec Hconductor Hhonest Hopened_by_time)
      as [opened [ev_open [fired
        [Hopened_number [Hin_open [Hopen_time
          [Hopened_output [Htimer Hslot_le]]]]]]]].
    destruct
      (cadence_open_slot_timer_firing_has_prior_conductor_output_due
         (tr:=tr) (net:=net) ev_open (v:=v) fired
         Hexec Hhonest_bool Hin_open Htimer)
      as [deadline [ev_sched
        [Hin_sched [Hscheduled
          [Hschedule_output [_Hschedule_before Hdeadline_due]]]]]].
    pose proof
      (cadence_honest_schedule_output_after_slot_start
         (tr:=tr) (net:=net) ev_sched (v:=v) fired deadline
         Hexec Hhonest_bool Hin_sched Hschedule_output)
      as Hschedule_after_start.
    pose proof
      (cadence_public_liveness_slot_schedule Henv)
      as Hschedule_env.
    pose proof
      (cadence_public_slot_schedule_network_delta_matches Hschedule_env)
      as Hdelta_matches.
    pose proof
      (cadence_public_slot_schedule_clock_epsilon_matches Hschedule_env)
      as Hepsilon_matches.
    rewrite Hdelta_matches, Hepsilon_matches in Hschedule_after_start.
    destruct
      (cadence_public_liveness_bounded_clock_skew Henv
         (h:=v) (te_time ev_open) Hhonest)
      as [Hclock_upper _Hclock_lower].
    change
      (local_clock v (te_time ev_open) <=
        te_time ev_open + clock_epsilon)
      in Hclock_upper.
    assert
      (Hfired_after_start :
        slot_start network_delta fired <= te_time ev_open).
    {
      assert
        (Hwith_epsilon :
          slot_start network_delta fired + clock_epsilon <=
          te_time ev_open + clock_epsilon).
      {
        eapply Nat.le_trans.
        {
          exact Hschedule_after_start.
        }
        eapply Nat.le_trans.
        {
          exact Hdeadline_due.
        }
        {
          exact Hclock_upper.
        }
      }
      exact
        ((proj2
            (Nat.add_le_mono_r
               (slot_start network_delta fired)
               (te_time ev_open) clock_epsilon))
           Hwith_epsilon).
    }
    pose proof
      (cadence_scheduled_open_timer_in_schedule_public
         (tr:=tr) (net:=net) (ev_sched:=ev_sched)
         (v:=v) (opened:=fired) (deadline:=deadline)
         Hexec Hconductor Hhonest_bool Hin_sched Hscheduled)
      as Hfired_scheduled.
    unfold cadence_slot_in_schedule, slot_in_schedule
      in Hs_scheduled, Hfired_scheduled.
    destruct Hs_scheduled as [Hs_positive Hs_canonical].
    destruct Hfired_scheduled as [Hfired_positive Hfired_canonical].
    assert
      (Hstarts_ordered :
        slot_start network_delta s <=
        slot_start network_delta fired).
    {
      destruct
        (Nat.eq_dec (slot_number s) (slot_number fired))
        as [Hnumbers_equal | Hnumbers_differ].
      {
        assert (Hs_eq_fired : s = fired).
        {
          rewrite <- Hs_canonical, <- Hfired_canonical.
          rewrite Hnumbers_equal.
          reflexivity.
        }
        subst fired.
        reflexivity.
      }
      {
        destruct
          (cadence_public_slot_schedule_wf Hschedule_env)
          as [_Hnumbers [_Hproposers Hdeadlines]].
        assert
          (Hnumbers_lt :
            slot_number s < slot_number fired)
          by lia.
        pose proof
          (Hdeadlines
             (slot_number s) (slot_number fired)
             Hs_positive Hnumbers_lt)
          as Hdeadline_order.
        rewrite Hs_canonical, Hfired_canonical in Hdeadline_order.
        unfold slot_start.
        lia.
      }
    }
    eapply Nat.le_trans.
    {
      exact Hstarts_ordered.
    }
    eapply Nat.le_trans.
    {
      exact Hfired_after_start.
    }
    {
      exact Hopen_time.
    }
  Qed.

  Lemma cadence_public_liveness_no_early_open
      (GST ell conductor_open_lag timer_lag mvba_latency
       slot_period : nat)
      (watched_slots : list SlotT)
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (s : SlotT) (v : Validator) (ev : CadenceEventT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    In s watched_slots ->
    @cadence_liveness_slot_eligible
      Validator network_delta GST ell s ->
    @cadence_honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_outputs CadenceTimedParamsT
      v (COutputChorus (MOutputOpened s)) ev ->
    slot_start network_delta s <= te_time ev.
  Proof using Type.
    intros Hexec Henv Hin_watched _Heligible Hhonest Hin_ev Hopened.
    eapply cadence_public_liveness_no_early_open_scheduled; eauto.
    exact
      (cadence_public_liveness_watched_slots_scheduled
         Henv s Hin_watched).
  Qed.

  Lemma cadence_public_liveness_no_honest_open_skip_conflict
      (GST ell conductor_open_lag timer_lag mvba_latency
       slot_period : nat)
      (watched_slots : list SlotT)
      (tr : list CadenceEventT) (net : CadenceNetworkT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    forall v_open v_skip t_open t_skip slot_no,
      @cadence_honest_node Validator node_is_honest v_open ->
      @cadence_honest_node Validator node_is_honest v_skip ->
      cadence_slot_number_opened_by_time
        tr t_open v_open slot_no ->
      cadence_slot_skipped_by_time tr t_skip v_skip slot_no ->
      False.
  Proof using Type.
    intros Hexec Henv.
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor.
    eapply cadence_conductor_no_honest_open_skip_conflict;
      eauto.
  Qed.

  Lemma cadence_public_liveness_opened_slot_in_final_schedule
      (GST ell conductor_open_lag timer_lag mvba_latency
       slot_period : nat)
      (watched_slots : list SlotT)
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (s : SlotT) (t : GlobalTime)
      (final_local : CadenceLocalStateT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    @cadence_honest_node Validator node_is_honest v ->
    cadence_slot_opened_by_time tr t v s ->
    tn_state net v = CadenceHonestNodeState final_local ->
    acs_conductor_member
      (slot_number s)
      (acs_scheduled_slots (cls_conductor final_local)) = true.
  Proof using Type.
    intros Hexec Henv Hhonest Hopened Hfinal_state.
    pose proof
      (cadence_public_liveness_conductor_safety_environment Henv)
      as Hconductor.
    assert
      (Hopened_number :
        cadence_slot_number_opened_by_time
          tr t v (slot_number s)).
    {
      exists s.
      split; [reflexivity | exact Hopened].
    }
    destruct
      (cadence_public_opened_observation_exact_schedule_source
         (tr:=tr) (net:=net) (v:=v) (t:=t)
         (slot_no:=slot_number s)
         Hexec Hhonest Hopened_number)
      as [opened [ev_fire [deadline [ev_sched
        [Hopened_number'
          [Hin_fire [_Hfire_time [Hopened_output
            [Hin_sched [Hschedule_output Hschedule_before]]]]]]]]]].
    pose proof
      (cadence_public_schedule_output_trace_source
         (tr:=tr) (net:=net) (v:=v)
         ev_sched opened deadline
         Hexec Hhonest Hin_sched Hschedule_output)
      as Htrace_source.
    destruct
      (cadence_schedule_trace_source_slot_number_window_source
         (tr:=tr) (v:=v) (s:=opened)
         (slot_no:=slot_number s)
         Hconductor Hhonest Htrace_source Hopened_number')
      as [first_slot [_Hin_window Hopened_eq]].
    assert (Hopened_same :
      opened = acs_slot_at conductor_config (slot_number s)).
    {
      exact Hopened_eq.
    }
    rewrite Hopened_same in Hschedule_output.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT)
         net tr ev_fire Hexec Hin_fire)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    assert (Hin_sched_pre : In ev_sched pre).
    {
      eapply
        (cadence_event_strictly_before_split_in_prefix
           (tr:=tr) pre (post:=post)
           (ev_middle:=ev_fire) ev_sched
           (net_before_middle:=net_before)
           (net_after_middle:=net_after)
           (net_final:=net)).
      {
        exact Htr.
      }
      {
        exact Hstep.
      }
      {
        exact Hsuffix.
      }
      {
        exact Hin_sched.
      }
      {
        exact Hschedule_before.
      }
    }
    pose proof
      (cadence_public_opened_slot_number_positive
         (tr:=tr) (net:=net) (v:=v) (t:=t)
         (slot_no:=slot_number s)
         Hexec Hconductor Hhonest Hopened_number)
      as Hslot_positive.
    destruct
      (cadence_public_schedule_output_member_before_event
         (tr:=tr) (pre_event:=pre) (post_event:=post)
         (net:=net) (net_before_event:=net_before)
         (net_after_event:=net_after)
         (v:=v) (ev_event:=ev_fire)
         ev_sched (slot_no:=slot_number s) deadline
         Hexec Hconductor Hhonest Htr Hprefix Hstep Hsuffix
         Hin_sched_pre Hschedule_output Hslot_positive)
      as [st_before [Hstate_before Hmember_before]].
    assert (Hstarted_before : In v (tn_started net_before)).
    {
      eapply cadence_timed_step_opened_output_started_before; eauto.
    }
    assert
      (Hremaining :
        @timed_step_star CadenceTimedParamsT
          net_before net (ev_fire :: post)).
    {
      econstructor; eauto.
    }
    eapply
      cadence_timed_step_star_conductor_scheduled_member_preserved_for_started_node.
    {
      exact Hremaining.
    }
    {
      exact Hstarted_before.
    }
    {
      exact Hstate_before.
    }
    {
      exact Hfinal_state.
    }
    {
      exact Hmember_before.
    }
  Qed.

  Lemma timed_step_post_packet_sent_or_pre
      {params : TimedParams}
      (net net' : @timed_network params)
      (ev : @timed_event params)
      (p : @timed_packet params) :
    @timed_step params net net' ev ->
    In p (tn_packets net') ->
    In p (event_sent_packets ev) \/ In p (tn_packets net).
  Proof.
    intros Hstep Hin.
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
      | net0 event_time Htime ];
      autorewrite with timed_network_state in Hin |- *.
    {
      apply in_app_iff in Hin.
      destruct Hin as [Hin_new | Hin_old].
      {
        left.
        destruct
          (net_timer_commands
             (local_time (tp_dst delivered) event_time)
             (tp_dst delivered) (tp_src delivered) (tp_body delivered)
             (tn_state net0 (tp_dst delivered)));
          simpl;
          exact Hin_new.
      }
      {
        right.
        rewrite Hpackets.
        apply in_app_iff in Hin_old.
        apply in_app_iff.
        destruct Hin_old as [Hin_pre | Hin_post].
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
      try (
        apply in_app_iff in Hin;
        destruct Hin as [Hin_new | Hin_old];
        [ left; exact Hin_new
        | right; exact Hin_old ]).
    {
      right.
      rewrite Hpackets.
      apply in_app_iff in Hin.
      apply in_app_iff.
      destruct Hin as [Hin_pre | Hin_post].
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
      right.
      exact Hin.
    }
  Qed.

  (**
    A watched Chorus packet emitted by a composed step is emitted by the paired
    projected step.  The queue simulation supplies a target packet with the
    same operational contents.  It cannot be an old target packet: an old
    watched target packet would project back to an old source packet, whose
    send time is strictly before the current event.
  *)
  Lemma cadence_projected_step_source_sent_packet
      (source_trace : list CadenceEventT)
      (watched_slot : SlotT)
      (source_event : CadenceEventT)
      (target_event :
        @timed_event
          (CadenceProjectedMcpTimedParams source_trace watched_slot))
      (source_packet : @timed_packet CadenceTimedParamsT)
      (dst : Validator) (msg : McpMessageT) :
    cadence_timed_step_projects
      (source_trace:=source_trace) (watched_slot:=watched_slot)
      source_event target_event ->
    In source_packet (event_sent_packets source_event) ->
    project_cadence_packet_body watched_slot source_packet =
      Some (dst, msg) ->
    exists target_packet,
      In target_packet (event_sent_packets target_event) /\
      cadence_packet_projects
        (source_trace:=source_trace) (watched_slot:=watched_slot)
        source_packet target_packet.
  Proof using Type.
    intros Hprojects Hsource_sent Hsource_body.
    destruct Hprojects as
      (prefix & rest
       & source_before & source_after & target_before & target_after
       & _Htrace & _Hprefix & Hsource_step & Htarget_step & Hbefore & Hafter
       & Hsource_sent_by_time & _Htimer_projects & _Hschedule_projects).
    assert
      (Hsource_after :
        In source_packet (tn_packets source_after)).
    {
      eapply cadence_timed_step_event_sent_packet_in_post_queue.
      {
        exact Hsource_step.
      }
      {
        exact Hsource_sent.
      }
    }
    apply in_split in Hsource_after.
    destruct Hsource_after as
      [source_prefix [source_suffix Hsource_queue]].
    pose proof (cadence_projected_packets Hafter) as Hqueue_projects.
    rewrite Hsource_queue in Hqueue_projects.
    destruct
      (cadence_packet_queue_projects_extract_projected
         (target_queue:=tn_packets target_after)
         (dst:=dst) (msg:=msg)
         source_prefix source_suffix source_packet
         Hqueue_projects Hsource_body)
      as
        (target_prefix & target_packet & target_suffix
         & Htarget_queue & Hpacket_projects & _Hrest_projects).
    assert
      (Htarget_after :
        In target_packet (tn_packets target_after)).
    {
      rewrite Htarget_queue.
      apply in_app_iff.
      right.
      simpl.
      left.
      reflexivity.
    }
    destruct
      (timed_step_post_packet_sent_or_pre
         target_packet Htarget_step Htarget_after)
      as [Htarget_sent | Htarget_before].
    {
      exists target_packet.
      split; assumption.
    }
    {
      exfalso.
      pose proof Hpacket_projects as Hpacket_fields.
      destruct Hpacket_fields as
        [_Hsender [_Hsrc [_Hdst [Hsent_at
          [_Hbody Htarget_watched]]]]].
      destruct
        (cadence_packet_queue_projects_target_watched_source
           (source_queue:=tn_packets source_before)
           (target_queue:=tn_packets target_before)
           target_packet
           (cadence_projected_packets Hbefore)
           Htarget_before Htarget_watched)
        as [source_old [Hsource_old Hsource_old_projects]].
      pose proof
        (Hsource_sent_by_time source_old Hsource_old)
        as Hsource_old_time.
      pose proof
        (@timed_step_event_sent_at
           CadenceTimedParamsT
           source_before source_after source_event source_packet
           Hsource_step Hsource_sent)
        as Hsource_packet_time.
      pose proof
        (cadence_projected_time Hbefore)
        as Hbefore_time.
      destruct (timed_step_time Hsource_step)
        as [Hsource_event_after _Hsource_after_time].
      destruct Hsource_old_projects as
        [_Hold_sender [_Hold_src [_Hold_dst [Hold_sent_at
          [_Hold_body _Hold_watched]]]]].
      assert
        (Hsame_sent_at :
          tp_sent_at source_old = tp_sent_at source_packet).
      {
        rewrite <- Hold_sent_at.
        exact Hsent_at.
      }
      rewrite Hsame_sent_at, Hsource_packet_time in Hsource_old_time.
      apply (Nat.lt_irrefl (te_time source_event)).
      exact
        (Nat.le_lt_trans
           (te_time source_event)
           (tn_time source_before)
           (te_time source_event)
           Hsource_old_time Hsource_event_after).
    }
  Qed.

  Lemma cadence_projected_trace_source_sent_packet
      (source_events : list CadenceEventT)
      (watched_slot : SlotT)
      (target_events :
        list
          (@timed_event
             (CadenceProjectedMcpTimedParams source_events watched_slot)))
      (source_packet : @timed_packet CadenceTimedParamsT)
      (dst : Validator) (msg : McpMessageT) :
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_events) (watched_slot:=watched_slot))
      source_events target_events ->
    @sent_in_trace CadenceTimedParamsT source_packet source_events ->
    project_cadence_packet_body watched_slot source_packet =
      Some (dst, msg) ->
    exists target_packet,
      @sent_in_trace
        (CadenceProjectedMcpTimedParams source_events watched_slot)
        target_packet target_events /\
      cadence_packet_projects
        (source_trace:=source_events) (watched_slot:=watched_slot)
        source_packet target_packet.
  Proof.
    intros Hprojects Hsent Hsource_body.
    destruct Hsent as [source_event [Hin_source Hsent_source]].
    destruct
      (cadence_forall2_projected_step_in_source
         source_event Hprojects Hin_source)
      as [target_event [Hin_target Hstep_projects]].
    destruct
      (cadence_projected_step_source_sent_packet
         (source_trace:=source_events) (watched_slot:=watched_slot)
         (source_event:=source_event) (target_event:=target_event)
         (dst:=dst) (msg:=msg) source_packet
         Hstep_projects Hsent_source Hsource_body)
      as [target_packet [Hsent_target Hpacket_projects]].
    exists target_packet.
    split.
    {
      exists target_event.
      split; assumption.
    }
    {
      exact Hpacket_projects.
    }
  Qed.

  (**
    A watched-slot packet covered by the composed network's post-GST delivery
    contract is also delivered in the projected Chorus trace.  The source and
    target traces may allocate different ghost packet identifiers, so the
    target conclusion compares operational packet contents.
  *)
  Lemma cadence_projected_source_packet_delivered_by_network_deadline
      (source_events : list CadenceEventT)
      (watched_slot : SlotT)
      (target_events :
        list
          (@timed_event
             (CadenceProjectedMcpTimedParams source_events watched_slot)))
      (GST Delta end_time : GlobalTime)
      (source_packet : @timed_packet CadenceTimedParamsT)
      (dst : Validator) (msg : McpMessageT) :
    List.Forall2
      (cadence_event_observations_project
         (source_trace:=source_events) (watched_slot:=watched_slot))
      source_events target_events ->
    List.Forall2
      (cadence_timed_step_projects
         (source_trace:=source_events) (watched_slot:=watched_slot))
      source_events target_events ->
    List.Forall2
      (cadence_event_deliveries_project
         (source_trace:=source_events) (watched_slot:=watched_slot))
      source_events target_events ->
    @bounded_delivery_after
      CadenceTimedParamsT GST Delta
      (fun p =>
        node_is_honest (tp_sender p) = true /\
        node_is_honest (tp_dst p) = true)
      source_events end_time ->
    @sent_in_trace CadenceTimedParamsT source_packet source_events ->
    (node_is_honest (tp_sender source_packet) = true /\
      node_is_honest (tp_dst source_packet) = true) ->
    GST <= tp_sent_at source_packet ->
    gst_delivery_deadline GST Delta (tp_sent_at source_packet) <= end_time ->
    project_cadence_packet_body watched_slot source_packet =
      Some (dst, msg) ->
    exists target_packet,
      @sent_in_trace
        (CadenceProjectedMcpTimedParams source_events watched_slot)
        target_packet target_events /\
      cadence_packet_projects
        (source_trace:=source_events) (watched_slot:=watched_slot)
        source_packet target_packet /\
      @delivered_same_contents_in_trace_by
        (CadenceProjectedMcpTimedParams source_events watched_slot)
        target_packet
        (gst_delivery_deadline GST Delta (tp_sent_at target_packet))
        target_events.
  Proof.
    intros Hobservations Hsteps Hdeliveries Hsource_delivery
      Hsent_source Hreliable_source Hafter_gst Hdeadline Hsource_body.
    destruct
      (cadence_projected_trace_source_sent_packet
         (source_events:=source_events) (watched_slot:=watched_slot)
         (target_events:=target_events) (source_packet:=source_packet)
         (dst:=dst) (msg:=msg)
         Hsteps Hsent_source Hsource_body)
      as [target_packet [Hsent_target Hpacket_projects]].
    pose proof Hpacket_projects as Hpacket_fields.
    destruct Hpacket_fields as
      [_Hsender [_Hsrc [Hdst [Hsent_at [_Hbody _Hwatched]]]]].
    assert
      (Hdelivered_source :
        @delivered_in_trace_by
          CadenceTimedParamsT source_packet
          (gst_delivery_deadline GST Delta (tp_sent_at source_packet))
          source_events).
    {
      exact
        (Hsource_delivery
           source_packet Hsent_source Hreliable_source
           Hafter_gst Hdeadline).
    }
    assert
      (Htarget_dst_honest :
        node_is_honest (tp_dst target_packet) = true).
    {
      destruct Hreliable_source as [_Hsource_sender Hsource_dst].
      rewrite Hdst.
      exact Hsource_dst.
    }
    exists target_packet.
    split.
    {
      exact Hsent_target.
    }
    split.
    {
      exact Hpacket_projects.
    }
    rewrite Hsent_at.
    eapply
      (cadence_delivered_same_contents_in_projected_trace_by
         (source_events:=source_events) (target_events:=target_events)
         (source_packet:=source_packet) (target_packet:=target_packet)).
    {
      exact Hobservations.
    }
    {
      exact Hdeliveries.
    }
    {
      exact Htarget_dst_honest.
    }
    {
      exact Hpacket_projects.
    }
    {
      exact Hdelivered_source.
    }
  Qed.


  (**
    The executable Conductor completion handler consumes a pending ACS
    decision as soon as recording the completed slot makes the current window
    ready.  This is the local handler fact behind the reordered branch where
    ACS decides before Chorus reaches the readiness prefix.
  *)
  Lemma cadence_ready_completion_schedules_pending_window_exact
      (now : LocalTime)
      (completed_slot : nat)
      (pairs : list (Validator * nat))
      (conductor conductor' : @AcsConductorState Validator)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (scheduled_slot_no : nat) :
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
      |} = true ->
    acs_conductor_lookup_decision
      (S (acs_current_window conductor))
      (acs_pending_decisions conductor) = Some pairs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (conductor_outputs, conductor') ->
    exists deadline,
      deadline =
        acs_conductor_schedule_time
          conductor_config now scheduled_slot_no /\
      In
        (AcsCOutputScheduleOpen
           (acs_slot_at conductor_config scheduled_slot_no) deadline)
        conductor_outputs.
  Proof.
    intros Hready Hpending Hin_slot Hcompletion.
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
    change
      (acs_conductor_ready conductor_config marked = true)
      in Hready.
    change
      (acs_conductor_lookup_decision
         (S (acs_current_window marked))
         (acs_pending_decisions marked) = Some pairs)
      in Hpending.
    assert
      (Hpending_conductor :
        acs_conductor_lookup_decision
          (S (acs_current_window conductor))
          (acs_pending_decisions conductor) = Some pairs).
    {
      exact Hpending.
    }
    assert
      (Hready_after_proposal :
        acs_conductor_ready
          conductor_config
          {|
            acs_current_window := acs_current_window conductor;
            acs_scheduled_slots := acs_scheduled_slots conductor;
            acs_completed_slots :=
              acs_conductor_add_slot
                completed_slot (acs_completed_slots conductor);
            acs_last_slots := acs_last_slots conductor;
            acs_proposed_windows :=
              acs_conductor_add_slot
                (S (acs_current_window conductor))
                (acs_proposed_windows conductor);
            acs_pending_decisions := acs_pending_decisions conductor;
          |} = true).
    {
      exact Hready.
    }
    unfold acs_conductor_maybe_propose in Hcompletion.
    destruct
      (acs_conductor_ready conductor_config marked &&
       negb
         (acs_conductor_member
            (S (acs_current_window marked))
            (acs_proposed_windows marked)))
      eqn:Hpropose.
    {
      simpl in Hcompletion.
      set
        (proposal :=
          @AcsCOutputAcsPropose Validator
            (S (acs_current_window marked))
            (acs_conductor_next_estimate
               conductor_config marked now)).
      unfold acs_conductor_maybe_enter_pending in Hcompletion.
      simpl in Hcompletion.
      rewrite Hpending_conductor in Hcompletion.
      unfold acs_conductor_maybe_enter_decided_window in Hcompletion.
      case_bool_decide as Hwindow.
      {
        simpl in Hcompletion.
        rewrite Hready_after_proposal in Hcompletion.
        simpl in Hcompletion.
        inversion Hcompletion; subst conductor_outputs conductor';
          clear Hcompletion.
        exists
          (acs_conductor_schedule_time
             conductor_config now scheduled_slot_no).
        split.
        {
          reflexivity.
        }
        simpl.
        right.
        unfold acs_conductor_enter_window.
        simpl.
        unfold acs_conductor_schedule_window_outputs.
        change
          (In
             (acs_conductor_schedule_open_output
                conductor_config now scheduled_slot_no)
             (List.map
                (acs_conductor_schedule_open_output conductor_config now)
                (acs_conductor_window_slots
                   conductor_config
                   (acs_conductor_decision_first_slot
                      conductor_config pairs)))).
        apply in_map.
        exact Hin_slot.
      }
      {
        exfalso.
        apply Hwindow.
        simpl.
        reflexivity.
      }
    }
    {
      unfold acs_conductor_maybe_enter_pending in Hcompletion.
      rewrite Hpending in Hcompletion.
      unfold acs_conductor_maybe_enter_decided_window in Hcompletion.
      case_bool_decide as Hwindow.
      {
        simpl in Hcompletion.
        rewrite Hready in Hcompletion.
        simpl in Hcompletion.
        inversion Hcompletion; subst conductor_outputs conductor';
          clear Hcompletion.
        exists
          (acs_conductor_schedule_time
             conductor_config now scheduled_slot_no).
        split.
        {
          reflexivity.
        }
        unfold acs_conductor_enter_window.
        simpl.
        unfold acs_conductor_schedule_window_outputs.
        change
          (In
             (acs_conductor_schedule_open_output
                conductor_config now scheduled_slot_no)
             (List.map
                (acs_conductor_schedule_open_output conductor_config now)
                (acs_conductor_window_slots
                   conductor_config
                   (acs_conductor_decision_first_slot
                      conductor_config pairs)))).
        apply in_map.
        exact Hin_slot.
      }
      {
        exfalso.
        apply Hwindow.
        simpl.
        reflexivity.
      }
    }
  Qed.

  Lemma cadence_ready_completion_schedules_pending_window
      (now : LocalTime)
      (completed_slot : nat)
      (pairs : list (Validator * nat))
      (conductor conductor' : @AcsConductorState Validator)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (scheduled_slot_no : nat) :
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
      |} = true ->
    acs_conductor_lookup_decision
      (S (acs_current_window conductor))
      (acs_pending_decisions conductor) = Some pairs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (conductor_outputs, conductor') ->
    exists deadline,
      In
        (AcsCOutputScheduleOpen
           (acs_slot_at conductor_config scheduled_slot_no) deadline)
        conductor_outputs.
  Proof.
    intros Hready Hpending Hin Hcompletion.
    destruct
      (cadence_ready_completion_schedules_pending_window_exact
         now completed_slot
         (pairs:=pairs) conductor
         (conductor':=conductor')
         (conductor_outputs:=conductor_outputs)
         scheduled_slot_no
         Hready Hpending Hin Hcompletion)
      as [deadline [_ Hschedule]].
    exists deadline.
    exact Hschedule.
  Qed.

  (**
    If a completion transition emits a proposal for the next ACS window while
    that window's decision is already buffered, the same transition schedules
    every slot selected by the buffered decision.  This is the exact
    decision-before-proposal ordering needed by the one-shot composition
    proof.
  *)
  Lemma acs_conductor_completion_proposal_schedules_pending_window_exact
      (now : LocalTime)
      (completed_slot window first_slot : nat)
      (pairs : list (Validator * nat))
      (conductor conductor' : @AcsConductorState Validator)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (scheduled_slot_no : nat) :
    acs_conductor_lookup_decision
      window (acs_pending_decisions conductor) = Some pairs ->
    In
      (AcsCOutputAcsPropose window first_slot)
      conductor_outputs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (conductor_outputs, conductor') ->
    exists deadline,
      deadline =
        acs_conductor_schedule_time
          conductor_config now scheduled_slot_no /\
      In
        (AcsCOutputScheduleOpen
           (acs_slot_at conductor_config scheduled_slot_no) deadline)
        conductor_outputs.
  Proof.
    intros Hpending Hproposal Hin_slot Hcompletion.
    pose proof
      (acs_conductor_after_completion_output_next_window
         conductor_config completed_slot now conductor
         (conductor':=conductor')
         (outputs:=conductor_outputs)
         window first_slot
         Hcompletion Hproposal)
      as Hwindow.
    subst window.
    assert
      (Hready :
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
          |} = true).
    {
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
        in Hcompletion.
      destruct
        (acs_conductor_maybe_propose conductor_config now marked)
        as [proposal_outputs proposed] eqn:Hpropose.
      destruct
        (acs_conductor_maybe_enter_pending conductor_config now proposed)
        as [entry_outputs entered] eqn:Henter.
      inversion Hcompletion; subst conductor_outputs conductor';
        clear Hcompletion.
      apply in_app_or in Hproposal.
      destruct Hproposal as [Hproposal | Hproposal].
      {
        unfold acs_conductor_maybe_propose in Hpropose.
        destruct
          (acs_conductor_ready conductor_config marked &&
           negb
             (acs_conductor_member
                (S (acs_current_window marked))
                (acs_proposed_windows marked)))
          eqn:Hguard.
        {
          apply Bool.andb_true_iff in Hguard.
          destruct Hguard as [Hready _Hnot_proposed].
          exact Hready.
        }
        {
          inversion Hpropose; subst proposal_outputs proposed.
          contradiction.
        }
      }
      {
        exfalso.
        eapply acs_conductor_maybe_enter_pending_no_propose;
          eauto.
      }
    }
    eapply cadence_ready_completion_schedules_pending_window_exact;
      eauto.
  Qed.

  Lemma acs_conductor_completion_proposal_schedules_pending_window
      (now : LocalTime)
      (completed_slot window first_slot : nat)
      (pairs : list (Validator * nat))
      (conductor conductor' : @AcsConductorState Validator)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (scheduled_slot_no : nat) :
    acs_conductor_lookup_decision
      window (acs_pending_decisions conductor) = Some pairs ->
    In
      (AcsCOutputAcsPropose window first_slot)
      conductor_outputs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (conductor_outputs, conductor') ->
    exists deadline,
      In
        (AcsCOutputScheduleOpen
           (acs_slot_at conductor_config scheduled_slot_no) deadline)
        conductor_outputs.
  Proof.
    intros Hpending Hproposal Hin Hcompletion.
    destruct
      (acs_conductor_completion_proposal_schedules_pending_window_exact
         now completed_slot window first_slot
         (pairs:=pairs) conductor
         (conductor':=conductor')
         (conductor_outputs:=conductor_outputs)
         scheduled_slot_no
         Hpending Hproposal Hin Hcompletion)
      as [deadline [_ Hschedule]].
    exists deadline.
    exact Hschedule.
  Qed.

  Lemma acs_conductor_completion_proposal_enters_pending_window
      (now : LocalTime)
      (completed_slot window first_slot : nat)
      (pairs : list (Validator * nat))
      (conductor conductor' : @AcsConductorState Validator)
      (conductor_outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_lookup_decision
      window (acs_pending_decisions conductor) = Some pairs ->
    In
      (AcsCOutputAcsPropose window first_slot)
      conductor_outputs ->
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (conductor_outputs, conductor') ->
    acs_current_window conductor' = window.
  Proof.
    intros Hpending Hproposal Hcompletion.
    pose proof
      (acs_conductor_after_completion_output_next_window
         conductor_config completed_slot now conductor
         (conductor':=conductor')
         (outputs:=conductor_outputs)
         window first_slot
         Hcompletion Hproposal)
      as Hwindow.
    subst window.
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
      in Hcompletion.
    destruct
      (acs_conductor_maybe_propose conductor_config now marked)
      as [proposal_outputs proposed] eqn:Hpropose.
    destruct
      (acs_conductor_maybe_enter_pending conductor_config now proposed)
      as [entry_outputs entered] eqn:Henter.
    inversion Hcompletion; subst conductor_outputs conductor';
      clear Hcompletion.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hproposal | Hproposal].
    2: {
      exfalso.
      eapply acs_conductor_maybe_enter_pending_no_propose;
        eauto.
    }
    unfold acs_conductor_maybe_propose in Hpropose.
    destruct
      (acs_conductor_ready conductor_config marked &&
       negb
         (acs_conductor_member
            (S (acs_current_window marked))
            (acs_proposed_windows marked)))
      eqn:Hguard.
    2: {
      inversion Hpropose; subst proposal_outputs proposed.
      contradiction.
    }
    inversion Hpropose; subst proposal_outputs proposed; clear Hpropose.
    unfold acs_conductor_maybe_enter_pending in Henter.
    simpl in Henter.
    rewrite Hpending in Henter.
    unfold acs_conductor_maybe_enter_decided_window in Henter.
    rewrite bool_decide_eq_true_2 in Henter by reflexivity.
    apply Bool.andb_true_iff in Hguard.
    destruct Hguard as [Hready _].
    simpl in Hready.
    assert
      (Hready_after_proposal :
        acs_conductor_ready
          conductor_config
          {|
            acs_current_window := acs_current_window conductor;
            acs_scheduled_slots := acs_scheduled_slots conductor;
            acs_completed_slots :=
              acs_conductor_add_slot
                completed_slot (acs_completed_slots conductor);
            acs_last_slots := acs_last_slots conductor;
            acs_proposed_windows :=
              acs_conductor_add_slot
                (S (acs_current_window conductor))
                (acs_proposed_windows conductor);
            acs_pending_decisions := acs_pending_decisions conductor;
          |} = true).
    {
      exact Hready.
    }
    rewrite Hready_after_proposal in Henter.
    unfold acs_conductor_enter_window in Henter.
    inversion Henter; subst entered; clear Henter.
    reflexivity.
  Qed.

  Lemma acs_conductor_ready_next_decision_enters_window
      (now : LocalTime)
      (window : nat) (pairs : list (Validator * nat))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    window = S (acs_current_window conductor) ->
    acs_conductor_ready conductor_config conductor = true ->
    acs_conductor_after_decision
      conductor_config window pairs now conductor =
      (outputs, conductor') ->
    acs_current_window conductor' = window.
  Proof.
    intros Hwindow Hready Hdecision.
    subst window.
    unfold acs_conductor_after_decision in Hdecision.
    unfold acs_conductor_maybe_enter_decided_window in Hdecision.
    rewrite bool_decide_eq_true_2 in Hdecision by reflexivity.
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
             (S (acs_current_window conductor), pairs) ::
               acs_pending_decisions conductor;
         |} = true)
      in Hready.
    rewrite Hready in Hdecision.
    unfold acs_conductor_enter_window in Hdecision.
    inversion Hdecision; subst conductor'; clear Hdecision.
    reflexivity.
  Qed.

  Lemma acs_conductor_after_completion_pending_decisions
      (completed_slot : nat) (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (outputs, conductor') ->
    acs_pending_decisions conductor' = acs_pending_decisions conductor.
  Proof.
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
    fold marked in Hcompletion.
    rewrite Hpropose, Henter in Hcompletion.
    inversion Hcompletion; subst outputs conductor'; clear Hcompletion.
    rewrite
      (@acs_conductor_maybe_enter_pending_pending
         Validator conductor_config now proposed
         entry_outputs entered Henter).
    rewrite
      (@acs_conductor_maybe_propose_pending
         Validator conductor_config now marked
         proposal_outputs proposed Hpropose).
    reflexivity.
  Qed.

  Lemma cadence_route_conductor_outputs_pending_decisions
      (me : Validator) (now : LocalTime)
      (outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    acs_pending_decisions
      (cr_conductor
         (@cadence_route_conductor_outputs
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay
            me now outputs conductor acs)) =
    acs_pending_decisions conductor.
  Proof.
    revert conductor acs.
    induction outputs as [|output rest IH];
      intros conductor acs.
    {
      reflexivity.
    }
    destruct output as
      [scheduled_slot scheduled_not_before
      | proposed_window proposed_first_slot].
    {
      simpl.
      apply IH.
    }
    cbn [cadence_route_conductor_outputs cr_conductor].
    destruct
      (cadence_acs_handle_input
         validators me
         (CAcsInputPropose proposed_window proposed_first_slot) acs)
      as [[acs_outputs acs'] acs_sent] eqn:Hacs.
    assert (Houtputs : acs_outputs = []).
    {
      destruct acs_outputs as [|output acs_outputs].
      {
        reflexivity.
      }
      destruct output as [window pairs].
      exfalso.
      eapply
        (cadence_acs_handle_input_no_decision_output
           validators me
           (CAcsInputPropose proposed_window proposed_first_slot)
           acs
           (st':=acs')
           (outputs:=CAcsOutputDecided window pairs :: acs_outputs)
           (sent:=acs_sent)
           window pairs Hacs).
      simpl.
      left.
      reflexivity.
    }
    subst acs_outputs.
    simpl.
    apply IH.
  Qed.

  Lemma cadence_feed_chorus_completions_pending_decisions
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    acs_pending_decisions
      (cr_conductor
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay
            me now mcp_outputs conductor acs)) =
    acs_pending_decisions conductor.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|output rest IH];
      intros conductor acs.
    {
      reflexivity.
    }
    destruct output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions cr_conductor];
      try apply IH.
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    cbn [acs_conductor_handle_input].
    rewrite Hcompletion.
    cbn [cr_conductor].
    rewrite IH.
    rewrite cadence_route_conductor_outputs_pending_decisions.
    eapply acs_conductor_after_completion_pending_decisions.
    exact Hcompletion.
  Qed.

  Lemma cadence_feed_chorus_completions_proposal_schedules_pending_window_exact
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (window first_slot : nat)
      (pairs : list (Validator * nat))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (scheduled_slot_no : nat) :
    acs_conductor_lookup_decision
      window (acs_pending_decisions conductor) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      (cr_outputs
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay
            me now mcp_outputs conductor acs)) ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    exists deadline,
      deadline =
        acs_conductor_schedule_time
          conductor_config now scheduled_slot_no /\
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config scheduled_slot_no) deadline))
        (cr_outputs
           (@cadence_feed_chorus_completions
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _
              validators conductor_config acs_decision_delay
              me now mcp_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|output rest IH];
      intros conductor acs Hpending Hproposal Hin_slot.
    {
      simpl in Hproposal.
      contradiction.
    }
    destruct output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions] in Hproposal |- *;
      try (eapply IH; eauto).
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    cbn [acs_conductor_handle_input] in Hproposal |- *.
    rewrite Hcompletion in Hproposal |- *.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now conductor_outputs conductor_after acs)
      as routed_conductor eqn:Hrouted.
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
      destruct
        (acs_conductor_completion_proposal_schedules_pending_window_exact
           now completed_slot window first_slot
           (pairs:=pairs)
           conductor
           (conductor':=conductor_after)
           (conductor_outputs:=conductor_outputs)
           scheduled_slot_no
           Hpending Hconductor_proposal Hin_slot Hcompletion)
        as [deadline [Hdeadline Hschedule]].
      exists deadline.
      split.
      {
        exact Hdeadline.
      }
      {
        apply in_or_app.
        left.
        rewrite Hrouted.
        eapply cadence_route_conductor_outputs_contains.
        exact Hschedule.
      }
    }
    {
      assert
        (Hpending_after :
          acs_conductor_lookup_decision
            window
            (acs_pending_decisions
               (cr_conductor routed_conductor)) =
          Some pairs).
      {
        rewrite Hrouted.
        rewrite cadence_route_conductor_outputs_pending_decisions.
        rewrite
          (acs_conductor_after_completion_pending_decisions
             completed_slot now conductor
             (conductor':=conductor_after)
             (outputs:=conductor_outputs)
             Hcompletion).
        exact Hpending.
      }
      destruct
        (IH
           (cr_conductor routed_conductor)
           (cr_acs routed_conductor)
           Hpending_after Hproposal Hin_slot)
        as [deadline [Hdeadline Hschedule]].
      exists deadline.
      split.
      {
        exact Hdeadline.
      }
      {
        apply in_or_app.
        right.
        exact Hschedule.
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_proposal_schedules_pending_window
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (window first_slot : nat)
      (pairs : list (Validator * nat))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (scheduled_slot_no : nat) :
    acs_conductor_lookup_decision
      window (acs_pending_decisions conductor) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      (cr_outputs
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay
            me now mcp_outputs conductor acs)) ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    exists deadline,
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config scheduled_slot_no) deadline))
        (cr_outputs
           (@cadence_feed_chorus_completions
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _
              validators conductor_config acs_decision_delay
              me now mcp_outputs conductor acs)).
  Proof.
    intros Hpending Hproposal Hin_slot.
    destruct
      (cadence_feed_chorus_completions_proposal_schedules_pending_window_exact
         me now mcp_outputs window first_slot
         (pairs:=pairs) conductor acs scheduled_slot_no
         Hpending Hproposal Hin_slot)
      as [deadline [_ Hschedule]].
    exists deadline.
    exact Hschedule.
  Qed.

  Lemma cadence_finish_chorus_step_proposal_schedules_pending_window_exact
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT))
      (window first_slot : nat)
      (pairs : list (Validator * nat))
      (scheduled_slot_no : nat) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timer_commands) ->
    acs_conductor_lookup_decision
      window (acs_pending_decisions conductor) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    exists deadline,
      deadline =
        acs_conductor_schedule_time
          conductor_config now scheduled_slot_no /\
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config scheduled_slot_no) deadline))
        outputs.
  Proof.
    intros Hfinish Hpending Hproposal Hin_slot.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timer_commands;
      clear Hfinish.
    simpl in Hproposal |- *.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hproposal | Hproposal].
    {
      apply in_map_iff in Hproposal.
      destruct Hproposal as [mcp_output [Himpossible _Hin]].
      discriminate Himpossible.
    }
    change
      (In
         (COutputConductor
            (AcsCOutputAcsPropose window first_slot))
         (cr_outputs
            {|
              cr_outputs := routed_outputs;
              cr_conductor := routed_conductor;
              cr_acs := routed_acs;
              cr_sent := routed_sent;
              cr_timer_commands := routed_timers;
            |}))
      in Hproposal.
    destruct
      (cadence_feed_chorus_completions_proposal_schedules_pending_window_exact
         me now mcp_outputs window first_slot
         (pairs:=pairs) conductor acs
         scheduled_slot_no Hpending)
      as [deadline [Hdeadline Hschedule]].
    {
      rewrite <- Hrouted.
      exact Hproposal.
    }
    {
      exact Hin_slot.
    }
    exists deadline.
    split.
    {
      exact Hdeadline.
    }
    {
      apply in_or_app.
      right.
      rewrite <- Hrouted in Hschedule.
      exact Hschedule.
    }
  Qed.

  Lemma cadence_finish_chorus_step_proposal_schedules_pending_window
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT))
      (window first_slot : nat)
      (pairs : list (Validator * nat))
      (scheduled_slot_no : nat) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timer_commands) ->
    acs_conductor_lookup_decision
      window (acs_pending_decisions conductor) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    exists deadline,
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config scheduled_slot_no) deadline))
        outputs.
  Proof.
    intros Hfinish Hpending Hproposal Hin_slot.
    destruct
      (@cadence_finish_chorus_step_proposal_schedules_pending_window_exact
         me now mcp_outputs chorus conductor acs
         outputs st' sent timer_commands
         window first_slot pairs scheduled_slot_no
         Hfinish Hpending Hproposal Hin_slot)
      as [deadline [_ Hschedule]].
    exists deadline.
    exact Hschedule.
  Qed.

  (**
    Non-completion Chorus outputs do not affect Conductor.  Therefore, when
    the first completion in a composed handler's output list makes Conductor
    ready, a previously buffered ACS decision produces its complete schedule
    output and matching timer in the same composed transition.
  *)
  Lemma cadence_buffered_acs_decision_scheduled_by_completion
      (now : LocalTime)
      (me : Validator)
      (prefix rest : list McpOutputT)
      (completed_slot : nat)
      (pairs : list (Validator * nat))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (routed :
        @CadenceRoutingState
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert)
      (scheduled_slot_no : nat) :
    mcp_completed_output_count prefix = 0 ->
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
      |} = true ->
    acs_conductor_lookup_decision
      (S (acs_current_window conductor))
      (acs_pending_decisions conductor) = Some pairs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    @cadence_feed_chorus_completions
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me now
      (prefix ++ MOutputCompleted completed_slot :: rest)
      conductor acs = routed ->
    exists deadline,
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config scheduled_slot_no) deadline))
        (cr_outputs routed) /\
      In
        (ScheduleTimerAt
           deadline
           (CTimerOpenSlot
              (acs_slot_at conductor_config scheduled_slot_no)))
        (cr_timer_commands routed).
  Proof.
    revert conductor acs routed.
    induction prefix as [|output prefix IH];
      intros conductor acs routed Hcount Hready Hpending Hin_slot Hfeed.
    {
      simpl in Hfeed.
      cbn [cadence_feed_chorus_completions] in Hfeed.
      destruct
        (acs_conductor_after_completion
           conductor_config completed_slot now conductor)
        as [conductor_outputs conductor_after] eqn:Hcompletion.
      destruct
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           conductor_outputs conductor_after acs)
        as
          [routed_outputs routed_conductor routed_acs
           routed_sent routed_timers]
        eqn:Hrouted.
      destruct
        (@cadence_feed_chorus_completions
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest routed_conductor routed_acs)
        as
          [rest_outputs rest_conductor rest_acs rest_sent rest_timers]
        eqn:Hrest.
      inversion Hfeed; subst routed.
      destruct
        (@cadence_ready_completion_schedules_pending_window
           now completed_slot pairs conductor conductor_after
           conductor_outputs scheduled_slot_no
           Hready Hpending Hin_slot Hcompletion)
        as [deadline Hin_conductor].
      destruct
        (@cadence_route_conductor_outputs_contains_schedule_open
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           now me conductor_outputs conductor_after acs
           {|
             cr_outputs := routed_outputs;
             cr_conductor := routed_conductor;
             cr_acs := routed_acs;
             cr_sent := routed_sent;
             cr_timer_commands := routed_timers;
           |}
           (acs_slot_at conductor_config scheduled_slot_no)
           deadline
           Hrouted Hin_conductor)
        as [Houtput Htimer].
      exists deadline.
      split.
      {
        apply in_or_app.
        left.
        exact Houtput.
      }
      {
        apply in_or_app.
        left.
        exact Htimer.
      }
    }
    {
      destruct output as
        [finalized_vector
        | current_log
        | speculative_vector
        | opened_slot
        | earlier_completed_slot
        | mvba_slot mvba_block];
        cbn
          [mcp_completed_output_count cadence_feed_chorus_completions]
          in Hcount, Hfeed.
      {
        exact
          (@IH conductor acs routed
             Hcount Hready Hpending Hin_slot Hfeed).
      }
      {
        exact
          (@IH conductor acs routed
             Hcount Hready Hpending Hin_slot Hfeed).
      }
      {
        exact
          (@IH conductor acs routed
             Hcount Hready Hpending Hin_slot Hfeed).
      }
      {
        exact
          (@IH conductor acs routed
             Hcount Hready Hpending Hin_slot Hfeed).
      }
      {
        lia.
      }
      {
        exact
          (@IH conductor acs routed
             Hcount Hready Hpending Hin_slot Hfeed).
      }
    }
  Qed.

  (**
    An ACS decision that arrives after Conductor is ready schedules every slot
    in the decided window.  The conclusion exposes both observable parts of
    the composed handler transition: the Conductor schedule output and the
    matching absolute open timer.

    This is one branch of the paper's conjunctive trigger.  If the decision
    arrives before readiness, Conductor records it in [acs_pending_decisions];
    a later completion transition consumes it instead.
  *)
  Lemma cadence_ready_acs_decision_schedules_window
      (now : LocalTime)
      (window : nat)
      (pairs : list (Validator * nat))
      (rest : list (@CadenceAcsOutput Validator))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT))
      (slot_no : nat) :
    window = S (acs_current_window conductor) ->
    acs_conductor_ready conductor_config conductor = true ->
    In slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    @cadence_feed_acs_decisions
      Validator Payload Root Sig
      conductor_config now
      (CAcsOutputDecided window pairs :: rest) conductor =
      (outputs, conductor', timer_commands) ->
    exists deadline,
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config slot_no) deadline))
        outputs /\
      In
        (ScheduleTimerAt
           deadline
           (CTimerOpenSlot (acs_slot_at conductor_config slot_no)))
        timer_commands.
  Proof.
    intros Hwindow Hready Hin_slot Hfeed.
    cbn [cadence_feed_acs_decisions] in Hfeed.
    unfold acs_conductor_handle_input in Hfeed.
    unfold acs_conductor_after_decision in Hfeed.
    unfold acs_conductor_maybe_enter_decided_window in Hfeed.
    case_bool_decide as Hnext.
    {
      change
        (acs_conductor_ready conductor_config conductor)
        with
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
        in Hready.
      rewrite Hready in Hfeed.
      cbn in Hfeed.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig
           (acs_conductor_schedule_window_outputs
              conductor_config now
              (acs_conductor_decision_first_slot conductor_config pairs)))
        as [scheduled_outputs scheduled_timers] eqn:Hrouted.
      match type of Hfeed with
      | context[
          cadence_feed_acs_decisions
            conductor_config now rest ?conductor_after] =>
          destruct
            (@cadence_feed_acs_decisions
               Validator Payload Root Sig
               conductor_config now rest conductor_after)
            as [[rest_outputs rest_conductor] rest_timers] eqn:Hrest
      end.
      inversion Hfeed; subst outputs conductor' timer_commands; clear Hfeed.
      exists (acs_conductor_schedule_time conductor_config now slot_no).
      assert
        (Hin_schedule :
          In
            (AcsCOutputScheduleOpen
               (acs_slot_at conductor_config slot_no)
               (acs_conductor_schedule_time
                  conductor_config now slot_no))
            (acs_conductor_schedule_window_outputs
               conductor_config now
               (acs_conductor_decision_first_slot
                  conductor_config pairs))).
      {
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
        exact Hin_slot.
      }
      destruct
        (@cadence_route_conductor_schedule_outputs_contains_schedule_open
           Validator Payload Root Sig
           (acs_conductor_schedule_window_outputs
              conductor_config now
              (acs_conductor_decision_first_slot conductor_config pairs))
           scheduled_outputs scheduled_timers
           (acs_slot_at conductor_config slot_no)
           (acs_conductor_schedule_time conductor_config now slot_no)
           Hrouted Hin_schedule)
        as [Houtput Htimer].
      split.
      {
        simpl.
        right.
        apply in_or_app.
        left.
        exact Houtput.
      }
      {
        apply in_or_app.
        left.
        exact Htimer.
      }
    }
    {
      exfalso.
      apply Hnext.
      simpl.
      exact Hwindow.
    }
  Qed.

  (**
    Any concrete Conductor schedule output reaches a corresponding public
    resolution observation by its bounded-skew timer horizon.  This is the
    later-window analogue of
    [cadence_initial_window_slot_reaches_resolution_by_time]: ACS and
    completion transitions need only establish the schedule output; this
    lemma handles the executable open timer uniformly.
  *)
  Lemma cadence_scheduled_slot_reaches_resolution_by_time
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (clock_skew timer_lag observation_time : nat)
      (v : Validator) (slot_no : nat) (deadline : LocalTime)
      (ev_sched : CadenceEventT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @bounded_clock_skew
      CadenceTimedParamsT
      (@cadence_honest_node Validator node_is_honest)
      clock_skew ->
    @bounded_local_timer_fairness
      CadenceTimedParamsT timer_lag tr (tn_time net) ->
    node_is_honest v = true ->
    0 < slot_no ->
    In ev_sched tr ->
    @event_outputs CadenceTimedParamsT
      v
      (COutputConductor
         (AcsCOutputScheduleOpen
            (acs_slot_at conductor_config slot_no) deadline))
      ev_sched ->
    Nat.max (te_time ev_sched) deadline +
      clock_skew + timer_lag <= observation_time ->
    observation_time <= tn_time net ->
    cadence_slot_number_opened_by_time
      tr observation_time v slot_no \/
    cadence_slot_completed_by_time
      tr observation_time v slot_no \/
    cadence_slot_skipped_by_time
      tr observation_time v slot_no.
  Proof.
    intros Hexec Hsafety Hskew Hfair Hhonest Hpositive
      Hin_sched Hschedule_output Hbound Hend.
    assert
      (Htimer_end :
        Nat.max (te_time ev_sched) deadline +
          clock_skew + timer_lag <= tn_time net).
    {
      lia.
    }
    destruct
      (cadence_scheduled_slot_timer_reaches_open_or_prior_mark
         (tr:=tr) (net:=net)
         (clock_skew:=clock_skew) (timer_lag:=timer_lag)
         (v:=v) (slot_no:=slot_no) deadline ev_sched
         Hexec Hsafety Hskew Hfair Hhonest Hpositive
         Hin_sched Hschedule_output Htimer_end)
      as
        (pre & post & net_before & net_after & ev_fire & st_before
         & Htr & Hprefix & Hstep & Hsuffix & Hstate_before
         & _Htimer & Hfire_time & Hreached).
    assert (Hfire_observed : te_time ev_fire <= observation_time).
    {
      lia.
    }
    assert
      (Hinit_state :
        tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
    {
      replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert CadenceByzantineData
             node_is_honest cadence_byzantine_init v)
        by reflexivity.
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct Hreached as
      [Hopened | [Hcompleted | [Hskipped | Hopened_now]]].
    {
      left.
      destruct
        (cadence_timed_step_star_opened_slots_source_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) (st':=st_before)
           v Hprefix Hinit_state Hstate_before slot_no Hopened)
        as
          [Hinitial_opened
          | [ev_opened [opened
              [Hin_opened [Hopened_number Hopened_output]]]]].
      {
        cbn in Hinitial_opened.
        discriminate.
      }
      {
        exists opened.
        split.
        {
          exact Hopened_number.
        }
        {
          exists ev_opened.
          split.
          {
            rewrite Htr.
            apply in_app_iff.
            left.
            exact Hin_opened.
          }
          split.
          {
            pose proof
              (@event_time_in_timed_step_star_bounds
                 CadenceTimedParamsT
                 (@timed_init_network CadenceTimedParamsT)
                 net_before pre ev_opened Hprefix Hin_opened)
              as [_ Hopened_before].
            destruct (timed_step_time Hstep) as [Hbefore_fire _].
            eapply Nat.le_trans.
            {
              exact Hopened_before.
            }
            eapply Nat.le_trans.
            {
              apply Nat.lt_le_incl.
              exact Hbefore_fire.
            }
            {
              exact Hfire_observed.
            }
          }
          {
            exact Hopened_output.
          }
        }
      }
    }
    {
      right.
      left.
      destruct
        (cadence_timed_step_star_completed_slots_source_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) (st':=st_before)
           v Hprefix Hinit_state Hstate_before slot_no Hcompleted)
        as
          [Hinitial_completed
          | [ev_completed [Hin_completed Hcompleted_output]]].
      {
        cbn in Hinitial_completed.
        discriminate.
      }
      {
        exists ev_completed.
        split.
        {
          rewrite Htr.
          apply in_app_iff.
          left.
          exact Hin_completed.
        }
        split.
        {
          pose proof
            (@event_time_in_timed_step_star_bounds
               CadenceTimedParamsT
               (@timed_init_network CadenceTimedParamsT)
               net_before pre ev_completed Hprefix Hin_completed)
            as [_ Hcompleted_before].
          destruct (timed_step_time Hstep) as [Hbefore_fire _].
          eapply Nat.le_trans.
          {
            exact Hcompleted_before.
          }
          eapply Nat.le_trans.
          {
            apply Nat.lt_le_incl.
            exact Hbefore_fire.
          }
          {
            exact Hfire_observed.
          }
        }
        {
          exact Hcompleted_output.
        }
      }
    }
    {
      right.
      right.
      destruct
        (cadence_timed_step_star_skipped_slots_source_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) (st':=st_before)
           v Hprefix Hinit_state Hstate_before slot_no Hskipped)
        as [Hinitial_skipped | Hskipped_source].
      {
        cbn in Hinitial_skipped.
        discriminate.
      }
      {
        destruct Hskipped_source as
          (pre_open & post_open & ev_opened
           & net_before_open & net_after_open & st_before_open & opened
           & Hpre & Hprefix_open & Hstep_open & Hsuffix_open
           & Hstate_before_open & _Hnot_skipped_before
           & st_after_open & Hstate_after_open & Hskipped_after
           & Hlt & Hnot_opened & Hnot_completed & Hopened_output).
        assert
          (Htr_open :
            tr = pre_open ++ ev_opened :: (post_open ++ ev_fire :: post)).
        {
          rewrite Htr, Hpre.
          rewrite <- app_assoc.
          reflexivity.
        }
        assert
          (Hsuffix_open_full :
            @timed_step_star CadenceTimedParamsT
              net_after_open net (post_open ++ ev_fire :: post)).
        {
          eapply cadence_timed_step_star_app.
          {
            exact Hsuffix_open.
          }
          {
            econstructor.
            {
              exact Hstep.
            }
            {
              exact Hsuffix.
            }
          }
        }
        assert (Hin_opened_pre : In ev_opened pre).
        {
          rewrite Hpre.
          apply in_app_iff.
          right.
          simpl.
          left.
          reflexivity.
        }
        assert (Hopened_time : te_time ev_opened <= observation_time).
        {
          pose proof
            (@event_time_in_timed_step_star_bounds
               CadenceTimedParamsT
               (@timed_init_network CadenceTimedParamsT)
               net_before pre ev_opened Hprefix Hin_opened_pre)
            as [_ Hopened_before].
          destruct (timed_step_time Hstep) as [Hbefore_fire _].
          eapply Nat.le_trans.
          {
            exact Hopened_before.
          }
          eapply Nat.le_trans.
          {
            apply Nat.lt_le_incl.
            exact Hbefore_fire.
          }
          {
            exact Hfire_observed.
          }
        }
        eapply cadence_skipped_observation_by_time.
        {
          exact Hhonest.
        }
        {
          exact Htr_open.
        }
        {
          exact Hprefix_open.
        }
        {
          exact Hstep_open.
        }
        {
          exact Hsuffix_open_full.
        }
        {
          exact Hopened_time.
        }
        {
          exact Hstate_before_open.
        }
        {
          exact Hstate_after_open.
        }
        {
          exact Hskipped_after.
        }
        {
          exact Hlt.
        }
        {
          exact Hnot_opened.
        }
        {
          exact Hnot_completed.
        }
        {
          exact Hopened_output.
        }
      }
    }
    {
      left.
      exists (acs_slot_at conductor_config slot_no).
      split.
      {
        destruct
          (cadence_conductor_safety_schedule_wf Hsafety)
          as [Hnumbers _].
        apply Hnumbers.
        exact Hpositive.
      }
      {
        exists ev_fire.
        split.
        {
          rewrite Htr.
          apply in_app_iff.
          right.
          simpl.
          left.
          reflexivity.
        }
        split.
        {
          exact Hfire_observed.
        }
        {
          exact Hopened_now.
        }
      }
    }
  Qed.

  (**
    A concrete schedule output leaves the scheduled slot in an honest
    Conductor history.  The history need not be chronologically comparable
    with another validator's history; the public-history invariant records the
    ACS decision that sourced the slot, which is enough to compare histories
    using the non-overlap property below.
  *)
  Lemma cadence_public_schedule_output_history_member
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (ev : CadenceEventT)
      (slot_no : nat) (deadline : LocalTime) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @cadence_honest_node Validator node_is_honest v ->
    0 < slot_no ->
    In ev tr ->
    @event_outputs CadenceTimedParamsT v
      (COutputConductor
         (AcsCOutputScheduleOpen
            (acs_slot_at conductor_config slot_no) deadline)) ev ->
    exists conductor,
      CadenceConductorPublicHistory tr conductor /\
      acs_conductor_member
        slot_no (acs_scheduled_slots conductor) = true.
  Proof.
    intros Hexec Henv Hhonest Hslot_positive Hin_ev Hout.
    pose proof Hhonest as Hhonest_bool.
    unfold cadence_honest_node in Hhonest_bool.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT) net tr ev
         Hexec Hin_ev)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep _Hsuffix]]]]]]].
    assert
      (Hinit_state :
        tn_state (@timed_init_network CadenceTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             CadenceByzantineData
             node_is_honest cadence_byzantine_init v)
        by reflexivity.
      unfold cadence_initial_node_state.
      rewrite Hhonest_bool.
      reflexivity.
    }
    assert
      (Hinitial_positive :
        cadence_local_state_positive conductor_config
          (@cadence_initial_local_state
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)).
    {
      unfold cadence_local_state_positive.
      split.
      {
        apply acs_conductor_pending_decisions_empty_positive.
        reflexivity.
      }
      {
        intros window instance Hin_instance.
        simpl in Hin_instance.
        contradiction.
      }
    }
    destruct
      (cadence_timed_step_star_honest_node_state_positive_from_public_trace
         (tr:=pre) (full_tr:=tr)
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before) (v:=v)
         (st:=@cadence_initial_local_state
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
         Henv
         (fun ev0 Hin0 =>
            eq_rect _ (fun tr0 => In ev0 tr0)
              (cadence_prefix_events_in_full pre post ev ev0 Hin0)
              _ (eq_sym Htr))
         Hhonest Hprefix Hinit_state Hinitial_positive)
      as [st_before [Hstate_before Hpositive_before]].
    destruct
      (cadence_timed_step_honest_schedule_output_member_after
         (net:=net_before) (net':=net_after) (ev:=ev)
         (st:=st_before) (slot_no:=slot_no)
         v deadline
         (cadence_conductor_safety_schedule_config_wf Henv)
         (fun window pairs Hdecision =>
            cadence_conductor_safety_acs_decisions_positive
              (tr:=tr) (v:=v) Henv ev window pairs
              Hhonest Hin_ev Hdecision)
         Hpositive_before Hslot_positive Hstep Hstate_before Hout)
      as [st_after [Hstate_after Hmember_after]].
    assert
      (Hhistory_before :
        cadence_network_public_history tr net_before).
    {
      eapply cadence_timed_step_star_network_public_history.
      {
        exact Henv.
      }
      {
        intros ev0 Hin0.
        rewrite Htr.
        eapply cadence_prefix_events_in_full.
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
    assert
      (Hhistory_after :
        cadence_network_public_history tr net_after).
    {
      eapply cadence_timed_step_network_public_history; eauto.
    }
    assert (Hstarted_after : In v (tn_started net_after)).
    {
      eapply cadence_timed_step_event_outputs_started_after; eauto.
    }
    exists (cls_conductor st_after).
    split.
    {
      exact
        (Hhistory_after v st_after Hhonest Hstarted_after Hstate_after).
    }
    {
      exact Hmember_after.
    }
  Qed.

  (**
    An honest Conductor schedule output and an honest skip observation for the
    same slot cannot coexist in one execution.  If the skip arose while a
    higher slot was opened, the ACS-derived non-overlapping window histories
    force the scheduled lower slot into the opening validator's prefix.  The
    executable prefix-opening handler therefore opens it instead of skipping
    it.
  *)
  Lemma cadence_honest_schedule_output_not_skipped
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v_sched v_skip : Validator)
      (ev_sched : CadenceEventT)
      (slot_no : nat) (deadline : LocalTime) (t_skip : GlobalTime) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @cadence_honest_node Validator node_is_honest v_sched ->
    @cadence_honest_node Validator node_is_honest v_skip ->
    0 < slot_no ->
    In ev_sched tr ->
    @event_outputs CadenceTimedParamsT v_sched
      (COutputConductor
         (AcsCOutputScheduleOpen
            (acs_slot_at conductor_config slot_no) deadline))
      ev_sched ->
    ~ cadence_slot_skipped_by_time tr t_skip v_skip slot_no.
  Proof.
    intros Hexec Henv Hsched_honest Hskip_honest Hpositive
      Hin_sched Hschedule_output Hskipped.
    destruct
      (cadence_public_schedule_output_history_member
         (tr:=tr) (net:=net) (v:=v_sched) ev_sched
         (slot_no:=slot_no) deadline
         Hexec Henv Hsched_honest Hpositive Hin_sched Hschedule_output)
      as [lower_conductor [Hlower_history Hlower_member]].
    pose proof
      (cadence_public_acs_decisions_nonoverlap_holds Hexec Henv)
      as Hnonoverlap.
    eapply
      (cadence_public_skipped_observation_reached_prefix_conflict
         (tr:=tr) (net:=net) (v:=v_skip)
         (t_skip:=t_skip) (slot_no:=slot_no)).
    {
      exact Hexec.
    }
    {
      exact Henv.
    }
    {
      exact Hskip_honest.
    }
    {
      lia.
    }
    {
      exact Hskipped.
    }
    intros pre_open post_open ev_opened opened
      net_before_open net_after_open st_before_open st_after_open
      Htr Hprefix_open Hopen_step _Hsuffix_open
      Hstate_before_open _Hstate_after_open
      _Hnot_skipped_before _Hskipped_after Hlt
      _Hnot_opened _Hnot_completed Hout_opened.
    assert
      (Hnetwork_history :
        cadence_network_public_history tr net_before_open).
    {
      eapply cadence_timed_step_star_network_public_history.
      {
        exact Henv.
      }
      {
        intros ev0 Hin0.
        rewrite Htr.
        eapply cadence_prefix_events_in_full.
        exact Hin0.
      }
      {
        exact Hprefix_open.
      }
      {
        intros v0 st0 _Hhonest0 Hstarted0 _Hstate0.
        simpl in Hstarted0.
        contradiction.
      }
    }
    assert (Hstarted : In v_skip (tn_started net_before_open)).
    {
      eapply cadence_timed_step_opened_output_started_before; eauto.
    }
    pose proof
      (Hnetwork_history
         v_skip st_before_open Hskip_honest Hstarted Hstate_before_open)
      as Hhigher_history.
    destruct
      (cadence_timed_step_honest_opened_output_scheduled_member_source
         (net:=net_before_open) (net':=net_after_open)
         (ev:=ev_opened) (st:=st_before_open)
         v_skip opened Hopen_step Hstate_before_open Hout_opened)
      as [higher_slot [Hhigher_in Hopened_source]].
    pose proof
      (cadence_acs_conductor_member_in_true
         higher_slot
         (acs_scheduled_slots (cls_conductor st_before_open))
         Hhigher_in) as Hhigher_member.
    destruct
      (cadence_public_history_scheduled_slot_window_source
         (tr:=tr) (conductor:=cls_conductor st_before_open)
         higher_slot Hhigher_history Hhigher_member)
      as [higher_window [higher_first
        [_Hhigher_window Hhigher_source]]].
    pose proof
      (cadence_public_slot_window_source_positive
         Henv Hhigher_source) as Hhigher_positive.
    destruct
      (cadence_conductor_safety_schedule_wf Henv)
      as [Hslot_numbers _Hschedule].
    assert (Hopened_slot_number : slot_number opened = higher_slot).
    {
      rewrite Hopened_source.
      apply Hslot_numbers.
      exact Hhigher_positive.
    }
    rewrite Hopened_slot_number in Hlt.
    pose proof
      (cadence_public_histories_lower_member
         (tr:=tr)
         (lower_conductor:=lower_conductor)
         (higher_conductor:=cls_conductor st_before_open)
         (lower_slot:=slot_no) (higher_slot:=higher_slot)
         Henv Hnonoverlap Hlower_history Hhigher_history
         Hlower_member Hhigher_member Hlt)
      as Hlower_member_higher.
    exact
      (cadence_public_history_scheduled_slots_reached
         Hhigher_history Hnonoverlap slot_no Hlower_member_higher).
  Qed.

  (**
    A scheduled slot therefore reaches an honest opening or was already
    completed by the timer horizon.  The discarded third branch of
    [cadence_scheduled_slot_reaches_resolution_by_time] is ruled out by the
    executable Conductor history invariant, not by a liveness assumption.
  *)
  Lemma cadence_scheduled_slot_opened_or_completed_by_time
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (clock_skew timer_lag observation_time : nat)
      (v : Validator) (slot_no : nat) (deadline : LocalTime)
      (ev_sched : CadenceEventT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @bounded_clock_skew
      CadenceTimedParamsT
      (@cadence_honest_node Validator node_is_honest)
      clock_skew ->
    @bounded_local_timer_fairness
      CadenceTimedParamsT timer_lag tr (tn_time net) ->
    node_is_honest v = true ->
    0 < slot_no ->
    In ev_sched tr ->
    @event_outputs CadenceTimedParamsT
      v
      (COutputConductor
         (AcsCOutputScheduleOpen
            (acs_slot_at conductor_config slot_no) deadline))
      ev_sched ->
    Nat.max (te_time ev_sched) deadline +
      clock_skew + timer_lag <= observation_time ->
    observation_time <= tn_time net ->
    cadence_slot_number_opened_by_time
      tr observation_time v slot_no \/
    cadence_slot_completed_by_time
      tr observation_time v slot_no.
  Proof.
    intros Hexec Hsafety Hskew Hfair Hhonest Hpositive
      Hin_sched Hschedule_output Hbound Hend.
    destruct
      (cadence_scheduled_slot_reaches_resolution_by_time
         (tr:=tr) (net:=net)
         (clock_skew:=clock_skew) (timer_lag:=timer_lag)
         (observation_time:=observation_time)
         (v:=v) (slot_no:=slot_no) deadline ev_sched
         Hexec Hsafety Hskew Hfair Hhonest Hpositive
         Hin_sched Hschedule_output Hbound Hend)
      as [Hopened | [Hcompleted | Hskipped]].
    {
      left.
      exact Hopened.
    }
    {
      right.
      exact Hcompleted.
    }
    {
      exfalso.
      eapply
        (cadence_honest_schedule_output_not_skipped
           (tr:=tr) (net:=net)
           (v_sched:=v) (v_skip:=v)
           ev_sched (slot_no:=slot_no)
           deadline (t_skip:=observation_time));
        eauto.
    }
  Qed.

  (**
    Once the current window is ready, [acs_conductor_maybe_propose] records a
    proposal to the immediately following ACS instance.  If that proposal was
    already recorded, the state is unchanged; otherwise this transition emits
    it and records it.
  *)
  Lemma acs_conductor_maybe_propose_ready_next_member
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_ready conductor_config conductor = true ->
    acs_conductor_maybe_propose conductor_config now conductor =
      (outputs, conductor') ->
    acs_conductor_member
      (S (acs_current_window conductor))
      (acs_proposed_windows conductor') = true.
  Proof.
    intros Hready Hpropose.
    unfold acs_conductor_maybe_propose in Hpropose.
    rewrite Hready in Hpropose.
    simpl in Hpropose.
    destruct
      (acs_conductor_member
         (S (acs_current_window conductor))
         (acs_proposed_windows conductor))
      eqn:Hmember.
    {
      simpl in Hpropose.
      inversion Hpropose; subst outputs conductor'; clear Hpropose.
      exact Hmember.
    }
    {
      simpl in Hpropose.
      inversion Hpropose; subst outputs conductor'; clear Hpropose.
      simpl.
      apply acs_conductor_member_add_slot_same.
    }
  Qed.

  (**
    A completion that makes the current window ready leaves the next ACS
    proposal recorded.  The subsequent pending-decision check may enter that
    next window, but it does not remove the proposal record.
  *)
  Lemma acs_conductor_after_completion_ready_next_member
      (completed_slot : nat) (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    let marked :=
      {|
        acs_current_window := acs_current_window conductor;
        acs_scheduled_slots := acs_scheduled_slots conductor;
        acs_completed_slots :=
          acs_conductor_add_slot
            completed_slot (acs_completed_slots conductor);
        acs_last_slots := acs_last_slots conductor;
        acs_proposed_windows := acs_proposed_windows conductor;
        acs_pending_decisions := acs_pending_decisions conductor;
      |} in
    acs_conductor_ready conductor_config marked = true ->
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (outputs, conductor') ->
    acs_conductor_member
      (S (acs_current_window conductor))
      (acs_proposed_windows conductor') = true.
  Proof.
    cbn zeta.
    intros Hready Hcompletion.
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
    rewrite
      (@acs_conductor_maybe_enter_pending_proposed_windows
         Validator conductor_config now proposed entry_outputs entered
         Henter).
    change
      (acs_conductor_member
         (S (acs_current_window marked))
         (acs_proposed_windows proposed) = true).
    eapply acs_conductor_maybe_propose_ready_next_member;
      eauto.
  Qed.

  (**
    If [acs_conductor_maybe_propose] newly records an ACS window, the same
    transition emits the corresponding proposal.  This is the local
    provenance fact needed to derive ACS participation from executable
    Conductor state.
  *)
  Lemma acs_conductor_maybe_propose_member_source
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator))
      (window : nat) :
    acs_conductor_maybe_propose conductor_config now conductor =
      (outputs, conductor') ->
    acs_conductor_member
      window (acs_proposed_windows conductor') = true ->
    acs_conductor_member
      window (acs_proposed_windows conductor) = true \/
    exists first_slot,
      0 < first_slot /\
      In (AcsCOutputAcsPropose window first_slot) outputs.
  Proof.
    unfold acs_conductor_maybe_propose.
    destruct
      (acs_conductor_ready conductor_config conductor &&
       negb
         (acs_conductor_member
            (S (acs_current_window conductor))
            (acs_proposed_windows conductor)))
      eqn:Hguard;
      intros Hpropose Hmember;
      inversion Hpropose; subst outputs conductor'; clear Hpropose.
    {
      simpl in Hmember.
      destruct
        (acs_conductor_member_add_slot_inv
           window (S (acs_current_window conductor))
           (acs_proposed_windows conductor) Hmember)
        as [Hbefore | Hwindow].
      {
        left.
        exact Hbefore.
      }
      {
        right.
        subst window.
        exists (acs_conductor_next_estimate conductor_config conductor now).
        split.
        {
          pose proof
            (@acs_conductor_next_estimate_after_current_last
               Validator conductor_config now conductor).
          lia.
        }
        {
          simpl.
          left.
          reflexivity.
        }
      }
    }
    {
      left.
      exact Hmember.
    }
  Qed.

  (**
    A completion callback is the only Conductor input that can create a new
    ACS proposal.  Any newly recorded proposed window is therefore represented
    by an output of that same callback.
  *)
  Lemma acs_conductor_after_completion_proposed_member_source
      (completed_slot : nat) (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator))
      (window : nat) :
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (outputs, conductor') ->
    acs_conductor_member
      window (acs_proposed_windows conductor') = true ->
    acs_conductor_member
      window (acs_proposed_windows conductor) = true \/
    exists first_slot,
      0 < first_slot /\
      In (AcsCOutputAcsPropose window first_slot) outputs.
  Proof.
    intros Hcompletion Hmember.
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
    pose proof
      (@acs_conductor_maybe_enter_pending_proposed_windows
         Validator conductor_config now proposed entry_outputs entered Henter)
      as Hentered.
    rewrite Hentered in Hmember.
    destruct
      (acs_conductor_maybe_propose_member_source
         now marked window Hpropose Hmember)
      as [Hbefore | [first_slot [Hpositive Hin]]].
    {
      left.
      exact Hbefore.
    }
    {
      right.
      exists first_slot.
      split.
      {
        exact Hpositive.
      }
      {
        apply in_or_app.
        left.
        exact Hin.
      }
    }
  Qed.

  Lemma acs_conductor_after_decision_proposed_windows
      (decision_window : nat) (pairs : list (Validator * nat))
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_after_decision
      conductor_config decision_window pairs now conductor =
      (outputs, conductor') ->
    acs_proposed_windows conductor' = acs_proposed_windows conductor.
  Proof.
    intros Hdecision.
    unfold acs_conductor_after_decision in Hdecision.
    set
      (recorded :=
        {|
          acs_current_window := acs_current_window conductor;
          acs_scheduled_slots := acs_scheduled_slots conductor;
          acs_completed_slots := acs_completed_slots conductor;
          acs_last_slots := acs_last_slots conductor;
          acs_proposed_windows := acs_proposed_windows conductor;
          acs_pending_decisions :=
            (decision_window, pairs) ::
              acs_pending_decisions conductor;
        |})
      in *.
    pose proof
      (@acs_conductor_maybe_enter_decided_window_proposed_windows
         Validator conductor_config now decision_window pairs
         recorded outputs conductor' Hdecision)
      as Hproposed.
    exact Hproposed.
  Qed.

  (**
    Routing ACS decision outputs through Conductor never changes the set of ACS
    windows to which this validator has already proposed.
  *)
  Lemma cadence_feed_acs_decisions_proposed_windows
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list CadenceOutputT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_feed_acs_decisions
      conductor_config now acs_outputs conductor =
      (outputs, conductor', timers) ->
    acs_proposed_windows conductor' = acs_proposed_windows conductor.
  Proof.
    revert conductor conductor' outputs timers.
    induction acs_outputs as [|acs_output rest IH];
      intros conductor conductor' outputs timers Hfeed.
    {
      simpl in Hfeed.
      inversion Hfeed.
      reflexivity.
    }
    {
      destruct acs_output as [window pairs].
      simpl in Hfeed.
      destruct
        (acs_conductor_after_decision
           conductor_config window pairs now conductor)
        as [conductor_outputs conductor1] eqn:Hdecision.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig conductor_outputs)
        as [scheduled_outputs scheduled_timers].
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig
           conductor_config now rest conductor1)
        as [[rest_outputs conductor2] rest_timers] eqn:Hrest.
      inversion Hfeed; subst conductor' outputs timers; clear Hfeed.
      rewrite
        (IH conductor1 conductor2 rest_outputs rest_timers Hrest).
      eapply acs_conductor_after_decision_proposed_windows.
      exact Hdecision.
    }
  Qed.

  (**
    Internal routing of Conductor outputs can advance Conductor through an ACS
    callback that fires immediately, but neither that callback nor recursive
    output routing changes [acs_proposed_windows].
  *)
  Lemma cadence_route_conductor_outputs_proposed_windows
      (me : Validator) (now : LocalTime)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    acs_proposed_windows
      (cr_conductor
         (@cadence_route_conductor_outputs
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay me now
            conductor_outputs conductor acs)) =
    acs_proposed_windows conductor.
  Proof.
    revert conductor acs.
    induction conductor_outputs as [|output rest IH];
      intros conductor acs.
    {
      reflexivity.
    }
    {
      destruct output as
        [scheduled_slot scheduled_not_before
        | proposed_window proposed_first_slot].
      {
        simpl.
        apply IH.
      }
      {
        cbn [cadence_route_conductor_outputs cr_conductor].
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_first_slot) acs)
          as [[acs_outputs acs'] acs_sent].
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers]
          eqn:Hdecisions.
        cbn [cr_conductor].
        rewrite IH.
        eapply cadence_feed_acs_decisions_proposed_windows.
        exact Hdecisions.
      }
    }
  Qed.

  (**
    New [acs_proposed_windows] membership produced while routing Chorus
    completion outputs has an observable [AcsCOutputAcsPropose] source in the
    same composed output list.
  *)
  Lemma cadence_feed_chorus_completions_proposed_member_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (window : nat) :
    acs_conductor_member
      window
      (acs_proposed_windows
         (cr_conductor
            (@cadence_feed_chorus_completions
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               mcp_outputs conductor acs))) = true ->
    acs_conductor_member
      window (acs_proposed_windows conductor) = true \/
    exists first_slot,
      0 < first_slot /\
      In
        (COutputConductor
           (AcsCOutputAcsPropose window first_slot))
        (cr_outputs
           (@cadence_feed_chorus_completions
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _
              validators conductor_config acs_decision_delay me now
              mcp_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Hmember.
    {
      simpl in Hmember.
      left.
      exact Hmember.
    }
    {
      destruct mcp_output as
        [finalized_vector
        | current_log
        | speculative_vector
        | opened_slot
        | completed_slot
        | mvba_slot mvba_block];
        cbn [cadence_feed_chorus_completions] in Hmember |- *;
        try (eapply IH; exact Hmember).
      destruct
        (acs_conductor_after_completion
           conductor_config completed_slot now conductor)
        as [conductor_outputs conductor1] eqn:Hcompletion.
      cbn [acs_conductor_handle_input] in Hmember |- *.
      rewrite Hcompletion in Hmember |- *.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           conductor_outputs conductor1 acs)
        as routed_conductor eqn:Hrouted.
      remember
        (@cadence_feed_chorus_completions
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           rest
           (cr_conductor routed_conductor)
           (cr_acs routed_conductor))
        as routed_rest eqn:Hrest.
      change
        (acs_conductor_member
           window
           (acs_proposed_windows (cr_conductor routed_rest)) = true)
        in Hmember.
      rewrite Hrest in Hmember.
      destruct
        (IH
           (cr_conductor routed_conductor)
           (cr_acs routed_conductor) Hmember)
        as [Hbefore_rest | [first_slot [Hpositive Hin_rest]]].
      {
        assert
          (Hmember_conductor1 :
            acs_conductor_member
              window (acs_proposed_windows conductor1) = true).
        {
          rewrite <-
            (cadence_route_conductor_outputs_proposed_windows
               me now conductor_outputs conductor1 acs).
          rewrite <- Hrouted.
          exact Hbefore_rest.
        }
        destruct
          (acs_conductor_after_completion_proposed_member_source
             completed_slot now conductor window
             Hcompletion Hmember_conductor1)
          as [Hbefore | [first_slot [Hpositive Hin_conductor]]].
        {
          left.
          exact Hbefore.
        }
        {
          right.
          exists first_slot.
          split.
          {
            exact Hpositive.
          }
          {
            apply in_or_app.
            left.
            rewrite Hrouted.
            eapply cadence_route_conductor_outputs_contains.
            exact Hin_conductor.
          }
        }
      }
      {
        right.
        exists first_slot.
        split.
        {
          exact Hpositive.
        }
        {
          apply in_or_app.
          right.
          rewrite Hrest.
          exact Hin_rest.
        }
      }
    }
  Qed.

  (**
    Finishing a Chorus handler step exposes any new proposed-window membership
    as a public Conductor proposal output.
  *)
  Lemma cadence_finish_chorus_step_proposed_member_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (window : nat) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    acs_conductor_member
      window (acs_proposed_windows (cls_conductor st')) = true ->
    acs_conductor_member
      window (acs_proposed_windows conductor) = true \/
    exists first_slot,
      0 < first_slot /\
      In
        (COutputConductor
           (AcsCOutputAcsPropose window first_slot))
        outputs.
  Proof.
    intros Hfinish Hmember.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    simpl in Hmember.
    destruct
      (cadence_feed_chorus_completions_proposed_member_source
         me now mcp_outputs conductor acs window)
      as [Hbefore | [first_slot [Hpositive Hin]]].
    {
      rewrite <- Hrouted.
      simpl.
      exact Hmember.
    }
    {
      left.
      exact Hbefore.
    }
    {
      right.
      exists first_slot.
      split.
      {
        exact Hpositive.
      }
      {
        apply in_or_app.
        right.
        rewrite <- Hrouted in Hin.
        simpl in Hin.
        exact Hin.
      }
    }
  Qed.

  (**
    Finishing an ACS handler step cannot create proposed-window membership:
    ACS decisions may schedule the next window, but proposals are emitted only
    while processing Chorus completions.
  *)
  Lemma cadence_finish_acs_step_proposed_windows
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    acs_proposed_windows (cls_conductor st') =
      acs_proposed_windows conductor.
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
    simpl.
    eapply cadence_feed_acs_decisions_proposed_windows.
    exact Hdecisions.
  Qed.

  Lemma cadence_feed_chorus_completions_proposed_member_preserved
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (window : nat) :
    acs_conductor_member
      window (acs_proposed_windows conductor) = true ->
    acs_conductor_member
      window
      (acs_proposed_windows
         (cr_conductor
            (@cadence_feed_chorus_completions
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               mcp_outputs conductor acs))) = true.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Hmember.
    {
      exact Hmember.
    }
    destruct mcp_output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions];
      try (apply IH; exact Hmember).
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor1] eqn:Hcompletion.
    cbn [acs_conductor_handle_input].
    rewrite Hcompletion.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         conductor_outputs conductor1 acs)
      as routed_conductor eqn:Hrouted.
    apply IH.
    rewrite Hrouted.
    rewrite
      (cadence_route_conductor_outputs_proposed_windows
         me now conductor_outputs conductor1 acs).
    eapply acs_conductor_after_completion_seen_preserved;
      eauto.
  Qed.

  Lemma cadence_finish_chorus_step_proposed_member_preserved
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (window : nat) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    acs_conductor_member
      window (acs_proposed_windows conductor) = true ->
    acs_conductor_member
      window (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hfinish Hmember.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    simpl.
    pose proof
      (cadence_feed_chorus_completions_proposed_member_preserved
         me now mcp_outputs conductor acs window Hmember)
      as Hpreserved.
    rewrite <- Hrouted in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma cadence_feed_chorus_completions_proposal_seen_after
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (window first_slot : nat) :
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      (cr_outputs
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay me now
            mcp_outputs conductor acs)) ->
    acs_conductor_member
      window
      (acs_proposed_windows
         (cr_conductor
            (@cadence_feed_chorus_completions
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay me now
               mcp_outputs conductor acs))) = true.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Hout.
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
      cbn [cadence_feed_chorus_completions] in Hout |- *;
      try (eapply IH; exact Hout).
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor1] eqn:Hcompletion.
    cbn [acs_conductor_handle_input] in Hout |- *.
    rewrite Hcompletion in Hout |- *.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         conductor_outputs conductor1 acs)
      as routed_conductor eqn:Hrouted.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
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
      in Hout.
    apply in_app_or in Hout.
    destruct Hout as [Hout | Hout].
    {
      assert
        (Hconductor_out :
          In
            (AcsCOutputAcsPropose window first_slot)
            conductor_outputs).
      {
        rewrite Hrouted in Hout.
        eapply cadence_route_conductor_outputs_acs_propose_source.
        exact Hout.
      }
      assert
        (Hmember_conductor1 :
          acs_conductor_member
            window (acs_proposed_windows conductor1) = true).
      {
        eapply acs_conductor_after_completion_proposal_seen_after.
        {
          exact Hcompletion.
        }
        {
          exact Hconductor_out.
        }
      }
      assert
        (Hmember_routed :
          acs_conductor_member
            window
            (acs_proposed_windows
               (cr_conductor routed_conductor)) = true).
      {
        rewrite Hrouted.
        rewrite
          (cadence_route_conductor_outputs_proposed_windows
             me now conductor_outputs conductor1 acs).
        exact Hmember_conductor1.
      }
      rewrite Hrest.
      eapply cadence_feed_chorus_completions_proposed_member_preserved.
      exact Hmember_routed.
    }
    {
      rewrite Hrest in Hout.
      rewrite Hrest.
      eapply IH.
      exact Hout.
    }
  Qed.

  Lemma cadence_finish_chorus_step_proposal_seen_after
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (window first_slot : nat) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    acs_conductor_member
      window (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hfinish Hout.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    simpl in Hout |- *.
    apply in_app_or in Hout.
    destruct Hout as [Hchorus | Hout].
    {
      apply in_map_iff in Hchorus.
      destruct Hchorus as [mcp_output [Himpossible _]].
      discriminate.
    }
    pose proof
      (cadence_feed_chorus_completions_proposal_seen_after
         me now mcp_outputs conductor acs window first_slot)
      as Hseen.
    rewrite <- Hrouted in Hseen.
    exact (Hseen Hout).
  Qed.

  Lemma cadence_honest_net_handler_proposed_member_preserved
      (now : LocalTime) (me src : Validator)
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
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    forall window,
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st)) = true ->
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hhandler window Hmember.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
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
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposed_member_preserved;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      rewrite
        (cadence_finish_acs_step_proposed_windows
           now acs_outputs (cls_chorus st) (cls_conductor st) acs'
           Hfinish).
      exact Hmember.
    }
  Qed.

  Lemma cadence_honest_net_handler_proposal_seen_after
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat) :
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
      now me src msg st = (outputs, st', sent) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    acs_conductor_member
      window (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hhandler Hout.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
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
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_seen_after;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_proposed_member_preserved
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    forall window,
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st)) = true ->
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hhandler window Hmember.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst; clear Hhandler.
      exact Hmember.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposed_member_preserved;
        eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_proposal_seen_after
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    acs_conductor_member
      window (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hhandler Hout.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hout.
      apply in_map_iff in Hout.
      destruct Hout as [mcp_output [Himpossible _]].
      discriminate.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_seen_after;
        eauto.
    }
  Qed.

  Lemma cadence_honest_timer_handler_proposed_member_preserved
      (now : LocalTime) (me : Validator)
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
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    forall window,
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st)) = true ->
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hhandler window Hmember.
    destruct tm as [chorus_timer | s | decision_window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposed_member_preserved;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposed_member_preserved;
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
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      rewrite
        (cadence_finish_acs_step_proposed_windows
           now acs_outputs (cls_chorus st) (cls_conductor st) acs'
           Hfinish).
      exact Hmember.
    }
  Qed.

  Lemma cadence_honest_timer_handler_proposal_seen_after
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (window first_slot : nat) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      outputs ->
    acs_conductor_member
      window (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hhandler Hout.
    destruct tm as [chorus_timer | s | decision_window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_seen_after;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_seen_after;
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
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_honest_net_handler_proposal_schedules_pending_window_exact
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat)
      (pairs : list (Validator * nat))
      (scheduled_slot_no : nat) :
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
      now me src msg st = (outputs, st', sent) ->
    acs_conductor_lookup_decision
      window (acs_pending_decisions (cls_conductor st)) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    exists deadline,
      deadline =
        acs_conductor_schedule_time
          conductor_config now scheduled_slot_no /\
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config scheduled_slot_no) deadline))
        outputs.
  Proof.
    intros Hhandler Hpending Hproposal Hin_slot.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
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
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_schedules_pending_window_exact;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_honest_net_handler_proposal_schedules_pending_window
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat)
      (pairs : list (Validator * nat))
      (scheduled_slot_no : nat) :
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
      now me src msg st = (outputs, st', sent) ->
    acs_conductor_lookup_decision
      window (acs_pending_decisions (cls_conductor st)) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    exists deadline,
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config scheduled_slot_no) deadline))
        outputs.
  Proof.
    intros Hhandler Hpending Hproposal Hin_slot.
    destruct
      (@cadence_honest_net_handler_proposal_schedules_pending_window_exact
         now me src msg st st' outputs sent
         window first_slot pairs scheduled_slot_no
         Hhandler Hpending Hproposal Hin_slot)
      as [deadline [_ Hschedule]].
    exists deadline.
    exact Hschedule.
  Qed.

  Lemma cadence_honest_input_handler_proposal_schedules_pending_window_exact
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat)
      (pairs : list (Validator * nat))
      (scheduled_slot_no : nat) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    acs_conductor_lookup_decision
      window (acs_pending_decisions (cls_conductor st)) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    exists schedule_now deadline,
      (exists s mb cert,
        inp = CInputMvbaDecision schedule_now s mb cert) /\
      deadline =
        acs_conductor_schedule_time
          conductor_config schedule_now scheduled_slot_no /\
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config scheduled_slot_no) deadline))
        outputs.
  Proof.
    intros Hhandler Hpending Hproposal Hin_slot.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hproposal.
      apply in_map_iff in Hproposal.
      destruct Hproposal as [mcp_output [Himpossible _Hin]].
      discriminate Himpossible.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      destruct
        (@cadence_finish_chorus_step_proposal_schedules_pending_window_exact
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st)
           outputs st' routed_sent routed_timers
           window first_slot pairs scheduled_slot_no
           Hfinish Hpending Hproposal Hin_slot)
        as [deadline [Hdeadline Hschedule]].
      exists now, deadline.
      split.
      {
        exists s, mb, cert.
        reflexivity.
      }
      split; assumption.
    }
  Qed.

  Lemma cadence_honest_input_handler_proposal_schedules_pending_window
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat)
      (pairs : list (Validator * nat))
      (scheduled_slot_no : nat) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    acs_conductor_lookup_decision
      window (acs_pending_decisions (cls_conductor st)) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    exists deadline,
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config scheduled_slot_no) deadline))
        outputs.
  Proof.
    intros Hhandler Hpending Hproposal Hin_slot.
    destruct
      (@cadence_honest_input_handler_proposal_schedules_pending_window_exact
         me inp st st' outputs sent
         window first_slot pairs scheduled_slot_no
         Hhandler Hpending Hproposal Hin_slot)
      as [schedule_now [deadline [_ [_ Hschedule]]]].
    exists deadline.
    exact Hschedule.
  Qed.

  Lemma cadence_honest_timer_handler_proposal_schedules_pending_window_exact
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (window first_slot : nat)
      (pairs : list (Validator * nat))
      (scheduled_slot_no : nat) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    acs_conductor_lookup_decision
      window (acs_pending_decisions (cls_conductor st)) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    exists deadline,
      deadline =
        acs_conductor_schedule_time
          conductor_config now scheduled_slot_no /\
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config scheduled_slot_no) deadline))
        outputs.
  Proof.
    intros Hhandler Hpending Hproposal Hin_slot.
    destruct tm as [chorus_timer | s | decision_window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_schedules_pending_window_exact;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_schedules_pending_window_exact;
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
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_honest_timer_handler_proposal_schedules_pending_window
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (window first_slot : nat)
      (pairs : list (Validator * nat))
      (scheduled_slot_no : nat) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    acs_conductor_lookup_decision
      window (acs_pending_decisions (cls_conductor st)) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    exists deadline,
      In
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config scheduled_slot_no) deadline))
        outputs.
  Proof.
    intros Hhandler Hpending Hproposal Hin_slot.
    destruct
      (@cadence_honest_timer_handler_proposal_schedules_pending_window_exact
         now me tm st st' outputs sent timers
         window first_slot pairs scheduled_slot_no
         Hhandler Hpending Hproposal Hin_slot)
      as [deadline [_ Hschedule]].
    exists deadline.
    exact Hschedule.
  Qed.

  Lemma cadence_timed_step_proposal_seen_after_for_node
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st st' : CadenceLocalStateT)
      (window first_slot : nat) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    @event_outputs CadenceTimedParamsT v
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      ev ->
    acs_conductor_member
      window (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hstep Hstate Hstate_after Hout.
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
         CadenceTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *;
      autorewrite with timed_network_state in *;
      simpl in Hout;
      try contradiction.
    {
      match type of Hout with
      | context[match ?commands with [] => _ | _ :: _ => _ end] =>
          destruct commands
      end.
      all: simpl in Hout.
      all: destruct Hout as [Hdst Hout].
      all: subst v.
      all: rewrite update_node_state_eq in Hstate_after.
      all: rewrite Hstate in Hhandler.
      all: cbn in Hhandler.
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
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      all: inversion Hhandler; subst; clear Hhandler.
      all:
        match goal with
        | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
            inversion H; subst; clear H
        end.
      all:
        eapply cadence_honest_net_handler_proposal_seen_after;
        eauto.
    }
    {
      destruct Hout as [Hv Hout].
      subst v.
      rewrite update_node_state_eq in Hstate_after.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           conductor_config acs_decision_delay
           h inp st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      match goal with
      | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
          inversion H; subst; clear H
      end.
      eapply cadence_honest_input_handler_proposal_seen_after;
        eauto.
    }
    {
      destruct Hout as [Hv Hout].
      subst v.
      rewrite update_node_state_eq in Hstate_after.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           conductor_config acs_decision_delay
           h inp st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      match goal with
      | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
          inversion H; subst; clear H
      end.
      eapply cadence_honest_input_handler_proposal_seen_after;
        eauto.
    }
    {
      destruct Hout as [Hv Hout].
      subst v.
      rewrite update_node_state_eq in Hstate_after.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@cadence_honest_startup_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay h st)
        as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      assert
        (Hsource :
          In
            (AcsCOutputAcsPropose window first_slot)
            (List.map
               (acs_conductor_schedule_open_output conductor_config 0)
               (acs_conductor_initial_window_slots conductor_config))).
      {
        eapply cadence_route_conductor_outputs_acs_propose_source.
        exact Hout.
      }
      apply in_map_iff in Hsource.
      destruct Hsource as [schedule_output [Himpossible _]].
      unfold acs_conductor_schedule_open_output in Himpossible.
      discriminate.
    }
    {
      destruct Hout as [Hv Hout].
      subst v.
      rewrite update_node_state_eq in Hstate_after.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_timer_handler
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
           valid_mvba_input try_fallback_metablock
           conductor_config acs_decision_delay
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st)
        as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      match goal with
      | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
          inversion H; subst; clear H
      end.
      eapply cadence_honest_timer_handler_proposal_seen_after;
        eauto.
    }
  Qed.

  Lemma cadence_timed_step_proposal_schedules_pending_window_for_node_exact
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st : CadenceLocalStateT)
      (window first_slot : nat)
      (pairs : list (Validator * nat))
      (scheduled_slot_no : nat) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadenceTimedParamsT v
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      ev ->
    acs_conductor_lookup_decision
      window
      (acs_pending_decisions (cls_conductor st)) = Some pairs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    exists schedule_now deadline,
      deadline =
        acs_conductor_schedule_time
          conductor_config schedule_now scheduled_slot_no /\
      @event_outputs CadenceTimedParamsT v
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config scheduled_slot_no) deadline))
        ev /\
      (schedule_now = local_clock v (te_time ev) \/
       exists s mb cert,
         @event_input CadenceTimedParamsT v
           (CInputMvbaDecision schedule_now s mb cert) ev).
  Proof.
    intros Hstep Hstate Hproposal Hpending Hin_slot.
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
         CadenceTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *;
      autorewrite with timed_network_state in *;
      simpl in Hproposal;
      try contradiction.
    {
      match type of Hproposal with
      | context[match ?commands with [] => _ | _ :: _ => _ end] =>
          destruct commands
      end.
      all: simpl in Hproposal |- *.
      all: destruct Hproposal as [Hdst Hproposal].
      all: subst v.
      all: rewrite Hstate in Hhandler.
      all: cbn in Hhandler.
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
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      all: inversion Hhandler; subst; clear Hhandler.
      all: destruct
        (cadence_honest_net_handler_proposal_schedules_pending_window_exact
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p)
           st (st':=st_h) (outputs:=outputs) (sent:=sent)
           window first_slot (pairs:=pairs) scheduled_slot_no
           Hhonest Hpending Hproposal Hin_slot)
        as [deadline [Hdeadline Hschedule]].
      all:
        exists (local_clock (tp_dst p) event_time), deadline;
        split; [exact Hdeadline |];
        split;
        [ split; [reflexivity | exact Hschedule]
        | left; reflexivity ].
    }
    {
      destruct Hproposal as [Hv Hproposal].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           conductor_config acs_decision_delay
           h inp st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      destruct
        (cadence_honest_input_handler_proposal_schedules_pending_window_exact
           h inp st (st':=st_h) (outputs:=outputs) (sent:=sent)
           window first_slot (pairs:=pairs) scheduled_slot_no
           Hhonest Hpending Hproposal Hin_slot)
        as [schedule_now [deadline [Hsource [Hdeadline Hschedule]]]].
      exists schedule_now, deadline.
      split.
      {
        exact Hdeadline.
      }
      split.
      {
        split; [reflexivity | exact Hschedule].
      }
      right.
      destruct Hsource as [s [mb [cert Hsource]]].
      exists s, mb, cert.
      simpl.
      split.
      {
        reflexivity.
      }
      exact Hsource.
    }
    {
      destruct Hproposal as [Hv Hproposal].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           conductor_config acs_decision_delay
           h inp st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      destruct
        (cadence_honest_input_handler_proposal_schedules_pending_window_exact
           h inp st (st':=st_h) (outputs:=outputs) (sent:=sent)
           window first_slot (pairs:=pairs) scheduled_slot_no
           Hhonest Hpending Hproposal Hin_slot)
        as [schedule_now [deadline [Hsource [Hdeadline Hschedule]]]].
      exists schedule_now, deadline.
      split.
      {
        exact Hdeadline.
      }
      split.
      {
        split; [reflexivity | exact Hschedule].
      }
      right.
      destruct Hsource as [s [mb [cert Hsource]]].
      exists s, mb, cert.
      simpl.
      split.
      {
        reflexivity.
      }
      exact Hsource.
    }
    {
      destruct Hproposal as [Hv Hproposal].
      subst h.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@cadence_honest_startup_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay v st)
        as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      assert
        (Hsource :
          In
            (AcsCOutputAcsPropose window first_slot)
            (List.map
               (acs_conductor_schedule_open_output conductor_config 0)
               (acs_conductor_initial_window_slots conductor_config))).
      {
        eapply cadence_route_conductor_outputs_acs_propose_source.
        exact Hproposal.
      }
      apply in_map_iff in Hsource.
      destruct Hsource as [schedule_output [Himpossible _Hin]].
      unfold acs_conductor_schedule_open_output in Himpossible.
      discriminate Himpossible.
    }
    {
      destruct Hproposal as [Hv Hproposal].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_timer_handler
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
           valid_mvba_input try_fallback_metablock
           conductor_config acs_decision_delay
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st)
        as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      destruct
        (cadence_honest_timer_handler_proposal_schedules_pending_window_exact
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled)
           st (st':=st_h) (outputs:=outputs) (sent:=sent)
           (timers:=timer_commands)
           window first_slot (pairs:=pairs) scheduled_slot_no
           Hhonest Hpending Hproposal Hin_slot)
        as [deadline [Hscheduled_deadline Hschedule]].
      exists (local_clock (st_owner scheduled) event_time), deadline.
      split.
      {
        exact Hscheduled_deadline.
      }
      split.
      {
        split; [reflexivity | exact Hschedule].
      }
      left.
      reflexivity.
    }
  Qed.

  Lemma cadence_timed_step_proposal_schedules_pending_window_for_node
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st : CadenceLocalStateT)
      (window first_slot : nat)
      (pairs : list (Validator * nat))
      (scheduled_slot_no : nat) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadenceTimedParamsT v
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      ev ->
    acs_conductor_lookup_decision
      window
      (acs_pending_decisions (cls_conductor st)) = Some pairs ->
    In scheduled_slot_no
      (acs_conductor_window_slots
         conductor_config
         (acs_conductor_decision_first_slot conductor_config pairs)) ->
    exists deadline,
      @event_outputs CadenceTimedParamsT v
        (COutputConductor
           (AcsCOutputScheduleOpen
              (acs_slot_at conductor_config scheduled_slot_no) deadline))
        ev.
  Proof.
    intros Hstep Hstate Hproposal Hpending Hin_slot.
    destruct
      (@cadence_timed_step_proposal_schedules_pending_window_for_node_exact
         net net' ev v st window first_slot pairs scheduled_slot_no
         Hstep Hstate Hproposal Hpending Hin_slot)
      as [schedule_now [deadline [_ [Hschedule _]]]].
    exists deadline.
    exact Hschedule.
  Qed.

  Lemma cadence_timed_step_started_preserved
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) :
    @timed_step CadenceTimedParamsT net net' ev ->
    In v (tn_started net) ->
    In v (tn_started net').
  Proof.
    intros Hstep Hstarted.
    destruct Hstep;
      autorewrite with timed_network_state;
      simpl;
      auto.
  Qed.

  Lemma cadence_timed_step_proposed_member_preserved_for_started_node
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step CadenceTimedParamsT net net' ev ->
    In v (tn_started net) ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    forall window,
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st)) = true ->
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hstep Hstarted Hstate Hstate_after window Hmember.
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
         CadenceTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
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
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        match goal with
        | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
            inversion H; subst; clear H
        end.
        eapply cadence_honest_net_handler_proposed_member_preserved;
          eauto.
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hmember.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate
             conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        match goal with
        | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
            inversion H; subst; clear H
        end.
        eapply cadence_honest_input_handler_proposed_member_preserved;
          eauto.
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hmember.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate
             conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        match goal with
        | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
            inversion H; subst; clear H
        end.
        eapply cadence_honest_input_handler_proposed_member_preserved;
          eauto.
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hmember.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        contradiction.
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hmember.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        match goal with
        | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
            inversion H; subst; clear H
        end.
        eapply cadence_honest_timer_handler_proposed_member_preserved;
          eauto.
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hmember.
      }
    }
    all:
      rewrite Hstate in Hstate_after;
      inversion Hstate_after; subst st';
      exact Hmember.
  Qed.

  Lemma cadence_timed_step_star_proposed_member_preserved_for_started_node
      (net net' : CadenceNetworkT) (tr : list CadenceEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    In v (tn_started net) ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    forall window,
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st)) = true ->
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st0 st3 Hstarted Hstate0 Hstate3 window Hmember.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      exact Hmember.
    }
    {
      destruct
        (cadence_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      apply (IH st2 st3).
      {
        eapply cadence_timed_step_started_preserved;
          eauto.
      }
      {
        exact Hstate2.
      }
      {
        exact Hstate3.
      }
      {
        eapply
          cadence_timed_step_proposed_member_preserved_for_started_node;
          eauto.
      }
    }
  Qed.

  Lemma cadence_timed_step_star_prior_proposal_recorded
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (st : CadenceLocalStateT)
      (window first_slot : nat) (proposal_event : CadenceEventT) :
    @timed_step_star CadenceTimedParamsT
      (@timed_init_network CadenceTimedParamsT) net tr ->
    node_is_honest v = true ->
    tn_state net v = CadenceHonestNodeState st ->
    In proposal_event tr ->
    @event_outputs CadenceTimedParamsT v
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      proposal_event ->
    acs_conductor_member
      window (acs_proposed_windows (cls_conductor st)) = true.
  Proof.
    intros Hstar Hhonest Hstate Hin_proposal Hproposal.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT)
         net tr proposal_event Hstar Hin_proposal)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    destruct
      (@cadence_initial_honest_node_state_shape
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert CadenceByzantineData
         node_is_honest cadence_byzantine_init v Hhonest)
      as [initial_state Hinitial_state].
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=initial_state) v Hprefix Hinitial_state)
      as [st_before Hstate_before].
    destruct
      (cadence_timed_step_preserves_honest_state_shape_for_node
         (net:=net_before) (net':=net_after)
         (ev:=proposal_event) (st:=st_before)
         v Hstep Hstate_before)
      as [st_after Hstate_after].
    assert
      (Hmember_after :
        acs_conductor_member
          window
          (acs_proposed_windows (cls_conductor st_after)) = true).
    {
      eapply cadence_timed_step_proposal_seen_after_for_node;
        eauto.
    }
    assert (Hstarted_after : In v (tn_started net_after)).
    {
      eapply cadence_timed_step_event_outputs_started_after;
        eauto.
    }
    eapply cadence_timed_step_star_proposed_member_preserved_for_started_node;
      eauto.
  Qed.

  Lemma cadence_honest_net_handler_proposed_member_source
      (now : LocalTime) (me src : Validator)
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
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    forall window,
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st')) = true ->
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st)) = true \/
      exists first_slot,
        0 < first_slot /\
        In
          (COutputConductor
             (AcsCOutputAcsPropose window first_slot))
          outputs.
  Proof.
    intros Hhandler window Hmember.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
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
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposed_member_source;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      left.
      rewrite
        (cadence_finish_acs_step_proposed_windows
           now acs_outputs (cls_chorus st) (cls_conductor st) acs'
           Hfinish)
        in Hmember.
      exact Hmember.
    }
  Qed.

  Lemma cadence_honest_input_handler_proposed_member_source
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    forall window,
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st')) = true ->
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st)) = true \/
      exists first_slot,
        0 < first_slot /\
        In
          (COutputConductor
             (AcsCOutputAcsPropose window first_slot))
          outputs.
  Proof.
    intros Hhandler window Hmember.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst; clear Hhandler.
      left.
      exact Hmember.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposed_member_source;
        eauto.
    }
  Qed.

  Lemma cadence_honest_timer_handler_proposed_member_source
      (now : LocalTime) (me : Validator)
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
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    forall window,
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st')) = true ->
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st)) = true \/
      exists first_slot,
        0 < first_slot /\
        In
          (COutputConductor
             (AcsCOutputAcsPropose window first_slot))
          outputs.
  Proof.
    intros Hhandler window Hmember.
    destruct tm as [chorus_timer | s | decision_window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposed_member_source;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposed_member_source;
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
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      left.
      rewrite
        (cadence_finish_acs_step_proposed_windows
           now acs_outputs (cls_chorus st) (cls_conductor st) acs'
           Hfinish)
        in Hmember.
      exact Hmember.
    }
  Qed.

  Lemma cadence_honest_startup_handler_proposed_member_source
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    forall window,
    acs_conductor_member
      window (acs_proposed_windows (cls_conductor st')) = true ->
    exists first_slot,
      0 < first_slot /\
      In
          (COutputConductor
             (AcsCOutputAcsPropose window first_slot))
          outputs.
  Proof.
    intros Hhandler window Hmember.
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
        acs_last_slots := [(1, acs_conductor_window_size conductor_config)];
        acs_proposed_windows := [];
        acs_pending_decisions := [];
      |}
      as conductor_start.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor_start (cls_acs st))
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent routed_timers].
    inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
    assert
      (Hproposed :
        acs_proposed_windows routed_conductor = []).
    {
      change
        (acs_proposed_windows
           (cr_conductor
              {|
                cr_outputs := routed_outputs;
                cr_conductor := routed_conductor;
                cr_acs := routed_acs;
                cr_sent := routed_sent;
                cr_timer_commands := routed_timers;
              |}) = []).
      rewrite Hrouted.
      rewrite
        (cadence_route_conductor_outputs_proposed_windows
           me 0 conductor_outputs conductor_start (cls_acs st)).
      subst conductor_start.
      reflexivity.
    }
    simpl in Hmember.
    rewrite Hproposed in Hmember.
    discriminate.
  Qed.

  Lemma cadence_timed_step_proposed_member_source_for_node
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    forall window,
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st')) = true ->
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st)) = true \/
      exists first_slot,
        0 < first_slot /\
        @event_outputs CadenceTimedParamsT v
          (COutputConductor
             (AcsCOutputAcsPropose window first_slot))
          ev.
  Proof.
    intros Hstep Hstate Hstate_after window Hproposed.
    pose proof Hstep as Hsource.
    eapply cadence_timed_step_slot_source_for_node
      with
        (v := v)
        (marked := fun st0 window0 =>
          acs_conductor_member
            window0 (acs_proposed_windows (cls_conductor st0)))
        (source_output := fun _ window0 out =>
          exists first_slot,
            0 < first_slot /\
            out =
            COutputConductor
              (AcsCOutputAcsPropose window0 first_slot))
      in Hsource.
    {
      destruct Hsource as
        [Hold | [out [[first_slot [Hpositive ->]] Hout]]].
      {
        left.
        exact Hold.
      }
      {
        right.
        exists first_slot.
        split.
        {
          exact Hpositive.
        }
        {
          exact Hout.
        }
      }
    }
    {
      intros now me src msg st0 st1 outputs sent
        Hhandler window0 Hmark.
      destruct
        (@cadence_honest_net_handler_proposed_member_source
           now me src msg st0 st1 outputs sent Hhandler window0 Hmark)
        as [Hold | [first_slot [Hpositive Hin]]].
      {
        left.
        exact Hold.
      }
      {
        right.
        exists
          (COutputConductor
             (AcsCOutputAcsPropose window0 first_slot)).
        split.
        {
          exists first_slot.
          split.
          {
            exact Hpositive.
          }
          {
            reflexivity.
          }
        }
        {
          exact Hin.
        }
      }
    }
    {
      intros me inp st0 st1 outputs sent Hhandler window0 Hmark.
      destruct
        (@cadence_honest_input_handler_proposed_member_source
           me inp st0 st1 outputs sent Hhandler window0 Hmark)
        as [Hold | [first_slot [Hpositive Hin]]].
      {
        left.
        exact Hold.
      }
      {
        right.
        exists
          (COutputConductor
             (AcsCOutputAcsPropose window0 first_slot)).
        split.
        {
          exists first_slot.
          split.
          {
            exact Hpositive.
          }
          {
            reflexivity.
          }
        }
        {
          exact Hin.
        }
      }
    }
    {
      intros me st0 st1 outputs sent timer_commands
        Hhandler window0 Hmark.
      right.
      destruct
        (@cadence_honest_startup_handler_proposed_member_source
           me st0 st1 outputs sent timer_commands Hhandler window0 Hmark)
        as [first_slot [Hpositive Hin]].
      exists
        (COutputConductor
           (AcsCOutputAcsPropose window0 first_slot)).
      split.
      {
        exists first_slot.
        split.
        {
          exact Hpositive.
        }
        {
          reflexivity.
        }
      }
      {
        exact Hin.
      }
    }
    {
      intros now me tm st0 st1 outputs sent timer_commands
        Hhandler window0 Hmark.
      destruct
        (@cadence_honest_timer_handler_proposed_member_source
           now me tm st0 st1 outputs sent timer_commands
           Hhandler window0 Hmark)
        as [Hold | [first_slot [Hpositive Hin]]].
      {
        left.
        exact Hold.
      }
      {
        right.
        exists
          (COutputConductor
             (AcsCOutputAcsPropose window0 first_slot)).
        split.
        {
          exists first_slot.
          split.
          {
            exact Hpositive.
          }
          {
            reflexivity.
          }
        }
        {
          exact Hin.
        }
      }
    }
    {
      exact Hstate.
    }
    {
      exact Hstate_after.
    }
    {
      exact Hproposed.
    }
  Qed.

  Lemma cadence_timed_step_star_proposed_member_source_for_node
      (net net' : CadenceNetworkT) (tr : list CadenceEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    forall window,
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st')) = true ->
      acs_conductor_member
        window (acs_proposed_windows (cls_conductor st)) = true \/
      exists ev_proposed first_slot,
        0 < first_slot /\
        In ev_proposed tr /\
        @event_outputs CadenceTimedParamsT v
          (COutputConductor
             (AcsCOutputAcsPropose window first_slot))
          ev_proposed.
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st0 st3 Hstate0 Hstate3 window Hproposed.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      left.
      exact Hproposed.
    }
    {
      destruct
        (cadence_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      destruct (IH st2 st3 Hstate2 Hstate3 window Hproposed)
        as [Hproposed_mid | [ev_done [first_slot_done
          [Hpositive_done [Hin_done Hout_done]]]]].
      {
        destruct
          (cadence_timed_step_proposed_member_source_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) (st':=st2)
             v Hstep Hstate0 Hstate2 window Hproposed_mid)
          as [Hproposed_initial |
              [first_slot_step [Hpositive_step Hout_step]]].
        {
          left.
          exact Hproposed_initial.
        }
        {
          right.
          exists ev.
          exists first_slot_step.
          split.
          {
            exact Hpositive_step.
          }
          {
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
      }
      {
        right.
        exists ev_done.
        exists first_slot_done.
        split.
        {
          exact Hpositive_done.
        }
        {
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
    }
  Qed.

  Lemma acs_conductor_completed_prefix_length_monotone
      (scheduled completed completed' : list nat) :
    (forall slot_no,
      acs_conductor_member slot_no completed = true ->
      acs_conductor_member slot_no completed' = true) ->
    acs_conductor_completed_prefix_length scheduled completed <=
      acs_conductor_completed_prefix_length scheduled completed'.
  Proof.
    intros Hsubset.
    induction scheduled as [|slot_no rest IH].
    {
      reflexivity.
    }
    cbn [acs_conductor_completed_prefix_length].
    destruct (acs_conductor_member slot_no completed) eqn:Hmember.
    {
      rewrite (Hsubset slot_no Hmember).
      simpl.
      lia.
    }
    {
      lia.
    }
  Qed.

  Lemma acs_conductor_ready_completed_superset
      (conductor conductor' : @AcsConductorState Validator) :
    acs_scheduled_slots conductor' = acs_scheduled_slots conductor ->
    (forall slot_no,
      acs_conductor_member
        slot_no (acs_completed_slots conductor) = true ->
      acs_conductor_member
        slot_no (acs_completed_slots conductor') = true) ->
    acs_conductor_ready conductor_config conductor = true ->
    acs_conductor_ready conductor_config conductor' = true.
  Proof.
    intros Hscheduled Hcompleted Hready.
    unfold acs_conductor_ready in *.
    apply Nat.leb_le in Hready.
    apply Nat.leb_le.
    rewrite Hscheduled.
    pose proof
      (acs_conductor_completed_prefix_length_monotone
         (acs_scheduled_slots conductor)
         (acs_completed_slots conductor)
         (acs_completed_slots conductor')
         Hcompleted).
    lia.
  Qed.

  (**
    Local progress invariant for the initial Conductor window.

    Before the validator enters window 2, its scheduled slots are exactly the
    startup window.  If that window has become ready, the completion handler
    has already proposed to ACS window 2.  Entering any later window likewise
    implies that the local proposal to window 2 has occurred.
  *)
  Definition acs_conductor_initial_progress_invariant
      (conductor : @AcsConductorState Validator) : Prop :=
    1 <= acs_current_window conductor /\
    (acs_current_window conductor = 1 ->
     acs_scheduled_slots conductor =
       acs_conductor_initial_window_slots conductor_config) /\
    (acs_current_window conductor = 1 ->
     acs_conductor_ready conductor_config conductor = true ->
     acs_conductor_member
       2 (acs_proposed_windows conductor) = true) /\
    (acs_current_window conductor = 1 ->
     acs_conductor_member
       2 (acs_proposed_windows conductor) = true ->
     acs_conductor_ready conductor_config conductor = true) /\
    (2 <= acs_current_window conductor ->
     acs_conductor_member
       2 (acs_proposed_windows conductor) = true).

  Definition acs_conductor_initial_progress_shape
      (conductor : @AcsConductorState Validator) : Prop :=
    1 <= acs_current_window conductor /\
    (acs_current_window conductor = 1 ->
     acs_scheduled_slots conductor =
       acs_conductor_initial_window_slots conductor_config) /\
    (acs_current_window conductor = 1 ->
     acs_conductor_member
       2 (acs_proposed_windows conductor) = true ->
     acs_conductor_ready conductor_config conductor = true) /\
    (2 <= acs_current_window conductor ->
     acs_conductor_member
       2 (acs_proposed_windows conductor) = true).

  Lemma acs_conductor_initial_progress_invariant_shape
      (conductor : @AcsConductorState Validator) :
    acs_conductor_initial_progress_invariant conductor ->
    acs_conductor_initial_progress_shape conductor.
  Proof.
    intros
      [Hpositive
        [Hscheduled [_Hready [Hproposed_ready Hentered]]]].
    repeat split; assumption.
  Qed.

  Lemma acs_conductor_maybe_propose_initial_progress
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_initial_progress_shape conductor ->
    acs_conductor_maybe_propose conductor_config now conductor =
      (outputs, conductor') ->
    acs_conductor_initial_progress_invariant conductor'.
  Proof.
    intros
      [Hpositive [Hscheduled [Hproposed_ready Hentered]]]
      Hpropose.
    unfold acs_conductor_maybe_propose in Hpropose.
    destruct
      (acs_conductor_ready conductor_config conductor &&
       negb
         (acs_conductor_member
            (S (acs_current_window conductor))
            (acs_proposed_windows conductor)))
      eqn:Hguard.
    {
      inversion Hpropose; subst outputs conductor'; clear Hpropose.
      unfold acs_conductor_initial_progress_invariant.
      split.
      {
        exact Hpositive.
      }
      split.
      {
        exact Hscheduled.
      }
      split.
      {
        intros Hcurrent _Hready.
        change (acs_current_window conductor = 1) in Hcurrent.
        simpl.
        rewrite Hcurrent.
        apply acs_conductor_member_add_slot_same.
      }
      split.
      {
        intros _Hcurrent _Hproposed.
        apply Bool.andb_true_iff in Hguard.
        exact (proj1 Hguard).
      }
      {
        intros Htwo.
        change (2 <= acs_current_window conductor) in Htwo.
        simpl.
        apply acs_conductor_member_add_slot_preserve.
        exact (Hentered Htwo).
      }
    }
    {
      inversion Hpropose; subst outputs conductor'; clear Hpropose.
      unfold acs_conductor_initial_progress_invariant.
      split.
      {
        exact Hpositive.
      }
      split.
      {
        exact Hscheduled.
      }
      split.
      {
        intros Hcurrent Hready.
        rewrite Hready in Hguard.
        rewrite Hcurrent in Hguard.
        simpl in Hguard.
        apply Bool.negb_false_iff in Hguard.
        exact Hguard.
      }
      split.
      {
        exact Hproposed_ready.
      }
      {
        exact Hentered.
      }
    }
  Qed.

  Lemma acs_conductor_maybe_enter_decided_initial_progress
      (now window : nat) (pairs : list (Validator * nat))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_initial_progress_invariant conductor ->
    acs_conductor_maybe_enter_decided_window
      conductor_config now window pairs conductor =
      (outputs, conductor') ->
    acs_conductor_initial_progress_invariant conductor'.
  Proof.
    intros
      [Hpositive
        [Hscheduled
          [Hready_proposed [Hproposed_ready Hentered_proposed]]]]
      Henter.
    unfold acs_conductor_maybe_enter_decided_window in Henter.
    destruct
      (bool_decide (window = S (acs_current_window conductor)) &&
       acs_conductor_ready conductor_config conductor)
      eqn:Hguard.
    {
      apply Bool.andb_true_iff in Hguard.
      destruct Hguard as [Hwindow Hready].
      apply bool_decide_eq_true_1 in Hwindow.
      unfold acs_conductor_enter_window in Henter.
      inversion Henter; subst outputs conductor'; clear Henter.
      unfold acs_conductor_initial_progress_invariant.
      split.
      {
        change (1 <= window).
        lia.
      }
      split.
      {
        intros Hcurrent.
        change (window = 1) in Hcurrent.
        lia.
      }
      split.
      {
        intros Hcurrent _Hready_after.
        change (window = 1) in Hcurrent.
        lia.
      }
      split.
      {
        intros Hcurrent _Hproposed_after.
        change (window = 1) in Hcurrent.
        lia.
      }
      {
        intros _Htwo.
        change
          (acs_conductor_member
             2 (acs_proposed_windows conductor) = true).
        destruct
          (decide (acs_current_window conductor = 1))
          as [Hcurrent_one | Hcurrent_not_one].
        {
          exact (Hready_proposed Hcurrent_one Hready).
        }
        {
          apply Hentered_proposed.
          lia.
        }
      }
    }
    {
      inversion Henter; subst outputs conductor'; clear Henter.
      repeat split; assumption.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_pending_initial_progress
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_initial_progress_invariant conductor ->
    acs_conductor_maybe_enter_pending conductor_config now conductor =
      (outputs, conductor') ->
    acs_conductor_initial_progress_invariant conductor'.
  Proof.
    intros Hinvariant Henter.
    unfold acs_conductor_maybe_enter_pending in Henter.
    destruct
      (acs_conductor_lookup_decision
         (S (acs_current_window conductor))
         (acs_pending_decisions conductor))
      as [pairs |] eqn:_Hlookup.
    {
      eapply acs_conductor_maybe_enter_decided_initial_progress;
        eauto.
    }
    {
      inversion Henter; subst outputs conductor'; clear Henter.
      exact Hinvariant.
    }
  Qed.

  Lemma acs_conductor_after_completion_initial_progress
      (completed_slot : nat) (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_initial_progress_invariant conductor ->
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (outputs, conductor') ->
    acs_conductor_initial_progress_invariant conductor'.
  Proof.
    intros Hinvariant Hcompletion.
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
      (acs_conductor_maybe_enter_pending
         conductor_config now proposed)
      as [entry_outputs entered] eqn:Henter.
    inversion Hcompletion; subst outputs conductor'; clear Hcompletion.
    assert
      (Hshape :
        acs_conductor_initial_progress_shape marked).
    {
      destruct Hinvariant as
        [Hpositive
          [Hscheduled
            [_Hready [Hproposed_ready Hentered]]]].
      unfold acs_conductor_initial_progress_shape.
      subst marked.
      split.
      {
        change (1 <= acs_current_window conductor).
        exact Hpositive.
      }
      split.
      {
        intros Hcurrent.
        change (acs_current_window conductor = 1) in Hcurrent.
        change
          (acs_scheduled_slots conductor =
           acs_conductor_initial_window_slots conductor_config).
        exact (Hscheduled Hcurrent).
      }
      split.
      {
        intros Hcurrent Hproposed.
        change (acs_current_window conductor = 1) in Hcurrent.
        change
          (acs_conductor_member
             2 (acs_proposed_windows conductor) = true)
          in Hproposed.
        eapply acs_conductor_ready_completed_superset
          with (conductor := conductor).
        {
          reflexivity.
        }
        {
          intros slot_no Hmember.
          apply acs_conductor_member_add_slot_preserve.
          exact Hmember.
        }
        {
          exact (Hproposed_ready Hcurrent Hproposed).
        }
      }
      {
        intros Htwo.
        change (2 <= acs_current_window conductor) in Htwo.
        change
          (acs_conductor_member
             2 (acs_proposed_windows conductor) = true).
        exact (Hentered Htwo).
      }
    }
    pose proof
      (acs_conductor_maybe_propose_initial_progress
         now (conductor:=marked) (conductor':=proposed)
         (outputs:=proposal_outputs) Hshape Hpropose)
      as Hproposed.
    eapply acs_conductor_maybe_enter_pending_initial_progress;
      eauto.
  Qed.

  Lemma acs_conductor_after_decision_initial_progress
      (decision_window : nat) (pairs : list (Validator * nat))
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_initial_progress_invariant conductor ->
    acs_conductor_after_decision
      conductor_config decision_window pairs now conductor =
      (outputs, conductor') ->
    acs_conductor_initial_progress_invariant conductor'.
  Proof.
    intros Hinvariant Hdecision.
    unfold acs_conductor_after_decision in Hdecision.
    set
      (recorded :=
        {|
          acs_current_window := acs_current_window conductor;
          acs_scheduled_slots := acs_scheduled_slots conductor;
          acs_completed_slots := acs_completed_slots conductor;
          acs_last_slots := acs_last_slots conductor;
          acs_proposed_windows := acs_proposed_windows conductor;
          acs_pending_decisions :=
            (decision_window, pairs) ::
              acs_pending_decisions conductor;
        |})
      in *.
    assert
      (Hrecorded :
        acs_conductor_initial_progress_invariant recorded).
    {
      destruct Hinvariant as
        [Hpositive
          [Hscheduled [Hready [Hproposed_ready Hentered]]]].
      unfold acs_conductor_initial_progress_invariant.
      subst recorded.
      split.
      {
        change (1 <= acs_current_window conductor).
        exact Hpositive.
      }
      split.
      {
        intros Hcurrent.
        change (acs_current_window conductor = 1) in Hcurrent.
        change
          (acs_scheduled_slots conductor =
           acs_conductor_initial_window_slots conductor_config).
        exact (Hscheduled Hcurrent).
      }
      split.
      {
        intros Hcurrent Hready_recorded.
        change (acs_current_window conductor = 1) in Hcurrent.
        change
          (acs_conductor_ready conductor_config conductor = true)
          in Hready_recorded.
        change
          (acs_conductor_member
             2 (acs_proposed_windows conductor) = true).
        exact (Hready Hcurrent Hready_recorded).
      }
      split.
      {
        intros Hcurrent Hproposed.
        change (acs_current_window conductor = 1) in Hcurrent.
        change
          (acs_conductor_member
             2 (acs_proposed_windows conductor) = true)
          in Hproposed.
        change
          (acs_conductor_ready conductor_config conductor = true).
        exact (Hproposed_ready Hcurrent Hproposed).
      }
      {
        intros Htwo.
        change (2 <= acs_current_window conductor) in Htwo.
        change
          (acs_conductor_member
             2 (acs_proposed_windows conductor) = true).
        exact (Hentered Htwo).
      }
    }
    eapply acs_conductor_maybe_enter_decided_initial_progress;
      eauto.
  Qed.

  Lemma cadence_feed_acs_decisions_initial_progress
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list CadenceOutputT)
      (timers : list (timer_command CadenceTimerT)) :
    acs_conductor_initial_progress_invariant conductor ->
    cadence_feed_acs_decisions
      conductor_config now acs_outputs conductor =
      (outputs, conductor', timers) ->
    acs_conductor_initial_progress_invariant conductor'.
  Proof.
    revert conductor conductor' outputs timers.
    induction acs_outputs as [|acs_output rest IH];
      intros conductor conductor' outputs timers Hinvariant Hfeed.
    {
      simpl in Hfeed.
      inversion Hfeed; subst.
      exact Hinvariant.
    }
    {
      destruct acs_output as [window pairs].
      simpl in Hfeed.
      destruct
        (acs_conductor_after_decision
           conductor_config window pairs now conductor)
        as [conductor_outputs conductor1] eqn:Hdecision.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig conductor_outputs)
        as [scheduled_outputs scheduled_timers].
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig
           conductor_config now rest conductor1)
        as [[rest_outputs conductor2] rest_timers] eqn:Hrest.
      inversion Hfeed; subst conductor' outputs timers; clear Hfeed.
      eapply IH.
      {
        eapply acs_conductor_after_decision_initial_progress;
          eauto.
      }
      {
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_initial_progress
      (me : Validator) (now : LocalTime)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    acs_conductor_initial_progress_invariant conductor ->
    acs_conductor_initial_progress_invariant
      (cr_conductor
         (@cadence_route_conductor_outputs
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay me now
            conductor_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction conductor_outputs as [|output rest IH];
      intros conductor acs Hinvariant.
    {
      exact Hinvariant.
    }
    {
      destruct output as
        [scheduled_slot scheduled_not_before
        | proposed_window proposed_first_slot].
      {
        simpl.
        apply IH.
        exact Hinvariant.
      }
      {
        cbn [cadence_route_conductor_outputs cr_conductor].
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_first_slot) acs)
          as [[acs_outputs acs'] acs_sent].
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers]
          eqn:Hdecisions.
        apply IH.
        eapply cadence_feed_acs_decisions_initial_progress;
          eauto.
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_initial_progress
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    acs_conductor_initial_progress_invariant conductor ->
    acs_conductor_initial_progress_invariant
      (cr_conductor
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay me now
            mcp_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Hinvariant.
    {
      exact Hinvariant.
    }
    {
      destruct mcp_output as
        [finalized_vector
        | current_log
        | speculative_vector
        | opened_slot
        | completed_slot
        | mvba_slot mvba_block];
        cbn [cadence_feed_chorus_completions];
        try (apply IH; exact Hinvariant).
      destruct
        (acs_conductor_after_completion
           conductor_config completed_slot now conductor)
        as [conductor_outputs conductor1] eqn:Hcompletion.
      cbn [acs_conductor_handle_input].
      rewrite Hcompletion.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           conductor_outputs conductor1 acs)
        as routed eqn:Hrouted.
      apply IH.
      rewrite Hrouted.
      apply cadence_route_conductor_outputs_initial_progress.
      eapply acs_conductor_after_completion_initial_progress;
        eauto.
    }
  Qed.

  Lemma cadence_finish_chorus_step_initial_progress
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    acs_conductor_initial_progress_invariant conductor ->
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    acs_conductor_initial_progress_invariant (cls_conductor st').
  Proof.
    intros Hinvariant Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    simpl.
    change
      (acs_conductor_initial_progress_invariant
         (cr_conductor
            {|
              cr_outputs := routed_outputs;
              cr_conductor := routed_conductor;
              cr_acs := routed_acs;
              cr_sent := routed_sent;
              cr_timer_commands := routed_timers;
            |})).
    rewrite Hrouted.
    apply cadence_feed_chorus_completions_initial_progress.
    exact Hinvariant.
  Qed.

  Lemma cadence_finish_acs_step_initial_progress
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    acs_conductor_initial_progress_invariant conductor ->
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    acs_conductor_initial_progress_invariant (cls_conductor st').
  Proof.
    intros Hinvariant Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers]
      eqn:Hdecisions.
    inversion Hfinish; subst outputs st' timers; clear Hfinish.
    simpl.
    eapply cadence_feed_acs_decisions_initial_progress;
      eauto.
  Qed.

  Lemma cadence_honest_net_handler_initial_progress
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    acs_conductor_initial_progress_invariant (cls_conductor st) ->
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
      now me src msg st = (outputs, st', sent) ->
    acs_conductor_initial_progress_invariant (cls_conductor st').
  Proof.
    intros Hinvariant Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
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
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_initial_progress;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_initial_progress;
        eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_initial_progress
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    acs_conductor_initial_progress_invariant (cls_conductor st) ->
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    acs_conductor_initial_progress_invariant (cls_conductor st').
  Proof.
    intros Hinvariant Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst; clear Hhandler.
      exact Hinvariant.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_initial_progress;
        eauto.
    }
  Qed.

  Lemma cadence_honest_timer_handler_initial_progress
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    acs_conductor_initial_progress_invariant (cls_conductor st) ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    acs_conductor_initial_progress_invariant (cls_conductor st').
  Proof.
    intros Hinvariant Hhandler.
    destruct tm as [chorus_timer | s | decision_window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_initial_progress;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_initial_progress;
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
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_initial_progress;
        eauto.
    }
  Qed.

  Lemma acs_conductor_initial_window_not_ready
      (Hthreshold_positive :
        0 < acs_conductor_readiness_threshold conductor_config)
      (Hthreshold_below_window :
        acs_conductor_readiness_threshold conductor_config <
        acs_conductor_window_size conductor_config) :
    acs_conductor_ready
      conductor_config
      {|
        acs_current_window := 1;
        acs_scheduled_slots :=
          acs_conductor_initial_window_slots conductor_config;
        acs_completed_slots := [];
        acs_last_slots :=
          [(1, acs_conductor_window_size conductor_config)];
        acs_proposed_windows := [];
        acs_pending_decisions := [];
      |} = false.
  Proof.
    unfold acs_conductor_ready, acs_conductor_initial_window_slots,
      acs_conductor_window_slots.
    remember
      (acs_conductor_window_size conductor_config)
      as window_size eqn:Hwindow_size.
    destruct window_size as [|window_size].
    {
      lia.
    }
    change
      (Nat.leb
         (length (1 :: acs_conductor_range_from 2 window_size) -
          acs_conductor_completed_prefix_length
            (1 :: acs_conductor_range_from 2 window_size) [])
         (S window_size -
          acs_conductor_readiness_threshold conductor_config) = false).
    cbn
      [acs_conductor_range_from
       acs_conductor_completed_prefix_length
       acs_conductor_member].
    cbn [List.length Nat.sub].
    rewrite acs_conductor_range_from_length.
    apply Nat.leb_gt.
    lia.
  Qed.

  Lemma acs_conductor_startup_initial_progress_invariant
      (Hthreshold_positive :
        0 < acs_conductor_readiness_threshold conductor_config)
      (Hthreshold_below_window :
        acs_conductor_readiness_threshold conductor_config <
        acs_conductor_window_size conductor_config)
      (now : LocalTime)
      (outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator) :
    acs_conductor_startup conductor_config now = (outputs, conductor) ->
    acs_conductor_initial_progress_invariant conductor.
  Proof.
    intros Hstartup.
    unfold acs_conductor_startup in Hstartup.
    inversion Hstartup; subst outputs conductor; clear Hstartup.
    unfold acs_conductor_initial_progress_invariant.
    split.
    {
      change (1 <= 1).
      lia.
    }
    split.
    {
      change
        (1 = 1 ->
         acs_conductor_initial_window_slots conductor_config =
         acs_conductor_initial_window_slots conductor_config).
      intros _.
      reflexivity.
    }
    split.
    {
      intros Hcurrent.
      intros Hready.
      rewrite
        (acs_conductor_initial_window_not_ready
           Hthreshold_positive Hthreshold_below_window)
        in Hready.
      discriminate.
    }
    split.
    {
      intros _ Hproposed.
      simpl in Hproposed.
      discriminate.
    }
    {
      intros Htwo.
      change (2 <= 1) in Htwo.
      lia.
    }
  Qed.

  Lemma cadence_honest_startup_handler_initial_progress
      (Hthreshold_positive :
        0 < acs_conductor_readiness_threshold conductor_config)
      (Hthreshold_below_window :
        acs_conductor_readiness_threshold conductor_config <
        acs_conductor_window_size conductor_config)
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    acs_conductor_initial_progress_invariant (cls_conductor st').
  Proof.
    intros Hhandler.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor_start] eqn:Hstartup.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor_start (cls_acs st))
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs routed_sent routed_timers].
    inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
    simpl.
    change
      (acs_conductor_initial_progress_invariant
         (cr_conductor
            {|
              cr_outputs := routed_outputs;
              cr_conductor := routed_conductor;
              cr_acs := routed_acs;
              cr_sent := routed_sent;
              cr_timer_commands := routed_timers;
            |})).
    rewrite Hrouted.
    apply cadence_route_conductor_outputs_initial_progress.
    eapply acs_conductor_startup_initial_progress_invariant;
      eauto.
  Qed.

  Definition cadence_network_initial_progress
      (net : CadenceNetworkT) : Prop :=
    forall v st,
      @cadence_honest_node Validator node_is_honest v ->
      In v (tn_started net) ->
      tn_state net v = CadenceHonestNodeState st ->
      acs_conductor_initial_progress_invariant (cls_conductor st).

  Lemma cadence_timed_step_network_initial_progress
      (Hthreshold_positive :
        0 < acs_conductor_readiness_threshold conductor_config)
      (Hthreshold_below_window :
        acs_conductor_readiness_threshold conductor_config <
        acs_conductor_window_size conductor_config)
      (net net' : CadenceNetworkT) (ev : CadenceEventT) :
    cadence_network_initial_progress net ->
    @timed_step CadenceTimedParamsT net net' ev ->
    cadence_network_initial_progress net'.
  Proof.
    intros Hhistory Hstep.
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
      intros v st Hhonest Hstarted Hstate.
    {
      change (In v net_started) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT
           net_state (tp_dst p) d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state (tp_dst p)) as [st_before | byz_before]
          eqn:Hstate_before.
        {
          simpl in Hhandler.
          destruct
            (@cadence_honest_net_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _ _ _ _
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
               (local_time (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st_before)
            as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_net_handler_initial_progress.
          {
            eapply Hhistory; eauto.
          }
          {
            exact Hhonest_handler.
          }
        }
        {
          simpl in Hhandler.
          destruct
            (cadence_byzantine_net_handler
               (local_time (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) byz_before)
            as [[outputs_b byz_after] sent_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
      }
    }
    {
      change (In v net_started) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT net_state h d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state h) as [st_before | byz_before]
          eqn:Hstate_before.
        {
          simpl in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators decrypt_share recover_proposals fast_certificate_shares
               sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate
               conductor_config acs_decision_delay
               h inp st_before)
            as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_input_handler_initial_progress.
          {
            eapply Hhistory; eauto.
          }
          {
            exact Hhonest_handler.
          }
        }
        {
          simpl in Hhandler.
          destruct (cadence_byzantine_input_handler h inp byz_before)
            as [[outputs_b byz_after] sent_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
      }
    }
    {
      change (In v net_started) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT net_state h d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state h) as [st_before | byz_before]
          eqn:Hstate_before.
        {
          simpl in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators decrypt_share recover_proposals fast_certificate_shares
               sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate
               conductor_config acs_decision_delay
               h inp st_before)
            as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_input_handler_initial_progress.
          {
            eapply Hhistory; eauto.
          }
          {
            exact Hhonest_handler.
          }
        }
        {
          simpl in Hhandler.
          destruct (cadence_byzantine_input_handler h inp byz_before)
            as [[outputs_b byz_after] sent_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
      }
    }
    {
      change (In v (h :: net_started)) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT net_state h d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state h) as [st_before | byz_before]
          eqn:Hstate_before.
        {
          simpl in Hhandler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_startup_handler_initial_progress;
            eauto.
        }
        {
          simpl in Hhandler.
          destruct (cadence_byzantine_startup_handler h byz_before)
            as [[[outputs_b byz_after] sent_b] timers_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
        simpl in Hstarted.
        destruct Hstarted as [Heq | Hstarted].
        {
          symmetry in Heq.
          contradiction.
        }
        {
          exact Hstarted.
        }
      }
    }
    {
      change (In v net_started) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT
           net_state (st_owner scheduled) d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state (st_owner scheduled))
          as [st_before | byz_before] eqn:Hstate_before.
        {
          simpl in Hhandler.
          destruct
            (@cadence_honest_timer_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _
               validators network_delta phase_gap clock_epsilon
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
               sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot sign_commit_entries
               valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
               valid_mvba_input try_fallback_metablock
               conductor_config acs_decision_delay
               (local_time (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) st_before)
            as [[[outputs_h st_after] sent_h] timers_h]
            eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_timer_handler_initial_progress.
          {
            eapply Hhistory; eauto.
          }
          {
            exact Hhonest_handler.
          }
        }
        {
          simpl in Hhandler.
          destruct
            (cadence_byzantine_timer_handler
               (local_time (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) byz_before)
            as [[[outputs_b byz_after] sent_b] timers_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
      }
    }
    {
      change (In v net_started) in Hstarted.
      change (net_state v = CadenceHonestNodeState st) in Hstate.
      eapply Hhistory; eauto.
    }
    {
      change (In v net_started) in Hstarted.
      change (net_state v = CadenceHonestNodeState st) in Hstate.
      eapply Hhistory; eauto.
    }
  Qed.

  Lemma cadence_timed_step_star_network_initial_progress
      (Hthreshold_positive :
        0 < acs_conductor_readiness_threshold conductor_config)
      (Hthreshold_below_window :
        acs_conductor_readiness_threshold conductor_config <
        acs_conductor_window_size conductor_config)
      (net net' : CadenceNetworkT) (tr : list CadenceEventT) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    cadence_network_initial_progress net ->
    cadence_network_initial_progress net'.
  Proof.
    intros Hstar.
    induction Hstar as
      [net0
      | net1 net2 net3 ev rest Hstep Hstar IH ];
      intros Hhistory.
    {
      exact Hhistory.
    }
    {
      apply IH.
      eapply cadence_timed_step_network_initial_progress;
        eauto.
    }
  Qed.

  Lemma cadence_initialized_network_initial_progress
      (Hthreshold_positive :
        0 < acs_conductor_readiness_threshold conductor_config)
      (Hthreshold_below_window :
        acs_conductor_readiness_threshold conductor_config <
        acs_conductor_window_size conductor_config)
      (tr : list CadenceEventT) (net : CadenceNetworkT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    cadence_network_initial_progress net.
  Proof.
    intros Hexec.
    eapply cadence_timed_step_star_network_initial_progress;
      eauto.
    unfold cadence_network_initial_progress.
    intros v st _Hhonest Hstarted _Hstate.
    unfold timed_init_network in Hstarted.
    simpl in Hstarted.
    contradiction.
  Qed.

  Lemma cadence_completed_by_time_final_conductor_member
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (t : GlobalTime) (slot_no : nat) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    node_is_honest v = true ->
    cadence_slot_completed_by_time tr t v slot_no ->
    exists st_final,
      In v (tn_started net) /\
      tn_state net v = CadenceHonestNodeState st_final /\
      acs_conductor_member
        slot_no (acs_completed_slots (cls_conductor st_final)) = true.
  Proof.
    intros Hexec Hhonest Hcompleted.
    destruct
      (cadence_completed_observation_final_conductor_state
         (tr:=tr) (net:=net) (v:=v) (t:=t) (slot_no:=slot_no)
         Hexec Hhonest Hcompleted)
      as (pre & post & ev_completed & net_before & net_after
        & st_before & st_after & Htr & Hprefix & Hstep & Hsuffix
        & Htime & Hstate_before & Hstate_after & Hmember
        & Hfinal_if_started & Hout).
    assert (Hstarted_after : In v (tn_started net_after)).
    {
      eapply cadence_timed_step_event_outputs_started_after;
        eauto.
    }
    assert (Hstarted_final : In v (tn_started net)).
    {
      eapply cadence_timed_step_star_started_preserved;
        eauto.
    }
    destruct (Hfinal_if_started Hstarted_after)
      as [st_final [Hstate_final Hmember_final]].
    exists st_final.
    repeat split; assumption.
  Qed.

  Lemma acs_conductor_completed_firstn_lower_bound
      (scheduled completed : list nat) (prefix : nat) :
    prefix <= length scheduled ->
    (forall slot_no,
      In slot_no (firstn prefix scheduled) ->
      acs_conductor_member slot_no completed = true) ->
    prefix <=
      acs_conductor_completed_prefix_length scheduled completed.
  Proof.
    revert scheduled.
    induction prefix as [|prefix IH];
      intros scheduled Hprefix_le Hcompleted.
    {
      lia.
    }
    destruct scheduled as [|slot_no rest].
    {
      simpl in Hprefix_le.
      lia.
    }
    cbn [firstn acs_conductor_completed_prefix_length].
    assert
      (Hslot_completed :
        acs_conductor_member slot_no completed = true).
    {
      apply Hcompleted.
      simpl.
      left.
      reflexivity.
    }
    rewrite Hslot_completed.
    assert
      (Hrest :
        prefix <=
          acs_conductor_completed_prefix_length rest completed).
    {
      apply IH.
      {
        simpl in Hprefix_le.
        lia.
      }
      {
        intros lower Hin.
        apply Hcompleted.
        simpl.
        right.
        exact Hin.
      }
    }
    lia.
  Qed.

  (**
    Readiness follows once a sufficiently long prefix of the accumulated
    schedule is complete.  Unlike the initial-window lemma below, this form is
    suitable for the induction over later windows because the schedule also
    contains every previously entered window.
  *)
  Lemma acs_conductor_completed_firstn_ready
      (conductor : @AcsConductorState Validator) (prefix : nat) :
    prefix <= length (acs_scheduled_slots conductor) ->
    length (acs_scheduled_slots conductor) - prefix <=
      acs_conductor_window_size conductor_config -
      acs_conductor_readiness_threshold conductor_config ->
    (forall slot_no,
      In slot_no (firstn prefix (acs_scheduled_slots conductor)) ->
      acs_conductor_member
        slot_no (acs_completed_slots conductor) = true) ->
    acs_conductor_ready conductor_config conductor = true.
  Proof.
    intros Hprefix Hremaining Hcompleted.
    unfold acs_conductor_ready.
    apply Nat.leb_le.
    pose proof
      (acs_conductor_completed_firstn_lower_bound
         (acs_scheduled_slots conductor)
         (acs_completed_slots conductor)
         (prefix:=prefix) Hprefix Hcompleted)
      as Hcompleted_prefix.
    lia.
  Qed.

  Lemma scheduled_prefix_reaches_slot_decompose
      (slot_no : nat) (scheduled : list nat) :
    scheduled_prefix_reaches_slot slot_no scheduled ->
    exists before after,
      scheduled = before ++ slot_no :: after /\
      Forall (fun earlier => earlier < slot_no) before.
  Proof.
    induction scheduled as [|head rest IH];
      intros Hreaches.
    {
      contradiction.
    }
    simpl in Hreaches.
    destruct Hreaches as [Heq | [Hhead_lt Hrest]].
    {
      subst head.
      exists [], rest.
      simpl.
      split.
      {
        reflexivity.
      }
      {
        constructor.
      }
    }
    destruct (IH Hrest) as [before [after [Hscheduled Hbefore]]].
    subst rest.
    exists (head :: before), after.
    simpl.
    split.
    {
      reflexivity.
    }
    {
      constructor; assumption.
    }
  Qed.

  Lemma acs_conductor_completed_prefix_app_lower_bound
      (before after completed : list nat) (slot_no : nat) :
    (forall completed_slot,
      In completed_slot (before ++ [slot_no]) ->
      acs_conductor_member completed_slot completed = true) ->
    S (length before) <=
      acs_conductor_completed_prefix_length
        (before ++ slot_no :: after) completed.
  Proof.
    revert after.
    induction before as [|head rest IH];
      intros after Hcompleted.
    {
      simpl.
      rewrite (Hcompleted slot_no ltac:(simpl; tauto)).
      lia.
    }
    simpl.
    assert
      (Hhead :
        acs_conductor_member head completed = true).
    {
      apply Hcompleted.
      simpl.
      left.
      reflexivity.
    }
    rewrite Hhead.
    assert
      (Hrest :
        S (length rest) <=
          acs_conductor_completed_prefix_length
            (rest ++ slot_no :: after) completed).
    {
      apply IH.
      intros completed_slot Hin.
      apply Hcompleted.
      simpl.
      right.
      exact Hin.
    }
    simpl.
    lia.
  Qed.

  Lemma scheduled_prefix_reaches_later_slot
      (slot_no later : nat) (before after : list nat) :
    List.NoDup (before ++ slot_no :: after) ->
    In later after ->
    scheduled_prefix_reaches_slot
      later (before ++ slot_no :: after) ->
    slot_no < later.
  Proof.
    revert slot_no later after.
    induction before as [|head rest IH];
      intros slot_no later after Hnodup Hin Hreaches.
    {
      simpl in Hreaches.
      destruct Hreaches as [Heq | [Hlt _Hrest]].
      {
        subst later.
        exfalso.
        simpl in Hnodup.
        apply List.NoDup_cons_iff in Hnodup.
        destruct Hnodup as [Hnotin _].
        apply Hnotin.
        exact Hin.
      }
      {
        exact Hlt.
      }
    }
    simpl in Hreaches.
    destruct Hreaches as [Heq | [_Hhead_lt Hrest]].
    {
      subst later.
      exfalso.
      simpl in Hnodup.
      apply List.NoDup_cons_iff in Hnodup.
      destruct Hnodup as [Hnotin _].
      apply Hnotin.
      simpl.
      apply in_or_app.
      right.
      simpl.
      right.
      exact Hin.
    }
    simpl in Hnodup.
    apply List.NoDup_cons_iff in Hnodup.
    destruct Hnodup as [_ Hnodup_tail].
    eapply IH;
      eauto.
  Qed.

  (**
    A completed ordered prefix makes the current window ready.  The argument
    counts only the duplicate-free suffix after [slot_no]: ordering places
    that suffix in the finite interval immediately above [slot_no], so at most
    [tail_budget] scheduled slots remain incomplete.
  *)
  Lemma acs_conductor_ready_from_completed_through_slot
      (conductor : @AcsConductorState Validator)
      (slot_no tail_budget : nat) :
    List.NoDup (acs_scheduled_slots conductor) ->
    scheduled_prefix_reaches_slot
      slot_no (acs_scheduled_slots conductor) ->
    (forall scheduled_slot,
      acs_conductor_member
        scheduled_slot (acs_scheduled_slots conductor) = true ->
      scheduled_prefix_reaches_slot
        scheduled_slot (acs_scheduled_slots conductor)) ->
    (forall scheduled_slot,
      acs_conductor_member
        scheduled_slot (acs_scheduled_slots conductor) = true ->
      scheduled_slot < S slot_no + tail_budget) ->
    (forall completed_slot,
      acs_conductor_member
        completed_slot (acs_scheduled_slots conductor) = true ->
      completed_slot <= slot_no ->
      acs_conductor_member
        completed_slot (acs_completed_slots conductor) = true) ->
    tail_budget <=
      acs_conductor_window_size conductor_config -
      acs_conductor_readiness_threshold conductor_config ->
    acs_conductor_ready conductor_config conductor = true.
  Proof.
    intros Hnodup Hslot_reaches Hall_reaches Hupper Hcompleted Hbudget.
    destruct
      (scheduled_prefix_reaches_slot_decompose
         slot_no (acs_scheduled_slots conductor) Hslot_reaches)
      as [before [after [Hscheduled Hbefore]]].
    assert (Hafter_nodup : List.NoDup after).
    {
      rewrite Hscheduled in Hnodup.
      apply List.NoDup_app_remove_l in Hnodup.
      inversion Hnodup.
      assumption.
    }
    assert
      (Hafter_incl :
        incl after (seq (S slot_no) tail_budget)).
    {
      intros later Hin.
      apply in_seq.
      assert
        (Hlater_member :
          acs_conductor_member
            later (acs_scheduled_slots conductor) = true).
      {
        apply cadence_acs_conductor_member_in_true.
        rewrite Hscheduled.
        apply in_or_app.
        right.
        simpl.
        right.
        exact Hin.
      }
      assert (Hslot_lt : slot_no < later).
      {
        eapply scheduled_prefix_reaches_later_slot.
        {
          rewrite <- Hscheduled.
          exact Hnodup.
        }
        {
          exact Hin.
        }
        {
          rewrite <- Hscheduled.
          exact (Hall_reaches later Hlater_member).
        }
      }
      pose proof (Hupper later Hlater_member) as Hlater_upper.
      lia.
    }
    pose proof
      (List.NoDup_incl_length Hafter_nodup Hafter_incl)
      as Hafter_length.
    rewrite seq_length in Hafter_length.
    assert
      (Hprefix :
        S (length before) <=
          acs_conductor_completed_prefix_length
            (acs_scheduled_slots conductor)
            (acs_completed_slots conductor)).
    {
      rewrite Hscheduled.
      apply acs_conductor_completed_prefix_app_lower_bound.
      intros completed_slot Hin.
      apply Hcompleted.
      {
        apply cadence_acs_conductor_member_in_true.
        rewrite Hscheduled.
        apply in_app_iff in Hin.
        apply in_app_iff.
        destruct Hin as [Hin_before | Hin_slot].
        {
          left.
          exact Hin_before.
        }
        {
          right.
          simpl in Hin_slot |- *.
          destruct Hin_slot as [Heq | Hin_empty].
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
        apply in_app_iff in Hin.
        destruct Hin as [Hin_before | Hin_slot].
        {
          apply Forall_forall with (x:=completed_slot) in Hbefore.
          {
            lia.
          }
          {
            exact Hin_before.
          }
        }
        {
          simpl in Hin_slot.
          destruct Hin_slot as [Heq | Hin_empty].
          {
            lia.
          }
          {
            contradiction.
          }
        }
      }
    }
    unfold acs_conductor_ready.
    apply Nat.leb_le.
    rewrite Hscheduled in Hprefix |- *.
    rewrite app_length.
    simpl.
    lia.
  Qed.

  Lemma acs_conductor_completed_prefix_range_lower_bound
      (first prefix total : nat) (completed : list nat) :
    prefix <= total ->
    (forall slot_no,
      In slot_no (acs_conductor_range_from first prefix) ->
      acs_conductor_member slot_no completed = true) ->
    prefix <=
      acs_conductor_completed_prefix_length
        (acs_conductor_range_from first total) completed.
  Proof.
    revert first total.
    induction prefix as [|prefix IH];
      intros first total Hprefix_le Hcompleted.
    {
      lia.
    }
    destruct total as [|total].
    {
      lia.
    }
    cbn [acs_conductor_range_from].
    cbn [acs_conductor_completed_prefix_length].
    assert
      (Hfirst :
        acs_conductor_member first completed = true).
    {
      apply Hcompleted.
      simpl.
      left.
      reflexivity.
    }
    rewrite Hfirst.
    assert
      (Htail :
        prefix <=
          acs_conductor_completed_prefix_length
            (acs_conductor_range_from (S first) total) completed).
    {
      apply IH.
      {
        lia.
      }
      {
        intros slot_no Hin.
        apply Hcompleted.
        simpl.
        right.
        exact Hin.
      }
    }
    lia.
  Qed.

  Lemma acs_conductor_initial_prefix_ready
      (conductor : @AcsConductorState Validator) :
    acs_conductor_readiness_threshold conductor_config <=
      acs_conductor_window_size conductor_config ->
    acs_scheduled_slots conductor =
      acs_conductor_initial_window_slots conductor_config ->
    (forall slot_no,
      In slot_no
        (acs_conductor_range_from
           1 (acs_conductor_readiness_threshold conductor_config)) ->
      acs_conductor_member
        slot_no (acs_completed_slots conductor) = true) ->
    acs_conductor_ready conductor_config conductor = true.
  Proof.
    intros Hthreshold_le Hscheduled Hcompleted.
    unfold acs_conductor_ready.
    rewrite Hscheduled.
    unfold
      acs_conductor_initial_window_slots,
      acs_conductor_window_slots.
    rewrite acs_conductor_range_from_length.
    apply Nat.leb_le.
    apply Nat.sub_le_mono_l.
    eapply acs_conductor_completed_prefix_range_lower_bound;
      eauto.
  Qed.

  Lemma cadence_completed_slots_event_witnesses
      (tr : list CadenceEventT) (t : GlobalTime)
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
        In ev tr /\ te_time ev <= t).
  Proof.
    induction slots as [|slot_no rest IH].
    {
      intros _.
      exists [].
      split.
      {
        intros slot_no Hin.
        contradiction.
      }
      {
        intros ev Hin.
        contradiction.
      }
    }
    intros Hcompleted.
    destruct
      (Hcompleted slot_no (or_introl eq_refl))
      as [ev [Hin_trace [Htime Hout]]].
    destruct IH as [events [Hevents_witness Hevents_trace]].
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

  Lemma cadence_initial_completion_prefix_proposes_window_two_by_time
      (Hthreshold_positive :
        0 < acs_conductor_readiness_threshold conductor_config)
      (Hthreshold_below_window :
        acs_conductor_readiness_threshold conductor_config <
        acs_conductor_window_size conductor_config)
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (t : GlobalTime) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    node_is_honest v = true ->
    (forall slot_no,
      In slot_no
        (acs_conductor_range_from
           1 (acs_conductor_readiness_threshold conductor_config)) ->
      cadence_slot_completed_by_time tr t v slot_no) ->
    exists first_slot,
      0 < first_slot /\
      cadence_acs_proposed_by_time tr t v 2 first_slot.
  Proof.
    intros Hexec Hhonest Hcompleted.
    set
      (initial_prefix :=
        acs_conductor_range_from
          1 (acs_conductor_readiness_threshold conductor_config)).
    destruct
      (cadence_completed_slots_event_witnesses
         (tr:=tr) (t:=t) (v:=v) initial_prefix
         Hcompleted)
      as [completion_events [Hevent_for_slot Hevents_trace]].
    assert (Hinitial_prefix_nonempty : initial_prefix <> []).
    {
      subst initial_prefix.
      destruct
        (acs_conductor_readiness_threshold conductor_config).
      {
        lia.
      }
      {
        discriminate.
      }
    }
    assert (Hcompletion_events_nonempty : completion_events <> []).
    {
      intros Hevents_empty.
      destruct initial_prefix as [|first rest].
      {
        contradiction.
      }
      destruct
        (Hevent_for_slot first (or_introl eq_refl))
        as [ev [Hin _Hout]].
      rewrite Hevents_empty in Hin.
      contradiction.
    }
    destruct
      (timed_event_list_latest
         (events:=completion_events) Hcompletion_events_nonempty)
      as [latest [Hlatest_in Hlatest_max]].
    destruct (Hevents_trace latest Hlatest_in)
      as [Hlatest_trace Hlatest_time].
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceTimedParamsT
         (@timed_init_network CadenceTimedParamsT) net tr latest
         Hexec Hlatest_trace)
      as (pre & post & net_before & net_after
        & Htr & Hprefix & Hstep & Hsuffix).
    assert
      (Hprefix_execution :
        @initialized_timed_execution
          CadenceTimedParamsT (pre ++ [latest]) net_after).
    {
      unfold initialized_timed_execution.
      eapply cadence_timed_step_star_snoc;
        eauto.
    }
    assert
      (Hprefix_completions :
        forall slot_no,
          In slot_no initial_prefix ->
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
      (Hfirst_in :
        In 1 initial_prefix).
    {
      subst initial_prefix.
      destruct
        (acs_conductor_readiness_threshold conductor_config).
      {
        lia.
      }
      {
        simpl.
        left.
        reflexivity.
      }
    }
    destruct
      (cadence_completed_by_time_final_conductor_member
         Hprefix_execution Hhonest
         (Hprefix_completions 1 Hfirst_in))
      as [st_final [Hstarted [Hstate_final _Hfirst_member]]].
    assert
      (Hall_members :
        forall slot_no,
          In slot_no initial_prefix ->
          acs_conductor_member
            slot_no
            (acs_completed_slots (cls_conductor st_final)) = true).
    {
      intros slot_no Hin_slot.
      destruct
        (cadence_completed_by_time_final_conductor_member
           Hprefix_execution Hhonest
           (Hprefix_completions slot_no Hin_slot))
        as [st_slot [_Hstarted [Hstate_slot Hmember]]].
      rewrite Hstate_final in Hstate_slot.
      inversion Hstate_slot; subst st_slot.
      exact Hmember.
    }
    pose proof
      (cadence_initialized_network_initial_progress
         Hthreshold_positive Hthreshold_below_window
         Hprefix_execution)
      as Hnetwork_progress.
    assert
      (Hprogress :
        acs_conductor_initial_progress_invariant
          (cls_conductor st_final)).
    {
      eapply Hnetwork_progress;
        eauto.
    }
    assert
      (Hproposed :
        acs_conductor_member
          2
          (acs_proposed_windows (cls_conductor st_final)) = true).
    {
      destruct Hprogress as
        [Hcurrent_positive
          [Hscheduled
            [Hready_proposed
              [_Hproposed_ready Hentered_proposed]]]].
      destruct
        (Nat.eq_dec
           (acs_current_window (cls_conductor st_final)) 1)
        as [Hcurrent_one | Hcurrent_not_one].
      {
        apply Hready_proposed.
        {
          exact Hcurrent_one.
        }
        {
          apply acs_conductor_initial_prefix_ready.
          {
            lia.
          }
          {
            apply Hscheduled.
            exact Hcurrent_one.
          }
          {
            intros slot_no Hin_slot.
            apply Hall_members.
            exact Hin_slot.
          }
        }
      }
      {
        apply Hentered_proposed.
        lia.
      }
    }
    assert
      (Hinit_state :
        tn_state (@timed_init_network CadenceTimedParamsT) v =
          CadenceHonestNodeState cadence_initial_local_state).
    {
      replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert CadenceByzantineData
             node_is_honest cadence_byzantine_init v)
        by reflexivity.
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (cadence_timed_step_star_proposed_member_source_for_node
         (net:=@timed_init_network CadenceTimedParamsT)
         (net':=net_after) (tr:=pre ++ [latest])
         v Hprefix_execution Hinit_state Hstate_final 2 Hproposed)
      as [Hinitial_proposed |
          [ev_proposed [first_slot
            [Hpositive [Hin_proposed Hout_proposed]]]]].
    {
      cbn
        [cadence_initial_local_state
         acs_conductor_member]
        in Hinitial_proposed.
      discriminate.
    }
    exists first_slot.
    split.
    {
      exact Hpositive.
    }
    unfold cadence_acs_proposed_by_time.
    exists ev_proposed.
    split.
    {
      rewrite Htr.
      apply in_app_iff in Hin_proposed.
      apply in_app_iff.
      destruct Hin_proposed as [Hin_pre | Hin_latest].
      {
        left.
        exact Hin_pre.
      }
      {
        right.
        simpl in Hin_latest.
        simpl.
        destruct Hin_latest as [Heq | []].
        left.
        exact Heq.
      }
    }
    split.
    {
      pose proof
        (@event_time_in_timed_step_star_bounds
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT)
           net_after (pre ++ [latest]) ev_proposed
           Hprefix_execution Hin_proposed)
        as [_ Hproposed_end].
      destruct (timed_step_time Hstep) as [_ Hlatest_end].
      rewrite <- Hlatest_end in Hproposed_end.
      exact (Nat.le_trans _ _ _ Hproposed_end Hlatest_time).
    }
    {
      exact Hout_proposed.
    }
  Qed.

  Lemma cadence_initial_completion_prefix_all_honest_propose_by_time
      (Hthreshold_positive :
        0 < acs_conductor_readiness_threshold conductor_config)
      (Hthreshold_below_window :
        acs_conductor_readiness_threshold conductor_config <
        acs_conductor_window_size conductor_config)
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (t : GlobalTime) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    (forall v slot_no,
      node_is_honest v = true ->
      In slot_no
        (acs_conductor_range_from
           1 (acs_conductor_readiness_threshold conductor_config)) ->
      cadence_slot_completed_by_time tr t v slot_no) ->
    cadence_acs_all_honest_proposed_by_time tr t 2.
  Proof.
    intros Hexec Hcompleted v Hhonest.
    unfold cadence_honest_node in Hhonest.
    unfold cadence_acs_valid_proposal_by_time.
    destruct
      (cadence_initial_completion_prefix_proposes_window_two_by_time
         Hthreshold_positive Hthreshold_below_window
         Hexec Hhonest
         (fun slot_no Hin_slot =>
            Hcompleted v slot_no Hhonest Hin_slot))
      as [first_slot [Hpositive Hproposed]].
    exists first_slot.
    split; assumption.
  Qed.

  Lemma acs_conductor_ready_window_two_decision_enters_or_has_entered
      (now : LocalTime) (pairs : list (Validator * nat))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    1 <= acs_current_window conductor ->
    (acs_current_window conductor = 1 ->
     acs_conductor_ready conductor_config conductor = true) ->
    acs_conductor_handle_input
      conductor_config (AcsCInputAcsDecided 2 pairs now) conductor =
      (outputs, conductor') ->
    2 <= acs_current_window conductor'.
  Proof using Type.
    intros Hpositive Hready_if_initial Hhandle.
    cbn [acs_conductor_handle_input] in Hhandle.
    unfold acs_conductor_after_decision in Hhandle.
    unfold acs_conductor_maybe_enter_decided_window in Hhandle.
    case_bool_decide as Hnext.
    {
      assert (Hcurrent : acs_current_window conductor = 1).
      {
        simpl in Hnext.
        lia.
      }
      pose proof (Hready_if_initial Hcurrent) as Hready.
      change
        (acs_conductor_ready conductor_config conductor)
        with
        (acs_conductor_ready
           conductor_config
           {|
             acs_current_window := acs_current_window conductor;
             acs_scheduled_slots := acs_scheduled_slots conductor;
             acs_completed_slots := acs_completed_slots conductor;
             acs_last_slots := acs_last_slots conductor;
             acs_proposed_windows := acs_proposed_windows conductor;
             acs_pending_decisions :=
               (2, pairs) :: acs_pending_decisions conductor;
           |})
        in Hready.
      rewrite Hready in Hhandle.
      cbn [acs_conductor_enter_window] in Hhandle.
      inversion Hhandle; subst conductor'; clear Hhandle.
      simpl.
      lia.
    }
    {
      inversion Hhandle; subst conductor'; clear Hhandle.
      simpl in Hnext |- *.
      assert (acs_current_window conductor <> 1).
      {
        intros Hone.
        apply Hnext.
        lia.
      }
      lia.
    }
  Qed.

  Lemma cadence_honest_acs_decision_handler_routes_schedule
      (now : LocalTime) (me : Validator)
      (window : nat) (pairs : list (Validator * nat))
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (s : SlotT) (deadline : LocalTime) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timers) ->
    In (COutputAcs (CAcsOutputDecided window pairs)) outputs ->
    acs_conductor_handle_input
      conductor_config
      (AcsCInputAcsDecided window pairs now)
      (cls_conductor st) =
      (conductor_outputs, cls_conductor st') ->
    In (AcsCOutputScheduleOpen s deadline) conductor_outputs ->
    In
      (COutputConductor (AcsCOutputScheduleOpen s deadline))
      outputs.
  Proof.
    intros Hhandler Hdecision Hconductor Hschedule.
    cbn [cadence_honest_timer_handler] in Hhandler.
    destruct
      (cadence_acs_handle_decide_timer
         validators window (cls_acs st))
      as [acs_outputs acs'] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timers0] eqn:Hfinish.
    inversion Hhandler; subst outputs0 st0 timers0; clear Hhandler.
    assert
      (Hsource :
        In (CAcsOutputDecided window pairs) acs_outputs).
    {
      eapply cadence_finish_acs_step_acs_output_source;
        eauto.
    }
    assert
      (Hsingle :
        acs_outputs = [CAcsOutputDecided window pairs]).
    {
      eapply cadence_acs_handle_decide_timer_outputs_singleton;
        eauto.
    }
    subst acs_outputs.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (cadence_feed_acs_decisions
         conductor_config now [CAcsOutputDecided window pairs]
         (cls_conductor st))
      as [[decision_outputs conductor'] decision_timers]
      eqn:Hfeed.
    inversion Hfinish;
      subst outputs st' timers;
      clear Hfinish.
    cbn [cadence_feed_acs_decisions] in Hfeed.
    rewrite Hconductor in Hfeed.
    destruct
      (@cadence_route_conductor_schedule_outputs
         Validator Payload Root Sig conductor_outputs)
      as [scheduled_outputs scheduled_timers] eqn:Hrouted.
    simpl in Hfeed.
    inversion Hfeed;
      subst decision_outputs decision_timers;
      clear Hfeed.
    simpl.
    right.
    pose proof
      (@cadence_route_conductor_schedule_outputs_contains
         Validator Payload Root Sig
         conductor_outputs
         (AcsCOutputScheduleOpen s deadline)
         Hschedule)
      as Hin_scheduled.
    rewrite Hrouted in Hin_scheduled.
    simpl in Hin_scheduled |- *.
    rewrite app_nil_r.
    exact Hin_scheduled.
  Qed.

  Lemma cadence_honest_acs_decision_handler_no_chorus_output
      (now : LocalTime) (me : Validator)
      (window : nat)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (out : McpOutputT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) st =
      (outputs, st', sent, timers) ->
    ~ In (COutputChorus out) outputs.
  Proof.
    cbn [cadence_honest_timer_handler].
    destruct
      (cadence_acs_handle_decide_timer
         validators window (cls_acs st))
      as [acs_outputs acs'].
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus st) (cls_conductor st) acs')
      as [[outputs0 st0] timers0] eqn:Hfinish.
    intros Hhandler.
    inversion Hhandler; subst outputs0 st0 timers0; clear Hhandler.
    eapply cadence_finish_acs_step_no_chorus.
    exact Hfinish.
  Qed.

  Lemma cadence_timed_step_honest_acs_decision_no_chorus_output
      (net net' : CadenceNetworkT)
      (ev : CadenceEventT)
      (v : Validator)
      (st : CadenceLocalStateT)
      (window : nat)
      (pairs : list (Validator * nat))
      (out : McpOutputT) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadenceTimedParamsT
      v
      (@COutputAcs Validator Payload Root Sig
         (CAcsOutputDecided window pairs))
      ev ->
    ~ @event_outputs CadenceTimedParamsT
        v (@COutputChorus Validator Payload Root Sig out) ev.
  Proof.
    intros Hstep Hstate Hdecision Hchorus.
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
        exact Hdecision.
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
    simpl in Hchorus.
    destruct Hchorus as [_ Hchorus].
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
         valid_mvba_input try_fallback_metablock
         conductor_config acs_decision_delay
         (@local_time CadenceTimedParamsT
            (st_owner scheduled) event_time)
         (st_owner scheduled) (CTimerAcsDecide window) st)
      as [[[honest_outputs honest_state] honest_sent] honest_timers]
      eqn:Hhonest.
    simpl in Hhandler.
    injection Hhandler as Houtputs _ _ _.
    subst step_outputs.
    eapply cadence_honest_acs_decision_handler_no_chorus_output.
    {
      exact Hhonest.
    }
    {
      exact Hchorus.
    }
  Qed.

  (**
    The local proposal frontier needed by the generic Conductor window
    induction.

    A validator can propose only to the ACS instance immediately following its
    current window.  Consequently every recorded proposal is at most one
    window ahead.  While the validator remains in a window, a recorded proposal
    to the immediately following window witnesses that the readiness guard has
    fired; completion events can only preserve that readiness.  Scheduled slots
    remain duplicate-free because the executable scheduler inserts through
    [acs_conductor_add_slot].
  *)
  Lemma acs_conductor_add_slot_nodup
      (slot_no : nat) (slots : list nat) :
    List.NoDup slots ->
    List.NoDup (acs_conductor_add_slot slot_no slots).
  Proof.
    intros Hnodup.
    unfold acs_conductor_add_slot.
    destruct (acs_conductor_member slot_no slots) eqn:Hmember.
    {
      exact Hnodup.
    }
    apply List.NoDup_app.
    {
      exact Hnodup.
    }
    {
      constructor.
      {
        intros Hin.
        contradiction.
      }
      {
        constructor.
      }
    }
    {
      intros other Hin_slots Hin_singleton.
      simpl in Hin_singleton.
      destruct Hin_singleton as [Heq | Hin_empty].
      {
        subst other.
        apply cadence_acs_conductor_member_in_true in Hin_slots.
        rewrite Hin_slots in Hmember.
        discriminate.
      }
      {
        contradiction.
      }
    }
  Qed.

  Lemma acs_conductor_add_slots_nodup
      (new_slots slots : list nat) :
    List.NoDup slots ->
    List.NoDup (acs_conductor_add_slots new_slots slots).
  Proof.
    revert slots.
    induction new_slots as [|slot_no rest IH];
      intros slots Hnodup.
    {
      exact Hnodup.
    }
    simpl.
    apply IH.
    apply acs_conductor_add_slot_nodup.
    exact Hnodup.
  Qed.

  Lemma acs_conductor_range_from_nodup
      (first count : nat) :
    List.NoDup (acs_conductor_range_from first count).
  Proof.
    revert first.
    induction count as [|count IH]; intros first.
    {
      constructor.
    }
    simpl.
    constructor.
    {
      intros Hin.
      pose proof
        (acs_conductor_range_from_in_bounds
           (S first) count first Hin)
        as [Hlower _Hupper].
      lia.
    }
    {
      apply IH.
    }
  Qed.

  Definition acs_conductor_proposal_frontier_invariant
      (conductor : @AcsConductorState Validator) : Prop :=
    (forall window,
      acs_conductor_member
        window (acs_proposed_windows conductor) = true ->
      window <= S (acs_current_window conductor)) /\
    (acs_conductor_member
       (S (acs_current_window conductor))
       (acs_proposed_windows conductor) = true ->
     acs_conductor_ready conductor_config conductor = true) /\
    List.NoDup (acs_scheduled_slots conductor).

  Lemma acs_conductor_maybe_propose_proposal_frontier
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_proposal_frontier_invariant conductor ->
    acs_conductor_maybe_propose conductor_config now conductor =
      (outputs, conductor') ->
    acs_conductor_proposal_frontier_invariant conductor'.
  Proof.
    intros [Hfrontier [Hnext_ready Hscheduled_nodup]] Hpropose.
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
      destruct Hguard as [Hready _Hnot_proposed].
      inversion Hpropose; subst outputs conductor'; clear Hpropose.
      split.
      {
        intros window Hmember.
        simpl in Hmember |- *.
        destruct
          (acs_conductor_member_add_slot_inv
             window (S (acs_current_window conductor))
             (acs_proposed_windows conductor) Hmember)
          as [Hold | Heq].
        {
          exact (Hfrontier window Hold).
        }
        {
          subst window.
          lia.
        }
      }
      split.
      {
        intros _Hmember.
        exact Hready.
      }
      {
        exact Hscheduled_nodup.
      }
    }
    {
      inversion Hpropose; subst outputs conductor'; clear Hpropose.
      repeat split; assumption.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_decided_proposal_frontier
      (now window : nat) (pairs : list (Validator * nat))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_proposal_frontier_invariant conductor ->
    acs_conductor_maybe_enter_decided_window
      conductor_config now window pairs conductor =
      (outputs, conductor') ->
    acs_conductor_proposal_frontier_invariant conductor'.
  Proof.
    intros [Hfrontier [Hnext_ready Hscheduled_nodup]] Henter.
    unfold acs_conductor_maybe_enter_decided_window in Henter.
    destruct
      (bool_decide (window = S (acs_current_window conductor)) &&
       acs_conductor_ready conductor_config conductor)
      eqn:Hguard.
    {
      apply Bool.andb_true_iff in Hguard.
      destruct Hguard as [Hwindow _Hready].
      apply bool_decide_eq_true_1 in Hwindow.
      subst window.
      unfold acs_conductor_enter_window in Henter.
      inversion Henter; subst outputs conductor'; clear Henter.
      split.
      {
        intros proposed_window Hmember.
        simpl in Hmember |- *.
        eapply Nat.le_trans.
        {
          exact (Hfrontier proposed_window Hmember).
        }
        {
          lia.
        }
      }
      split.
      {
        intros Hmember.
        simpl in Hmember.
        exfalso.
        pose proof
          (Hfrontier
             (S (S (acs_current_window conductor))) Hmember)
          as Hbound.
        lia.
      }
      {
        simpl.
        apply acs_conductor_add_slots_nodup.
        exact Hscheduled_nodup.
      }
    }
    {
      inversion Henter; subst outputs conductor'; clear Henter.
      repeat split; assumption.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_pending_proposal_frontier
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_proposal_frontier_invariant conductor ->
    acs_conductor_maybe_enter_pending conductor_config now conductor =
      (outputs, conductor') ->
    acs_conductor_proposal_frontier_invariant conductor'.
  Proof.
    intros Hinvariant Henter.
    unfold acs_conductor_maybe_enter_pending in Henter.
    destruct
      (acs_conductor_lookup_decision
         (S (acs_current_window conductor))
         (acs_pending_decisions conductor))
      as [pairs |] eqn:_Hlookup.
    {
      eapply acs_conductor_maybe_enter_decided_proposal_frontier;
        eauto.
    }
    {
      inversion Henter; subst outputs conductor'; clear Henter.
      exact Hinvariant.
    }
  Qed.

  Lemma acs_conductor_after_completion_proposal_frontier
      (completed_slot : nat) (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_proposal_frontier_invariant conductor ->
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (outputs, conductor') ->
    acs_conductor_proposal_frontier_invariant conductor'.
  Proof.
    intros [Hfrontier [Hnext_ready Hscheduled_nodup]] Hcompletion.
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
    assert
      (Hmarked :
        acs_conductor_proposal_frontier_invariant marked).
    {
      subst marked.
      split.
      {
        intros window Hmember.
        change
          (acs_conductor_member
             window (acs_proposed_windows conductor) = true)
          in Hmember.
        change (window <= S (acs_current_window conductor)).
        exact (Hfrontier window Hmember).
      }
      split.
      {
        intros Hmember.
        change
          (acs_conductor_member
             (S (acs_current_window conductor))
             (acs_proposed_windows conductor) = true)
          in Hmember.
        eapply acs_conductor_ready_completed_superset
          with (conductor := conductor).
        {
          reflexivity.
        }
        {
          intros slot_no Hold.
          apply acs_conductor_member_add_slot_preserve.
          exact Hold.
        }
        {
          exact (Hnext_ready Hmember).
        }
      }
      {
        exact Hscheduled_nodup.
      }
    }
    pose proof
      (acs_conductor_maybe_propose_proposal_frontier
         now (conductor:=marked) (conductor':=proposed)
         (outputs:=proposal_outputs) Hmarked Hpropose)
      as Hproposed.
    eapply acs_conductor_maybe_enter_pending_proposal_frontier;
      eauto.
  Qed.

  Lemma acs_conductor_after_decision_proposal_frontier
      (decision_window : nat) (pairs : list (Validator * nat))
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_proposal_frontier_invariant conductor ->
    acs_conductor_after_decision
      conductor_config decision_window pairs now conductor =
      (outputs, conductor') ->
    acs_conductor_proposal_frontier_invariant conductor'.
  Proof.
    intros Hinvariant Hdecision.
    unfold acs_conductor_after_decision in Hdecision.
    set
      (recorded :=
        {|
          acs_current_window := acs_current_window conductor;
          acs_scheduled_slots := acs_scheduled_slots conductor;
          acs_completed_slots := acs_completed_slots conductor;
          acs_last_slots := acs_last_slots conductor;
          acs_proposed_windows := acs_proposed_windows conductor;
          acs_pending_decisions :=
            (decision_window, pairs) ::
              acs_pending_decisions conductor;
        |})
      in *.
    assert
      (Hrecorded :
        acs_conductor_proposal_frontier_invariant recorded).
    {
      subst recorded.
      exact Hinvariant.
    }
    eapply acs_conductor_maybe_enter_decided_proposal_frontier;
      eauto.
  Qed.

  Lemma cadence_feed_acs_decisions_proposal_frontier
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list CadenceOutputT)
      (timers : list (timer_command CadenceTimerT)) :
    acs_conductor_proposal_frontier_invariant conductor ->
    cadence_feed_acs_decisions
      conductor_config now acs_outputs conductor =
      (outputs, conductor', timers) ->
    acs_conductor_proposal_frontier_invariant conductor'.
  Proof.
    revert conductor conductor' outputs timers.
    induction acs_outputs as [|acs_output rest IH];
      intros conductor conductor' outputs timers Hinvariant Hfeed.
    {
      simpl in Hfeed.
      inversion Hfeed; subst.
      exact Hinvariant.
    }
    {
      destruct acs_output as [window pairs].
      simpl in Hfeed.
      destruct
        (acs_conductor_after_decision
           conductor_config window pairs now conductor)
        as [conductor_outputs conductor1] eqn:Hdecision.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig conductor_outputs)
        as [scheduled_outputs scheduled_timers].
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig
           conductor_config now rest conductor1)
        as [[rest_outputs conductor2] rest_timers] eqn:Hrest.
      inversion Hfeed; subst conductor' outputs timers; clear Hfeed.
      eapply IH.
      {
        eapply acs_conductor_after_decision_proposal_frontier;
          eauto.
      }
      {
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_proposal_frontier
      (me : Validator) (now : LocalTime)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    acs_conductor_proposal_frontier_invariant conductor ->
    acs_conductor_proposal_frontier_invariant
      (cr_conductor
         (@cadence_route_conductor_outputs
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay me now
            conductor_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction conductor_outputs as [|output rest IH];
      intros conductor acs Hinvariant.
    {
      exact Hinvariant.
    }
    {
      destruct output as
        [scheduled_slot scheduled_not_before
        | proposed_window proposed_first_slot].
      {
        simpl.
        apply IH.
        exact Hinvariant.
      }
      {
        cbn [cadence_route_conductor_outputs cr_conductor].
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_first_slot) acs)
          as [[acs_outputs acs'] acs_sent].
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers]
          eqn:Hdecisions.
        apply IH.
        eapply cadence_feed_acs_decisions_proposal_frontier;
          eauto.
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_proposal_frontier
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    acs_conductor_proposal_frontier_invariant conductor ->
    acs_conductor_proposal_frontier_invariant
      (cr_conductor
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay me now
            mcp_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Hinvariant.
    {
      exact Hinvariant.
    }
    {
      destruct mcp_output as
        [finalized_vector
        | current_log
        | speculative_vector
        | opened_slot
        | completed_slot
        | mvba_slot mvba_block];
        cbn [cadence_feed_chorus_completions];
        try (apply IH; exact Hinvariant).
      destruct
        (acs_conductor_after_completion
           conductor_config completed_slot now conductor)
        as [conductor_outputs conductor1] eqn:Hcompletion.
      cbn [acs_conductor_handle_input].
      rewrite Hcompletion.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           conductor_outputs conductor1 acs)
        as routed eqn:Hrouted.
      apply IH.
      rewrite Hrouted.
      apply cadence_route_conductor_outputs_proposal_frontier.
      eapply acs_conductor_after_completion_proposal_frontier;
        eauto.
    }
  Qed.

  Lemma cadence_finish_chorus_step_proposal_frontier
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    acs_conductor_proposal_frontier_invariant conductor ->
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    acs_conductor_proposal_frontier_invariant (cls_conductor st').
  Proof.
    intros Hinvariant Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    simpl.
    change
      (acs_conductor_proposal_frontier_invariant
         (cr_conductor
            {|
              cr_outputs := routed_outputs;
              cr_conductor := routed_conductor;
              cr_acs := routed_acs;
              cr_sent := routed_sent;
              cr_timer_commands := routed_timers;
            |})).
    rewrite Hrouted.
    apply cadence_feed_chorus_completions_proposal_frontier.
    exact Hinvariant.
  Qed.

  Lemma cadence_finish_acs_step_proposal_frontier
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    acs_conductor_proposal_frontier_invariant conductor ->
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    acs_conductor_proposal_frontier_invariant (cls_conductor st').
  Proof.
    intros Hinvariant Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers]
      eqn:Hdecisions.
    inversion Hfinish; subst outputs st' timers; clear Hfinish.
    simpl.
    eapply cadence_feed_acs_decisions_proposal_frontier;
      eauto.
  Qed.

  Lemma cadence_honest_net_handler_proposal_frontier
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    acs_conductor_proposal_frontier_invariant (cls_conductor st) ->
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
      now me src msg st = (outputs, st', sent) ->
    acs_conductor_proposal_frontier_invariant (cls_conductor st').
  Proof.
    intros Hinvariant Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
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
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_frontier;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_proposal_frontier;
        eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_proposal_frontier
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    acs_conductor_proposal_frontier_invariant (cls_conductor st) ->
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    acs_conductor_proposal_frontier_invariant (cls_conductor st').
  Proof.
    intros Hinvariant Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst; clear Hhandler.
      exact Hinvariant.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_frontier;
        eauto.
    }
  Qed.

  Lemma cadence_honest_timer_handler_proposal_frontier
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    acs_conductor_proposal_frontier_invariant (cls_conductor st) ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    acs_conductor_proposal_frontier_invariant (cls_conductor st').
  Proof.
    intros Hinvariant Hhandler.
    destruct tm as [chorus_timer | s | decision_window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_frontier;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_frontier;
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
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_acs_step_proposal_frontier;
        eauto.
    }
  Qed.

  Lemma cadence_honest_startup_handler_proposal_frontier
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    acs_conductor_proposal_frontier_invariant (cls_conductor st').
  Proof.
    intros Hhandler.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor_start] eqn:Hstartup.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor_start (cls_acs st))
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
    simpl.
    change
      (acs_conductor_proposal_frontier_invariant
         (cr_conductor
            {|
              cr_outputs := routed_outputs;
              cr_conductor := routed_conductor;
              cr_acs := routed_acs;
              cr_sent := routed_sent;
              cr_timer_commands := routed_timers;
            |})).
    rewrite Hrouted.
    apply cadence_route_conductor_outputs_proposal_frontier.
    unfold acs_conductor_startup in Hstartup.
    inversion Hstartup; subst conductor_outputs conductor_start;
      clear Hstartup.
    split.
    {
      intros window Hmember.
      simpl in Hmember.
      discriminate.
    }
    split.
    {
      intros Hmember.
      simpl in Hmember.
      discriminate.
    }
    {
      unfold acs_conductor_initial_window_slots,
        acs_conductor_window_slots.
      apply acs_conductor_range_from_nodup.
    }
  Qed.

  Definition cadence_network_proposal_frontier
      (net : CadenceNetworkT) : Prop :=
    forall v st,
      @cadence_honest_node Validator node_is_honest v ->
      In v (tn_started net) ->
      tn_state net v = CadenceHonestNodeState st ->
      acs_conductor_proposal_frontier_invariant (cls_conductor st).

  Lemma cadence_timed_step_network_proposal_frontier
      (net net' : CadenceNetworkT) (ev : CadenceEventT) :
    cadence_network_proposal_frontier net ->
    @timed_step CadenceTimedParamsT net net' ev ->
    cadence_network_proposal_frontier net'.
  Proof.
    intros Hhistory Hstep.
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
      intros v st Hhonest Hstarted Hstate.
    {
      change (In v net_started) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT
           net_state (tp_dst p) d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state (tp_dst p)) as [st_before | byz_before]
          eqn:Hstate_before.
        {
          simpl in Hhandler.
          destruct
            (@cadence_honest_net_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _ _ _ _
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
               (local_time (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st_before)
            as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_net_handler_proposal_frontier.
          {
            eapply Hhistory; eauto.
          }
          {
            exact Hhonest_handler.
          }
        }
        {
          simpl in Hhandler.
          destruct
            (cadence_byzantine_net_handler
               (local_time (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) byz_before)
            as [[outputs_b byz_after] sent_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
      }
    }
    {
      change (In v net_started) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT net_state h d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state h) as [st_before | byz_before]
          eqn:Hstate_before.
        {
          simpl in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators decrypt_share recover_proposals fast_certificate_shares
               sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate
               conductor_config acs_decision_delay
               h inp st_before)
            as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_input_handler_proposal_frontier.
          {
            eapply Hhistory; eauto.
          }
          {
            exact Hhonest_handler.
          }
        }
        {
          simpl in Hhandler.
          destruct (cadence_byzantine_input_handler h inp byz_before)
            as [[outputs_b byz_after] sent_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
      }
    }
    {
      change (In v net_started) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT net_state h d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state h) as [st_before | byz_before]
          eqn:Hstate_before.
        {
          simpl in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators decrypt_share recover_proposals fast_certificate_shares
               sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate
               conductor_config acs_decision_delay
               h inp st_before)
            as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_input_handler_proposal_frontier.
          {
            eapply Hhistory; eauto.
          }
          {
            exact Hhonest_handler.
          }
        }
        {
          simpl in Hhandler.
          destruct (cadence_byzantine_input_handler h inp byz_before)
            as [[outputs_b byz_after] sent_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
      }
    }
    {
      change (In v (h :: net_started)) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT net_state h d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state h) as [st_before | byz_before]
          eqn:Hstate_before.
        {
          simpl in Hhandler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_startup_handler_proposal_frontier;
            eauto.
        }
        {
          simpl in Hhandler.
          destruct (cadence_byzantine_startup_handler h byz_before)
            as [[[outputs_b byz_after] sent_b] timers_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
        simpl in Hstarted.
        destruct Hstarted as [Heq | Hstarted].
        {
          symmetry in Heq.
          contradiction.
        }
        {
          exact Hstarted.
        }
      }
    }
    {
      change (In v net_started) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT
           net_state (st_owner scheduled) d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state (st_owner scheduled))
          as [st_before | byz_before] eqn:Hstate_before.
        {
          simpl in Hhandler.
          destruct
            (@cadence_honest_timer_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _
               validators network_delta phase_gap clock_epsilon
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
               sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot sign_commit_entries
               valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
               valid_mvba_input try_fallback_metablock
               conductor_config acs_decision_delay
               (local_time (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) st_before)
            as [[[outputs_h st_after] sent_h] timers_h]
            eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_timer_handler_proposal_frontier.
          {
            eapply Hhistory; eauto.
          }
          {
            exact Hhonest_handler.
          }
        }
        {
          simpl in Hhandler.
          destruct
            (cadence_byzantine_timer_handler
               (local_time (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) byz_before)
            as [[[outputs_b byz_after] sent_b] timers_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
      }
    }
    {
      change (In v net_started) in Hstarted.
      change (net_state v = CadenceHonestNodeState st) in Hstate.
      eapply Hhistory; eauto.
    }
    {
      change (In v net_started) in Hstarted.
      change (net_state v = CadenceHonestNodeState st) in Hstate.
      eapply Hhistory; eauto.
    }
  Qed.

  Lemma cadence_timed_step_star_network_proposal_frontier
      (net net' : CadenceNetworkT) (tr : list CadenceEventT) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    cadence_network_proposal_frontier net ->
    cadence_network_proposal_frontier net'.
  Proof.
    intros Hstar.
    induction Hstar as
      [net0
      | net1 net2 net3 ev rest Hstep Hstar IH ];
      intros Hhistory.
    {
      exact Hhistory.
    }
    {
      apply IH.
      eapply cadence_timed_step_network_proposal_frontier;
        eauto.
    }
  Qed.

  Lemma cadence_initialized_network_proposal_frontier
      (tr : list CadenceEventT) (net : CadenceNetworkT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    cadence_network_proposal_frontier net.
  Proof.
    intros Hexec.
    eapply cadence_timed_step_star_network_proposal_frontier;
      eauto.
    unfold cadence_network_proposal_frontier.
    intros v st _Hhonest Hstarted _Hstate.
    unfold timed_init_network in Hstarted.
    simpl in Hstarted.
    contradiction.
  Qed.

  (**
    Conductor never removes buffered ACS decisions.  It may prepend a newer
    decision for the same or another window, but every concrete list entry
    already present remains present.  This state invariant is what lets the
    liveness proof handle a one-shot ACS callback that arrives before Chorus
    has completed enough slots to make Conductor ready.
  *)
  Definition cadence_pending_entries_preserved
      (before after : @AcsConductorState Validator) : Prop :=
    forall entry,
      In entry (acs_pending_decisions before) ->
      In entry (acs_pending_decisions after).

  Lemma acs_conductor_after_completion_pending_entries_preserved
      (completed_slot : nat) (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (outputs, conductor') ->
    cadence_pending_entries_preserved conductor conductor'.
  Proof.
    intros Hcompletion entry Hin.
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
    fold marked in Hcompletion.
    rewrite Hpropose, Henter in Hcompletion.
    inversion Hcompletion; subst outputs conductor'; clear Hcompletion.
    pose proof
      (@acs_conductor_maybe_propose_pending
         Validator conductor_config now marked
         proposal_outputs proposed Hpropose)
      as Hproposal_pending.
    pose proof
      (@acs_conductor_maybe_enter_pending_pending
         Validator conductor_config now proposed
         entry_outputs entered Henter)
      as Hentry_pending.
    rewrite Hentry_pending, Hproposal_pending.
    exact Hin.
  Qed.

  Lemma acs_conductor_after_decision_pending_entries_preserved
      (window : nat) (pairs : list (Validator * nat))
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_after_decision
      conductor_config window pairs now conductor =
      (outputs, conductor') ->
    cadence_pending_entries_preserved conductor conductor'.
  Proof.
    intros Hdecision entry Hin.
    unfold acs_conductor_after_decision in Hdecision.
    set
      (recorded :=
        {|
          acs_current_window := acs_current_window conductor;
          acs_scheduled_slots := acs_scheduled_slots conductor;
          acs_completed_slots := acs_completed_slots conductor;
          acs_last_slots := acs_last_slots conductor;
          acs_proposed_windows := acs_proposed_windows conductor;
          acs_pending_decisions :=
            (window, pairs) :: acs_pending_decisions conductor;
        |}).
    pose proof
      (@acs_conductor_maybe_enter_decided_window_pending
         Validator conductor_config now window pairs recorded
         outputs conductor' Hdecision)
      as Hpending.
    rewrite Hpending.
    subst recorded.
    simpl.
    right.
    exact Hin.
  Qed.

  Lemma acs_conductor_after_decision_records_pending_entry
      (window : nat) (pairs : list (Validator * nat))
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_after_decision
      conductor_config window pairs now conductor =
      (outputs, conductor') ->
    In (window, pairs) (acs_pending_decisions conductor').
  Proof.
    intros Hdecision.
    unfold acs_conductor_after_decision in Hdecision.
    set
      (recorded :=
        {|
          acs_current_window := acs_current_window conductor;
          acs_scheduled_slots := acs_scheduled_slots conductor;
          acs_completed_slots := acs_completed_slots conductor;
          acs_last_slots := acs_last_slots conductor;
          acs_proposed_windows := acs_proposed_windows conductor;
          acs_pending_decisions :=
            (window, pairs) :: acs_pending_decisions conductor;
        |}).
    pose proof
      (@acs_conductor_maybe_enter_decided_window_pending
         Validator conductor_config now window pairs recorded
         outputs conductor' Hdecision)
      as Hpending.
    rewrite Hpending.
    subst recorded.
    simpl.
    left.
    reflexivity.
  Qed.

  Lemma cadence_feed_acs_decisions_pending_entries_preserved
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT)) :
    @cadence_feed_acs_decisions
      Validator Payload Root Sig
      conductor_config now acs_outputs conductor =
      (outputs, conductor', timer_commands) ->
    cadence_pending_entries_preserved conductor conductor'.
  Proof.
    revert conductor conductor' outputs timer_commands.
    induction acs_outputs as [|acs_output rest IH];
      intros conductor conductor' outputs timer_commands Hfeed.
    {
      simpl in Hfeed.
      inversion Hfeed; subst.
      intros entry Hin.
      exact Hin.
    }
    destruct acs_output as [window pairs].
    simpl in Hfeed.
    destruct
      (acs_conductor_after_decision
         conductor_config window pairs now conductor)
      as [conductor_outputs conductor_after] eqn:Hdecision.
    destruct
      (@cadence_route_conductor_schedule_outputs
         Validator Payload Root Sig conductor_outputs)
      as [scheduled_outputs scheduled_timers].
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now rest conductor_after)
      as [[rest_outputs conductor_final] rest_timers]
      eqn:Hrest.
    inversion Hfeed; subst conductor' outputs timer_commands; clear Hfeed.
    intros entry Hin.
    eapply (IH conductor_after conductor_final rest_outputs rest_timers).
    {
      exact Hrest.
    }
    {
      eapply acs_conductor_after_decision_pending_entries_preserved.
      {
        exact Hdecision.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_pending_entries_preserved
      (me : Validator) (now : LocalTime)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    cadence_pending_entries_preserved
      conductor
      (cr_conductor
         (@cadence_route_conductor_outputs
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay
            me now conductor_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction conductor_outputs as [|output rest IH];
      intros conductor acs entry Hin.
    {
      exact Hin.
    }
    destruct output as
      [scheduled_slot scheduled_not_before
      | proposed_window proposed_first_slot].
    {
      simpl.
      apply IH.
      exact Hin.
    }
    cbn [cadence_route_conductor_outputs cr_conductor].
    destruct
      (cadence_acs_handle_input
         validators me
         (CAcsInputPropose proposed_window proposed_first_slot) acs)
      as [[acs_outputs acs'] acs_sent].
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers]
      eqn:Hdecisions.
    apply IH.
    eapply cadence_feed_acs_decisions_pending_entries_preserved.
    {
      exact Hdecisions.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_feed_chorus_completions_pending_entries_preserved
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    cadence_pending_entries_preserved
      conductor
      (cr_conductor
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay
            me now mcp_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|output rest IH];
      intros conductor acs entry Hin.
    {
      exact Hin.
    }
    destruct output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions cr_conductor].
    all: try solve [apply IH; exact Hin].
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    cbn [acs_conductor_handle_input].
    rewrite Hcompletion.
    cbn [cr_conductor].
    apply IH.
    eapply cadence_route_conductor_outputs_pending_entries_preserved.
    eapply acs_conductor_after_completion_pending_entries_preserved.
    {
      exact Hcompletion.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_finish_chorus_step_pending_entries_preserved
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timer_commands) ->
    cadence_pending_entries_preserved
      conductor (cls_conductor st').
  Proof.
    intros Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timer_commands; clear Hfinish.
    simpl.
    pose proof
      (cadence_feed_chorus_completions_pending_entries_preserved
         me now mcp_outputs conductor acs)
      as Hpreserved.
    rewrite <- Hrouted in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma cadence_finish_acs_step_pending_entries_preserved
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timer_commands : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timer_commands) ->
    cadence_pending_entries_preserved
      conductor (cls_conductor st').
  Proof.
    intros Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers]
      eqn:Hfeed.
    inversion Hfinish; subst outputs st' timer_commands; clear Hfinish.
    simpl.
    eapply cadence_feed_acs_decisions_pending_entries_preserved.
    exact Hfeed.
  Qed.

  Definition cadence_local_pending_entries_preserved
      (before after : CadenceLocalStateT) : Prop :=
    cadence_pending_entries_preserved
      (cls_conductor before) (cls_conductor after).

  Lemma cadence_honest_net_handler_pending_entries_preserved
      (now : LocalTime) (me src : Validator)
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
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_local_pending_entries_preserved st st'.
  Proof.
    intros Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler,
        cadence_honest_net_handler_full in Hhandler.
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
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_finish_chorus_step_pending_entries_preserved.
      exact Hfinish.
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
        as [[cadence_outputs cadence_state] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_finish_acs_step_pending_entries_preserved.
      exact Hfinish.
    }
  Qed.

  Lemma cadence_honest_input_handler_pending_entries_preserved
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st = (outputs, st', sent) ->
    cadence_local_pending_entries_preserved st st'.
  Proof.
    intros Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      intros entry Hin.
      exact Hin.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_finish_chorus_step_pending_entries_preserved.
      exact Hfinish.
    }
  Qed.

  Lemma cadence_honest_timer_handler_pending_entries_preserved
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timer_commands) ->
    cadence_local_pending_entries_preserved st st'.
  Proof.
    intros Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      eapply cadence_finish_chorus_step_pending_entries_preserved.
      exact Hfinish.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s)
           (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      eapply cadence_finish_chorus_step_pending_entries_preserved.
      exact Hfinish.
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
        as [[cadence_outputs cadence_state] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      eapply cadence_finish_acs_step_pending_entries_preserved.
      exact Hfinish.
    }
  Qed.

  Ltac reduce_cadence_liveness_timed_handlers :=
    cbn
      [net_handlers input_handlers input_timer_commands startup_handler
       handle_timer local_time environment_local_time
       timed_protocol_params timed_environment_params
       CadenceTimedParamsT CadenceTimedProtocolParams
       CadenceTimedEnvironmentParams]
      in *.

  Lemma cadence_timed_step_pending_entries_preserved_for_started_node
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step CadenceTimedParamsT net net' ev ->
    In v (tn_started net) ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    cadence_local_pending_entries_preserved st st'.
  Proof.
    intros Hstep Hstarted Hstate Hstate_after entry Hin.
    destruct Hstep as
      [ net0 event_time pre post p step_outputs d step_sent
        new_packets next_id' Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp step_outputs d step_sent new_packets
        next_id' Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp step_outputs d step_sent step_timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h step_outputs d step_sent step_timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled step_outputs d step_sent
        step_timer_commands new_packets next_id'
        Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      reduce_cadence_liveness_timed_handlers;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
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
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[honest_outputs honest_state] honest_sent]
          eqn:Hhonest.
        pose proof
          (cadence_honest_net_handler_pending_entries_preserved
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p)
             st
             (st':=honest_state)
             (outputs:=honest_outputs) (sent:=honest_sent)
             Hhonest)
          as Hpreserved.
        inversion Hhandler; subst; clear Hhandler.
        match goal with
        | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
            inversion H; subst; clear H
        end.
        exact (Hpreserved entry Hin).
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hin.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate
             conductor_config acs_decision_delay
             h inp st)
          as [[honest_outputs honest_state] honest_sent]
          eqn:Hhonest.
        pose proof
          (cadence_honest_input_handler_pending_entries_preserved
             h inp st
             (st':=honest_state)
             (outputs:=honest_outputs) (sent:=honest_sent)
             Hhonest)
          as Hpreserved.
        inversion Hhandler; subst; clear Hhandler.
        match goal with
        | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
            inversion H; subst; clear H
        end.
        exact (Hpreserved entry Hin).
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hin.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate
             conductor_config acs_decision_delay
             h inp st)
          as [[honest_outputs honest_state] honest_sent]
          eqn:Hhonest.
        pose proof
          (cadence_honest_input_handler_pending_entries_preserved
             h inp st
             (st':=honest_state)
             (outputs:=honest_outputs) (sent:=honest_sent)
             Hhonest)
          as Hpreserved.
        inversion Hhandler; subst; clear Hhandler.
        match goal with
        | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
            inversion H; subst; clear H
        end.
        exact (Hpreserved entry Hin).
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hin.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        contradiction.
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hin.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[honest_outputs honest_state] honest_sent] honest_timers]
          eqn:Hhonest.
        pose proof
          (cadence_honest_timer_handler_pending_entries_preserved
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled)
             st
             (st':=honest_state)
             (outputs:=honest_outputs) (sent:=honest_sent)
             (timer_commands:=honest_timers)
             Hhonest)
          as Hpreserved.
        inversion Hhandler; subst; clear Hhandler.
        match goal with
        | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
            inversion H; subst; clear H
        end.
        exact (Hpreserved entry Hin).
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        exact Hin.
      }
    }
    all:
      rewrite Hstate in Hstate_after;
      inversion Hstate_after; subst st';
      exact Hin.
  Qed.

  Lemma cadence_timed_step_star_pending_entries_preserved_for_started_node
      (net net' : CadenceNetworkT) (tr : list CadenceEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    In v (tn_started net) ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    cadence_local_pending_entries_preserved st st'.
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev rest Hstep Hstar IH ];
      intros st0 st3 Hstarted Hstate0 Hstate3 entry Hin.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      exact Hin.
    }
    destruct
      (cadence_timed_step_preserves_honest_state_shape_for_node
         (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
         v Hstep Hstate0)
      as [st2 Hstate2].
    apply (IH st2 st3).
    {
      eapply cadence_timed_step_started_preserved; eauto.
    }
    {
      exact Hstate2.
    }
    {
      exact Hstate3.
    }
    {
      eapply
        cadence_timed_step_pending_entries_preserved_for_started_node;
        eauto.
    }
  Qed.

  Lemma cadence_timed_step_acs_decision_records_pending_for_node
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st : CadenceLocalStateT)
      (window : nat) (pairs : list (Validator * nat)) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadenceTimedParamsT v
      (COutputAcs (CAcsOutputDecided window pairs)) ev ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      In (window, pairs)
        (acs_pending_decisions (cls_conductor st')).
  Proof.
    intros Hstep Hstate Hdecision.
    destruct
      (cadence_timed_step_honest_event_acs_decision_feeds_conductor
         (net:=net) (net':=net') (ev:=ev)
         v (st:=st) window pairs
         Hstep Hstate Hdecision)
      as
        (now & outputs & st_after & sent & timers & conductor_outputs
         & Hnow & Hstate_after & Hhonest & _Hdecision_output & Hconductor
         & _Houtput_source).
    subst now.
    assert
      (Hrecorded :
        In (window, pairs)
          (acs_pending_decisions (cls_conductor st_after))).
    {
      cbn [acs_conductor_handle_input] in Hconductor.
      eapply acs_conductor_after_decision_records_pending_entry.
      exact Hconductor.
    }
    exists st_after.
    split.
    {
      exact Hstate_after.
    }
    {
      exact Hrecorded.
    }
  Qed.

  Lemma acs_conductor_pending_entry_has_lookup
      (window : nat) (pairs : list (Validator * nat))
      (pending : list (nat * list (Validator * nat))) :
    In (window, pairs) pending ->
    exists lookup_pairs,
      acs_conductor_lookup_decision window pending = Some lookup_pairs.
  Proof.
    induction pending as [|[recorded_window recorded_pairs] rest IH];
      intros Hin.
    {
      contradiction.
    }
    simpl in Hin.
    destruct Hin as [Heq | Hin].
    {
      inversion Heq; subst recorded_window recorded_pairs.
      exists pairs.
      simpl.
      rewrite bool_decide_eq_true_2 by reflexivity.
      reflexivity.
    }
    simpl.
    case_bool_decide.
    {
      exists recorded_pairs.
      reflexivity.
    }
    {
      exact (IH Hin).
    }
  Qed.

  Lemma acs_conductor_lookup_decision_has_entry
      (window : nat) (pairs : list (Validator * nat))
      (pending : list (nat * list (Validator * nat))) :
    acs_conductor_lookup_decision window pending = Some pairs ->
    In (window, pairs) pending.
  Proof.
    induction pending as [|[recorded_window recorded_pairs] rest IH];
      simpl.
    {
      discriminate.
    }
    case_bool_decide as Hwindow.
    {
      intros Hlookup.
      inversion Hlookup; subst recorded_pairs.
      left.
      subst recorded_window.
      reflexivity.
    }
    {
      intros Hlookup.
      right.
      exact (IH Hlookup).
    }
  Qed.

  Definition cadence_entered_windows_have_pending_decisions
      (conductor : @AcsConductorState Validator) : Prop :=
    forall window,
      2 <= window ->
      window <= acs_current_window conductor ->
      exists pairs,
        In (window, pairs) (acs_pending_decisions conductor).

  Lemma acs_conductor_after_decision_succ_input_window
      (decision_window : nat) (pairs : list (Validator * nat))
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_after_decision
      conductor_config decision_window pairs now conductor =
      (outputs, conductor') ->
    acs_current_window conductor' = S (acs_current_window conductor) ->
    decision_window = S (acs_current_window conductor).
  Proof.
    intros Hdecision Hsucc.
    unfold acs_conductor_after_decision in Hdecision.
    set
      (recorded :=
        {|
          acs_current_window := acs_current_window conductor;
          acs_scheduled_slots := acs_scheduled_slots conductor;
          acs_completed_slots := acs_completed_slots conductor;
          acs_last_slots := acs_last_slots conductor;
          acs_proposed_windows := acs_proposed_windows conductor;
          acs_pending_decisions :=
            (decision_window, pairs) :: acs_pending_decisions conductor;
        |})
      in Hdecision.
    unfold acs_conductor_maybe_enter_decided_window in Hdecision.
    case_bool_decide as Hnext.
    {
      exact Hnext.
    }
    {
      inversion Hdecision; subst conductor'; clear Hdecision.
      subst recorded.
      simpl in Hsucc.
      lia.
    }
  Qed.

  Lemma acs_conductor_after_decision_entered_pending
      (decision_window : nat) (pairs : list (Validator * nat))
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    cadence_entered_windows_have_pending_decisions conductor ->
    acs_conductor_after_decision
      conductor_config decision_window pairs now conductor =
      (outputs, conductor') ->
    cadence_entered_windows_have_pending_decisions conductor'.
  Proof.
    intros Hentered Hdecision window Htwo Hle.
    pose proof
      (@acs_conductor_after_decision_current_window_step
         Validator conductor_config decision_window pairs now
         conductor conductor' outputs Hdecision)
      as Hcurrent.
    destruct Hcurrent as [Hsame | Hsucc].
    {
      rewrite Hsame in Hle.
      destruct (Hentered window Htwo Hle) as [old_pairs Hin].
      exists old_pairs.
      eapply acs_conductor_after_decision_pending_entries_preserved;
        eauto.
    }
    destruct (decide (window <= acs_current_window conductor))
      as [Hold | Hnew].
    {
      destruct (Hentered window Htwo Hold) as [old_pairs Hin].
      exists old_pairs.
      eapply acs_conductor_after_decision_pending_entries_preserved;
        eauto.
    }
    assert (Hwindow : window = S (acs_current_window conductor)) by lia.
    subst window.
    pose proof
      (acs_conductor_after_decision_succ_input_window
         decision_window pairs now conductor
         (conductor' := conductor') (outputs := outputs)
         Hdecision Hsucc)
      as Hdecision_window.
    rewrite <- Hdecision_window.
    exists pairs.
    eapply acs_conductor_after_decision_records_pending_entry.
    exact Hdecision.
  Qed.

  Lemma acs_conductor_after_completion_succ_pending
      (completed_slot : nat) (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (outputs, conductor') ->
    acs_current_window conductor' = S (acs_current_window conductor) ->
    exists pairs,
      In
        (S (acs_current_window conductor), pairs)
        (acs_pending_decisions conductor').
  Proof.
    intros Hcompletion Hsucc.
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
    fold marked in Hcompletion.
    rewrite Hpropose, Henter in Hcompletion.
    inversion Hcompletion; subst outputs conductor'; clear Hcompletion.
    pose proof
      (@acs_conductor_maybe_propose_current_window
         Validator conductor_config now marked proposed
         proposal_outputs Hpropose)
      as Hproposed_current.
    pose proof
      (acs_conductor_maybe_propose_pending
         conductor_config now marked
         (outputs := proposal_outputs) (st' := proposed) Hpropose)
      as Hproposed_pending.
    unfold acs_conductor_maybe_enter_pending in Henter.
    destruct
      (acs_conductor_lookup_decision
         (S (acs_current_window proposed))
         (acs_pending_decisions proposed))
      as [pending_pairs |] eqn:Hlookup.
    {
      exists pending_pairs.
      pose proof
        (acs_conductor_lookup_decision_has_entry
           (S (acs_current_window proposed))
           (pairs := pending_pairs)
           (acs_pending_decisions proposed) Hlookup)
        as Hin.
      pose proof
        (@acs_conductor_maybe_enter_decided_window_pending
           Validator conductor_config now
           (S (acs_current_window proposed)) pending_pairs
           proposed entry_outputs entered Henter)
        as Hentered_pending.
      rewrite Hentered_pending.
      rewrite Hproposed_pending in Hin |- *.
      subst marked.
      simpl in Hproposed_current, Hin |- *.
      rewrite Hproposed_current in Hin.
      exact Hin.
    }
    {
      inversion Henter; subst entered entry_outputs; clear Henter.
      subst marked.
      simpl in Hproposed_current, Hsucc.
      rewrite Hproposed_current in Hsucc.
      lia.
    }
  Qed.

  Lemma acs_conductor_after_completion_entered_pending
      (completed_slot : nat) (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    cadence_entered_windows_have_pending_decisions conductor ->
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (outputs, conductor') ->
    cadence_entered_windows_have_pending_decisions conductor'.
  Proof.
    intros Hentered Hcompletion window Htwo Hle.
    pose proof
      (@acs_conductor_after_completion_current_window_step
         Validator conductor_config completed_slot now
         conductor conductor' outputs Hcompletion)
      as Hcurrent.
    destruct Hcurrent as [Hsame | Hsucc].
    {
      rewrite Hsame in Hle.
      destruct (Hentered window Htwo Hle) as [old_pairs Hin].
      exists old_pairs.
      eapply acs_conductor_after_completion_pending_entries_preserved;
        eauto.
    }
    destruct (decide (window <= acs_current_window conductor))
      as [Hold | Hnew].
    {
      destruct (Hentered window Htwo Hold) as [old_pairs Hin].
      exists old_pairs.
      eapply acs_conductor_after_completion_pending_entries_preserved;
        eauto.
    }
    assert (Hwindow : window = S (acs_current_window conductor)) by lia.
    subst window.
    eapply acs_conductor_after_completion_succ_pending;
      eauto.
  Qed.

  Lemma cadence_feed_acs_decisions_entered_pending
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list CadenceOutputT)
      (timer_commands : list (timer_command CadenceTimerT)) :
    cadence_entered_windows_have_pending_decisions conductor ->
    @cadence_feed_acs_decisions
      Validator Payload Root Sig
      conductor_config now acs_outputs conductor =
      (outputs, conductor', timer_commands) ->
    cadence_entered_windows_have_pending_decisions conductor'.
  Proof.
    revert conductor conductor' outputs timer_commands.
    induction acs_outputs as [|acs_output rest IH];
      intros conductor conductor' outputs timer_commands
        Hentered Hfeed.
    {
      simpl in Hfeed.
      inversion Hfeed; subst.
      exact Hentered.
    }
    destruct acs_output as [window pairs].
    simpl in Hfeed.
    destruct
      (acs_conductor_after_decision
         conductor_config window pairs now conductor)
      as [conductor_outputs conductor_after] eqn:Hdecision.
    destruct
      (@cadence_route_conductor_schedule_outputs
         Validator Payload Root Sig conductor_outputs)
      as [scheduled_outputs scheduled_timers].
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now rest conductor_after)
      as [[rest_outputs conductor_final] rest_timers]
      eqn:Hrest.
    inversion Hfeed; subst conductor' outputs timer_commands; clear Hfeed.
    eapply IH.
    {
      eapply acs_conductor_after_decision_entered_pending;
        eauto.
    }
    {
      exact Hrest.
    }
  Qed.

  Lemma cadence_route_conductor_outputs_entered_pending
      (me : Validator) (now : LocalTime)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    cadence_entered_windows_have_pending_decisions conductor ->
    cadence_entered_windows_have_pending_decisions
      (cr_conductor
         (@cadence_route_conductor_outputs
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay
            me now conductor_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction conductor_outputs as [|output rest IH];
      intros conductor acs Hentered.
    {
      exact Hentered.
    }
    destruct output as
      [scheduled_slot scheduled_not_before
      | proposed_window proposed_first_slot].
    {
      simpl.
      apply IH.
      exact Hentered.
    }
    cbn [cadence_route_conductor_outputs cr_conductor].
    destruct
      (cadence_acs_handle_input
         validators me
         (CAcsInputPropose proposed_window proposed_first_slot) acs)
      as [[acs_outputs acs'] acs_sent].
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers]
      eqn:Hdecisions.
    apply IH.
    eapply cadence_feed_acs_decisions_entered_pending;
      eauto.
  Qed.

  Lemma cadence_feed_chorus_completions_entered_pending
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    cadence_entered_windows_have_pending_decisions conductor ->
    cadence_entered_windows_have_pending_decisions
      (cr_conductor
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay
            me now mcp_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|output rest IH];
      intros conductor acs Hentered.
    {
      exact Hentered.
    }
    destruct output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions cr_conductor].
    all: try solve [apply IH; exact Hentered].
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    cbn [acs_conductor_handle_input].
    rewrite Hcompletion.
    cbn [cr_conductor].
    apply IH.
    apply cadence_route_conductor_outputs_entered_pending.
    eapply acs_conductor_after_completion_entered_pending;
      eauto.
  Qed.

  Lemma cadence_finish_chorus_step_entered_pending
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT)) :
    cadence_entered_windows_have_pending_decisions conductor ->
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timer_commands) ->
    cadence_entered_windows_have_pending_decisions
      (cls_conductor st').
  Proof.
    intros Hentered Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timer_commands; clear Hfinish.
    simpl.
    pose proof
      (cadence_feed_chorus_completions_entered_pending
         me now mcp_outputs (conductor := conductor) acs Hentered)
      as Hinvariant.
    rewrite <- Hrouted in Hinvariant.
    exact Hinvariant.
  Qed.

  Lemma cadence_finish_acs_step_entered_pending
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timer_commands : list (timer_command CadenceTimerT)) :
    cadence_entered_windows_have_pending_decisions conductor ->
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timer_commands) ->
    cadence_entered_windows_have_pending_decisions
      (cls_conductor st').
  Proof.
    intros Hentered Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers]
      eqn:Hfeed.
    inversion Hfinish; subst outputs st' timer_commands; clear Hfinish.
    simpl.
    eapply cadence_feed_acs_decisions_entered_pending;
      eauto.
  Qed.

  Definition cadence_local_entered_windows_have_pending
      (st : CadenceLocalStateT) : Prop :=
    cadence_entered_windows_have_pending_decisions
      (cls_conductor st).

  Lemma cadence_honest_net_handler_entered_pending
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_local_entered_windows_have_pending st ->
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_local_entered_windows_have_pending st'.
  Proof.
    intros Hentered Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler,
        cadence_honest_net_handler_full in Hhandler.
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
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_finish_chorus_step_entered_pending;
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
        as [[cadence_outputs cadence_state] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_finish_acs_step_entered_pending;
        eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_entered_pending
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_local_entered_windows_have_pending st ->
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st = (outputs, st', sent) ->
    cadence_local_entered_windows_have_pending st'.
  Proof.
    intros Hentered Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      exact Hentered.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_finish_chorus_step_entered_pending;
        eauto.
    }
  Qed.

  Lemma cadence_honest_timer_handler_entered_pending
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT)) :
    cadence_local_entered_windows_have_pending st ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timer_commands) ->
    cadence_local_entered_windows_have_pending st'.
  Proof.
    intros Hentered Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      eapply cadence_finish_chorus_step_entered_pending;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s)
           (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      eapply cadence_finish_chorus_step_entered_pending;
        eauto.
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
        as [[cadence_outputs cadence_state] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      eapply cadence_finish_acs_step_entered_pending;
        eauto.
    }
  Qed.

  Lemma cadence_honest_startup_handler_entered_pending
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_local_entered_windows_have_pending st'.
  Proof.
    intros Hhandler.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct
      (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor_start] eqn:Hstartup.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor_start (cls_acs st))
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
    unfold cadence_local_entered_windows_have_pending.
    simpl.
    change
      (cadence_entered_windows_have_pending_decisions
         (cr_conductor
            {|
              cr_outputs := routed_outputs;
              cr_conductor := routed_conductor;
              cr_acs := routed_acs;
              cr_sent := routed_sent;
              cr_timer_commands := routed_timers;
            |})).
    rewrite Hrouted.
    apply cadence_route_conductor_outputs_entered_pending.
    unfold acs_conductor_startup in Hstartup.
    inversion Hstartup; subst conductor_start; clear Hstartup.
    intros window Htwo Hle.
    simpl in Hle.
    lia.
  Qed.

  Definition cadence_network_entered_windows_have_pending
      (net : CadenceNetworkT) : Prop :=
    forall v st,
      @cadence_honest_node Validator node_is_honest v ->
      In v (tn_started net) ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_local_entered_windows_have_pending st.

  Lemma cadence_timed_step_network_entered_windows_have_pending
      (net net' : CadenceNetworkT) (ev : CadenceEventT) :
    cadence_network_entered_windows_have_pending net ->
    @timed_step CadenceTimedParamsT net net' ev ->
    cadence_network_entered_windows_have_pending net'.
  Proof.
    intros Hhistory Hstep.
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
      intros v st Hhonest Hstarted Hstate.
    {
      change (In v net_started) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT
           net_state (tp_dst p) d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state (tp_dst p)) as [st_before | byz_before]
          eqn:Hstate_before.
        {
          simpl in Hhandler.
          destruct
            (@cadence_honest_net_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _ _ _ _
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
               (local_time (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st_before)
            as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_net_handler_entered_pending.
          {
            eapply Hhistory; eauto.
          }
          {
            exact Hhonest_handler.
          }
        }
        {
          simpl in Hhandler.
          destruct
            (cadence_byzantine_net_handler
               (local_time (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) byz_before)
            as [[outputs_b byz_after] sent_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
      }
    }
    {
      change (In v net_started) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT net_state h d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state h) as [st_before | byz_before]
          eqn:Hstate_before.
        {
          simpl in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators decrypt_share recover_proposals fast_certificate_shares
               sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate
               conductor_config acs_decision_delay
               h inp st_before)
            as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_input_handler_entered_pending.
          {
            eapply Hhistory; eauto.
          }
          {
            exact Hhonest_handler.
          }
        }
        {
          simpl in Hhandler.
          destruct (cadence_byzantine_input_handler h inp byz_before)
            as [[outputs_b byz_after] sent_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
      }
    }
    {
      change (In v net_started) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT net_state h d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state h) as [st_before | byz_before]
          eqn:Hstate_before.
        {
          simpl in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators decrypt_share recover_proposals fast_certificate_shares
               sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate
               conductor_config acs_decision_delay
               h inp st_before)
            as [[outputs_h st_after] sent_h] eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_input_handler_entered_pending.
          {
            eapply Hhistory; eauto.
          }
          {
            exact Hhonest_handler.
          }
        }
        {
          simpl in Hhandler.
          destruct (cadence_byzantine_input_handler h inp byz_before)
            as [[outputs_b byz_after] sent_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
      }
    }
    {
      change (In v (h :: net_started)) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT net_state h d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state h) as [st_before | byz_before]
          eqn:Hstate_before.
        {
          simpl in Hhandler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_startup_handler_entered_pending;
            eauto.
        }
        {
          simpl in Hhandler.
          destruct (cadence_byzantine_startup_handler h byz_before)
            as [[[outputs_b byz_after] sent_b] timers_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
        simpl in Hstarted.
        destruct Hstarted as [Heq | Hstarted].
        {
          symmetry in Heq.
          contradiction.
        }
        {
          exact Hstarted.
        }
      }
    }
    {
      change (In v net_started) in Hstarted.
      change
        (@update_node_state CadenceTimedParamsT
           net_state (st_owner scheduled) d v =
         CadenceHonestNodeState st) in Hstate.
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate.
        rewrite Hstate in Hhandler.
        destruct (net_state (st_owner scheduled))
          as [st_before | byz_before] eqn:Hstate_before.
        {
          simpl in Hhandler.
          destruct
            (@cadence_honest_timer_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _
               validators network_delta phase_gap clock_epsilon
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
               sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot sign_commit_entries
               valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
               valid_mvba_input try_fallback_metablock
               conductor_config acs_decision_delay
               (local_time (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) st_before)
            as [[[outputs_h st_after] sent_h] timers_h]
            eqn:Hhonest_handler.
          inversion Hhandler; subst; clear Hhandler.
          eapply cadence_honest_timer_handler_entered_pending.
          {
            eapply Hhistory; eauto.
          }
          {
            exact Hhonest_handler.
          }
        }
        {
          simpl in Hhandler.
          destruct
            (cadence_byzantine_timer_handler
               (local_time (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) byz_before)
            as [[[outputs_b byz_after] sent_b] timers_b].
          inversion Hhandler.
        }
      }
      {
        rewrite update_node_state_neq in Hstate by exact Hneq.
        eapply Hhistory; eauto.
      }
    }
    {
      change (In v net_started) in Hstarted.
      change (net_state v = CadenceHonestNodeState st) in Hstate.
      eapply Hhistory; eauto.
    }
    {
      change (In v net_started) in Hstarted.
      change (net_state v = CadenceHonestNodeState st) in Hstate.
      eapply Hhistory; eauto.
    }
  Qed.

  Lemma cadence_timed_step_star_network_entered_windows_have_pending
      (net net' : CadenceNetworkT) (tr : list CadenceEventT) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    cadence_network_entered_windows_have_pending net ->
    cadence_network_entered_windows_have_pending net'.
  Proof.
    intros Hstar.
    induction Hstar as
      [net0
      | net1 net2 net3 ev rest Hstep Hstar IH ];
      intros Hhistory.
    {
      exact Hhistory.
    }
    {
      apply IH.
      eapply cadence_timed_step_network_entered_windows_have_pending;
        eauto.
    }
  Qed.

  Lemma cadence_initialized_network_entered_windows_have_pending
      (tr : list CadenceEventT) (net : CadenceNetworkT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    cadence_network_entered_windows_have_pending net.
  Proof.
    intros Hexec.
    eapply cadence_timed_step_star_network_entered_windows_have_pending;
      eauto.
    intros v st _Hhonest Hstarted _Hstate.
    unfold timed_init_network in Hstarted.
    simpl in Hstarted.
    contradiction.
  Qed.

  Lemma cadence_timed_step_acs_decision_no_proposal_for_node
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st : CadenceLocalStateT)
      (window : nat) (pairs : list (Validator * nat)) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadenceTimedParamsT v
      (COutputAcs (CAcsOutputDecided window pairs)) ev ->
    forall first_slot,
      ~ @event_outputs CadenceTimedParamsT v
          (COutputConductor
             (AcsCOutputAcsPropose window first_slot))
          ev.
  Proof.
    intros Hstep Hstate Hdecision first_slot Hproposal.
    destruct
      (cadence_timed_step_honest_event_acs_decision_feeds_conductor
         (net:=net) (net':=net') (ev:=ev)
         v (st:=st) window pairs
         Hstep Hstate Hdecision)
      as
        (now & outputs & st_after & sent & timers & conductor_outputs
         & Hnow & _Hstate_after & Hhonest & _Hdecision_output & _Hconductor
         & _Houtput_source).
    subst now.
    assert
      (Htimer :
        @event_timer CadenceTimedParamsT
          v (CTimerAcsDecide window) ev).
    {
      eapply cadence_timed_step_honest_event_acs_decision_output_is_timer;
        eauto.
    }
    destruct Hstep as
      [ net0 event_time pre post p step_outputs d step_sent
        step_new_packets next_id' Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp step_outputs d step_sent step_new_packets
        next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h inp step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h step_outputs d step_sent step_timer_commands
        step_new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled step_outputs d step_sent
        step_timer_commands step_new_packets next_id'
        Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      try solve [
        simpl in Htimer;
        repeat match type of Htimer with
        | context[match ?commands with _ => _ end] =>
            destruct commands
        end;
        simpl in Htimer;
        contradiction
      ].
    destruct Htimer as [Howner Htimer].
    subst v.
    simpl in Hproposal.
    destruct Hproposal as [_Hproposal_owner Hproposal].
    rewrite Hstate in Hhandler.
    cbn in Hhandler.
    rewrite Htimer in Hhandler.
    change
      (cadence_honest_timer_handler
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries
         valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
         valid_mvba_input try_fallback_metablock
         conductor_config acs_decision_delay
         (local_clock (st_owner scheduled) event_time)
         (st_owner scheduled) (CTimerAcsDecide window) st =
       (outputs, st_after, sent, timers))
      in Hhonest.
    rewrite Hhonest in Hhandler.
    inversion Hhandler; subst step_outputs; clear Hhandler.
    cbn [cadence_honest_timer_handler] in Hhonest.
    destruct
      (cadence_acs_handle_decide_timer validators window (cls_acs st))
      as [acs_outputs acs'].
    destruct
      (cadence_finish_acs_step
         conductor_config
         (local_clock (st_owner scheduled) event_time)
         acs_outputs (cls_chorus st) (cls_conductor st) acs')
      as [[handler_outputs handler_state] handler_timers]
      eqn:Hfinish.
    inversion Hhonest; subst outputs; clear Hhonest.
    eapply cadence_finish_acs_step_no_acs_proposal;
      eauto.
  Qed.

  Lemma acs_conductor_after_completion_same_current_ready_next_member
      (completed_slot : nat) (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (outputs, conductor') ->
    acs_current_window conductor' = acs_current_window conductor ->
    acs_conductor_ready conductor_config conductor' = true ->
    acs_conductor_member
      (S (acs_current_window conductor))
      (acs_proposed_windows conductor') = true.
  Proof.
    intros Hcompletion Hcurrent Hready.
    pose proof Hcompletion as Hcompletion_original.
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
    assert (Hentered_eq : entered = proposed).
    {
      unfold acs_conductor_maybe_enter_pending in Henter.
      destruct
        (acs_conductor_lookup_decision
           (S (acs_current_window proposed))
           (acs_pending_decisions proposed))
        as [pairs |] eqn:Hlookup.
      {
        unfold acs_conductor_maybe_enter_decided_window in Henter.
        destruct
          (bool_decide
             (S (acs_current_window proposed) =
              S (acs_current_window proposed)) &&
           acs_conductor_ready conductor_config proposed)
          eqn:Hguard.
        {
          unfold acs_conductor_enter_window in Henter.
          inversion Henter; subst entered entry_outputs; clear Henter.
          pose proof
            (@acs_conductor_maybe_propose_current_window
               Validator conductor_config now marked proposed
               proposal_outputs Hpropose)
            as Hproposed_current.
          exfalso.
          subst marked.
          simpl in Hproposed_current, Hcurrent.
          lia.
        }
        {
          inversion Henter; subst entered entry_outputs; clear Henter.
          reflexivity.
        }
      }
      {
        inversion Henter; subst entered entry_outputs; clear Henter.
        reflexivity.
      }
    }
    subst entered.
    assert
      (Hmarked_ready :
        acs_conductor_ready conductor_config marked = true).
    {
      unfold acs_conductor_maybe_propose in Hpropose.
      destruct
        (acs_conductor_ready conductor_config marked &&
         negb
           (acs_conductor_member
              (S (acs_current_window marked))
              (acs_proposed_windows marked)));
        inversion Hpropose; subst proposed proposal_outputs;
        exact Hready.
    }
    eapply acs_conductor_after_completion_ready_next_member;
      eauto.
  Qed.

  Lemma acs_conductor_handle_input_current_window_monotone
      (inp : @AcsConductorInput Validator)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_handle_input conductor_config inp conductor =
      (outputs, conductor') ->
    acs_current_window conductor <= acs_current_window conductor'.
  Proof.
    intros Hhandle.
    pose proof
      (@acs_conductor_handle_input_current_window_step
         Validator conductor_config inp conductor conductor' outputs Hhandle)
      as [Hsame | Hsucc];
      lia.
  Qed.

  Lemma acs_conductor_after_decision_same_current_ready
      (window : nat) (pairs : list (Validator * nat))
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_after_decision
      conductor_config window pairs now conductor =
      (outputs, conductor') ->
    acs_current_window conductor' = acs_current_window conductor ->
    acs_conductor_ready conductor_config conductor' =
      acs_conductor_ready conductor_config conductor.
  Proof.
    intros Hdecision Hcurrent.
    unfold acs_conductor_after_decision in Hdecision.
    unfold acs_conductor_maybe_enter_decided_window in Hdecision.
    destruct
      (bool_decide
         (window =
          S
            (acs_current_window
               {|
                 acs_current_window := acs_current_window conductor;
                 acs_scheduled_slots := acs_scheduled_slots conductor;
                 acs_completed_slots := acs_completed_slots conductor;
                 acs_last_slots := acs_last_slots conductor;
                 acs_proposed_windows := acs_proposed_windows conductor;
                 acs_pending_decisions :=
                   (window, pairs) ::
                     acs_pending_decisions conductor;
               |})) &&
       acs_conductor_ready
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
      eqn:Hguard.
    {
      unfold acs_conductor_enter_window in Hdecision.
      inversion Hdecision; subst conductor' outputs; clear Hdecision.
      apply Bool.andb_true_iff in Hguard.
      destruct Hguard as [Hwindow _Hready].
      apply bool_decide_eq_true_1 in Hwindow.
      simpl in Hwindow, Hcurrent.
      lia.
    }
    {
      inversion Hdecision; subst conductor' outputs; clear Hdecision.
      reflexivity.
    }
  Qed.

  Lemma acs_conductor_after_decision_current_window_monotone
      (window : nat) (pairs : list (Validator * nat))
      (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_after_decision
      conductor_config window pairs now conductor =
      (outputs, conductor') ->
    acs_current_window conductor <= acs_current_window conductor'.
  Proof.
    intros Hdecision.
    pose proof
      (@acs_conductor_after_decision_current_window_step
         Validator conductor_config window pairs now
         conductor conductor' outputs Hdecision)
      as [Hsame | Hsucc];
      lia.
  Qed.

  Lemma cadence_feed_acs_decisions_current_window_monotone
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list CadenceOutputT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_feed_acs_decisions
      conductor_config now acs_outputs conductor =
      (outputs, conductor', timers) ->
    acs_current_window conductor <= acs_current_window conductor'.
  Proof.
    revert conductor conductor' outputs timers.
    induction acs_outputs as [|acs_output rest IH];
      intros conductor conductor' outputs timers Hfeed.
    {
      simpl in Hfeed.
      inversion Hfeed; subst.
      lia.
    }
    destruct acs_output as [window pairs].
    simpl in Hfeed.
    destruct
      (acs_conductor_after_decision
         conductor_config window pairs now conductor)
      as [conductor_outputs conductor1] eqn:Hdecision.
    destruct
      (@cadence_route_conductor_schedule_outputs
         Validator Payload Root Sig conductor_outputs)
      as [scheduled_outputs scheduled_timers].
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now rest conductor1)
      as [[rest_outputs conductor2] rest_timers] eqn:Hrest.
    inversion Hfeed; subst conductor' outputs timers; clear Hfeed.
    eapply Nat.le_trans.
    {
      eapply acs_conductor_after_decision_current_window_monotone.
      exact Hdecision.
    }
    {
      eapply IH.
      exact Hrest.
    }
  Qed.

  Lemma cadence_feed_acs_decisions_same_current_ready
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list CadenceOutputT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_feed_acs_decisions
      conductor_config now acs_outputs conductor =
      (outputs, conductor', timers) ->
    acs_current_window conductor' = acs_current_window conductor ->
    acs_conductor_ready conductor_config conductor' =
      acs_conductor_ready conductor_config conductor.
  Proof.
    revert conductor conductor' outputs timers.
    induction acs_outputs as [|acs_output rest IH];
      intros conductor conductor' outputs timers Hfeed Hcurrent.
    {
      simpl in Hfeed.
      inversion Hfeed; subst.
      reflexivity.
    }
    destruct acs_output as [window pairs].
    simpl in Hfeed.
    destruct
      (acs_conductor_after_decision
         conductor_config window pairs now conductor)
      as [conductor_outputs conductor1] eqn:Hdecision.
    destruct
      (@cadence_route_conductor_schedule_outputs
         Validator Payload Root Sig conductor_outputs)
      as [scheduled_outputs scheduled_timers].
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now rest conductor1)
      as [[rest_outputs conductor2] rest_timers] eqn:Hrest.
    inversion Hfeed; subst conductor' outputs timers; clear Hfeed.
    pose proof
      (acs_conductor_after_decision_current_window_monotone
         window pairs now conductor Hdecision)
      as Hfirst_monotone.
    pose proof
      (IH conductor1 conductor2 rest_outputs rest_timers Hrest)
      as Hrest_ready.
    pose proof
      (cadence_feed_acs_decisions_current_window_monotone
         now rest conductor1 Hrest)
      as Hrest_monotone.
    assert
      (Hfirst_current :
        acs_current_window conductor1 =
        acs_current_window conductor) by lia.
    assert
      (Hrest_current :
        acs_current_window conductor2 =
        acs_current_window conductor1).
    {
      lia.
    }
    rewrite (Hrest_ready Hrest_current).
    eapply acs_conductor_after_decision_same_current_ready;
      eauto.
  Qed.

  Lemma cadence_route_conductor_outputs_current_window_monotone
      (me : Validator) (now : LocalTime)
      (outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    acs_current_window conductor <=
      acs_current_window
        (cr_conductor
           (@cadence_route_conductor_outputs
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _
              validators conductor_config acs_decision_delay
              me now outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [|output rest IH];
      intros conductor acs.
    {
      simpl.
      lia.
    }
    destruct output as
      [scheduled_slot scheduled_not_before
      | proposed_window proposed_first_slot].
    {
      simpl.
      apply IH.
    }
    cbn [cadence_route_conductor_outputs cr_conductor].
    destruct
      (cadence_acs_handle_input
         validators me
         (CAcsInputPropose proposed_window proposed_first_slot) acs)
      as [[acs_outputs acs'] acs_sent].
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers]
      eqn:Hdecisions.
    eapply Nat.le_trans.
    {
      eapply cadence_feed_acs_decisions_current_window_monotone.
      exact Hdecisions.
    }
    {
      apply IH.
    }
  Qed.

  Lemma cadence_route_conductor_outputs_same_current_ready
      (me : Validator) (now : LocalTime)
      (outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    let routed :=
      @cadence_route_conductor_outputs
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators conductor_config acs_decision_delay
        me now outputs conductor acs in
    acs_current_window (cr_conductor routed) =
      acs_current_window conductor ->
    acs_conductor_ready
      conductor_config (cr_conductor routed) =
      acs_conductor_ready conductor_config conductor.
  Proof.
    cbn zeta.
    revert conductor acs.
    induction outputs as [|output rest IH];
      intros conductor acs Hcurrent.
    {
      reflexivity.
    }
    destruct output as
      [scheduled_slot scheduled_not_before
      | proposed_window proposed_first_slot].
    {
      simpl in Hcurrent |- *.
      exact (IH conductor acs Hcurrent).
    }
    cbn [cadence_route_conductor_outputs cr_conductor] in Hcurrent |- *.
    destruct
      (cadence_acs_handle_input
         validators me
         (CAcsInputPropose proposed_window proposed_first_slot) acs)
      as [[acs_outputs acs'] acs_sent].
    destruct
      (@cadence_feed_acs_decisions
         Validator Payload Root Sig
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers]
      eqn:Hdecisions.
    simpl in Hcurrent |- *.
    pose proof
      (cadence_feed_acs_decisions_current_window_monotone
         now acs_outputs conductor Hdecisions)
      as Hdecisions_monotone.
    pose proof
      (cadence_route_conductor_outputs_current_window_monotone
         me now rest conductor' acs')
      as Hrest_monotone.
    assert
      (Hdecisions_current :
        acs_current_window conductor' =
        acs_current_window conductor) by lia.
    assert
      (Hrest_current :
        acs_current_window
          (cr_conductor
             (@cadence_route_conductor_outputs
                Validator Payload Root Chunk MerkleProof Share Sig
                FastCommitCert MvbaCert _
                validators conductor_config acs_decision_delay
                me now rest conductor' acs')) =
        acs_current_window conductor') by lia.
    rewrite (IH conductor' acs' Hrest_current).
    eapply cadence_feed_acs_decisions_same_current_ready;
      eauto.
  Qed.

  Lemma acs_conductor_after_completion_current_window_monotone
      (completed_slot : nat) (now : LocalTime)
      (conductor conductor' : @AcsConductorState Validator)
      (outputs : list (@AcsConductorOutput Validator)) :
    acs_conductor_after_completion
      conductor_config completed_slot now conductor =
      (outputs, conductor') ->
    acs_current_window conductor <= acs_current_window conductor'.
  Proof.
    intros Hcompletion.
    pose proof
      (@acs_conductor_after_completion_current_window_step
         Validator conductor_config completed_slot now
         conductor conductor' outputs Hcompletion)
      as [Hsame | Hsucc];
      lia.
  Qed.

  Lemma cadence_feed_chorus_completions_current_window_monotone
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    acs_current_window conductor <=
      acs_current_window
        (cr_conductor
           (@cadence_feed_chorus_completions
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _
              validators conductor_config acs_decision_delay
              me now mcp_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs.
    {
      simpl.
      lia.
    }
    destruct mcp_output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions];
      try apply IH.
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor1] eqn:Hcompletion.
    cbn [acs_conductor_handle_input].
    rewrite Hcompletion.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now conductor_outputs conductor1 acs)
      as routed eqn:Hrouted.
    pose proof
      (cadence_route_conductor_outputs_current_window_monotone
         me now conductor_outputs conductor1 acs)
      as Hroute.
    rewrite <- Hrouted in Hroute.
    simpl.
    eapply Nat.le_trans.
    {
      eapply acs_conductor_after_completion_current_window_monotone.
      exact Hcompletion.
    }
    eapply Nat.le_trans.
    {
      exact Hroute.
    }
    {
      apply IH.
    }
  Qed.

  Lemma cadence_finish_chorus_step_current_window_monotone
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    acs_current_window conductor <=
      acs_current_window (cls_conductor st').
  Proof.
    intros Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    simpl.
    pose proof
      (cadence_feed_chorus_completions_current_window_monotone
         me now mcp_outputs conductor acs)
      as Hmonotone.
    rewrite <- Hrouted in Hmonotone.
    exact Hmonotone.
  Qed.

  Lemma cadence_finish_acs_step_current_window_monotone
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timers) ->
    acs_current_window conductor <=
      acs_current_window (cls_conductor st').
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
    simpl.
    eapply cadence_feed_acs_decisions_current_window_monotone.
    exact Hdecisions.
  Qed.

  Lemma cadence_honest_net_handler_current_window_monotone
      (now : LocalTime) (me src : Validator)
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
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    acs_current_window (cls_conductor st) <=
      acs_current_window (cls_conductor st').
  Proof.
    intros Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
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
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_finish_chorus_step_current_window_monotone.
      exact Hfinish.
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
        as [[cadence_outputs cadence_state] timer_commands]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_finish_acs_step_current_window_monotone.
      exact Hfinish.
    }
  Qed.

  Lemma cadence_honest_input_handler_current_window_monotone
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st = (outputs, st', sent) ->
    acs_current_window (cls_conductor st) <=
      acs_current_window (cls_conductor st').
  Proof.
    intros Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      simpl.
      lia.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      eapply cadence_finish_chorus_step_current_window_monotone.
      exact Hfinish.
    }
  Qed.

  Lemma cadence_honest_timer_handler_current_window_monotone
      (now : LocalTime) (me : Validator)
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
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    acs_current_window (cls_conductor st) <=
      acs_current_window (cls_conductor st').
  Proof.
    intros Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply cadence_finish_chorus_step_current_window_monotone.
      exact Hfinish.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s)
           (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs cadence_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply cadence_finish_chorus_step_current_window_monotone.
      exact Hfinish.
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
        as [[cadence_outputs cadence_state] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      eapply cadence_finish_acs_step_current_window_monotone.
      exact Hfinish.
    }
  Qed.

  Lemma cadence_timed_step_current_window_monotone_for_started_node
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step CadenceTimedParamsT net net' ev ->
    In v (tn_started net) ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    acs_current_window (cls_conductor st) <=
      acs_current_window (cls_conductor st').
  Proof.
    intros Hstep Hstarted Hstate Hstate_after.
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
         CadenceTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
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
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        match goal with
        | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
            inversion H; subst; clear H
        end.
        eapply cadence_honest_net_handler_current_window_monotone;
          eauto.
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        lia.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate
             conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        match goal with
        | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
            inversion H; subst; clear H
        end.
        eapply cadence_honest_input_handler_current_window_monotone;
          eauto.
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        lia.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate
             conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        match goal with
        | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
            inversion H; subst; clear H
        end.
        eapply cadence_honest_input_handler_current_window_monotone;
          eauto.
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        lia.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        contradiction.
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        lia.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hstate_after.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        match goal with
        | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
            inversion H; subst; clear H
        end.
        eapply cadence_honest_timer_handler_current_window_monotone;
          eauto.
      }
      {
        rewrite update_node_state_neq in Hstate_after by exact Hneq.
        rewrite Hstate in Hstate_after.
        inversion Hstate_after; subst st'.
        lia.
      }
    }
    all:
      rewrite Hstate in Hstate_after;
      inversion Hstate_after; subst st';
      lia.
  Qed.

  Lemma cadence_timed_step_star_current_window_monotone_for_started_node
      (net net' : CadenceNetworkT) (tr : list CadenceEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step_star CadenceTimedParamsT net net' tr ->
    In v (tn_started net) ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    acs_current_window (cls_conductor st) <=
      acs_current_window (cls_conductor st').
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st0 st3 Hstarted Hstate0 Hstate3.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      lia.
    }
    {
      destruct
        (cadence_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      eapply Nat.le_trans.
      {
        eapply cadence_timed_step_current_window_monotone_for_started_node;
          eauto.
      }
      {
        apply (IH st2 st3).
        {
          eapply cadence_timed_step_started_preserved;
            eauto.
        }
        {
          exact Hstate2.
        }
        {
          exact Hstate3.
        }
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_proposal_enters_pending_window
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (window first_slot : nat)
      (pairs : list (Validator * nat))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    acs_conductor_lookup_decision
      window (acs_pending_decisions conductor) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      (cr_outputs
         (@cadence_feed_chorus_completions
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _
            validators conductor_config acs_decision_delay
            me now mcp_outputs conductor acs)) ->
    window <=
      acs_current_window
        (cr_conductor
           (@cadence_feed_chorus_completions
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _
              validators conductor_config acs_decision_delay
              me now mcp_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|output rest IH];
      intros conductor acs Hpending Hproposal.
    {
      simpl in Hproposal.
      contradiction.
    }
    destruct output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions] in Hproposal |- *;
      try (eapply IH; eauto).
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor_after] eqn:Hcompletion.
    cbn [acs_conductor_handle_input] in Hproposal |- *.
    rewrite Hcompletion in Hproposal |- *.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now conductor_outputs conductor_after acs)
      as routed eqn:Hrouted.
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
        (acs_conductor_completion_proposal_enters_pending_window
           now completed_slot window first_slot
           (pairs:=pairs) conductor
           (conductor':=conductor_after)
           (conductor_outputs:=conductor_outputs)
           Hpending Hconductor_proposal Hcompletion)
        as Hentered.
      pose proof
        (cadence_route_conductor_outputs_current_window_monotone
           me now conductor_outputs conductor_after acs)
        as Hrouted_monotone.
      rewrite <- Hrouted in Hrouted_monotone.
      pose proof
        (cadence_feed_chorus_completions_current_window_monotone
           me now rest (cr_conductor routed) (cr_acs routed))
        as Hrest_monotone.
      change
        (window <=
          acs_current_window
            (cr_conductor
               (@cadence_feed_chorus_completions
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert _
                  validators conductor_config acs_decision_delay
                  me now rest (cr_conductor routed) (cr_acs routed)))).
      lia.
    }
    {
      assert
        (Hpending_after :
          acs_conductor_lookup_decision
            window
            (acs_pending_decisions (cr_conductor routed)) =
          Some pairs).
      {
        rewrite Hrouted.
        rewrite cadence_route_conductor_outputs_pending_decisions.
        rewrite
          (acs_conductor_after_completion_pending_decisions
             completed_slot now conductor
             (conductor':=conductor_after)
             (outputs:=conductor_outputs)
             Hcompletion).
        exact Hpending.
      }
      eapply IH;
        eauto.
    }
  Qed.

  Lemma cadence_finish_chorus_step_proposal_enters_pending_window
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT))
      (window first_slot : nat)
      (pairs : list (Validator * nat)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timer_commands) ->
    acs_conductor_lookup_decision
      window (acs_pending_decisions conductor) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    window <= acs_current_window (cls_conductor st').
  Proof.
    intros Hfinish Hpending Hproposal.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timer_commands;
      clear Hfinish.
    simpl in Hproposal |- *.
    apply in_app_or in Hproposal.
    destruct Hproposal as [Hproposal | Hproposal].
    {
      apply in_map_iff in Hproposal.
      destruct Hproposal as [mcp_output [Himpossible _Hin]].
      discriminate Himpossible.
    }
    pose proof
      (cadence_feed_chorus_completions_proposal_enters_pending_window
         me now mcp_outputs window first_slot
         (pairs:=pairs) conductor acs Hpending)
      as Hentered.
    {
      rewrite <- Hrouted in Hentered.
      exact (Hentered Hproposal).
    }
  Qed.

  Lemma cadence_honest_net_handler_proposal_enters_pending_window
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat)
      (pairs : list (Validator * nat)) :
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
      now me src msg st = (outputs, st', sent) ->
    acs_conductor_lookup_decision
      window (acs_pending_decisions (cls_conductor st)) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    window <= acs_current_window (cls_conductor st').
  Proof.
    intros Hhandler Hpending Hproposal.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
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
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_enters_pending_window;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_proposal_enters_pending_window
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (window first_slot : nat)
      (pairs : list (Validator * nat)) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    acs_conductor_lookup_decision
      window (acs_pending_decisions (cls_conductor st)) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    window <= acs_current_window (cls_conductor st').
  Proof.
    intros Hhandler Hpending Hproposal.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hproposal.
      apply in_map_iff in Hproposal.
      destruct Hproposal as [mcp_output [Himpossible _Hin]].
      discriminate Himpossible.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_enters_pending_window;
        eauto.
    }
  Qed.

  Lemma cadence_honest_timer_handler_proposal_enters_pending_window
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (window first_slot : nat)
      (pairs : list (Validator * nat)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    acs_conductor_lookup_decision
      window (acs_pending_decisions (cls_conductor st)) = Some pairs ->
    In
      (COutputConductor (AcsCOutputAcsPropose window first_slot))
      outputs ->
    window <= acs_current_window (cls_conductor st').
  Proof.
    intros Hhandler Hpending Hproposal.
    destruct tm as [chorus_timer | s | decision_window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_enters_pending_window;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands].
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_proposal_enters_pending_window;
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
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_acs_proposal;
        eauto.
    }
  Qed.

  Lemma cadence_timed_step_proposal_enters_pending_window_for_node
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st st' : CadenceLocalStateT)
      (window first_slot : nat)
      (pairs : list (Validator * nat)) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    @event_outputs CadenceTimedParamsT v
      (COutputConductor
         (AcsCOutputAcsPropose window first_slot))
      ev ->
    acs_conductor_lookup_decision
      window
      (acs_pending_decisions (cls_conductor st)) = Some pairs ->
    window <= acs_current_window (cls_conductor st').
  Proof.
    intros Hstep Hstate Hstate_after Hproposal Hpending.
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
         CadenceTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *;
      autorewrite with timed_network_state in *;
      simpl in Hproposal;
      try contradiction.
    {
      match type of Hproposal with
      | context[match ?commands with [] => _ | _ :: _ => _ end] =>
          destruct commands
      end.
      all: simpl in Hproposal |- *.
      all: destruct Hproposal as [Hdst Hproposal].
      all: subst v.
      all: rewrite update_node_state_eq in Hstate_after.
      all: rewrite Hstate in Hhandler.
      all: cbn in Hhandler.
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
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      all: inversion Hhandler; subst; clear Hhandler.
      all: match goal with
      | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
          inversion H; subst; clear H
      end.
      all: eapply cadence_honest_net_handler_proposal_enters_pending_window;
        eauto.
    }
    {
      destruct Hproposal as [Hv Hproposal].
      subst v.
      rewrite update_node_state_eq in Hstate_after.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           conductor_config acs_decision_delay
           h inp st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      match goal with
      | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
          inversion H; subst; clear H
      end.
      eapply cadence_honest_input_handler_proposal_enters_pending_window;
        eauto.
    }
    {
      destruct Hproposal as [Hv Hproposal].
      subst v.
      rewrite update_node_state_eq in Hstate_after.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           conductor_config acs_decision_delay
           h inp st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      match goal with
      | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
          inversion H; subst; clear H
      end.
      eapply cadence_honest_input_handler_proposal_enters_pending_window;
        eauto.
    }
    {
      destruct Hproposal as [Hv Hproposal].
      subst h.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@cadence_honest_startup_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay v st)
        as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      assert
        (Hsource :
          In
            (AcsCOutputAcsPropose window first_slot)
            (List.map
               (acs_conductor_schedule_open_output conductor_config 0)
               (acs_conductor_initial_window_slots conductor_config))).
      {
        eapply cadence_route_conductor_outputs_acs_propose_source.
        exact Hproposal.
      }
      apply in_map_iff in Hsource.
      destruct Hsource as [schedule_output [Himpossible _Hin]].
      unfold acs_conductor_schedule_open_output in Himpossible.
      discriminate Himpossible.
    }
    {
      destruct Hproposal as [Hv Hproposal].
      subst v.
      rewrite update_node_state_eq in Hstate_after.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (cadence_honest_timer_handler
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
           valid_mvba_input try_fallback_metablock
           conductor_config acs_decision_delay
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st)
        as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      match goal with
      | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
          inversion H; subst; clear H
      end.
      eapply cadence_honest_timer_handler_proposal_enters_pending_window;
        eauto.
    }
  Qed.

  Lemma cadence_feed_chorus_completions_without_completed
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    (forall slot_no,
      ~ In (MOutputCompleted slot_no) mcp_outputs) ->
    cr_conductor
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now mcp_outputs conductor acs) =
      conductor.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Hnone.
    {
      reflexivity.
    }
    destruct mcp_output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block];
      cbn [cadence_feed_chorus_completions].
    all: try (
      apply IH;
      intros slot_no Hin;
      apply (Hnone slot_no);
      simpl;
      right;
      exact Hin).
    exfalso.
    apply (Hnone completed_slot).
    simpl.
    left.
    reflexivity.
  Qed.

  Lemma cadence_feed_chorus_completions_same_current_ready_next_member
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    let routed :=
      @cadence_feed_chorus_completions
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators conductor_config acs_decision_delay
        me now mcp_outputs conductor acs in
    acs_current_window (cr_conductor routed) =
      acs_current_window conductor ->
    acs_conductor_ready
      conductor_config (cr_conductor routed) = true ->
    (exists completed_slot,
      In (MOutputCompleted completed_slot) mcp_outputs) ->
    acs_conductor_member
      (S (acs_current_window conductor))
      (acs_proposed_windows (cr_conductor routed)) = true.
  Proof.
    cbn zeta.
    revert conductor acs.
    induction mcp_outputs as [|mcp_output rest IH];
      intros conductor acs Hcurrent Hready Hcompleted.
    {
      destruct Hcompleted as [completed_slot Hin].
      contradiction.
    }
    destruct mcp_output as
      [finalized_vector
      | current_log
      | speculative_vector
      | opened_slot
      | completed_slot
      | mvba_slot mvba_block].
    all: try (
      cbn [cadence_feed_chorus_completions] in Hcurrent, Hready |- *;
      apply IH;
      [ exact Hcurrent
      | exact Hready
      | destruct Hcompleted as [later Hin];
        exists later;
        simpl in Hin;
        destruct Hin as [Heq | Hin];
        [ discriminate Heq | exact Hin ] ]).
    cbn [cadence_feed_chorus_completions] in Hcurrent, Hready |- *.
    destruct
      (acs_conductor_after_completion
         conductor_config completed_slot now conductor)
      as [conductor_outputs conductor1] eqn:Hcompletion.
    cbn [acs_conductor_handle_input] in Hcurrent, Hready |- *.
    rewrite Hcompletion in Hcurrent, Hready |- *.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now conductor_outputs conductor1 acs)
      as routed eqn:Hrouted.
    simpl in Hcurrent, Hready |- *.
    pose proof
      (acs_conductor_after_completion_current_window_monotone
         completed_slot now conductor Hcompletion)
      as Hcompletion_monotone.
    pose proof
      (cadence_route_conductor_outputs_current_window_monotone
         me now conductor_outputs conductor1 acs)
      as Hroute_monotone.
    rewrite <- Hrouted in Hroute_monotone.
    pose proof
      (cadence_feed_chorus_completions_current_window_monotone
         me now rest (cr_conductor routed) (cr_acs routed))
      as Hrest_monotone.
    assert
      (Hcompletion_current :
        acs_current_window conductor1 =
        acs_current_window conductor) by lia.
    assert
      (Hroute_current :
        acs_current_window (cr_conductor routed) =
        acs_current_window conductor1) by lia.
    assert
      (Hrest_current :
        acs_current_window
          (cr_conductor
             (@cadence_feed_chorus_completions
                Validator Payload Root Chunk MerkleProof Share Sig
                FastCommitCert MvbaCert _
                validators conductor_config acs_decision_delay
                me now rest (cr_conductor routed) (cr_acs routed))) =
        acs_current_window (cr_conductor routed)) by lia.
    destruct
      (acs_conductor_ready conductor_config conductor1)
      eqn:Hready_after_completion.
    {
      assert
        (Hmember_conductor1 :
          acs_conductor_member
            (S (acs_current_window conductor))
            (acs_proposed_windows conductor1) = true).
      {
        eapply
          acs_conductor_after_completion_same_current_ready_next_member;
          eauto.
      }
      assert
        (Hmember_routed :
          acs_conductor_member
            (S (acs_current_window conductor))
            (acs_proposed_windows (cr_conductor routed)) = true).
      {
        rewrite Hrouted.
        rewrite
          (cadence_route_conductor_outputs_proposed_windows
             me now conductor_outputs conductor1 acs).
        exact Hmember_conductor1.
      }
      eapply cadence_feed_chorus_completions_proposed_member_preserved.
      exact Hmember_routed.
    }
    destruct
      (classic
         (exists later,
           In (MOutputCompleted later) rest))
      as [Hrest_completed | Hrest_without_completed].
    {
      pose proof
        (IH
           (cr_conductor routed) (cr_acs routed)
           Hrest_current Hready Hrest_completed)
        as Hmember.
      rewrite Hroute_current, Hcompletion_current in Hmember.
      exact Hmember.
    }
    {
      assert
        (Hrest_state :
          cr_conductor
            (@cadence_feed_chorus_completions
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay
               me now rest (cr_conductor routed) (cr_acs routed)) =
          cr_conductor routed).
      {
        apply cadence_feed_chorus_completions_without_completed.
        intros later Hin.
        apply Hrest_without_completed.
        exists later.
        exact Hin.
      }
      pose proof Hroute_current as Hroute_current_actual.
      rewrite Hrouted in Hroute_current_actual.
      pose proof
        (cadence_route_conductor_outputs_same_current_ready
           me now conductor_outputs conductor1 acs Hroute_current_actual)
        as Hroute_ready.
      rewrite <- Hrouted in Hroute_ready.
      rewrite Hrest_state in Hready.
      rewrite Hroute_ready, Hready_after_completion in Hready.
      discriminate.
    }
  Qed.

  Lemma cadence_finish_chorus_step_same_current_ready_next_member
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    @cadence_finish_chorus_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timers) ->
    acs_current_window (cls_conductor st') =
      acs_current_window conductor ->
    acs_conductor_ready conductor_config (cls_conductor st') = true ->
    (exists completed_slot,
      In (MOutputCompleted completed_slot) mcp_outputs) ->
    acs_conductor_member
      (S (acs_current_window conductor))
      (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hfinish Hcurrent Hready Hcompleted.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (@cadence_feed_chorus_completions
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    destruct routed as
      [routed_outputs routed_conductor routed_acs
       routed_sent routed_timers].
    inversion Hfinish; subst outputs st' sent timers; clear Hfinish.
    simpl in Hcurrent, Hready |- *.
    assert
      (Hcurrent_feed :
        acs_current_window
          (cr_conductor
             (@cadence_feed_chorus_completions
                Validator Payload Root Chunk MerkleProof Share Sig
                FastCommitCert MvbaCert _
                validators conductor_config acs_decision_delay
                me now mcp_outputs conductor acs)) =
        acs_current_window conductor).
    {
      rewrite <- Hrouted.
      exact Hcurrent.
    }
    assert
      (Hready_feed :
        acs_conductor_ready
          conductor_config
          (cr_conductor
             (@cadence_feed_chorus_completions
                Validator Payload Root Chunk MerkleProof Share Sig
                FastCommitCert MvbaCert _
                validators conductor_config acs_decision_delay
                me now mcp_outputs conductor acs)) = true).
    {
      rewrite <- Hrouted.
      exact Hready.
    }
    pose proof
      (cadence_feed_chorus_completions_same_current_ready_next_member
         me now mcp_outputs conductor acs
         Hcurrent_feed Hready_feed Hcompleted)
      as Hmember.
    rewrite <- Hrouted in Hmember.
    exact Hmember.
  Qed.

  Lemma cadence_honest_net_handler_completed_same_current_ready_next_member
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (slot_no : nat) :
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    acs_current_window (cls_conductor st') =
      acs_current_window (cls_conductor st) ->
    acs_conductor_ready conductor_config (cls_conductor st') = true ->
    acs_conductor_member
      (S (acs_current_window (cls_conductor st)))
      (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hhandler Hin Hcurrent Hready.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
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
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      eapply cadence_finish_chorus_step_same_current_ready_next_member;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus;
        eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_completed_same_current_ready_next_member
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (slot_no : nat) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    acs_current_window (cls_conductor st') =
      acs_current_window (cls_conductor st) ->
    acs_conductor_ready conductor_config (cls_conductor st') = true ->
    acs_conductor_member
      (S (acs_current_window (cls_conductor st)))
      (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hhandler Hin Hcurrent Hready.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      apply cadence_mapped_chorus_output_inv in Hin.
      unfold honest_input_handler in Hchorus.
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) (cls_chorus st)));
        inversion Hchorus; subst; clear Hchorus;
        simpl in Hin;
        contradiction.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      eapply cadence_finish_chorus_step_same_current_ready_next_member;
        eauto.
    }
  Qed.

  Lemma cadence_honest_timer_handler_completed_same_current_ready_next_member
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (slot_no : nat) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputCompleted slot_no)) outputs ->
    acs_current_window (cls_conductor st') =
      acs_current_window (cls_conductor st) ->
    acs_conductor_ready conductor_config (cls_conductor st') = true ->
    acs_conductor_member
      (S (acs_current_window (cls_conductor st)))
      (acs_proposed_windows (cls_conductor st')) = true.
  Proof.
    intros Hhandler Hin Hcurrent Hready.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      eapply cadence_finish_chorus_step_same_current_ready_next_member;
        eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputCompleted slot_no) Hfinish Hin)
        as Hmcp_out.
      eapply cadence_finish_chorus_step_same_current_ready_next_member;
        eauto.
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
        as [[cadence_outputs st_final] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timers; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus;
        eauto.
    }
  Qed.

  Lemma cadence_timed_step_completed_same_current_ready_next_member
      (net net' : CadenceNetworkT) (ev : CadenceEventT)
      (v : Validator) (st : CadenceLocalStateT) (slot_no : nat) :
    @timed_step CadenceTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs
      CadenceTimedParamsT v
      (COutputChorus (MOutputCompleted slot_no)) ev ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      (acs_current_window (cls_conductor st') =
         acs_current_window (cls_conductor st) ->
       acs_conductor_ready conductor_config (cls_conductor st') = true ->
       acs_conductor_member
         (S (acs_current_window (cls_conductor st)))
         (acs_proposed_windows (cls_conductor st')) = true).
  Proof.
    intros Hstep Hstate Hout.
    eapply
      (cadence_timed_step_chorus_output_matches_pre_post_state
         (fun st0 st1 =>
           acs_current_window (cls_conductor st1) =
             acs_current_window (cls_conductor st0) ->
           acs_conductor_ready
             conductor_config (cls_conductor st1) = true ->
           acs_conductor_member
             (S (acs_current_window (cls_conductor st0)))
             (acs_proposed_windows (cls_conductor st1)) = true)
         (MOutputCompleted slot_no) v).
    {
      intros now me src msg st0 st1 outputs sent
        Hhandler Hin Hcurrent Hready.
      eapply cadence_honest_net_handler_completed_same_current_ready_next_member;
        eauto.
    }
    {
      intros me inp st0 st1 outputs sent
        Hhandler Hin Hcurrent Hready.
      eapply cadence_honest_input_handler_completed_same_current_ready_next_member;
        eauto.
    }
    {
      intros me st0 st1 outputs sent timers
        Hhandler Hin _Hcurrent _Hready.
      exfalso.
      eapply cadence_honest_startup_handler_no_chorus_output;
        eauto.
    }
    {
      intros now me tm st0 st1 outputs sent timers
        Hhandler Hin Hcurrent Hready.
      eapply cadence_honest_timer_handler_completed_same_current_ready_next_member;
        eauto.
    }
    {
      exact Hstep.
    }
    {
      exact Hstate.
    }
    {
      exact Hout.
    }
  Qed.

End McpCadenceLivenessProofs.
