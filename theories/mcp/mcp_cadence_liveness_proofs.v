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

  (**
    A recurring timer cannot stop immediately before an arbitrary cutoff.

    The premises contain only generic clock/scheduler facts and the local
    recurrence rule: every firing no later than [cutoff] schedules the next
    instance.  The proof chooses the latest bounded-deadline schedule event at
    or before [cutoff].  A firing of that instance before the cutoff would
    itself be a strictly later schedule event, contradicting latestness.
    Consequently either the instance has already fired after the cutoff or
    bounded timer fairness supplies such a firing.
  *)
  Lemma recurring_timer_fires_strictly_after_cutoff
      (Eligible : name -> Prop)
      (tr : list EventT) (end_time : GlobalTime)
      (clock_skew timer_lag retry_delay cutoff : nat)
      (v : name) (tm : timer_payload)
      (initial_deadline : LocalTime) (ev_initial : EventT) :
    @bounded_clock_skew timed_params Eligible clock_skew ->
    @bounded_local_timer_fairness
      timed_params timer_lag tr end_time ->
    Eligible v ->
    In ev_initial tr ->
    @event_schedules_timer timed_params
      v initial_deadline tm ev_initial ->
    te_time ev_initial <= cutoff ->
    initial_deadline <= cutoff + clock_skew + retry_delay ->
    0 < retry_delay ->
    (forall ev,
      In ev tr ->
      @event_timer timed_params v tm ev ->
      te_time ev <= cutoff ->
      @event_schedules_timer timed_params
        v (local_time v (te_time ev) + retry_delay) tm ev) ->
    cutoff + 2 * clock_skew + retry_delay + timer_lag <= end_time ->
    exists ev_fire,
      In ev_fire tr /\
      @event_timer timed_params v tm ev_fire /\
      cutoff < te_time ev_fire /\
      te_time ev_fire <=
        cutoff + 2 * clock_skew + retry_delay + timer_lag.
  Proof.
    intros Hskew Hfair Heligible Hin_initial Hinitial
      Hinitial_time Hinitial_deadline Hretry_positive Hretry Hend.
    set
      (candidate :=
        fun ev : EventT =>
          exists deadline,
            @event_schedules_timer timed_params v deadline tm ev /\
            te_time ev <= cutoff /\
            deadline <= cutoff + clock_skew + retry_delay).
    set
      (candidate_dec :=
        fun ev : EventT =>
          if excluded_middle_informative (candidate ev)
          then true
          else false).
    set (candidates := List.filter candidate_dec tr).
    assert (Hinitial_candidate : candidate ev_initial).
    {
      exists initial_deadline.
      repeat split; assumption.
    }
    assert (Hin_initial_candidates : In ev_initial candidates).
    {
      subst candidates.
      apply List.filter_In.
      split.
      {
        exact Hin_initial.
      }
      {
        unfold candidate_dec.
        destruct (excluded_middle_informative (candidate ev_initial))
          as [_ | Hnot_candidate].
        {
          reflexivity.
        }
        {
          contradiction.
        }
      }
    }
    assert (Hcandidates_nonempty : candidates <> []).
    {
      intros Hempty.
      rewrite Hempty in Hin_initial_candidates.
      contradiction.
    }
    destruct
      (timed_event_list_latest Hcandidates_nonempty)
      as [ev_latest [Hin_latest Hlatest]].
    assert (Hin_latest_trace : In ev_latest tr).
    {
      subst candidates.
      apply List.filter_In in Hin_latest.
      exact (proj1 Hin_latest).
    }
    assert (Hlatest_candidate : candidate ev_latest).
    {
      subst candidates.
      apply List.filter_In in Hin_latest.
      destruct Hin_latest as [_ Hselected].
      unfold candidate_dec in Hselected.
      destruct (excluded_middle_informative (candidate ev_latest))
        as [Hcandidate | Hnot_candidate].
      {
        exact Hcandidate.
      }
      {
        discriminate.
      }
    }
    destruct Hlatest_candidate as
      [latest_deadline [Hlatest_schedule
        [Hlatest_time Hlatest_deadline]]].
    assert
      (Hcandidate_latest :
        forall ev,
          In ev tr ->
          candidate ev ->
          te_time ev <= te_time ev_latest).
    {
      intros ev Hin Hcandidate.
      apply Hlatest.
      subst candidates.
      apply List.filter_In.
      split.
      {
        exact Hin.
      }
      {
        unfold candidate_dec.
        destruct (excluded_middle_informative (candidate ev))
          as [_ | Hnot_candidate].
        {
          reflexivity.
        }
        {
          contradiction.
        }
      }
    }
    set
      (due_time :=
        Nat.max (S cutoff) (latest_deadline + clock_skew)).
    assert (Hlatest_due : te_time ev_latest <= due_time).
    {
      subst due_time.
      lia.
    }
    assert (Hdeadline_due : latest_deadline <= local_time v due_time).
    {
      destruct (Hskew v due_time Heligible) as [_ Hclock_slow].
      subst due_time.
      lia.
    }
    assert
      (Hdue_bound :
        due_time + timer_lag <=
        cutoff + 2 * clock_skew + retry_delay + timer_lag).
    {
      subst due_time.
      lia.
    }
    assert (Hdue_end : due_time + timer_lag <= end_time).
    {
      eapply Nat.le_trans.
      {
        exact Hdue_bound.
      }
      {
        exact Hend.
      }
    }
    destruct
      (classic
         (@timer_fired_after_schedule_before
            timed_params v tm due_time ev_latest tr))
      as [Halready | Hpending].
    {
      destruct Halready as
        [ev_fire [Hin_fire [Htimer [Hafter Hbefore]]]].
      destruct (le_gt_dec (te_time ev_fire) cutoff) as [Hbefore_cutoff | Hafter_cutoff].
      {
        assert (Hfire_candidate : candidate ev_fire).
        {
          exists (local_time v (te_time ev_fire) + retry_delay).
          split.
          {
            eapply Hretry; eauto.
          }
          split.
          {
            exact Hbefore_cutoff.
          }
          {
            destruct (Hskew v (te_time ev_fire) Heligible)
              as [Hclock_fast _].
            lia.
          }
        }
        pose proof
          (Hcandidate_latest ev_fire Hin_fire Hfire_candidate)
          as Hnot_later.
        lia.
      }
      {
        exists ev_fire.
        repeat split; try assumption.
        eapply Nat.le_trans.
        {
          apply Nat.lt_le_incl.
          exact Hbefore.
        }
        {
          eapply Nat.le_trans.
          {
            apply Nat.le_add_r.
          }
          {
            exact Hdue_bound.
          }
        }
      }
    }
    {
      destruct
        (Hfair
           v latest_deadline tm ev_latest due_time
           Hin_latest_trace Hlatest_schedule Hlatest_due Hdeadline_due
           Hpending Hdue_end)
        as [ev_fire [Hin_fire [Htimer [Hdue Hupper]]]].
      exists ev_fire.
      repeat split; try assumption.
      {
        subst due_time.
        lia.
      }
      {
        eapply Nat.le_trans.
        {
          exact Hupper.
        }
        {
          exact Hdue_bound.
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
    @VoteMessage Validator Root Chunk MerkleProof Share Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Sig.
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
    SlotT -> Validator -> Root -> Validator -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT -> @ProposalVector Validator Payload.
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
      decrypt_share recover_proposals fallback_decoded_root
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
      decrypt_share recover_proposals fallback_decoded_root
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
           decrypt_share recover_proposals fallback_decoded_root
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
      validators recover_proposals
      sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
           validators recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
           validators recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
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
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_mvba_input
           try_fast_commit_certificate try_fallback_metablock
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
           recover_proposals sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate conductor_config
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
           decrypt_share recover_proposals fallback_decoded_root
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
              decrypt_share recover_proposals fallback_decoded_root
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
           validators recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           v inp st)
        as input_result eqn:Hhonest.
      destruct input_result as [[outputs_h st_h] sent_h].
      cbn in Hhandler.
      inversion Hhandler; subst.
      assert
        (Hhonest_handler :
          cadence_honest_input_handler
            validators recover_proposals
            sign_fallback_entry sign_commit_entries
            valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
           validators recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
           conductor_config acs_decision_delay
           v inp st)
        as input_result eqn:Hhonest.
      destruct input_result as [[outputs_h st_h] sent_h].
      cbn in Hhandler.
      inversion Hhandler; subst.
      assert
        (Hhonest_handler :
          cadence_honest_input_handler
            validators recover_proposals
            sign_fallback_entry sign_commit_entries
            valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
           decrypt_share recover_proposals fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
           try_fast_commit_certificate try_fallback_metablock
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
      recover_proposals sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate me s chorus =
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
        (finalization_certificate_for
           s
           (mls_finalization_certificates
              (open_slot_and_skip_lower s chorus))) as [retained|].
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate retained).
        {
          intros Hhandler _Hopened.
          inversion Hhandler; subst.
          simpl.
          auto.
        }
        {
          intros Hhandler _Hopened.
          inversion Hhandler; subst.
          simpl.
          auto.
        }
      }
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
      recover_proposals sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate conductor_config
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
           recover_proposals sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate me
           (acs_slot_at conductor_config scheduled_slot_no) chorus)
        as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
      destruct
        (cadence_open_scheduled_prefix
           validators network_delta phase_gap clock_epsilon
           recover_proposals sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate conductor_config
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
            eapply cadence_open_chorus_slot_opened_output_eq; eauto.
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
            eapply cadence_open_chorus_slot_opened_output_eq; eauto.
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
           recover_proposals sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate conductor_config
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
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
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
         recover_proposals sign_fallback_entry sign_commit_entries
         valid_fast_commit_certificate conductor_config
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

  (**
    The composed Cadence handler preserves the Chorus MVBA retry command.

    This is a handler equation, not a liveness assumption: when the inner
    Chorus MVBA timer leaves its slot unresolved, the retry scheduled by
    [honest_timer_handler] appears in the composed timer-command result as a
    [CTimerChorus] command.
  *)
  Lemma cadence_honest_mvba_timer_schedules_retry_if_unresolved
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
      valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerChorus (MTimerMvba s)) st =
      (outputs, st', sent, timer_commands) ->
    slot_resolved s (cls_chorus st') = false ->
    In
      (ScheduleTimerAt
         (now + retry_interval) (CTimerChorus (MTimerMvba s)))
      timer_commands.
  Proof.
    cbn [cadence_honest_timer_handler].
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
         now me (MTimerMvba s) (cls_chorus st))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
      eqn:Hchorus.
    destruct
      (@cadence_finish_chorus_step
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor st) (cls_acs st))
      as [[[cadence_outputs st_final] routed_sent] routed_timers]
      eqn:Hfinish.
    intros Hhandler Hunresolved.
    inversion Hhandler; subst; clear Hhandler.
    unfold cadence_finish_chorus_step in Hfinish.
    inversion Hfinish; subst; clear Hfinish.
    simpl in Hunresolved.
    assert
      (Hretry :
        In
          (ScheduleTimerAt
             (now + retry_interval) (MTimerMvba s))
          mcp_timer_commands).
    {
      eapply mcp_liveness_mvba_timer_schedules_retry_if_unresolved.
      {
        exact Hchorus.
      }
      {
        exact Hunresolved.
      }
    }
    apply in_or_app.
    left.
    unfold wrap_mcp_timer_commands.
    change
      (In
         (wrap_mcp_timer_command
            (ScheduleTimerAt
               (now + retry_interval) (MTimerMvba s)))
         (List.map wrap_mcp_timer_command mcp_timer_commands)).
    apply in_map.
    exact Hretry.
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
      recover_proposals sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate me opened st =
      (outputs, st', sent, commands) ->
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators recover_proposals
      sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      me (MInputOpenSlot opened) st = (outputs, st', sent).
  Proof using Type valid_mvba_input valid_mvba_certificate.
    intros Hopen.
    unfold cadence_open_chorus_slot, honest_input_handler in Hopen |- *.
    destruct (slot_opened opened st || slot_resolved opened st).
    {
      inversion Hopen; subst; clear Hopen.
      reflexivity.
    }
    destruct
      (finalization_certificate_for
         opened
         (mls_finalization_certificates
            (open_slot_and_skip_lower opened st))) as [retained|].
    {
      destruct
        (retained_finalization_certificate_valid
           validators sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate retained);
        inversion Hopen; subst; clear Hopen;
        reflexivity.
    }
    inversion Hopen; subst; clear Hopen.
    reflexivity.
  Qed.

  Lemma cadence_liveness_open_chorus_slot_slot_state_transition
      (me : Validator) (opened target : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      validators network_delta phase_gap clock_epsilon
      recover_proposals sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate me opened st =
      (outputs, st', sent, commands) ->
    get_slot_state target st' = get_slot_state target st \/
    get_slot_state target st' =
      mark_slot_finalized (get_slot_state target st).
  Proof using Type valid_mvba_input valid_mvba_certificate.
    intros Hopen.
    eapply mcp_liveness_honest_input_handler_slot_state_transition.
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
      recover_proposals sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate conductor_config
      me target_slot_no scheduled_slots st =
      (outputs, st', sent, commands) ->
    get_slot_state target st' = get_slot_state target st \/
    get_slot_state target st' =
      mark_slot_finalized (get_slot_state target st).
  Proof using Type valid_mvba_input valid_mvba_certificate.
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
             recover_proposals sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate me
             (acs_slot_at conductor_config slot_no) st)
          as [[[first_outputs first_state] first_sent] first_commands]
          eqn:Hfirst.
        destruct
          (cadence_open_scheduled_prefix
             validators network_delta phase_gap clock_epsilon
             recover_proposals sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate conductor_config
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
             recover_proposals sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate conductor_config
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
      decrypt_share recover_proposals fallback_decoded_root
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
           decrypt_share recover_proposals fallback_decoded_root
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
      validators recover_proposals
      sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
           validators recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
           validators recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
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
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_mvba_input
           try_fast_commit_certificate try_fallback_metablock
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
           recover_proposals sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate conductor_config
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
             decrypt_share recover_proposals fallback_decoded_root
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
             validators recover_proposals
             sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
             validators recover_proposals
             sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
             decrypt_share recover_proposals fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
             try_fast_commit_certificate try_fallback_metablock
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
        decrypt_share recover_proposals fallback_decoded_root
        sign_proposal_root sign_entry sign_fallback_entry
        sign_fallback_slot sign_commit_entries
        valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
        try_fast_commit_certificate try_fallback_metablock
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
           decrypt_share recover_proposals fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
           try_fast_commit_certificate try_fallback_metablock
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

  (**
    A real composed MVBA-timer event schedules the next retry whenever the slot
    has not yet completed or been skipped in the public Cadence trace.

    The proof derives the unresolved post-handler state from the executable
    state's completion/skip provenance lemmas, then applies
    [cadence_honest_mvba_timer_schedules_retry_if_unresolved].
  *)
  Lemma cadence_liveness_mvba_timer_event_schedules_retry_if_unresolved
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v : Validator) (s : SlotT) (ev : CadenceEventT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    @cadence_honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer
      CadenceTimedParamsT v (CTimerChorus (MTimerMvba s)) ev ->
    ~ cadence_slot_completed_by_time
        tr (te_time ev) v (slot_number s) ->
    ~ cadence_slot_skipped_by_time
        tr (te_time ev) v (slot_number s) ->
    @event_schedules_timer CadenceTimedParamsT
      v
      (local_clock v (te_time ev) + retry_interval)
      (CTimerChorus (MTimerMvba s)) ev.
  Proof.
    intros Hexec Hhonest Hin Htimer Hnot_completed Hnot_skipped.
    destruct
      (cadence_liveness_honest_timer_event_split_with_state
         (tr:=tr) (net:=net) (v:=v)
         (CTimerChorus (MTimerMvba s)) ev
         Hexec Hhonest Hin Htimer)
      as
        (pre & post & net_before & net_after & st_before & outputs
         & st_after & sent & timer_commands & new_packets
         & _next_id & _next_id'
         & Htr & Hprefix & Hstep & Hsuffix & Hstate_before
         & Hstate_after & Hkind & Hhandler & _Htag).
    unfold cadence_honest_node in Hhonest.
    assert
      (Hcompleted_before :
        slot_number_completed
          (slot_number s)
          (mls_completed_slots (cls_chorus st_before)) = false).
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
        exact Hstep.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hnot_completed.
      }
    }
    assert
      (Hskipped_before :
        slot_number_skipped
          (slot_number s)
          (mls_skipped_slots (cls_chorus st_before)) = false).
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
        exact Hstep.
      }
      {
        exact Hsuffix.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstate_before.
      }
      {
        exact Hnot_skipped.
      }
    }
    assert
      (Hcompleted_after :
        slot_number_completed
          (slot_number s)
          (mls_completed_slots (cls_chorus st_after)) = false).
    {
      destruct
        (slot_number_completed
           (slot_number s)
           (mls_completed_slots (cls_chorus st_after)))
      eqn:Hcompleted_after.
      {
        assert
          (Hsource :
            cadence_completed_slots_source st_before outputs st_after).
        {
          eapply
            (cadence_honest_timer_handler_completed_slots_source
               validators network_delta phase_gap clock_epsilon
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot sign_commit_entries
               valid_fast_metablock valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate
               try_fast_commit_certificate try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock v (te_time ev)) v
               (CTimerChorus (MTimerMvba s)) st_before).
          exact Hhandler.
        }
        destruct
          (Hsource (slot_number s) Hcompleted_after)
          as [Hcompleted_before' | Hcompleted_output].
        {
          rewrite Hcompleted_before in Hcompleted_before'.
          discriminate.
        }
        {
          exfalso.
          apply Hnot_completed.
          exists ev.
          repeat split; try assumption.
          {
            apply Nat.le_refl.
          }
          {
            destruct ev as [event_time event_kind].
            cbn in Hkind |- *.
            subst event_kind.
            cbn.
            split.
            {
              reflexivity.
            }
            {
              exact Hcompleted_output.
            }
          }
        }
      }
      {
        reflexivity.
      }
    }
    assert
      (Hskipped_after :
        slot_number_skipped
          (slot_number s)
          (mls_skipped_slots (cls_chorus st_after)) = false).
    {
      destruct
        (slot_number_skipped
           (slot_number s)
           (mls_skipped_slots (cls_chorus st_after)))
      eqn:Hskipped_after.
      {
        assert
          (Hsource :
            cadence_skipped_slots_source st_before outputs st_after).
        {
          eapply
            (cadence_honest_timer_handler_skipped_slots_source
               validators network_delta phase_gap clock_epsilon
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot sign_commit_entries
               valid_fast_metablock valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate
               try_fast_commit_certificate try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock v (te_time ev)) v
               (CTimerChorus (MTimerMvba s)) st_before).
          exact Hhandler.
        }
        destruct
          (Hsource (slot_number s) Hskipped_after)
          as
            [Hskipped_before'
            | [opened [Hlt [Hnot_opened
                [Hnot_completed_before Hopened_output]]]]].
        {
          rewrite Hskipped_before in Hskipped_before'.
          discriminate.
        }
        {
          exfalso.
          apply Hnot_skipped.
          eapply cadence_skipped_observation_by_time.
          {
            exact Hhonest.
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
            apply Nat.le_refl.
          }
          {
            exact Hstate_before.
          }
          {
            exact Hstate_after.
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
            exact Hnot_completed_before.
          }
          {
            destruct ev as [event_time event_kind].
            cbn in Hkind |- *.
            subst event_kind.
            cbn.
            split.
            {
              reflexivity.
            }
            {
              exact Hopened_output.
            }
          }
        }
      }
      {
        reflexivity.
      }
    }
    assert (Hresolved_after : slot_resolved s (cls_chorus st_after) = false).
    {
      unfold slot_resolved, slot_number_resolved.
      rewrite Hcompleted_after, Hskipped_after.
      reflexivity.
    }
    assert
      (Hretry :
        In
          (ScheduleTimerAt
             (local_clock v (te_time ev) + retry_interval)
             (CTimerChorus (MTimerMvba s)))
          timer_commands).
    {
      eapply cadence_honest_mvba_timer_schedules_retry_if_unresolved.
      {
        exact Hhandler.
      }
      {
        exact Hresolved_after.
      }
    }
    unfold event_schedules_timer.
    exists timer_commands.
    split.
    {
      destruct ev as [event_time event_kind].
      cbn in Hkind |- *.
      subst event_kind.
      cbn.
      split; reflexivity.
    }
    {
      exact Hretry.
    }
  Qed.

  (**
    An opened, unresolved slot cannot stop retrying before [cutoff].  The
    initial MVBA command comes from the executable open-slot handler, and each
    unresolved firing schedules the next command.  Generic bounded timer
    fairness therefore supplies a firing strictly after [cutoff].
  *)
  Lemma cadence_unresolved_opened_slot_retries_after_cutoff
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (clock_skew timer_lag cutoff : nat)
      (v : Validator) (slot_no : nat) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @bounded_clock_skew
      CadenceTimedParamsT
      (@cadence_honest_node Validator node_is_honest)
      clock_skew ->
    @bounded_local_timer_fairness
      CadenceTimedParamsT timer_lag tr (tn_time net) ->
    @cadence_honest_node Validator node_is_honest v ->
    cadence_slot_number_opened_by_time tr cutoff v slot_no ->
    ~ cadence_slot_completed_by_time tr cutoff v slot_no ->
    ~ cadence_slot_skipped_by_time tr cutoff v slot_no ->
    (forall opened : SlotT,
      slot_number opened = slot_no ->
      slot_deadline opened + 2 * phase_gap + clock_epsilon <=
        cutoff + clock_skew + retry_interval) ->
    cutoff + 2 * clock_skew + retry_interval + timer_lag <=
      tn_time net ->
    exists opened ev_fire,
      slot_number opened = slot_no /\
      cadence_slot_opened_by_time tr cutoff v opened /\
      In ev_fire tr /\
      @event_timer CadenceTimedParamsT
        v (CTimerChorus (MTimerMvba opened)) ev_fire /\
      cutoff < te_time ev_fire /\
      te_time ev_fire <=
        cutoff + 2 * clock_skew + retry_interval + timer_lag.
  Proof.
    intros Hexec Hsafety Hskew Hfair Hhonest Hopened
      Hnot_completed Hnot_skipped Hdeadline Hend.
    destruct
      (cadence_opened_observation_schedules_mvba
         (tr:=tr) (net:=net) (v:=v) (t:=cutoff) (slot_no:=slot_no)
         Hexec Hsafety Hhonest Hopened)
      as (opened & ev_initial & Hslot & Hopened_exact & Hin_initial
          & Hinitial_time & Hinitial_schedule).
    assert
      (Hnot_completed_opened :
        ~ cadence_slot_completed_by_time
            tr cutoff v (slot_number opened)).
    {
      rewrite Hslot.
      exact Hnot_completed.
    }
    assert
      (Hnot_skipped_opened :
        ~ cadence_slot_skipped_by_time
            tr cutoff v (slot_number opened)).
    {
      rewrite Hslot.
      exact Hnot_skipped.
    }
    assert
      (Hretry :
        forall ev,
          In ev tr ->
          @event_timer CadenceTimedParamsT
            v (CTimerChorus (MTimerMvba opened)) ev ->
          te_time ev <= cutoff ->
          @event_schedules_timer CadenceTimedParamsT
            v (local_clock v (te_time ev) + retry_interval)
            (CTimerChorus (MTimerMvba opened)) ev).
    {
      intros ev Hin Htimer Htime.
      eapply cadence_liveness_mvba_timer_event_schedules_retry_if_unresolved.
      {
        exact Hexec.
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
      {
        intros Hcompleted.
        apply Hnot_completed_opened.
        destruct Hcompleted as
          [ev_completed [Hin_completed [Hcompleted_time Hcompleted_output]]].
        exists ev_completed.
        split.
        {
          exact Hin_completed.
        }
        split.
        {
          lia.
        }
        {
          exact Hcompleted_output.
        }
      }
      {
        intros Hskipped.
        apply Hnot_skipped_opened.
        destruct Hskipped as
          [higher [ev_open
            [Hhigher [Hin_open [Hopen_time
              [Hopen_output [Hno_open Hno_completed]]]]]]].
        exists higher, ev_open.
        repeat split; try assumption.
        lia.
      }
    }
    destruct
      (recurring_timer_fires_strictly_after_cutoff
         (timed_params:=CadenceTimedParamsT)
         (Eligible:=@cadence_honest_node Validator node_is_honest)
         (tr:=tr) (end_time:=tn_time net)
         (clock_skew:=clock_skew) (timer_lag:=timer_lag)
         (retry_delay:=retry_interval) (cutoff:=cutoff)
         (v:=v) (tm:=CTimerChorus (MTimerMvba opened))
         (initial_deadline:=
            slot_deadline opened + 2 * phase_gap + clock_epsilon)
         (ev_initial:=ev_initial)
         Hskew Hfair Hhonest Hin_initial Hinitial_schedule
         Hinitial_time (Hdeadline opened Hslot)
         ltac:(unfold retry_interval; lia)
         Hretry Hend)
      as [ev_fire [Hin_fire [Htimer [Hafter Hupper]]]].
    exists opened, ev_fire.
    repeat split; assumption.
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

  (**
    A composed Chorus MVBA retry broadcasts the validator's stored first-round
    vote.  This follows directly from [retry_slot_messages] in the executable
    inner timer handler and [wrap_mcp_sent] in the Cadence wrapper.
  *)
  Lemma cadence_honest_mvba_timer_rebroadcasts_stored_vote
      (now : LocalTime) (me dst : Validator) (s : SlotT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT))
      (vote : VoteMessageT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerChorus (MTimerMvba s)) st =
      (outputs, st', sent, timer_commands) ->
    own_vote_message me s
      (get_slot_state s (cls_chorus st')) = Some vote ->
    In dst validators ->
    In (dst, CMsgChorus (MMsgVote vote)) sent.
  Proof using Type.
    cbn [cadence_honest_timer_handler].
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
         now me (MTimerMvba s) (cls_chorus st))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
      eqn:Hchorus.
    destruct
      (@cadence_finish_chorus_step
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor st) (cls_acs st))
      as [[[cadence_outputs st_final] routed_sent] routed_timers]
      eqn:Hfinish.
    intros Hhandler Hstored Hdst.
    inversion Hhandler; subst; clear Hhandler.
    unfold cadence_finish_chorus_step in Hfinish.
    inversion Hfinish; subst; clear Hfinish.
    unfold honest_timer_handler, slot_phase_timer_step in Hchorus.
    destruct
      (slot_phase_step
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot valid_fast_metablock valid_mvba_input
         try_fallback_metablock me now s (cls_chorus st))
      as [[mcp_outputs' chorus_after] mcp_sent'] eqn:Hphase.
    inversion Hchorus; subst; clear Hchorus.
    apply in_or_app.
    left.
    unfold wrap_mcp_sent.
    apply in_map_iff.
    exists (dst, MMsgVote vote).
    split.
    {
      reflexivity.
    }
    apply in_or_app.
    right.
    unfold retry_slot_messages.
    apply in_or_app.
    left.
    unfold retry_stored_message.
    cbn in Hstored.
    rewrite Hstored.
    apply mcp_liveness_broadcast_in.
    exact Hdst.
  Qed.

  (**
    Exact vote evidence in a slot state makes the executable retry lookup
    succeed.  The premise uses [vote_seen], which identifies votes by slot and
    voter, just as the receive handler's deduplication rule does.
  *)
  Lemma cadence_own_vote_message_exists_from_vote_seen
      (me : Validator) (s : SlotT) (slot_state : McpSlotState)
      (vote : VoteMessageT) :
    vote_seen vote (mss_votes slot_state) = true ->
    vote_message_voter vote = me ->
    vote_message_slot vote = s ->
    exists stored,
      own_vote_message me s slot_state = Some stored.
  Proof.
    intros Hseen Hvoter Hslot.
    unfold vote_seen in Hseen.
    apply List.existsb_exists in Hseen.
    destruct Hseen as [stored [Hin Hmatches]].
    apply decidable.bool_decide_eq_true_1 in Hmatches.
    destruct Hmatches as [Hstored_slot Hstored_voter].
    unfold own_vote_message.
    induction (mss_votes slot_state) as [|old rest IH].
    {
      contradiction.
    }
    {
      simpl in Hin |- *.
      destruct Hin as [Heq | Hin].
      {
        subst old.
        rewrite decidable.bool_decide_eq_true_2.
        {
          eexists.
          reflexivity.
        }
        {
          split.
          {
            etransitivity.
            {
              exact Hstored_voter.
            }
            {
              exact Hvoter.
            }
          }
          {
            etransitivity.
            {
              exact Hstored_slot.
            }
            {
              exact Hslot.
            }
          }
        }
      }
      {
        destruct
          (decidable.bool_decide
             (vote_message_voter old = me /\
              vote_message_slot old = s)).
        {
          eexists.
          reflexivity.
        }
        {
          apply IH.
          exact Hin.
        }
      }
    }
  Qed.

  Definition own_slot_vote_reflected
      (me : Validator) (s : SlotT) (slot_state : McpSlotState) : Prop :=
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
      decrypt_share recover_proposals fallback_decoded_root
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
           decrypt_share recover_proposals fallback_decoded_root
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
      validators recover_proposals
      sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    own_slot_vote_reflected me s (get_slot_state s st) ->
    own_slot_vote_reflected me s (get_slot_state s st').
  Proof using Type.
    intros Hhandler Hreflected Hvoted_after.
    pose proof
      (mcp_liveness_honest_input_handler_preserves_own_vote_sent
         validators recover_proposals
         sign_fallback_entry sign_commit_entries
         valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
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
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_mvba_input
           try_fast_commit_certificate try_fallback_metablock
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
      decrypt_share recover_proposals fallback_decoded_root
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
           decrypt_share recover_proposals fallback_decoded_root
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
      validators recover_proposals
      sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
           validators recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
           validators recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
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
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_mvba_input
           try_fast_commit_certificate try_fallback_metablock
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
           recover_proposals sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate conductor_config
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
             decrypt_share recover_proposals fallback_decoded_root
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
             validators recover_proposals
             sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
             validators recover_proposals
             sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
             decrypt_share recover_proposals fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
             try_fast_commit_certificate try_fallback_metablock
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

  (**
    The executable [mss_own_vote_sent] flag of an honest Cadence node always
    names a vote for that node and slot that remains in the inner Chorus state.
  *)
  Lemma cadence_initialized_own_vote_sent_implies_own_vote_message
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (s : SlotT) (v : Validator) (st : CadenceLocalStateT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    @cadence_honest_node Validator node_is_honest v ->
    tn_state net v =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert CadenceByzantineData st) ->
    mss_own_vote_sent
      (get_slot_state s (cls_chorus st)) = true ->
    exists vote,
      own_vote_message
        v s (get_slot_state s (cls_chorus st)) = Some vote.
  Proof using Type validators_all.
    intros Hexec Hhonest Hstate Hvoted.
    pose proof
      (cadence_liveness_initialized_own_slot_vote_reflected
         (tr:=tr) (net:=net) (v:=v) s (st:=st)
         Hhonest Hexec Hstate)
      as Hreflected.
    destruct
      (Hreflected Hvoted)
      as (vote & Hvote_slot & Hvote_voter & Hseen).
    eapply cadence_own_vote_message_exists_from_vote_seen.
    {
      exact Hseen.
    }
    {
      exact Hvote_voter.
    }
    {
      exact Hvote_slot.
    }
  Qed.

  (**
    At an MVBA retry, an active honest node sends a first-round vote to every
    validator.  If the node had not voted, [slot_phase_step] creates the vote;
    otherwise [retry_slot_messages] re-broadcasts the exact retained vote.
  *)
  Lemma cadence_honest_mvba_timer_sends_vote
      (now : LocalTime) (me dst : Validator) (s : SlotT)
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
      valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerChorus (MTimerMvba s)) st =
      (outputs, st', sent, timer_commands) ->
    active_participating s (cls_chorus st) = true ->
    slot_deadline s <= now ->
    own_slot_vote_reflected
      me s (get_slot_state s (cls_chorus st)) ->
    In dst validators ->
    exists vote : VoteMessageT,
      vote_message_slot vote = s /\
      vote_message_voter vote = me /\
      In (dst, CMsgChorus (MMsgVote vote)) sent.
  Proof using Type validators_all.
    intros Hhandler Hactive Hdeadline Hreflected Hdst.
    pose proof Hhandler as Hhandler_original.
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
         now me (MTimerMvba s) (cls_chorus st))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
      eqn:Hchorus.
    destruct
      (@cadence_finish_chorus_step
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor st) (cls_acs st))
      as [[[cadence_outputs st_final] routed_sent] routed_timers]
      eqn:Hfinish.
    inversion Hhandler; subst; clear Hhandler.
    destruct
      (mss_own_vote_sent (get_slot_state s (cls_chorus st)))
      eqn:Hvoted.
    {
      destruct (Hreflected Hvoted)
        as (vote & Hslot & Hvoter & Hseen).
      assert
        (Hseen_after :
          vote_seen vote (mss_votes (get_slot_state s chorus')) = true).
      {
        eapply mcp_liveness_honest_timer_handler_preserves_vote_seen.
        {
          exact Hchorus.
        }
        {
          exact Hseen.
        }
      }
      destruct
        (cadence_own_vote_message_exists_from_vote_seen
           (get_slot_state s chorus') vote
           Hseen_after Hvoter Hslot)
        as (stored & Hstored).
      pose proof (mcp_protocol_proofs.own_vote_message_some me s _ Hstored)
        as (Hstored_voter & Hstored_slot).
      exists stored.
      split; [ exact Hstored_slot | ].
      split; [ exact Hstored_voter | ].
      eapply cadence_honest_mvba_timer_rebroadcasts_stored_vote.
      {
        exact Hhandler_original.
      }
      {
        rewrite (cadence_liveness_finish_chorus_step_chorus Hfinish).
        exact Hstored.
      }
      {
        exact Hdst.
      }
    }
    {
      exists
        (vote_message_for decrypt_share sign_entry
           me s (get_slot_state s (cls_chorus st))).
      split; [ reflexivity | ].
      split; [ reflexivity | ].
      apply in_or_app.
      left.
      unfold wrap_mcp_sent.
      apply in_map_iff.
      exists
        (dst,
         MMsgVote
           (vote_message_for decrypt_share sign_entry
              me s (get_slot_state s (cls_chorus st)))).
      split.
      {
        reflexivity.
      }
      eapply mcp_liveness_honest_phase_timer_handler_sends_own_vote.
      {
        exact Hchorus.
      }
      {
        right.
        right.
        reflexivity.
      }
      {
        exact Hdst.
      }
      {
        exact Hactive.
      }
      {
        exact Hdeadline.
      }
      {
        exact Hvoted.
      }
    }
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
      recover_proposals sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate me opened st =
      (outputs, st', sent, commands) ->
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type valid_mvba_input valid_mvba_certificate.
    intros Hopen Hstate.
    eapply
      (mcp_liveness_honest_input_handler_finalized_slots_completed_state
         validators recover_proposals
         sign_fallback_entry sign_commit_entries
         valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
      recover_proposals sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate conductor_config
      me target_slot_no scheduled_slots st =
      (outputs, st', sent, commands) ->
    mcp_liveness_finalized_slots_completed_state st ->
    mcp_liveness_finalized_slots_completed_state st'.
  Proof using Type valid_mvba_input valid_mvba_certificate.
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
             recover_proposals sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate me
             (acs_slot_at conductor_config slot_no) st)
          as [[[first_outputs first_state] first_sent] first_commands]
          eqn:Hfirst.
        destruct
          (cadence_open_scheduled_prefix
             validators network_delta phase_gap clock_epsilon
             recover_proposals sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate conductor_config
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
             recover_proposals sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate conductor_config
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
      decrypt_share recover_proposals fallback_decoded_root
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
           decrypt_share recover_proposals fallback_decoded_root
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
      validators recover_proposals
      sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
           validators recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
           validators recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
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
           sign_fallback_slot sign_commit_entries
           valid_fast_metablock valid_mvba_input
           try_fast_commit_certificate try_fallback_metablock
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
           recover_proposals sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate conductor_config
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
             decrypt_share recover_proposals fallback_decoded_root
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
             validators recover_proposals
             sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
             validators recover_proposals
             sign_fallback_entry sign_commit_entries
             valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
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
             decrypt_share recover_proposals fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_fast_commit_certificate valid_mvba_input
             try_fast_commit_certificate try_fallback_metablock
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

  Lemma cadence_liveness_retry_timer_event_sends_vote_packet
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (v dst : Validator) (s : SlotT) (cutoff : GlobalTime)
      (ev : CadenceEventT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @cadence_honest_node Validator node_is_honest v ->
    cadence_slot_opened_by_time tr cutoff v s ->
    cutoff < te_time ev ->
    In ev tr ->
    @event_timer
      CadenceTimedParamsT v (CTimerChorus (MTimerMvba s)) ev ->
    ~ cadence_slot_completed_by_time
        tr (te_time ev) v (slot_number s) ->
    ~ cadence_slot_skipped_by_time
        tr (te_time ev) v (slot_number s) ->
    slot_deadline s <= local_clock v (te_time ev) ->
    In dst validators ->
    exists (vote : VoteMessageT)
           (p : @timed_packet CadenceTimedParamsT),
      vote_message_slot vote = s /\
      vote_message_voter vote = v /\
      In p (event_sent_packets ev) /\
      tp_sender p = v /\
      tp_src p = v /\
      tp_dst p = dst /\
      tp_body p = CMsgChorus (MMsgVote vote) /\
      tp_sent_at p = te_time ev.
  Proof using Type validators_all.
    intros Hexec Henv Hhonest Hopened Hafter Hin Htimer
      Hnot_completed Hnot_skipped Hdeadline Hdst.
    destruct
      (cadence_liveness_honest_timer_event_split_with_state
         (tr:=tr) (net:=net) (v:=v)
         (CTimerChorus (MTimerMvba s)) ev
         Hexec Hhonest Hin Htimer)
      as
        (pre & post & net_before & net_after & st_before & outputs
         & st_after & sent & timer_commands & new_packets
         & next_id & next_id'
         & Htr & Hprefix & Hstep & Hsuffix & Hstate_before
         & _Hstate_after & Hkind & Hhandler & Htag).
    assert
      (Hactive :
        active_participating s (cls_chorus st_before) = true).
    {
      eapply cadence_liveness_open_unresolved_state_active_by_later_time.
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
        exact Hopened.
      }
      {
        exact Hafter.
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
        exact Hnot_completed.
      }
      {
        exact Hnot_skipped.
      }
    }
    pose proof
      (cadence_liveness_initialized_own_slot_vote_reflected
         (tr:=pre) (net:=net_before) (v:=v) s (st:=st_before)
         Hhonest Hprefix Hstate_before)
      as Hvote_reflected.
    destruct
      (cadence_honest_mvba_timer_sends_vote
         (now:=local_clock v (te_time ev))
         (me:=v) dst (s:=s) st_before (st':=st_after)
         (outputs:=outputs) (sent:=sent)
         (timer_commands:=timer_commands)
         Hhandler Hactive Hdeadline Hvote_reflected Hdst)
      as [vote [Hvote_slot [Hvote_voter Hsent]]].
    destruct
      (@tag_packets_from_out
         CadenceTimedParamsT
         (te_time ev) next_id v sent new_packets next_id'
         dst (CMsgChorus (MMsgVote vote))
         Htag Hsent)
      as [p [Hp_in [Hp_src [Hp_dst [Hp_body Hp_time]]]]].
    exists vote, p.
    repeat split; try assumption.
    {
      unfold event_sent_packets.
      rewrite Hkind.
      exact Hp_in.
    }
    {
      eapply tag_packets_from_sender.
      {
        exact Htag.
      }
      {
        exact Hp_in.
      }
    }
  Qed.

  Lemma cadence_liveness_retry_vote_delivered_by_network_deadline
      (tr : list CadenceEventT) (net : CadenceNetworkT)
      (GST clock_skew : nat)
      (v dst : Validator) (s : SlotT) (cutoff : GlobalTime)
      (ev : CadenceEventT) :
    @initialized_timed_execution CadenceTimedParamsT tr net ->
    CadenceConductorSafetyEnvironment tr ->
    @bounded_clock_skew
      CadenceTimedParamsT
      (@cadence_honest_node Validator node_is_honest)
      clock_skew ->
    @bounded_delivery_after
      CadenceTimedParamsT GST network_delta
      (fun p =>
        node_is_honest (tp_sender p) = true /\
        node_is_honest (tp_dst p) = true)
      tr (tn_time net) ->
    @cadence_honest_node Validator node_is_honest v ->
    @cadence_honest_node Validator node_is_honest dst ->
    cadence_slot_opened_by_time tr cutoff v s ->
    GST <= cutoff ->
    slot_deadline s + clock_skew <= cutoff ->
    cutoff < te_time ev ->
    In ev tr ->
    @event_timer
      CadenceTimedParamsT v (CTimerChorus (MTimerMvba s)) ev ->
    ~ cadence_slot_completed_by_time
        tr (te_time ev) v (slot_number s) ->
    ~ cadence_slot_skipped_by_time
        tr (te_time ev) v (slot_number s) ->
    In dst validators ->
    gst_delivery_deadline GST network_delta (te_time ev) <= tn_time net ->
    exists (vote : VoteMessageT)
           (p : @timed_packet CadenceTimedParamsT),
      vote_message_slot vote = s /\
      vote_message_voter vote = v /\
      tp_sender p = v /\
      tp_src p = v /\
      tp_dst p = dst /\
      tp_body p = CMsgChorus (MMsgVote vote) /\
      tp_sent_at p = te_time ev /\
      delivered_in_trace_by
        p (gst_delivery_deadline GST network_delta (te_time ev)) tr.
  Proof using Type validators_all.
    intros Hexec Henv Hskew Hdelivery Hhonest Hdst_honest Hopened
      Hgst Hslot_deadline Hafter Hin Htimer Hnot_completed
      Hnot_skipped Hdst Hend.
    destruct (Hskew v (te_time ev) Hhonest) as [_ Hclock_lower].
    change
      (te_time ev <= local_clock v (te_time ev) + clock_skew)
      in Hclock_lower.
    assert
      (Hdeadline :
        slot_deadline s <= local_clock v (te_time ev)).
    {
      lia.
    }
    destruct
      (cadence_liveness_retry_timer_event_sends_vote_packet
         (tr:=tr) (net:=net) (v:=v) dst (s:=s)
         (cutoff:=cutoff) ev
         Hexec Henv Hhonest Hopened Hafter Hin Htimer
         Hnot_completed Hnot_skipped Hdeadline Hdst)
      as (vote & p & Hvote_slot & Hvote_voter & Hp_in
          & Hp_sender & Hp_src & Hp_dst & Hp_body & Hp_time).
    assert (Hp_sent : sent_in_trace p tr).
    {
      exists ev.
      split; assumption.
    }
    assert
      (Hp_reliable :
        node_is_honest (tp_sender p) = true /\
        node_is_honest (tp_dst p) = true).
    {
      rewrite Hp_sender, Hp_dst.
      split; assumption.
    }
    assert (Hp_after_gst : GST <= tp_sent_at p).
    {
      rewrite Hp_time.
      lia.
    }
    assert
      (Hp_deadline :
        gst_delivery_deadline GST network_delta (tp_sent_at p) <=
          tn_time net).
    {
      rewrite Hp_time.
      exact Hend.
    }
    pose proof
      (Hdelivery p Hp_sent Hp_reliable Hp_after_gst Hp_deadline)
      as Hp_delivered.
    exists vote, p.
    repeat split; try assumption.
    rewrite <- Hp_time.
    exact Hp_delivered.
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
      (cadence_public_liveness_watched_slots_scheduled
         Henv s Hin_watched)
      as Hs_scheduled.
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
      (rest & source_before & source_after & target_before & target_after
       & Hsource_step & Htarget_step & Hbefore & Hafter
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
    A recurring MVBA timer callback in the composed execution supplies a
    delivered first-round vote in the projected Chorus execution.  This is the
    retry step used by the recovery proof: all protocol behavior is obtained
    from the executable timer handler, while clock skew and packet delivery
    are the only environment facts used here.
  *)
  Lemma cadence_projected_retry_vote_delivered_by_network_deadline
      (source_events : list CadenceEventT) (net : CadenceNetworkT)
      (watched_slot : SlotT)
      (target_events :
        list
          (@timed_event
             (CadenceProjectedMcpTimedParams source_events watched_slot)))
      (GST clock_skew cutoff : nat)
      (v dst : Validator) (ev : CadenceEventT) :
    @initialized_timed_execution CadenceTimedParamsT source_events net ->
    CadenceConductorSafetyEnvironment source_events ->
    @bounded_clock_skew
      CadenceTimedParamsT
      (@cadence_honest_node Validator node_is_honest)
      clock_skew ->
    @bounded_delivery_after
      CadenceTimedParamsT GST network_delta
      (fun p =>
        node_is_honest (tp_sender p) = true /\
        node_is_honest (tp_dst p) = true)
      source_events (tn_time net) ->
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
    @cadence_honest_node Validator node_is_honest v ->
    @cadence_honest_node Validator node_is_honest dst ->
    cadence_slot_opened_by_time
      source_events cutoff v watched_slot ->
    GST <= cutoff ->
    slot_deadline watched_slot + clock_skew <= cutoff ->
    cutoff < te_time ev ->
    In ev source_events ->
    @event_timer
      CadenceTimedParamsT
      v (CTimerChorus (MTimerMvba watched_slot)) ev ->
    ~ cadence_slot_completed_by_time
        source_events (te_time ev) v (slot_number watched_slot) ->
    ~ cadence_slot_skipped_by_time
        source_events (te_time ev) v (slot_number watched_slot) ->
    In dst validators ->
    gst_delivery_deadline GST network_delta (te_time ev) <= tn_time net ->
    exists (vote : VoteMessageT)
           (source_packet : @timed_packet CadenceTimedParamsT)
           (target_packet :
             @timed_packet
               (CadenceProjectedMcpTimedParams
                  source_events watched_slot)),
      vote_message_slot vote = watched_slot /\
      vote_message_voter vote = v /\
      @sent_in_trace
        (CadenceProjectedMcpTimedParams source_events watched_slot)
        target_packet target_events /\
      tp_sender target_packet = v /\
      tp_src target_packet = v /\
      tp_dst target_packet = dst /\
      tp_body target_packet = MMsgVote vote /\
      tp_sent_at target_packet = te_time ev /\
      cadence_packet_projects
        (source_trace:=source_events) (watched_slot:=watched_slot)
        source_packet target_packet /\
      @delivered_same_contents_in_trace_by
        (CadenceProjectedMcpTimedParams source_events watched_slot)
        target_packet
        (gst_delivery_deadline
           GST network_delta (tp_sent_at target_packet))
        target_events.
  Proof using Type validators_all.
    intros Hexec Hsafety Hskew Hdelivery
      Hobservations Hsteps Hdeliveries
      Hhonest Hdst_honest Hopened Hgst Hslot_deadline
      Hafter Hin Htimer Hnot_completed Hnot_skipped Hdst Hend.
    destruct (Hskew v (te_time ev) Hhonest) as [_ Hclock_lower].
    change
      (te_time ev <= local_clock v (te_time ev) + clock_skew)
      in Hclock_lower.
    assert
      (Hdeadline :
        slot_deadline watched_slot <= local_clock v (te_time ev)).
    {
      lia.
    }
    destruct
      (cadence_liveness_retry_timer_event_sends_vote_packet
         (tr:=source_events) (net:=net)
         (v:=v) dst (s:=watched_slot) (cutoff:=cutoff) ev
         Hexec Hsafety Hhonest Hopened Hafter Hin Htimer
         Hnot_completed Hnot_skipped Hdeadline Hdst)
      as
        (vote & source_packet & Hvote_slot & Hvote_voter
         & Hsource_in & Hsource_sender & Hsource_src
         & Hsource_dst & Hsource_body & Hsource_time).
    assert
      (Hsource_sent :
        @sent_in_trace
          CadenceTimedParamsT source_packet source_events).
    {
      exists ev.
      split; assumption.
    }
    assert
      (Hsource_reliable :
        node_is_honest (tp_sender source_packet) = true /\
        node_is_honest (tp_dst source_packet) = true).
    {
      rewrite Hsource_sender, Hsource_dst.
      split; assumption.
    }
    assert
      (Hsource_after_gst :
        GST <= tp_sent_at source_packet).
    {
      rewrite Hsource_time.
      lia.
    }
    assert
      (Hsource_deadline :
        gst_delivery_deadline
          GST network_delta (tp_sent_at source_packet) <= tn_time net).
    {
      rewrite Hsource_time.
      exact Hend.
    }
    assert
      (Hsource_projectable :
        project_cadence_packet_body watched_slot source_packet =
          Some (dst, MMsgVote vote)).
    {
      destruct source_packet as
        [source_id source_sender source_src source_dst
         source_body source_sent_at].
      cbn in Hsource_body, Hsource_dst |- *.
      inversion Hsource_body; subst source_body.
      unfold project_cadence_packet_body.
      cbn.
      assert
        (Hfor_slot :
          mcp_message_for_slot
            watched_slot (MMsgVote vote : McpMessageT) = true).
      {
        unfold mcp_message_for_slot.
        apply bool_decide_eq_true_2.
        exact Hvote_slot.
      }
      rewrite Hfor_slot, Hsource_dst.
      reflexivity.
    }
    destruct
      (cadence_projected_source_packet_delivered_by_network_deadline
         (source_events:=source_events) (watched_slot:=watched_slot)
         (target_events:=target_events)
         (GST:=GST) (Delta:=network_delta) (end_time:=tn_time net)
         (source_packet:=source_packet)
         (dst:=dst) (msg:=MMsgVote vote)
         Hobservations Hsteps Hdeliveries Hdelivery
         Hsource_sent Hsource_reliable Hsource_after_gst
         Hsource_deadline Hsource_projectable)
      as
        [target_packet
          [Htarget_sent [Hpacket_projects Htarget_delivered]]].
    pose proof Hpacket_projects as Hpacket_fields.
    destruct Hpacket_fields as
      [Htarget_sender
        [Htarget_src
          [Htarget_dst
            [Htarget_time [Htarget_body _Htarget_watched]]]]].
    assert
      (Htarget_vote_body :
        tp_body target_packet = MMsgVote vote).
    {
      assert
        (Hbody :
          CMsgChorus (tp_body target_packet) =
            CMsgChorus (MMsgVote vote)).
      {
        transitivity (tp_body source_packet).
        {
          symmetry.
          exact Htarget_body.
        }
        {
          exact Hsource_body.
        }
      }
      now injection Hbody.
    }
    exists vote, source_packet, target_packet.
    repeat split; try assumption.
    {
      rewrite Htarget_sender.
      exact Hsource_sender.
    }
    {
      rewrite Htarget_src.
      exact Hsource_src.
    }
    {
      rewrite Htarget_dst.
      exact Hsource_dst.
    }
    {
      rewrite Htarget_time.
      exact Hsource_time.
    }
  Qed.

  (**
    The executable Conductor completion handler consumes a pending ACS
    decision as soon as recording the completed slot makes the current window
    ready.  This is the local handler fact behind the reordered branch where
    ACS decides before Chorus reaches the readiness prefix.
  *)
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

End McpCadenceLivenessProofs.
