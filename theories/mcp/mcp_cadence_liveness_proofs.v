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

From Stdlib Require Import Arith Bool Classical List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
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
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let CadenceOutputT : Type := @CadenceOutput Validator Payload Root Sig.
  Let CadenceTimerT : Type := @CadenceTimer Validator.
  Let CadenceLocalStateT : Type :=
    @CadenceLocalState
      Validator Payload Root Chunk MerkleProof Share Sig.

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
             Validator Payload Root Chunk MerkleProof Share Sig)).
    {
      replace (tn_state (@timed_init_network CadenceTimedParamsT) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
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
             Validator Payload Root Chunk MerkleProof Share Sig)).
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
             Validator Payload Root Chunk MerkleProof Share Sig)).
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
               Validator Payload Root Chunk MerkleProof Share Sig)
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

End McpCadenceLivenessProofs.
