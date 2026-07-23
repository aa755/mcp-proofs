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

End McpCadenceLivenessProofs.
