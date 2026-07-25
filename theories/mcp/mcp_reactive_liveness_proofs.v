(**
  Reactive liveness for one-shot Chorus instances.

  The slot-relative proof in [mcp_liveness_proofs] covers the steady state,
  where Conductor opens a slot before its public phase deadlines.  Recovery
  after GST also has to drain slots whose one-shot timers were scheduled before
  the network became synchronous.  For those slots, packet delivery rather
  than a later periodic retry re-runs [slot_phase_step].

  This file develops that recovery argument over the same executable handlers.
  Its first lemma, [mcp_reactive_open_phase_timer_fires], removes the
  slot-relative deadline accounting from the existing timer proof: a timer
  scheduled by an actual open event fires once its local deadline is reached,
  even when that deadline was already stale when the slot opened.
*)

From Stdlib Require Import Arith Lia List.
From stdpp Require Import base.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_liveness_proofs.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpReactiveLivenessProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.
  Context `{!EqDecision FastCommitCert}.
  Context `{!EqDecision MvbaCert}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Share Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let CommitVoteRecordT : Type :=
    @CommitVoteRecord Validator Root Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpInputT : Type :=
    @McpInput Validator Payload Root Sig MvbaCert.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert.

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
  Variable byzantine_init : Validator -> ByzantineData.
  Variable byzantine_net_handler :
    Validator -> Validator -> McpMessageT -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT).
  Variable byzantine_input_handler :
    Validator -> McpInputT -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT).
  Variable byzantine_startup_handler :
    Validator -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT) *
      list (timer_command McpTimerT).
  Variable byzantine_timer_handler :
    Validator -> McpTimerT -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT) *
      list (timer_command McpTimerT).
  Variable local_clock : Validator -> GlobalTime -> LocalTime.

  Let McpTimedParamsT : TimedParams :=
    McpTimedParams
      (validators:=validators)
      validators_all validators_nodup node_is_honest network_delta
      phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock.

  Let McpEventT : Type := @timed_event McpTimedParamsT.
  Let McpNetworkT : Type := @timed_network McpTimedParamsT.

  (**
    A phase timer scheduled by an actual open event eventually fires, without
    assuming that the open or the configured local deadline is near the
    slot's public start time.

    [due_time] is the first convenient global instant at which both the open
    event has occurred and bounded skew guarantees that the local clock has
    reached the timer's local deadline.  The proof handles both possible
    scheduler histories: the one-shot timer may already have fired between the
    open and [due_time], or generic timer fairness fires the still-pending
    instance by [due_time + timer_lag].
  *)
  Lemma mcp_reactive_open_phase_timer_fires
      (timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v : Validator) (tm : McpTimerT)
      (ev_open : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @honest_node Validator node_is_honest v ->
    In s watched_slots ->
    In ev_open tr ->
    mcp_open_slot_input_event v s ev_open ->
    mcp_event_outputs v (MOutputOpened s) ev_open ->
    mcp_slot_phase_timer_for s tm ->
    Nat.max
        (te_time ev_open)
        (mcp_timer_deadline network_delta phase_gap clock_epsilon tm +
         clock_epsilon) +
      timer_lag <= tn_time net ->
    exists ev_fire,
      In ev_fire tr /\
      @event_timer McpTimedParamsT v tm ev_fire /\
      te_time ev_open <= te_time ev_fire /\
      mcp_timer_deadline network_delta phase_gap clock_epsilon tm <=
        local_clock v (te_time ev_fire) /\
      te_time ev_fire <=
        Nat.max
          (te_time ev_open)
          (mcp_timer_deadline network_delta phase_gap clock_epsilon tm +
           clock_epsilon) +
        timer_lag.
  Proof.
    intros Hexec Hclock Hhonest Hin_watched Hin_open Hinput Hopened
      Hphase_timer Hend.
    assert
      (Hscheduled : mcp_slot_phase_timers_scheduled v s ev_open).
    {
      eapply mcp_open_slot_input_event_schedules_phase_timers; eauto.
    }
    assert
      (Htimer_scheduled :
        @event_schedules_timer McpTimedParamsT
          v
          (mcp_timer_deadline network_delta phase_gap clock_epsilon tm)
          tm ev_open).
    {
      unfold mcp_slot_phase_timers_scheduled in Hscheduled.
      destruct Hscheduled as
        [Hslot_start [Hvote [Hfallback Hmvba]]].
      unfold mcp_slot_phase_timer_for in Hphase_timer.
      destruct Hphase_timer as
        [Htm | [Htm | [Htm | Htm]]];
        subst tm;
        assumption.
    }
    assert
      (Htracked : mcp_liveness_timer_watched watched_slots tm).
    {
      unfold mcp_slot_phase_timer_for in Hphase_timer.
      destruct Hphase_timer as
        [Htm | [Htm | [Htm | Htm]]];
        subst tm;
        exact Hin_watched.
    }
    set
      (due_time :=
        Nat.max
          (te_time ev_open)
          (mcp_timer_deadline network_delta phase_gap clock_epsilon tm +
           clock_epsilon)).
    destruct
      (mcp_timer_fired_after_schedule_before_dec
         v tm due_time ev_open tr)
      as [Halready | Hpending].
    {
      destruct Halready as
        [ev_fire [Hin_fire [Htimer [Hafter Hbefore]]]].
      exists ev_fire.
      repeat split.
      {
        exact Hin_fire.
      }
      {
        exact Htimer.
      }
      {
        exact (Nat.lt_le_incl _ _ Hafter).
      }
      {
        eapply mcp_timer_clock_not_early; eauto.
      }
      {
        unfold due_time in Hbefore.
        unfold due_time.
        eapply Nat.le_trans.
        {
          exact (Nat.lt_le_incl _ _ Hbefore).
        }
        {
          apply Nat.le_add_r.
        }
      }
    }
    {
      pose proof (mcp_timer_clock_fairness Hclock) as Hfair.
      specialize
        (Hfair
           v
           (mcp_timer_deadline network_delta phase_gap clock_epsilon tm)
           tm ev_open due_time
           Hhonest Htracked Hin_open Htimer_scheduled).
      assert (Hschedule_due : te_time ev_open <= due_time).
      {
        unfold due_time.
        apply Nat.le_max_l.
      }
      assert
        (Hdeadline_due :
          mcp_timer_deadline network_delta phase_gap clock_epsilon tm <=
            local_clock v due_time).
      {
        pose proof
          (mcp_timer_clock_skew Hclock (h:=v) due_time Hhonest)
          as [_ Hclock_lower].
        unfold due_time in Hclock_lower |- *.
        assert
          (Hdeadline_with_skew :
            mcp_timer_deadline network_delta phase_gap clock_epsilon tm +
              clock_epsilon <=
            local_clock v
              (Nat.max
                 (te_time ev_open)
                 (mcp_timer_deadline
                    network_delta phase_gap clock_epsilon tm +
                  clock_epsilon)) +
              clock_epsilon).
        {
          eapply Nat.le_trans.
          {
            apply Nat.le_max_r.
          }
          {
            exact Hclock_lower.
          }
        }
        lia.
      }
      assert (Hdue_end : due_time + timer_lag <= tn_time net).
      {
        unfold due_time.
        exact Hend.
      }
      destruct
        (Hfair Hschedule_due Hdeadline_due Hpending Hdue_end)
        as [ev_fire [Hin_fire [Htimer [Hdue Hbound]]]].
      exists ev_fire.
      repeat split.
      {
        exact Hin_fire.
      }
      {
        exact Htimer.
      }
      {
        eapply Nat.le_trans.
        {
          exact Hschedule_due.
        }
        {
          exact Hdue.
        }
      }
      {
        eapply mcp_timer_clock_not_early; eauto.
      }
      {
        exact Hbound.
      }
    }
  Qed.

End McpReactiveLivenessProofs.
