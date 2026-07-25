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

  (**
    Turn the projection-stable reliable-channel contract into the concrete
    delivery event consumed by the Chorus handler proofs.

    Unlike the older steady-state bridge, this lemma does not require
    [GST <= tp_sent_at p].  A packet sent before GST is therefore covered at
    the paper deadline [max GST (tp_sent_at p) + network_delta].
  *)
  Lemma mcp_reactive_reliable_packet_delivery_event
      (GST : nat)
      (reliable : @timed_packet McpTimedParamsT -> Prop)
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta reliable tr (tn_time net) ->
    @sent_in_trace McpTimedParamsT p tr ->
    reliable p ->
    reliable_delivery_deadline GST network_delta (tp_sent_at p) <=
      tn_time net ->
    exists delivered_packet deliver_ev outputs new_packets,
      @same_packet_contents McpTimedParamsT p delivered_packet /\
      In deliver_ev tr /\
      te_kind deliver_ev =
        @TimedEventDeliver
          McpTimedParamsT delivered_packet outputs new_packets /\
      te_time deliver_ev <=
        reliable_delivery_deadline GST network_delta (tp_sent_at p).
  Proof.
    intros Hexec Hreliable Hsent Hpacket Hdeadline.
    unfold same_contents_reliable_delivery_across_gst in Hreliable.
    destruct
      (Hreliable p Hsent Hpacket Hdeadline)
      as [delivered_packet [Hsame
        [deliver_ev [Hin_deliver [Hdelivered Hdeliver_time]]]]].
    destruct (te_kind deliver_ev) as
      [event_packet outputs new_packets
      | event_packet outputs new_packets timer_commands
      | input_dst input_value input_outputs input_packets input_timer_commands
      | startup_node startup_outputs startup_packets startup_timer_commands
      | timer_node fired_timer timer_outputs timer_packets timer_commands
      | dropped_packet
      | ] eqn:Hkind.
    2: {
      exfalso.
      eapply mcp_initialized_no_deliver_timer_event.
      {
        exact Hexec.
      }
      {
        exact Hin_deliver.
      }
      {
        exact Hkind.
      }
    }
    all: try
      (unfold delivered_in_event in Hdelivered;
       rewrite Hkind in Hdelivered;
       simpl in Hdelivered;
       contradiction).
    unfold delivered_in_event in Hdelivered.
    rewrite Hkind in Hdelivered.
    simpl in Hdelivered.
    subst event_packet.
    exists delivered_packet, deliver_ev, outputs, new_packets.
    split.
    {
      exact Hsame.
    }
    split.
    {
      exact Hin_deliver.
    }
    split.
    {
      exact Hkind.
    }
    {
      exact Hdeliver_time.
    }
  Qed.

  (**
    A due one-shot vote timer emits a vote packet and the reliable channel
    supplies a concrete delivery event even when that timer fired before GST.

    The three implications in the conclusion are protocol-state guards, not
    assumptions that progress occurred.  Later recovery lemmas discharge them
    from the preceding open event and from the temporary contradiction
    hypothesis that the slot has not already resolved.
  *)
  Lemma mcp_reactive_vote_timer_packet_delivered
      (GST : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (v dst : Validator) (s : SlotT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun p =>
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) watched_slots)
      tr (tn_time net) ->
    In s watched_slots ->
    @honest_node Validator node_is_honest v ->
    @honest_node Validator node_is_honest dst ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerVote s) ev ->
    In dst validators ->
    reliable_delivery_deadline GST network_delta (te_time ev) <=
      tn_time net ->
    exists sender_st_before : McpLocalStateT,
      active_participating s sender_st_before = true ->
      slot_deadline s <= local_clock v (te_time ev) ->
      mss_own_vote_sent (get_slot_state s sender_st_before) = false ->
      exists p delivered_packet deliver_ev outputs new_packets,
        @sent_in_trace McpTimedParamsT p tr /\
        In p (@event_sent_packets McpTimedParamsT ev) /\
        tp_sender p = v /\
        tp_src p = v /\
        tp_dst p = dst /\
        tp_body p =
          MMsgVote
            (vote_message_for decrypt_share sign_entry
               v s (get_slot_state s sender_st_before)) /\
        tp_sent_at p = te_time ev /\
        @same_packet_contents McpTimedParamsT p delivered_packet /\
        In deliver_ev tr /\
        te_kind deliver_ev =
          @TimedEventDeliver
            McpTimedParamsT delivered_packet outputs new_packets /\
        te_time deliver_ev <=
          reliable_delivery_deadline GST network_delta (te_time ev).
  Proof.
    intros Hexec Hreliable Hwatched Hhonest_sender Hhonest_dst
      Hin_timer Htimer Hdst_in Hdeadline.
    destruct
      (mcp_vote_timer_event_sends_vote_packet
         (tr:=tr) (net:=net) (v:=v) dst s ev
         Hexec Hhonest_sender Hin_timer Htimer Hdst_in)
      as [sender_st_before Hsent_if_due].
    exists sender_st_before.
    intros Hactive Hlocal_deadline Hnot_voted.
    destruct
      (Hsent_if_due Hactive Hlocal_deadline Hnot_voted)
      as [p [Hsent [Hin_packet [Hsender [Hsrc [Hdst [Hbody Hsent_at]]]]]]].
    assert
      (Hpacket_reliable :
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) watched_slots).
    {
      split.
      {
        unfold mcp_reliable_packet.
        split.
        {
          rewrite Hsender.
          exact Hhonest_sender.
        }
        {
          rewrite Hdst.
          exact Hhonest_dst.
        }
      }
      {
        rewrite Hbody.
        simpl.
        exact Hwatched.
      }
    }
    assert
      (Hpacket_deadline :
        reliable_delivery_deadline
          GST network_delta (tp_sent_at p) <= tn_time net).
    {
      rewrite Hsent_at.
      exact Hdeadline.
    }
    destruct
      (mcp_reactive_reliable_packet_delivery_event
         (GST:=GST)
         (reliable:=
            fun packet =>
              mcp_reliable_packet packet /\
              In (mcp_message_slot (tp_body packet)) watched_slots)
         (tr:=tr) (net:=net) (p:=p)
         Hexec Hreliable Hsent Hpacket_reliable Hpacket_deadline)
      as [delivered_packet [deliver_ev [outputs [new_packets
        [Hsame [Hin_deliver [Hkind Hdeliver_time]]]]]]].
    exists p, delivered_packet, deliver_ev, outputs, new_packets.
    split.
    {
      exact Hsent.
    }
    split.
    {
      exact Hin_packet.
    }
    split.
    {
      exact Hsender.
    }
    split.
    {
      exact Hsrc.
    }
    split.
    {
      exact Hdst.
    }
    split.
    {
      exact Hbody.
    }
    split.
    {
      exact Hsent_at.
    }
    split.
    {
      exact Hsame.
    }
    split.
    {
      exact Hin_deliver.
    }
    split.
    {
      exact Hkind.
    }
    {
      pose proof
        (f_equal
           (reliable_delivery_deadline GST network_delta)
           Hsent_at) as Hdeadline_eq.
      exact
        (eq_rect
           _
           (fun deadline => te_time deliver_ev <= deadline)
           Hdeliver_time
           _
           Hdeadline_eq).
    }
  Qed.

  (**
    Opening a slot turns every buffered message for that slot into a local
    replay envelope.  This is the executable link between the receive buffer
    and the ordinary network-handler path used after participation begins.
  *)
  Lemma mcp_reactive_buffered_message_in_replay
      (me src : Validator) (s : SlotT)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    buffered_mcp_message_slot buffered = s ->
    In (src, buffered) (mss_buffered_messages slot_state) ->
    In
      (me, (MMsgBufferedReplay src buffered : McpMessageT))
      (buffered_messages_for_replay me s slot_state).
  Proof.
    intros Hslot Hin.
    unfold buffered_messages_for_replay.
    apply in_map_iff.
    exists (src, buffered).
    split.
    {
      reflexivity.
    }
    {
      apply filter_In.
      split.
      {
        exact
          (proj1
             (in_rev
                (mss_buffered_messages slot_state) (src, buffered))
             Hin).
      }
      {
        apply decidable.bool_decide_eq_true_2.
        exact Hslot.
      }
    }
  Qed.

  (**
    An effective open either consumes a previously retained finalization
    certificate immediately or emits every matching buffered receive as a
    local replay packet.  The disjunction follows the executable handler:
    completion supersedes replay when a final certificate is already known.
  *)
  Lemma mcp_reactive_open_input_handler_completes_or_replays
      (me src : Validator) (s : SlotT)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators recover_proposals
      sign_fallback_entry sign_commit_entries
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      me (MInputOpenSlot s) st = (outputs, st', sent) ->
    In (MOutputOpened s) outputs ->
    buffered_mcp_message_slot buffered = s ->
    In
      (src, buffered)
      (mss_buffered_messages (get_slot_state s st)) ->
    In (MOutputCompleted (slot_number s)) outputs \/
    In (me, (MMsgBufferedReplay src buffered : McpMessageT)) sent.
  Proof.
    intros Hhandler Hopened Hslot Hbuffered.
    unfold honest_input_handler in Hhandler.
    destruct (slot_opened s st || slot_resolved s st) eqn:Hresolved.
    {
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      simpl in Hopened.
      contradiction.
    }
    set (st_open := open_slot_and_skip_lower s st) in *.
    assert
      (Hbuffered_open :
        In
          (src, buffered)
          (mss_buffered_messages (get_slot_state s st_open))).
    {
      subst st_open.
      rewrite mcp_liveness_open_slot_and_skip_lower_get_slot_state.
      exact Hbuffered.
    }
    assert
      (Hreplay :
        In
          (me, (MMsgBufferedReplay src buffered : McpMessageT))
          (buffered_messages_for_replay
             me s (get_slot_state s st_open))).
    {
      eapply mcp_reactive_buffered_message_in_replay.
      {
        exact Hslot.
      }
      {
        exact Hbuffered_open.
      }
    }
    destruct
      (finalization_certificate_for
         s (mls_finalization_certificates st_open))
      as [retained |] eqn:Hretained.
    {
      destruct
        (retained_finalization_certificate_valid
           validators sign_fallback_entry sign_commit_entries
           valid_fast_commit_certificate retained)
        eqn:Hvalid.
      {
        pose proof
          (finalization_certificate_for_slot
             s (mls_finalization_certificates st_open) Hretained)
          as Hretained_slot.
        unfold finalize_retained_certificate in Hhandler.
        destruct
          (emit_finalization_outputs
             (retained_finalization_slot retained)
             (recover_proposals
                (retained_finalization_slot retained)
                (retained_finalization_entries retained))
             st_open)
          as [final_outputs final_state] eqn:Hfinalize.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        left.
        unfold emit_finalization_outputs in Hfinalize.
        inversion Hfinalize; subst final_outputs final_state; clear Hfinalize.
        rewrite Hretained_slot.
        simpl.
        auto.
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        right.
        exact Hreplay.
      }
    }
    {
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      right.
      exact Hreplay.
    }
  Qed.

  (**
    Lift the preceding handler fact to the timed trace.  When opening does not
    complete the slot, the replay work item is an ordinary tagged self-packet
    sent by the open event, so the generic reliable-channel contract applies to
    it just as it applies to protocol wire packets.
  *)
  Lemma mcp_reactive_open_event_completes_or_sends_replay_packet
      (tr : list McpEventT) (net : McpNetworkT)
      (v original_src : Validator) (s : SlotT)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (ev_open : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest v ->
    In ev_open tr ->
    mcp_open_slot_input_event v s ev_open ->
    mcp_event_outputs v (MOutputOpened s) ev_open ->
    buffered_mcp_message_slot buffered = s ->
    exists st_before : McpLocalStateT,
      In
        (original_src, buffered)
        (mss_buffered_messages (get_slot_state s st_before)) ->
      mcp_event_outputs
        v (MOutputCompleted (slot_number s)) ev_open \/
      exists p : @timed_packet McpTimedParamsT,
        @sent_in_trace McpTimedParamsT p tr /\
        In p (@event_sent_packets McpTimedParamsT ev_open) /\
        tp_sender p = v /\
        tp_src p = v /\
        tp_dst p = v /\
        tp_body p =
          (MMsgBufferedReplay original_src buffered : McpMessageT) /\
        tp_sent_at p = te_time ev_open.
  Proof.
    intros Hexec Hhonest Hin_open Hinput Hopened Hslot.
    destruct
      (mcp_honest_input_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (v:=v) (MInputOpenSlot s) ev_open
         Hexec Hhonest Hin_open Hinput)
      as [st_before [outputs [st_after [sent [new_packets
        [timer_commands [next_id [next_id'
          [Hkind [Hhandler Htag]]]]]]]]]].
    exists st_before.
    intros Hbuffered.
    assert (Hopened_in : In (MOutputOpened s) outputs).
    {
      unfold mcp_event_outputs in Hopened.
      rewrite Hkind in Hopened.
      simpl in Hopened.
      exact (proj2 Hopened).
    }
    destruct
      (mcp_reactive_open_input_handler_completes_or_replays
         v original_src (s:=s) buffered st_before
         (st':=st_after) (outputs:=outputs) (sent:=sent)
         Hhandler Hopened_in Hslot Hbuffered)
      as [Hcompleted | Hreplay].
    {
      left.
      unfold mcp_event_outputs.
      rewrite Hkind.
      simpl.
      split.
      {
        reflexivity.
      }
      {
        exact Hcompleted.
      }
    }
    {
      right.
      destruct
        (@tag_packets_from_out McpTimedParamsT
           (te_time ev_open) next_id v sent new_packets next_id'
           v (MMsgBufferedReplay original_src buffered) Htag Hreplay)
        as [p [Hp_in [Hsrc [Hdst [Hbody Hsent_at]]]]].
      pose proof
        (@tag_packets_from_sender McpTimedParamsT
           (te_time ev_open) next_id v sent new_packets next_id'
           p Htag Hp_in)
        as Hsender.
      assert
        (Hp_event : In p (@event_sent_packets McpTimedParamsT ev_open)).
      {
        unfold event_sent_packets.
        destruct ev_open as [event_time event_kind].
        simpl in Hkind |- *.
        subst event_kind.
        exact Hp_in.
      }
      exists p.
      split.
      {
        unfold sent_in_trace.
        exists ev_open.
        split.
        {
          exact Hin_open.
        }
        {
          exact Hp_event.
        }
      }
      split.
      {
        exact Hp_event.
      }
      split.
      {
        exact Hsender.
      }
      split.
      {
        exact Hsrc.
      }
      split.
      {
        exact Hdst.
      }
      split.
      {
        exact Hbody.
      }
      {
        exact Hsent_at.
      }
    }
  Qed.

End McpReactiveLivenessProofs.
