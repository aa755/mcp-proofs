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
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let CommitVoteRecordT : Type :=
    @CommitVoteRecord Validator Root Share Sig.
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
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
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
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      me (MInputOpenSlot s) st = (outputs, st', sent) ->
    In (MOutputOpened s) outputs ->
    buffered_mcp_message_slot buffered = s ->
    In
      (src, buffered)
      (mss_buffered_messages (get_slot_state s st)) ->
    mcp_local_chunks_valid valid_chunk_message st ->
    (forall cert,
      In cert (mls_finalization_certificates st) ->
      retained_finalization_slot cert = s ->
      mcp_certificate_recovery_complete validators recover_proposals
        fast_certificate_shares sign_fallback_entry sign_commit_entries
        valid_chunk_message valid_commit_vote valid_fast_commit_certificate cert) ->
    In (MOutputCompleted (slot_number s)) outputs \/
    In (me, (MMsgBufferedReplay src buffered : McpMessageT)) sent.
  Proof.
    intros Hhandler Hopened Hslot Hbuffered Hchunks_valid Hcomplete.
    unfold honest_input_handler in Hhandler.
    unfold honest_open_slot_handler in Hhandler.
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
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         s st_open (mls_finalization_certificates st_open))
      as [retained |] eqn:Hretained.
    {
      destruct
        (retained_finalization_certificate_valid
           validators sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate retained)
        eqn:Hvalid.
      {
        pose proof
          (mcp_liveness_ready_finalization_certificate_for_slot
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate
             s st_open (mls_finalization_certificates st_open) Hretained)
          as Hretained_slot.
        destruct
          (retained_finalization_recovery_ready
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate
             retained st_open) eqn:Hready.
        {
          assert (Hrecover : exists vector,
            recover_proposals (retained_finalization_slot retained)
              (retained_finalization_entries retained)
              (mss_chunks (get_slot_state (retained_finalization_slot retained) st_open))
              (retained_finalization_shares fast_certificate_shares retained) = Some vector).
          {
            eapply Hcomplete.
            { pose proof (mcp_ready_finalization_certificate_in
                validators sign_fallback_entry sign_commit_entries
                valid_commit_vote valid_fast_commit_certificate s st_open
                (mls_finalization_certificates st_open) Hretained) as Hmem.
              subst st_open.
              rewrite mcp_liveness_open_slot_preserves_retained_certificates in Hmem.
              exact Hmem. }
            { exact Hretained_slot. }
            { exact Hvalid. }
            { subst st_open.
              rewrite mcp_liveness_open_slot_and_skip_lower_get_slot_state.
              exact (proj1 (Hchunks_valid (retained_finalization_slot retained))). }
            { unfold retained_finalization_recovery_ready in Hready.
              apply Bool.andb_true_iff in Hready. exact (proj2 Hready). }
          }
          destruct Hrecover as [recovered Hrecovered].
          unfold finalize_retained_certificate in Hhandler.
          rewrite Hrecovered in Hhandler.
          destruct
            (emit_finalization_outputs
               (retained_finalization_slot retained)
               recovered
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
          apply List.in_app_iff.
          right.
          exact Hreplay.
        }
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

  (** Existing buffered work is never removed by another buffered receive. *)
  Lemma mcp_reactive_buffer_message_for_slot_preserves_member
      (should_buffer : bool) (buffer_slot target_slot : SlotT)
      (new_src old_src : Validator)
      (new_msg old_msg :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (st : McpLocalStateT) :
    In
      (old_src, old_msg)
      (mss_buffered_messages (get_slot_state target_slot st)) ->
    In
      (old_src, old_msg)
      (mss_buffered_messages
         (get_slot_state target_slot
            (buffer_message_for_slot
               should_buffer buffer_slot new_src new_msg st))).
  Proof.
    intros Hin.
    unfold buffer_message_for_slot.
    destruct (decide (target_slot = buffer_slot)) as [Heq | Hneq].
    {
      subst target_slot.
      rewrite mcp_liveness_get_put_slot_state_eq.
      destruct should_buffer.
      {
        simpl.
        right.
        exact Hin.
      }
      {
        exact Hin.
      }
    }
    {
      rewrite mcp_liveness_get_put_slot_state_neq by exact Hneq.
      exact Hin.
    }
  Qed.

  Lemma mcp_reactive_mark_slot_finalized_preserves_buffer
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mss_buffered_messages (mark_slot_finalized slot_state) =
    mss_buffered_messages slot_state.
  Proof.
    reflexivity.
  Qed.

  Lemma mcp_reactive_slot_vote_phase_step_preserves_buffer
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator * McpMessageT)) :
    slot_vote_phase_step
      validators decrypt_share sign_entry me now s slot_state =
      (slot_state', sent) ->
    mss_buffered_messages slot_state' =
    mss_buffered_messages slot_state.
  Proof.
    intros Hstep.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false));
      inversion Hstep;
      reflexivity.
  Qed.

  Lemma mcp_reactive_slot_fallback_phase_step_preserves_buffer
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator * McpMessageT)) :
    slot_fallback_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root sign_fallback_entry sign_fallback_slot
      me now s slot_state = (slot_state', sent) ->
    mss_buffered_messages slot_state' =
    mss_buffered_messages slot_state.
  Proof.
    intros Hstep.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true)).
    {
      destruct
        (fallback_vote_and_messages_for
           validators
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root sign_fallback_entry sign_fallback_slot
           me s slot_state);
        inversion Hstep; subst; clear Hstep.
      unfold record_fallback_vote.
      destruct
        (fallback_vote_seen f (mss_fallback_votes slot_state));
        reflexivity.
    }
    {
      inversion Hstep.
      reflexivity.
    }
  Qed.

  Lemma mcp_reactive_slot_mvba_phase_step_preserves_buffer
      (now : LocalTime) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list McpOutputT) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state =
      (slot_state', outputs) ->
    mss_buffered_messages slot_state' =
    mss_buffered_messages slot_state.
  Proof.
    intros Hstep.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)).
    {
      destruct
        (try_fallback_metablock s (mss_fallback_votes slot_state))
        as [fallback_mb |] eqn:Hfallback.
      {
        destruct
          (decidable.bool_decide
             (metablock_for_slot s fallback_mb = true /\
              valid_mvba_input fallback_mb = true)).
        all:
          destruct
            (fast_metablock_from_evidence s (mss_evidence slot_state))
            as [fast_mb |] eqn:Hfast.
        all:
          try
            destruct
              (decidable.bool_decide
                 (valid_fast_metablock fast_mb = true /\
                  valid_mvba_input fast_mb = true)).
        all: inversion Hstep; reflexivity.
      }
      {
        destruct
          (fast_metablock_from_evidence s (mss_evidence slot_state))
          as [fast_mb |] eqn:Hfast.
        {
          destruct
            (decidable.bool_decide
               (valid_fast_metablock fast_mb = true /\
                valid_mvba_input fast_mb = true));
            inversion Hstep;
            reflexivity.
        }
        {
          inversion Hstep.
          reflexivity.
        }
      }
    }
    {
      inversion Hstep.
      reflexivity.
    }
  Qed.

  Lemma mcp_reactive_slot_phase_step_preserves_buffer
      (me : Validator) (now : LocalTime) (phase_slot target_slot : SlotT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    slot_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now phase_slot st = (outputs, st', sent) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st)) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st')).
  Proof.
    intros Hstep Hin.
    unfold slot_phase_step in Hstep.
    destruct (active_participating phase_slot st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry
           me now phase_slot (get_slot_state phase_slot st))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root sign_fallback_entry sign_fallback_slot
           me now phase_slot slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now phase_slot slot_state2)
        as [slot_state3 outputs_mvba] eqn:Hmvba.
      inversion Hstep; subst st' outputs sent; clear Hstep.
      destruct (decide (target_slot = phase_slot)) as [Heq | Hneq].
      {
        subst target_slot.
        rewrite mcp_liveness_get_put_slot_state_eq.
        rewrite
          (mcp_reactive_slot_mvba_phase_step_preserves_buffer
             now phase_slot slot_state2 Hmvba).
        rewrite
          (mcp_reactive_slot_fallback_phase_step_preserves_buffer
             me now phase_slot slot_state1 Hfallback).
        rewrite
          (mcp_reactive_slot_vote_phase_step_preserves_buffer
             me now phase_slot (get_slot_state phase_slot st) Hvote).
        exact Hin.
      }
      {
        rewrite mcp_liveness_get_put_slot_state_neq by exact Hneq.
        exact Hin.
      }
    }
    {
      inversion Hstep; subst st' outputs sent; clear Hstep.
      exact Hin.
    }
  Qed.

  Lemma mcp_reactive_honest_timer_handler_preserves_buffer
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT))
      (target_slot : SlotT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      now me tm st = (outputs, st', sent, timer_commands) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st)) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st')).
  Proof.
    intros Hhandler Hin.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s | s | s | s].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (@partition_slot_start_proposals
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta
           proposal_root proposal_chunk proposal_merkle_proof
           sign_proposal_root me now s st (mls_pending_proposals st))
        as [remaining sent_proposals] eqn:Hpartition.
      inversion Hhandler; subst st' outputs sent timer_commands; clear Hhandler.
      unfold set_pending_proposals.
      simpl.
      exact Hin.
    }
    all:
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s st)
        as [[outputs' st_after] sent'] eqn:Hphase;
      inversion Hhandler; subst st' outputs sent timer_commands; clear Hhandler;
      eapply mcp_reactive_slot_phase_step_preserves_buffer;
      eauto.
  Qed.

  Lemma mcp_reactive_honest_input_handler_preserves_buffer
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (target_slot : SlotT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st)) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st')).
  Proof.
    intros Hhandler Hin.
    destruct
      (mcp_liveness_honest_input_handler_slot_state_transition
         validators decrypt_share recover_proposals fast_certificate_shares
         sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
         me inp st Hhandler target_slot)
      as [Hsame | Hmarked].
    {
      rewrite Hsame.
      exact Hin.
    }
    destruct Hmarked as [Hmarked | [mb [Hpending | Hcleared]]].
    {
      rewrite Hmarked.
      rewrite mcp_reactive_mark_slot_finalized_preserves_buffer.
      exact Hin.
    }
    {
      rewrite Hpending.
      exact Hin.
    }
    {
      rewrite Hcleared.
      exact Hin.
    }
  Qed.

  Lemma mcp_reactive_put_slot_state_preserves_buffer_member
      (updated_slot target_slot : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (st : McpLocalStateT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st)) ->
    (target_slot = updated_slot ->
      In
        (original_src, buffered)
        (mss_buffered_messages slot_state)) ->
    In
      (original_src, buffered)
      (mss_buffered_messages
         (get_slot_state target_slot
            (put_slot_state updated_slot slot_state st))).
  Proof.
    intros Hin Hupdated.
    destruct (decide (target_slot = updated_slot)) as [Heq | Hneq].
    {
      pose proof (Hupdated Heq) as Hin_updated.
      subst target_slot.
      rewrite mcp_liveness_get_put_slot_state_eq.
      exact Hin_updated.
    }
    {
      rewrite mcp_liveness_get_put_slot_state_neq by exact Hneq.
      exact Hin.
    }
  Qed.

  Lemma mcp_reactive_record_chunk_preserves_buffer
      (eligible : bool) (chunk : ChunkMessageT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mss_buffered_messages (record_chunk eligible chunk slot_state) =
    mss_buffered_messages slot_state.
  Proof.
    unfold record_chunk.
    destruct (chunk_seen chunk (mss_chunks slot_state));
      reflexivity.
  Qed.

  Lemma mcp_reactive_record_valid_vote_chunks_preserves_buffer
      (eligible : bool) (chunks : list ChunkMessageT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mss_buffered_messages
      (record_valid_vote_chunks
         valid_chunk_message eligible chunks slot_state) =
    mss_buffered_messages slot_state.
  Proof.
    revert slot_state.
    induction chunks as [|chunk chunks IH]; intros slot_state; simpl.
    {
      reflexivity.
    }
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid.
      {
        rewrite IH.
        apply mcp_reactive_record_chunk_preserves_buffer.
      }
      {
        apply IH.
      }
    }
  Qed.

  Lemma mcp_reactive_record_chunk_preserves_fast_block_sent
      (eligible : bool) (chunk : ChunkMessageT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mss_fast_block_sent (record_chunk eligible chunk slot_state) =
    mss_fast_block_sent slot_state.
  Proof.
    unfold record_chunk.
    destruct (chunk_seen chunk (mss_chunks slot_state));
      reflexivity.
  Qed.

  Lemma mcp_reactive_record_valid_vote_chunks_preserves_fast_block_sent
      (eligible : bool) (chunks : list ChunkMessageT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mss_fast_block_sent
      (record_valid_vote_chunks
         valid_chunk_message eligible chunks slot_state) =
    mss_fast_block_sent slot_state.
  Proof.
    revert slot_state.
    induction chunks as [|chunk chunks IH]; intros slot_state; simpl.
    {
      reflexivity.
    }
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid.
      {
        rewrite IH.
        apply mcp_reactive_record_chunk_preserves_fast_block_sent.
      }
      {
        apply IH.
      }
    }
  Qed.

  Lemma mcp_reactive_record_vote_preserves_fast_block_sent
      (vote : VoteMessageT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mss_fast_block_sent (record_vote vote slot_state) =
    mss_fast_block_sent slot_state.
  Proof.
    unfold record_vote.
    destruct (vote_seen vote (mss_votes slot_state));
      reflexivity.
  Qed.

  Lemma mcp_reactive_record_vote_preserves_buffer
      (vote : VoteMessageT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mss_buffered_messages (record_vote vote slot_state) =
    mss_buffered_messages slot_state.
  Proof.
    unfold record_vote.
    destruct (vote_seen vote (mss_votes slot_state));
      reflexivity.
  Qed.

  Lemma mcp_reactive_record_commit_vote_preserves_buffer
      (vote : CommitVoteRecordT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mss_buffered_messages (record_commit_vote vote slot_state) =
    mss_buffered_messages slot_state.
  Proof.
    unfold record_commit_vote.
    destruct (commit_vote_seen vote (mss_commit_votes slot_state));
      reflexivity.
  Qed.

  Lemma mcp_reactive_record_fallback_vote_preserves_buffer
      (vote : FallbackVoteMessageT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mss_buffered_messages (record_fallback_vote vote slot_state) =
    mss_buffered_messages slot_state.
  Proof.
    unfold record_fallback_vote.
    destruct (fallback_vote_seen vote (mss_fallback_votes slot_state));
      reflexivity.
  Qed.

  Lemma mcp_reactive_record_fallback_commit_vote_preserves_buffer
      (vote :
        @FallbackCommitVoteRecord Validator Root Share Sig)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mss_buffered_messages
      (record_fallback_commit_vote vote slot_state) =
    mss_buffered_messages slot_state.
  Proof.
    unfold record_fallback_commit_vote.
    destruct
      (fallback_commit_vote_seen
         vote (mss_fallback_commit_votes slot_state));
      reflexivity.
  Qed.

  Lemma mcp_reactive_set_path_vote_fast_preserves_buffer
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mss_buffered_messages (set_path_vote_fast slot_state) =
    mss_buffered_messages slot_state.
  Proof.
    reflexivity.
  Qed.

  Lemma mcp_reactive_process_fast_metablock_preserves_buffer
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    process_fast_metablock
      validators decrypt_share recover_proposals sign_commit_entries
      valid_fast_metablock valid_commit_vote
      me s mb slot_state = (slot_state', outputs, sent) ->
    mss_buffered_messages slot_state' =
    mss_buffered_messages slot_state.
  Proof.
    intros Hprocess.
    unfold process_fast_metablock in Hprocess.
    repeat
      match type of Hprocess with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end;
      inversion Hprocess;
      subst;
      clear Hprocess;
      cbn;
      try reflexivity.
    rewrite mcp_reactive_record_commit_vote_preserves_buffer.
    reflexivity.
  Qed.

  Lemma mcp_reactive_process_fast_metablock_and_due_mvba_preserves_buffer
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap decrypt_share recover_proposals sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outputs, sent) ->
    mss_buffered_messages slot_state' =
    mss_buffered_messages slot_state.
  Proof.
    intros Hprocess.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock
         validators decrypt_share recover_proposals sign_commit_entries
         valid_fast_metablock valid_commit_vote
         me s mb slot_state)
      as [[slot_state1 outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outputs_mvba] eqn:Hmvba.
    inversion Hprocess; subst slot_state' outputs sent; clear Hprocess.
    rewrite
      (mcp_reactive_slot_mvba_phase_step_preserves_buffer
         now s slot_state1 Hmvba).
    rewrite
      (mcp_reactive_process_fast_metablock_preserves_buffer
         me s mb slot_state Hfast).
    reflexivity.
  Qed.

  Lemma mcp_reactive_finalize_retained_certificate_preserves_buffer
      (cert :
        @RetainedFinalizationCertificate Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (target_slot : SlotT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st)) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st')).
  Proof.
    intros Hfinalize Hin.
    destruct
      (mcp_liveness_finalize_retained_certificate_slot_state_transition
         validators recover_proposals fast_certificate_shares cert st
         Hfinalize target_slot)
      as [Hsame | Hmarked].
    {
      rewrite Hsame.
      exact Hin.
    }
    {
      rewrite Hmarked.
      rewrite mcp_reactive_mark_slot_finalized_preserves_buffer.
      exact Hin.
    }
  Qed.

  Lemma mcp_reactive_process_retained_certificate_preserves_buffer
      (cert :
        @RetainedFinalizationCertificate Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (target_slot : SlotT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st)) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st')).
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate cert st).
    {
      eapply mcp_reactive_finalize_retained_certificate_preserves_buffer.
    }
    {
      intros Hhandler Hin.
      inversion Hhandler; subst.
      exact Hin.
    }
  Qed.

  Lemma mcp_reactive_try_emit_pending_fallback_commit_preserves_buffer
      (me : Validator) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator * McpMessageT)) :
    try_emit_pending_fallback_commit
      validators decrypt_share sign_fallback_entry sign_commit_entries
      me s slot_state = (slot_state', sent) ->
    mss_buffered_messages slot_state' =
    mss_buffered_messages slot_state.
  Proof.
    intros Hstep.
    pose proof
      (mcp_liveness_try_emit_pending_fallback_commit_state_shape
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s slot_state Hstep) as [-> | ->];
      reflexivity.
  Qed.

  Lemma mcp_reactive_retry_retained_finalization_preserves_buffer
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (target_slot : SlotT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st)) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st')).
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    {
      intros Hhandler Hin.
      inversion Hhandler; subst.
      exact Hin.
    }
    destruct (slot_skipped s st); simpl.
    {
      intros Hhandler Hin.
      inversion Hhandler; subst.
      exact Hin.
    }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         s st (mls_finalization_certificates st)) as [cert|]; simpl.
    {
      destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate cert st).
      {
        eapply mcp_reactive_finalize_retained_certificate_preserves_buffer.
      }
      {
        intros Hhandler Hin.
        inversion Hhandler; subst.
        exact Hin.
      }
    }
    {
      intros Hhandler Hin.
      inversion Hhandler; subst.
      exact Hin.
    }
  Qed.

  Lemma mcp_reactive_continue_after_chunk_progress_preserves_buffer
      (me : Validator) (s : SlotT)
      (initial_outputs : list McpOutputT) (st : McpLocalStateT)
      (initial_sent : list (Validator * McpMessageT))
      (outputs : list McpOutputT) (st' : McpLocalStateT)
      (sent : list (Validator * McpMessageT))
      (target_slot : SlotT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @continue_after_chunk_progress
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me s (initial_outputs, st, initial_sent) = (outputs, st', sent) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st)) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st')).
  Proof.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state' fallback_sent] eqn:Hpending.
    destruct
      (@retry_retained_finalization
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state' st))
      as [[recovery_outputs recovery_state] recovery_sent] eqn:Hretry.
    intros Hcontinue Hin.
    inversion Hcontinue; subst; clear Hcontinue.
    eapply mcp_reactive_retry_retained_finalization_preserves_buffer.
    {
      exact Hretry.
    }
    eapply mcp_reactive_put_slot_state_preserves_buffer_member.
    {
      exact Hin.
    }
    {
      intro Heq.
      subst target_slot.
      rewrite
        (mcp_reactive_try_emit_pending_fallback_commit_preserves_buffer
           me s (get_slot_state s st) Hpending).
      exact Hin.
    }
  Qed.

  Lemma mcp_reactive_try_emit_pending_fallback_commit_preserves_path_vote
      (me : Validator) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator * McpMessageT)) :
    try_emit_pending_fallback_commit
      validators decrypt_share sign_fallback_entry sign_commit_entries
      me s slot_state = (slot_state', sent) ->
    mss_path_vote slot_state' = mss_path_vote slot_state.
  Proof.
    intros Hstep.
    pose proof
      (mcp_liveness_try_emit_pending_fallback_commit_state_shape
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s slot_state Hstep) as [-> | ->];
      reflexivity.
  Qed.

  Lemma mcp_reactive_try_emit_pending_fallback_commit_preserves_votes
      (me : Validator) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator * McpMessageT)) :
    try_emit_pending_fallback_commit
      validators decrypt_share sign_fallback_entry sign_commit_entries
      me s slot_state = (slot_state', sent) ->
    mss_votes slot_state' = mss_votes slot_state.
  Proof.
    intros Hstep.
    pose proof
      (mcp_liveness_try_emit_pending_fallback_commit_state_shape
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s slot_state Hstep) as [-> | ->];
      reflexivity.
  Qed.

  Lemma mcp_reactive_retry_retained_finalization_preserves_path_vote
      (retry_slot target_slot : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    retry_retained_finalization
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      retry_slot st = (outputs, st', sent) ->
    mss_path_vote (get_slot_state target_slot st') =
    mss_path_vote (get_slot_state target_slot st).
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized retry_slot st); simpl.
    { intro Hstep. inversion Hstep; reflexivity. }
    destruct (slot_skipped retry_slot st); simpl.
    { intro Hstep. inversion Hstep; reflexivity. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate retry_slot st
         (mls_finalization_certificates st))
      as [cert|] eqn:Hcert; simpl.
    2: { intro Hstep. inversion Hstep; reflexivity. }
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate cert st); simpl.
    2: { intro Hstep. inversion Hstep; reflexivity. }
    pose proof
      (mcp_liveness_ready_finalization_certificate_for_slot
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         retry_slot st (mls_finalization_certificates st) Hcert)
      as Hcert_slot.
    intro Hstep.
    expose_finalization_recovery Hstep ltac:(
      inversion Hstep; subst; reflexivity).
    unfold finalize_retained_certificate, emit_finalization_outputs in Hstep.
    inversion Hstep; subst; clear Hstep.
    unfold update_slot_state.
    destruct (decide (target_slot = retained_finalization_slot cert))
      as [Heq | Hneq].
    {
      subst target_slot.
      rewrite mcp_liveness_get_put_slot_state_eq.
      apply mcp_liveness_mark_slot_finalized_preserves_path_vote.
    }
    {
      rewrite mcp_liveness_get_put_slot_state_neq by exact Hneq.
      reflexivity.
    }
  Qed.

  Lemma mcp_reactive_retry_retained_finalization_preserves_votes
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    retry_retained_finalization
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    mss_votes (get_slot_state s st') = mss_votes (get_slot_state s st).
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intro Hstep. inversion Hstep; reflexivity. }
    destruct (slot_skipped s st); simpl.
    { intro Hstep. inversion Hstep; reflexivity. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate s st
         (mls_finalization_certificates st))
      as [cert|] eqn:Hcert; simpl.
    2: { intro Hstep. inversion Hstep; reflexivity. }
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate cert st); simpl.
    2: { intro Hstep. inversion Hstep; reflexivity. }
    pose proof
      (mcp_liveness_ready_finalization_certificate_for_slot
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         s st (mls_finalization_certificates st) Hcert)
      as Hcert_slot.
    intro Hstep.
    expose_finalization_recovery Hstep ltac:(
      inversion Hstep; subst; reflexivity).
    unfold finalize_retained_certificate, emit_finalization_outputs in Hstep.
    inversion Hstep; subst; clear Hstep.
    unfold update_slot_state.
    rewrite mcp_liveness_get_put_slot_state_eq.
    reflexivity.
  Qed.

  Lemma mcp_reactive_continue_after_chunk_progress_preserves_path_vote
      (me : Validator) (progress_slot target_slot : SlotT)
      (initial_outputs : list McpOutputT) (st st' : McpLocalStateT)
      (initial_sent sent : list (Validator * McpMessageT))
      (outputs : list McpOutputT) :
    continue_after_chunk_progress
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me progress_slot (initial_outputs, st, initial_sent) =
      (outputs, st', sent) ->
    mss_path_vote (get_slot_state target_slot st') =
    mss_path_vote (get_slot_state target_slot st).
  Proof.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me progress_slot (get_slot_state progress_slot st))
      as [slot_state' fallback_sent] eqn:Hfallback.
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         progress_slot (put_slot_state progress_slot slot_state' st))
      as [[recovery_outputs recovery_state] recovery_sent] eqn:Hretry.
    intro Hstep.
    inversion Hstep; subst; clear Hstep.
    rewrite
      (mcp_reactive_retry_retained_finalization_preserves_path_vote
         progress_slot target_slot
         (put_slot_state progress_slot slot_state' st) Hretry).
    destruct (decide (target_slot = progress_slot)) as [Heq | Hneq].
    {
      subst target_slot.
      rewrite mcp_liveness_get_put_slot_state_eq.
      apply
        mcp_reactive_try_emit_pending_fallback_commit_preserves_path_vote
        in Hfallback.
      exact Hfallback.
    }
    {
      rewrite mcp_liveness_get_put_slot_state_neq by exact Hneq.
      reflexivity.
    }
  Qed.

  Lemma mcp_reactive_continue_after_chunk_progress_preserves_votes
      (me : Validator) (s : SlotT)
      (initial_outputs : list McpOutputT) (st st' : McpLocalStateT)
      (initial_sent sent : list (Validator * McpMessageT))
      (outputs : list McpOutputT) :
    continue_after_chunk_progress
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me s (initial_outputs, st, initial_sent) = (outputs, st', sent) ->
    mss_votes (get_slot_state s st') = mss_votes (get_slot_state s st).
  Proof.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state' fallback_sent] eqn:Hfallback.
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         s (put_slot_state s slot_state' st))
      as [[recovery_outputs recovery_state] recovery_sent] eqn:Hretry.
    intro Hstep.
    inversion Hstep; subst; clear Hstep.
    rewrite
      (mcp_reactive_retry_retained_finalization_preserves_votes
         s (put_slot_state s slot_state' st) Hretry).
    rewrite mcp_liveness_get_put_slot_state_eq.
    apply mcp_reactive_try_emit_pending_fallback_commit_preserves_votes
      in Hfallback.
    exact Hfallback.
  Qed.

  Lemma mcp_reactive_remember_finalization_certificate_preserves_buffer
      (cert :
        @RetainedFinalizationCertificate Validator Root Share Sig FastCommitCert)
      (st : McpLocalStateT) (target_slot : SlotT) :
    mss_buffered_messages
      (get_slot_state target_slot
         (remember_finalization_certificate cert st)) =
    mss_buffered_messages (get_slot_state target_slot st).
  Proof.
    reflexivity.
  Qed.

  Lemma mcp_reactive_honest_protocol_message_handler_preserves_buffer
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (target_slot : SlotT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @honest_protocol_message_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st)) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st')).
  Proof.
    intros Hhandler Hin.
    destruct msg as
      [chunk | vote | s mb | vote | s entries cert | vote | vote
      | s entries cert | retained chunks | s mb cert | replay_src replay_msg];
      simpl in Hhandler.
    {
      destruct (valid_chunk_message chunk).
      {
        match type of Hhandler with
        | context [if ?condition then _ else _] =>
            destruct condition eqn:?
        end.
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st)
            eqn:Hactive.
          {
            change
              (continue_after_chunk_progress
                 validators decrypt_share recover_proposals fast_certificate_shares
                 sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate
                 me (chunk_header_slot (chunk_message_header chunk))
                 ([],
                  put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (decidable.bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st,
                  []) =
               (outputs, st', sent)) in Hhandler.
            eapply mcp_reactive_continue_after_chunk_progress_preserves_buffer.
            {
              exact Hhandler.
            }
            eapply mcp_reactive_put_slot_state_preserves_buffer_member.
            {
              exact Hin.
            }
            {
              intro Heq.
              subst target_slot.
              rewrite mcp_reactive_record_chunk_preserves_buffer.
              exact Hin.
            }
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply mcp_reactive_put_slot_state_preserves_buffer_member.
            {
              exact Hin.
            }
            {
              intro Heq.
              subst target_slot.
              rewrite mcp_reactive_record_chunk_preserves_buffer.
              exact Hin.
            }
          }
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st)
            eqn:Hactive.
          {
            change
              (continue_after_chunk_progress
                 validators decrypt_share recover_proposals fast_certificate_shares
                 sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate
                 me (chunk_header_slot (chunk_message_header chunk))
                 ([], st, []) = (outputs, st', sent)) in Hhandler.
            eapply mcp_reactive_continue_after_chunk_progress_preserves_buffer;
              eauto.
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            exact Hin.
          }
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hin.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (get_slot_state (vote_message_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember
          (if vote_seen vote (mss_votes slot_state0)
           then
             (record_valid_vote_chunks
                valid_chunk_message
                (decidable.bool_decide
                   (now <= slot_deadline (vote_message_slot vote)))
                (vote_message_chunks vote) slot_state0)
           else
             record_vote vote
               (record_valid_vote_chunks
                  valid_chunk_message
                  (decidable.bool_decide
                     (now <= slot_deadline (vote_message_slot vote)))
                  (vote_message_chunks vote) slot_state0))
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_member :
            target_slot = vote_message_slot vote ->
            In
              (original_src, buffered)
              (mss_buffered_messages slot_state)).
        {
          intro Heq.
          subst target_slot.
          subst slot_state.
          destruct (vote_seen vote (mss_votes slot_state0)).
          {
            rewrite mcp_reactive_record_valid_vote_chunks_preserves_buffer.
            subst slot_state0.
            exact Hin.
          }
          {
            rewrite mcp_reactive_record_vote_preserves_buffer.
            rewrite mcp_reactive_record_valid_vote_chunks_preserves_buffer.
            subst slot_state0.
            exact Hin.
          }
        }
        destruct
          (try_fast_metablock
             (vote_message_slot vote) (mss_votes slot_state))
          as [fast_mb |] eqn:Hfast.
        {
          match type of Hhandler with
          | context [if ?condition then _ else _] =>
              destruct condition eqn:?
          end.
          {
            destruct
              (@process_fast_metablock_and_due_mvba
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _ _ _
                 validators phase_gap decrypt_share recover_proposals
                 sign_commit_entries valid_fast_metablock valid_commit_vote
                 valid_mvba_input try_fallback_metablock
                 me now (vote_message_slot vote) fast_mb slot_state)
              as [[slot_state' phase_outputs] phase_sent] eqn:Hprocess.
            eapply mcp_reactive_continue_after_chunk_progress_preserves_buffer.
            {
              exact Hhandler.
            }
            eapply mcp_reactive_put_slot_state_preserves_buffer_member.
            {
              exact Hin.
            }
            {
              intro Heq.
              rewrite
                (mcp_reactive_process_fast_metablock_and_due_mvba_preserves_buffer
                   me now (vote_message_slot vote) fast_mb slot_state
                   Hprocess).
              exact (Hslot_member Heq).
            }
          }
          {
            destruct
              (slot_phase_step
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 sign_entry sign_fallback_entry sign_fallback_slot
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st))
              as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
            eapply mcp_reactive_continue_after_chunk_progress_preserves_buffer.
            {
              exact Hhandler.
            }
            eapply mcp_reactive_slot_phase_step_preserves_buffer.
            {
              exact Hphase.
            }
            eapply mcp_reactive_put_slot_state_preserves_buffer_member.
            {
              exact Hin.
            }
            {
              exact Hslot_member.
            }
          }
        }
        {
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               sign_entry sign_fallback_entry sign_fallback_slot
               valid_fast_metablock valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          eapply mcp_reactive_continue_after_chunk_progress_preserves_buffer.
          {
            exact Hhandler.
          }
          eapply mcp_reactive_slot_phase_step_preserves_buffer.
          {
            exact Hphase.
          }
          eapply mcp_reactive_put_slot_state_preserves_buffer_member.
          {
            exact Hin.
          }
          {
            exact Hslot_member.
          }
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply mcp_reactive_buffer_message_for_slot_preserves_member.
        exact Hin.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock
             me now s mb (get_slot_state s st))
          as [[slot_state' phase_outputs] phase_sent] eqn:Hprocess.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply mcp_reactive_put_slot_state_preserves_buffer_member.
        {
          exact Hin.
        }
        {
          intro Heq.
          rewrite
            (mcp_reactive_process_fast_metablock_and_due_mvba_preserves_buffer
               me now s mb (get_slot_state s st) Hprocess).
          subst target_slot.
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply mcp_reactive_buffer_message_for_slot_preserves_member.
        exact Hin.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (get_slot_state (commit_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember
          (record_commit_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hlocal_member :
            In
              (original_src, buffered)
              (mss_buffered_messages
                 (get_slot_state target_slot
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st)))).
        {
          eapply mcp_reactive_put_slot_state_preserves_buffer_member.
          {
            exact Hin.
          }
          {
            intro Heq.
            subst target_slot slot_state.
            rewrite mcp_reactive_record_commit_vote_preserves_buffer.
            subst slot_state0.
            exact Hin.
          }
        }
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state))
          as [fast_cert |] eqn:Hcert.
        {
          match type of Hhandler with
          | context [if ?condition then _ else _] =>
              destruct condition eqn:?
          end.
          {
            remember
              (@RetainedFastCommitCertificate
                 Validator Root Share Sig FastCommitCert
                 (commit_vote_slot vote) (commit_vote_entries vote) fast_cert)
              as retained.
            destruct
              (@process_retained_finalization_certificate
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _ _ _
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate retained
                 (remember_finalization_certificate retained
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st)))
              as [[final_outputs final_state] final_sent] eqn:Hfinalize.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply
              mcp_reactive_process_retained_certificate_preserves_buffer
              with
                (cert := retained)
                (st :=
                   remember_finalization_certificate retained
                     (put_slot_state
                        (commit_vote_slot vote) slot_state st))
                (outputs := final_outputs)
                (sent := final_sent)
                (target_slot := target_slot)
                (original_src := original_src)
                (buffered := buffered).
            {
              exact Hfinalize.
            }
            {
              rewrite
                mcp_reactive_remember_finalization_certificate_preserves_buffer.
              exact Hlocal_member.
            }
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            exact Hlocal_member.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hlocal_member.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply mcp_reactive_buffer_message_for_slot_preserves_member.
        exact Hin.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (@RetainedFastCommitCertificate
             Validator Root Share Sig FastCommitCert s entries cert)
          as retained.
        remember
          (remember_finalization_certificate retained st)
          as retained_state eqn:Hretained_state.
        assert
          (Hretained_member :
            In
              (original_src, buffered)
              (mss_buffered_messages
                 (get_slot_state target_slot retained_state))).
        {
          subst retained_state.
          rewrite
            mcp_reactive_remember_finalization_certificate_preserves_buffer.
          exact Hin.
        }
        destruct (active_participating s st).
        {
          eapply
            mcp_reactive_process_retained_certificate_preserves_buffer
            with
              (cert := retained)
              (st := retained_state)
              (outputs := outputs)
              (sent := sent)
              (target_slot := target_slot)
              (original_src := original_src)
              (buffered := buffered);
            eauto.
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hretained_member.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hin.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (get_slot_state (fallback_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember
          (record_fallback_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply mcp_reactive_slot_phase_step_preserves_buffer.
        {
          exact Hphase.
        }
        eapply mcp_reactive_put_slot_state_preserves_buffer_member.
        {
          exact Hin.
        }
        {
          intro Heq.
          subst target_slot slot_state.
          rewrite mcp_reactive_record_fallback_vote_preserves_buffer.
          subst slot_state0.
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply mcp_reactive_buffer_message_for_slot_preserves_member.
        exact Hin.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (get_slot_state (fallback_commit_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember
          (record_fallback_commit_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hlocal_member :
            In
              (original_src, buffered)
              (mss_buffered_messages
                 (get_slot_state target_slot
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))).
        {
          eapply mcp_reactive_put_slot_state_preserves_buffer_member.
          {
            exact Hin.
          }
          {
            intro Heq.
            subst target_slot slot_state.
            rewrite
              mcp_reactive_record_fallback_commit_vote_preserves_buffer.
            subst slot_state0.
            exact Hin.
          }
        }
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state))
          as [fallback_cert |] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert).
          {
            remember
              (@RetainedFallbackCommitCertificate
                 Validator Root Share Sig FastCommitCert
                 (fallback_commit_vote_slot vote)
                 (fallback_commit_vote_entries vote) fallback_cert)
              as retained.
            destruct
              (@process_retained_finalization_certificate
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _ _ _
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate retained
                 (remember_finalization_certificate retained
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[final_outputs final_state] final_sent] eqn:Hfinalize.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply
              mcp_reactive_process_retained_certificate_preserves_buffer
              with
                (cert := retained)
                (st :=
                   remember_finalization_certificate retained
                     (put_slot_state
                        (fallback_commit_vote_slot vote) slot_state st))
                (outputs := final_outputs)
                (sent := final_sent)
                (target_slot := target_slot)
                (original_src := original_src)
                (buffered := buffered).
            {
              exact Hfinalize.
            }
            {
              rewrite
                mcp_reactive_remember_finalization_certificate_preserves_buffer.
              exact Hlocal_member.
            }
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            exact Hlocal_member.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hlocal_member.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply mcp_reactive_buffer_message_for_slot_preserves_member.
        exact Hin.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (@RetainedFallbackCommitCertificate
             Validator Root Share Sig FastCommitCert s entries cert)
          as retained.
        remember
          (remember_finalization_certificate retained st)
          as retained_state eqn:Hretained_state.
        assert
          (Hretained_member :
            In
              (original_src, buffered)
              (mss_buffered_messages
                 (get_slot_state target_slot retained_state))).
        {
          subst retained_state.
          rewrite
            mcp_reactive_remember_finalization_certificate_preserves_buffer.
          exact Hin.
        }
        destruct (active_participating s st).
        {
          eapply
            mcp_reactive_process_retained_certificate_preserves_buffer
            with
              (cert := retained)
              (st := retained_state)
              (outputs := outputs)
              (sent := sent)
              (target_slot := target_slot)
              (original_src := original_src)
              (buffered := buffered);
            eauto.
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hretained_member.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hin.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (record_valid_vote_chunks
             valid_chunk_message false chunks
             (get_slot_state (retained_finalization_slot retained) st))
          as slot_state eqn:Hslot_state.
        remember
          (remember_finalization_certificate retained
             (put_slot_state
                (retained_finalization_slot retained) slot_state st))
          as retained_state eqn:Hretained_state.
        assert
          (Hretained_member :
            In
              (original_src, buffered)
              (mss_buffered_messages
                 (get_slot_state target_slot retained_state))).
        {
          subst retained_state.
          rewrite
            mcp_reactive_remember_finalization_certificate_preserves_buffer.
          eapply mcp_reactive_put_slot_state_preserves_buffer_member.
          {
            exact Hin.
          }
          {
            intro Heq.
            subst target_slot slot_state.
            rewrite mcp_reactive_record_valid_vote_chunks_preserves_buffer.
            exact Hin.
          }
        }
        destruct (active_participating (retained_finalization_slot retained) st).
        {
          destruct
            (@process_retained_finalization_certificate
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained retained_state)
            as [[final_outputs final_state] final_sent] eqn:Hfinalize.
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          eapply mcp_reactive_process_retained_certificate_preserves_buffer;
            eauto.
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hretained_member.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hin.
      }
    }
    {
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      exact Hin.
    }
    {
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      exact Hin.
    }
  Qed.

  Lemma mcp_reactive_honest_net_handler_preserves_buffer
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (target_slot : SlotT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st)) ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state target_slot st')).
  Proof.
    intros Hhandler Hin.
    unfold honest_net_handler in Hhandler.
    eapply mcp_reactive_honest_protocol_message_handler_preserves_buffer.
    {
      exact Hhandler.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma mcp_reactive_timed_step_preserves_buffer
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (target_slot : SlotT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @honest_node Validator node_is_honest v ->
    @timed_step McpTimedParamsT net net' ev ->
    (exists st,
      tn_state net v = McpHonestState st /\
      In
        (original_src, buffered)
        (mss_buffered_messages (get_slot_state target_slot st))) ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      In
        (original_src, buffered)
        (mss_buffered_messages (get_slot_state target_slot st')).
  Proof.
    intros Hhonest Hstep Hbuffered_net.
    destruct Hbuffered_net as [st [Hstate Hin]].
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@honest_net_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _ _ _ _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries valid_chunk_message valid_vote_message
             valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote
             valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_reactive_honest_net_handler_preserves_buffer.
          {
            exact Hhonest_handler.
          }
          {
            exact Hin.
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hin].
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
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_reactive_honest_input_handler_preserves_buffer;
            eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hin].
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
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_reactive_honest_input_handler_preserves_buffer;
            eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hin].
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
        exists st.
        split; [reflexivity | exact Hin].
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hin].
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
          (@honest_timer_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators network_delta phase_gap
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outputs' st_after] sent'] timer_commands']
          eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_reactive_honest_timer_handler_preserves_buffer;
            eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; [exact Hstate | exact Hin].
      }
    }
    all:
      exists st;
      split; [exact Hstate | exact Hin].
  Qed.

  Lemma mcp_reactive_timed_step_star_preserves_buffer
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (target_slot : SlotT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @honest_node Validator node_is_honest v ->
    @timed_step_star McpTimedParamsT net net' tr ->
    (exists st,
      tn_state net v = McpHonestState st /\
      In
        (original_src, buffered)
        (mss_buffered_messages (get_slot_state target_slot st))) ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      In
        (original_src, buffered)
        (mss_buffered_messages (get_slot_state target_slot st')).
  Proof.
    intros Hhonest Hstar Hbuffered.
    induction Hstar as [net0 | net1 net2 net3 ev rest Hstep Hsuffix IH].
    {
      exact Hbuffered.
    }
    {
      apply IH.
      eapply mcp_reactive_timed_step_preserves_buffer.
      {
        exact Hhonest.
      }
      {
        exact Hstep.
      }
      {
        exact Hbuffered.
      }
    }
  Qed.

  Definition mcp_reactive_valid_buffered_message
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) : Prop :=
    match buffered with
    | BufferedVote vote =>
        validator_member validators (vote_message_voter vote) = true /\
        valid_vote_message (vote_message_voter vote) vote = true
    | BufferedFastBlock s mb =>
        valid_fast_metablock mb = true /\
        metablock_slot mb = s
    | BufferedCommitVote vote =>
        validator_member validators (commit_vote_voter vote) = true /\
        valid_commit_vote (commit_vote_voter vote) vote = true
    | BufferedFallbackVote vote =>
        validator_member validators (fallback_vote_voter vote) = true /\
        valid_fallback_vote (fallback_vote_voter vote) vote = true
    | BufferedFallbackCommitVote vote =>
        validator_member validators
          (fallback_commit_vote_voter vote) = true /\
        valid_fallback_commit_vote
          sign_fallback_entry sign_commit_entries
          valid_commit_vote
          (fallback_commit_vote_voter vote) vote = true
    end.

  Lemma mcp_reactive_buffer_message_for_slot_adds
      (s : SlotT) (src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (st : McpLocalStateT) :
    In
      (src, buffered)
      (mss_buffered_messages
         (get_slot_state s
            (buffer_message_for_slot true s src buffered st))).
  Proof.
    unfold buffer_message_for_slot.
    rewrite mcp_liveness_get_put_slot_state_eq.
    simpl.
    left.
    reflexivity.
  Qed.

  Lemma mcp_reactive_honest_protocol_handler_buffers_valid_inactive
      (now : LocalTime) (me src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    mcp_reactive_valid_buffered_message buffered ->
    active_participating (buffered_mcp_message_slot buffered) st = false ->
    @honest_protocol_message_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src (buffered_mcp_message_payload buffered) st =
      (outputs, st', sent) ->
    In
      (src, buffered)
      (mss_buffered_messages
         (get_slot_state (buffered_mcp_message_slot buffered) st')).
  Proof.
    intros Hvalid Hinactive Hhandler.
    destruct buffered as
      [vote | s mb | vote | vote | vote];
      simpl in Hvalid, Hinactive, Hhandler |- *.
    {
      destruct Hvalid as [Hmember Hvote_valid].
      rewrite decidable.bool_decide_eq_false_2 in Hhandler.
      2: {
        intros [_ [_ Hactive]].
        rewrite Hinactive in Hactive.
        discriminate.
      }
      rewrite decidable.bool_decide_eq_true_2 in Hhandler.
      2: {
        repeat split; assumption.
      }
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      apply mcp_reactive_buffer_message_for_slot_adds.
    }
    {
      destruct Hvalid as [Hfast_valid Hslot].
      rewrite decidable.bool_decide_eq_false_2 in Hhandler.
      2: {
        intros [_ [_ Hactive]].
        rewrite Hinactive in Hactive.
        discriminate.
      }
      rewrite decidable.bool_decide_eq_true_2 in Hhandler.
      2: {
        repeat split; assumption.
      }
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      apply mcp_reactive_buffer_message_for_slot_adds.
    }
    {
      destruct Hvalid as [Hmember Hvote_valid].
      rewrite decidable.bool_decide_eq_false_2 in Hhandler.
      2: {
        intros [_ [_ [Hactive _]]].
        rewrite Hinactive in Hactive.
        discriminate.
      }
      rewrite decidable.bool_decide_eq_true_2 in Hhandler.
      2: {
        repeat split; assumption.
      }
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      apply mcp_reactive_buffer_message_for_slot_adds.
    }
    {
      destruct Hvalid as [Hmember Hvote_valid].
      rewrite decidable.bool_decide_eq_false_2 in Hhandler.
      2: {
        intros [_ [_ Hactive]].
        rewrite Hinactive in Hactive.
        discriminate.
      }
      rewrite decidable.bool_decide_eq_true_2 in Hhandler.
      2: {
        repeat split; assumption.
      }
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      apply mcp_reactive_buffer_message_for_slot_adds.
    }
    {
      destruct Hvalid as [Hmember Hvote_valid].
      rewrite decidable.bool_decide_eq_false_2 in Hhandler.
      2: {
        intros [_ [_ Hactive]].
        rewrite Hinactive in Hactive.
        discriminate.
      }
      rewrite decidable.bool_decide_eq_true_2 in Hhandler.
      2: {
        repeat split; assumption.
      }
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      apply mcp_reactive_buffer_message_for_slot_adds.
    }
  Qed.

  Lemma mcp_reactive_honest_net_handler_buffered_payload
      (now : LocalTime) (me src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (st : McpLocalStateT) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src (buffered_mcp_message_payload buffered) st =
    @honest_protocol_message_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src (buffered_mcp_message_payload buffered) st.
  Proof.
    destruct buffered; reflexivity.
  Qed.

  Lemma mcp_reactive_delivered_valid_message_active_or_buffered_before_later
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_later : McpEventT)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = buffered_mcp_message_payload buffered ->
    mcp_reactive_valid_buffered_message buffered ->
    In ev_later tr ->
    te_time ev_delivery < te_time ev_later ->
    exists receiver_st_before receiver_st_after sent
      pre_delivery post_delivery net_before_delivery net_after_delivery
      pre_later post_later net_before_later net_after_later st_later,
      tr = pre_later ++ ev_later :: post_later /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before_later pre_later /\
      @timed_step McpTimedParamsT
        net_before_later net_after_later ev_later /\
      @timed_step_star
        McpTimedParamsT net_after_later net post_later /\
      tn_state net_before_later (tp_dst p) = McpHonestState st_later /\
      tr = pre_delivery ++ ev_delivery :: post_delivery /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before_delivery pre_delivery /\
      @timed_step McpTimedParamsT
        net_before_delivery net_after_delivery ev_delivery /\
      tn_state net_before_delivery (tp_dst p) =
        McpHonestState receiver_st_before /\
      tn_state net_after_delivery (tp_dst p) =
        McpHonestState receiver_st_after /\
      @timed_step_star
        McpTimedParamsT net_after_delivery net post_delivery /\
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        (local_clock (tp_dst p) (te_time ev_delivery))
        (tp_dst p) (tp_src p)
        (buffered_mcp_message_payload buffered) receiver_st_before =
      (outputs, receiver_st_after, sent) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert _
         (buffered_mcp_message_slot buffered) receiver_st_before = true \/
       In
         (tp_src p, buffered)
         (mss_buffered_messages
            (get_slot_state
               (buffered_mcp_message_slot buffered) st_later))).
  Proof.
    intros Hexec Hhonest_dst Hin_delivery Hdelivery Hbody Hvalid
      Hin_later Hdelivery_before_later.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev_delivery
         Hexec Hhonest_dst Hin_delivery Hdelivery)
      as [pre [post [net_before [net_after
        [receiver_st_before [receiver_st_after [sent [next_id [next_id'
          [Htr [Hprefix [Hstep [Hsuffix
            [Hstate_before [Hstate_after [Hhandler _Htag]]]]]]]]]]]]]]]].
    assert (Hin_later_post : In ev_later post).
    {
      eapply mcp_liveness_event_strictly_after_split_in_suffix.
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
        exact Hin_later.
      }
      {
        exact Hdelivery_before_later.
      }
    }
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT net_after net post ev_later
         Hsuffix Hin_later_post)
      as [between [post_later [net_before_later [net_after_later
        [Hpost [Hbetween [Hlater_step Hafter_later]]]]]]].
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=net_after) (net':=net_before_later) (tr:=between)
         (tp_dst p) (st:=receiver_st_after)
         Hbetween Hstate_after)
      as [st_later Hstate_later].
    assert
      (Hhandler_payload :
        @honest_net_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _ _ _ _ _ _
          validators phase_gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
          sign_entry sign_fallback_entry sign_fallback_slot
          sign_commit_entries valid_chunk_message valid_vote_message
          valid_fast_metablock valid_commit_vote
          valid_fast_commit_certificate valid_fallback_vote
          valid_mvba_input try_fast_metablock
          try_fast_commit_certificate try_fallback_metablock
          (local_clock (tp_dst p) (te_time ev_delivery))
          (tp_dst p) (tp_src p)
          (buffered_mcp_message_payload buffered) receiver_st_before =
        (outputs, receiver_st_after, sent)).
    {
      rewrite <- Hbody.
      exact Hhandler.
    }
    set (pre_later := List.app pre (ev_delivery :: between)).
    exists receiver_st_before.
    exists receiver_st_after.
    exists sent.
    exists pre.
    exists post.
    exists net_before.
    exists net_after.
    exists pre_later.
    exists post_later.
    exists net_before_later.
    exists net_after_later.
    exists st_later.
    split.
    {
      subst pre_later.
      rewrite Htr.
      rewrite Hpost.
      rewrite <- app_assoc.
      reflexivity.
    }
    split.
    {
      eapply mcp_timed_step_star_app.
      {
        exact Hprefix.
      }
      {
        econstructor.
        {
          exact Hstep.
        }
        {
          exact Hbetween.
        }
      }
    }
    split.
    {
      exact Hlater_step.
    }
    split.
    {
      exact Hafter_later.
    }
    split.
    {
      exact Hstate_later.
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
      exact Hstate_before.
    }
    split.
    {
      exact Hstate_after.
    }
    split.
    {
      exact Hsuffix.
    }
    split.
    {
      exact Hhandler_payload.
    }
    destruct
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert _
         (buffered_mcp_message_slot buffered) receiver_st_before)
      eqn:Hactive.
    {
      left.
      reflexivity.
    }
    {
      right.
      assert
        (Hbuffered_after :
          In
            (tp_src p, buffered)
            (mss_buffered_messages
               (get_slot_state
                  (buffered_mcp_message_slot buffered)
                  receiver_st_after))).
      {
        rewrite
          mcp_reactive_honest_net_handler_buffered_payload
          in Hhandler_payload.
        eapply
          (mcp_reactive_honest_protocol_handler_buffers_valid_inactive
             (local_clock (tp_dst p) (te_time ev_delivery))
             (tp_dst p) (tp_src p) buffered receiver_st_before);
          eauto.
      }
      destruct
        (mcp_reactive_timed_step_star_preserves_buffer
           (net:=net_after) (net':=net_before_later) (tr:=between)
           (v:=tp_dst p)
           (buffered_mcp_message_slot buffered) (tp_src p) buffered
           Hhonest_dst Hbetween)
        as [st_later' [Hstate_later' Hbuffered_later]].
      {
        exists receiver_st_after.
        split.
        {
          exact Hstate_after.
        }
        {
          exact Hbuffered_after.
        }
      }
      assert
        (Heq_state :
          @McpHonestState
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert ByzantineData st_later' =
          @McpHonestState
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert ByzantineData st_later).
      {
        transitivity (tn_state net_before_later (tp_dst p)).
        {
          symmetry.
          exact Hstate_later'.
        }
        {
          exact Hstate_later.
        }
      }
      inversion Heq_state; subst st_later'.
      exact Hbuffered_later.
    }
  Qed.

  Lemma mcp_reactive_honest_input_step_runs_handler_with_tags
      (net_before net_after : McpNetworkT)
      (v : Validator) (inp : McpInputT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (timer_commands : list (timer_command McpTimerT))
      (ev : McpEventT) (st_before : McpLocalStateT) :
    @honest_node Validator node_is_honest v ->
    @timed_step McpTimedParamsT net_before net_after ev ->
    tn_state net_before v = McpHonestState st_before ->
    te_kind ev =
      @TimedEventInput McpTimedParamsT
        v inp outputs new_packets timer_commands ->
    exists st_after sent next_id next_id',
      tn_state net_after v = McpHonestState st_after /\
      @honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators decrypt_share recover_proposals fast_certificate_shares
        sign_fallback_entry sign_commit_entries
        valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
        v inp st_before = (outputs, st_after, sent) /\
      @tag_packets_from McpTimedParamsT
        (te_time ev) next_id v sent = (new_packets, next_id').
  Proof.
    intros _Hhonest Hstep Hstate_before Hinput.
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs' d sent
        new_packets' next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp' outputs' d sent new_packets' next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp' outputs' d sent timer_commands'
        new_packets' next_id' Htime Hstarted Hhandler Htimer_commands' Htag
      | net0 event_time h outputs' d sent timer_commands'
        new_packets' next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs' d sent
        timer_commands' new_packets' next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hinput;
      inversion Hinput;
      subst;
      clear Hinput;
      try discriminate.
    {
      change
        (@mcp_input_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert ByzantineData
          _ _ _ validators decrypt_share recover_proposals fast_certificate_shares
          sign_fallback_entry sign_commit_entries
          valid_commit_vote valid_fast_commit_certificate valid_mvba_input
          valid_mvba_certificate byzantine_input_handler
          v inp (tn_state net0 v) =
        (outputs, d, sent)) in Hhandler.
      replace (tn_state net0 v) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate v inp st_before)
        as [[outputs0 st_after] sent0] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      exists st_after, sent, (tn_next_id net0), next_id'.
      split.
      {
        autorewrite with timed_network_state.
        reflexivity.
      }
      split.
      {
        reflexivity.
      }
      {
        exact Htag.
      }
    }
    {
      change
        (@mcp_input_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert ByzantineData
          _ _ _ validators decrypt_share recover_proposals fast_certificate_shares
          sign_fallback_entry sign_commit_entries
          valid_commit_vote valid_fast_commit_certificate valid_mvba_input
          valid_mvba_certificate byzantine_input_handler
          v inp (tn_state net0 v) =
        (outputs, d, sent)) in Hhandler.
      replace (tn_state net0 v) with
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           ByzantineData st_before)
        in Hhandler by (symmetry; exact Hstate_before).
      cbn in Hhandler.
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate v inp st_before)
        as [[outputs0 st_after] sent0] eqn:Hhonest_handler.
      inversion Hhandler; subst; clear Hhandler.
      exists st_after, sent, (tn_next_id net0), next_id'.
      split.
      {
        autorewrite with timed_network_state.
        reflexivity.
      }
      split.
      {
        reflexivity.
      }
      {
        exact Htag.
      }
    }
  Qed.

  Lemma mcp_reactive_open_step_completes_or_sends_replay_packet
      (net_before net_after : McpNetworkT)
      (v original_src : Validator) (s : SlotT)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (timer_commands : list (timer_command McpTimerT))
      (ev_open : McpEventT) (st_before : McpLocalStateT) :
    @honest_node Validator node_is_honest v ->
    @timed_step McpTimedParamsT net_before net_after ev_open ->
    tn_state net_before v = McpHonestState st_before ->
    te_kind ev_open =
      @TimedEventInput McpTimedParamsT
        v (MInputOpenSlot s) outputs new_packets timer_commands ->
    In (MOutputOpened s) outputs ->
    buffered_mcp_message_slot buffered = s ->
    In
      (original_src, buffered)
      (mss_buffered_messages (get_slot_state s st_before)) ->
    mcp_local_chunks_valid valid_chunk_message st_before ->
    mcp_recovery_implementation_for_slot net_before s ->
    In (MOutputCompleted (slot_number s)) outputs \/
    exists p : @timed_packet McpTimedParamsT,
      In p new_packets /\
      tp_sender p = v /\
      tp_src p = v /\
      tp_dst p = v /\
      tp_body p =
        (MMsgBufferedReplay original_src buffered : McpMessageT) /\
      tp_sent_at p = te_time ev_open.
  Proof.
    intros Hhonest Hstep Hstate_before Hkind Hopened Hslot Hbuffered
      Hchunks_valid Himplementation.
    destruct
      (mcp_reactive_honest_input_step_runs_handler_with_tags
         (net_before:=net_before) (net_after:=net_after)
         (v:=v) (inp:=MInputOpenSlot s)
         (outputs:=outputs) (new_packets:=new_packets)
         (timer_commands:=timer_commands)
         (ev:=ev_open) (st_before:=st_before)
         Hhonest Hstep Hstate_before Hkind)
      as [st_after [sent [next_id [next_id'
        [_Hstate_after [Hhandler Htag]]]]]].
    destruct
      (mcp_reactive_open_input_handler_completes_or_replays
         v original_src (s:=s) buffered (st:=st_before)
         (st':=st_after) (outputs:=outputs) (sent:=sent)
         Hhandler Hopened Hslot Hbuffered Hchunks_valid
         (fun cert Hin Hslot => Himplementation v st_before cert
           Hstate_before Hin Hslot))
      as [Hcompleted | Hreplay].
    {
      left.
      exact Hcompleted.
    }
    {
      right.
      destruct
        (@tag_packets_from_out McpTimedParamsT
           (te_time ev_open) next_id v sent new_packets next_id'
           v (MMsgBufferedReplay original_src buffered) Htag Hreplay)
        as [p [Hp_in [Hsrc [Hdst [Hbody Hsent_at]]]]].
      exists p.
      split.
      {
        exact Hp_in.
      }
      split.
      {
        eapply tag_packets_from_sender; eauto.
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

  (**
    A valid one-shot message delivered before the receiver opens its slot is
    not lost.  Either the receiver was already participating at the original
    delivery, opening completes from retained evidence, or the open event
    emits a self-directed replay packet carrying the original transport source.
  *)
  Lemma mcp_reactive_delivery_before_open_active_completed_or_replayed
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open : McpEventT)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    mcp_recovery_implementation_for_slot net (buffered_mcp_message_slot buffered) ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = buffered_mcp_message_payload buffered ->
    mcp_reactive_valid_buffered_message buffered ->
    In ev_open tr ->
    te_time ev_delivery < te_time ev_open ->
    mcp_open_slot_input_event
      (tp_dst p) (buffered_mcp_message_slot buffered) ev_open ->
    mcp_event_outputs
      (tp_dst p)
      (MOutputOpened (buffered_mcp_message_slot buffered)) ev_open ->
    (exists receiver_st_before receiver_st_after received_sent
        pre_delivery post_delivery net_before_delivery net_after_delivery,
      tr = pre_delivery ++ ev_delivery :: post_delivery /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before_delivery pre_delivery /\
      @timed_step
        McpTimedParamsT net_before_delivery net_after_delivery ev_delivery /\
      tn_state net_before_delivery (tp_dst p) =
        McpHonestState receiver_st_before /\
      tn_state net_after_delivery (tp_dst p) =
        McpHonestState receiver_st_after /\
      @timed_step_star
        McpTimedParamsT net_after_delivery net post_delivery /\
      @active_participating
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert _
        (buffered_mcp_message_slot buffered) receiver_st_before = true /\
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        (local_clock (tp_dst p) (te_time ev_delivery))
        (tp_dst p) (tp_src p)
        (buffered_mcp_message_payload buffered) receiver_st_before =
      (outputs, receiver_st_after, received_sent)) \/
    mcp_event_outputs
      (tp_dst p)
      (MOutputCompleted
         (slot_number (buffered_mcp_message_slot buffered))) ev_open \/
    exists replay_packet : @timed_packet McpTimedParamsT,
      @sent_in_trace McpTimedParamsT replay_packet tr /\
      In replay_packet (@event_sent_packets McpTimedParamsT ev_open) /\
      tp_sender replay_packet = tp_dst p /\
      tp_src replay_packet = tp_dst p /\
      tp_dst replay_packet = tp_dst p /\
      tp_body replay_packet =
        (MMsgBufferedReplay (tp_src p) buffered : McpMessageT) /\
      tp_sent_at replay_packet = te_time ev_open.
  Proof.
    intros Hexec Himplementation Hhonest_dst Hin_delivery Hdelivery Hbody Hvalid
      Hin_open Hdelivery_before_open Hinput Hopened.
    destruct
      (mcp_reactive_delivered_valid_message_active_or_buffered_before_later
         (tr:=tr) (net:=net) (p:=p)
         (outputs:=outputs) (new_packets:=new_packets)
         ev_delivery ev_open buffered
         Hexec Hhonest_dst Hin_delivery Hdelivery Hbody Hvalid
         Hin_open Hdelivery_before_open)
      as
        (receiver_st_before & receiver_st_after & received_sent
         & pre_delivery & post_delivery
         & net_before_delivery & net_after_delivery
         & pre_open & post_open
         & net_before_open & net_after_open & st_open
         & Htr_open & Hprefix_open & Hstep_open & Hsuffix_open
         & Hstate_before_open
         & Htr_delivery & Hprefix_delivery & Hstep_delivery
         & Hreceived_state_before & Hreceived_state_after
         & Hreceived_suffix & Hreceived_handler & Hactive_or_buffered).
    destruct Hactive_or_buffered as [Hactive | Hbuffered].
    {
      left.
      exists receiver_st_before, receiver_st_after, received_sent,
        pre_delivery, post_delivery, net_before_delivery, net_after_delivery.
      repeat split; assumption.
    }
    right.
    destruct ev_open as [open_time open_kind].
    cbn [mcp_open_slot_input_event event_input] in Hinput.
    destruct open_kind as
      [ delivered_packet open_outputs open_packets
      | delivered_packet open_outputs open_packets open_timer_commands
      | open_node open_input open_outputs open_packets open_timer_commands
      | startup_node startup_outputs startup_packets startup_timer_commands
      | timer_node timer_payload timer_outputs timer_packets timer_commands
      | dropped_packet
      | ];
      try contradiction.
    destruct Hinput as [Hopen_node Hopen_input].
    subst open_node open_input.
    cbn in Hopened.
    destruct Hopened as [_ Hopened].
    assert (Hchunks_open : mcp_local_chunks_valid valid_chunk_message st_open).
    {
      destruct (mcp_liveness_initialized_honest_local_chunks_valid
        (tr:=pre_open) (net:=net_before_open) (v:=tp_dst p)
        Hprefix_open Hhonest_dst) as [st_valid [Hstate_valid Hvalid_chunks]].
      change (@tn_state McpTimedParamsT net_before_open (tp_dst p) =
        McpHonestState st_valid) in Hstate_valid.
      rewrite Hstate_before_open in Hstate_valid.
      inversion Hstate_valid; subst st_valid. exact Hvalid_chunks.
    }
    assert (Himplementation_open : mcp_recovery_implementation_for_slot
      net_before_open (buffered_mcp_message_slot buffered)).
    {
      intros v st cert Hstate Hmem Hslot.
      eapply (mcp_recovery_implementation_before_suffix
        (fun _ => buffered_mcp_message_slot buffered) v cert).
      { exact Himplementation. }
      { econstructor; [exact Hstep_open|exact Hsuffix_open]. }
      { exact Hstate. }
      { exact Hmem. }
      { exact Hslot. }
    }
    destruct
      (mcp_reactive_open_step_completes_or_sends_replay_packet
         (net_before:=net_before_open) (net_after:=net_after_open)
         (v:=tp_dst p) (tp_src p)
         (s:=buffered_mcp_message_slot buffered) buffered
         (outputs:=open_outputs) (new_packets:=open_packets)
         (timer_commands:=open_timer_commands)
         (ev_open:=
            {|
              te_time := open_time;
              te_kind :=
                @TimedEventInput McpTimedParamsT
                  (tp_dst p)
                  (MInputOpenSlot (buffered_mcp_message_slot buffered))
                  open_outputs open_packets open_timer_commands;
            |})
         (st_before:=st_open)
         Hhonest_dst Hstep_open Hstate_before_open eq_refl
         Hopened eq_refl Hbuffered Hchunks_open Himplementation_open)
      as [Hcompleted | Hreplay].
    {
      left.
      cbn [mcp_event_outputs].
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
      destruct Hreplay as [replay_packet
        [Hin_replay [Hsender [Hsrc [Hdst [Hreplay_body Hsent_at]]]]]].
      exists replay_packet.
      assert
        (Hin_event :
          In replay_packet
            (@event_sent_packets McpTimedParamsT
               {|
                 te_time := open_time;
                 te_kind :=
                   @TimedEventInput McpTimedParamsT
                     (tp_dst p)
                     (MInputOpenSlot
                        (buffered_mcp_message_slot buffered))
                     open_outputs open_packets open_timer_commands;
               |})).
      {
        exact Hin_replay.
      }
      split.
      {
        unfold sent_in_trace.
        exists
          {|
            te_time := open_time;
            te_kind :=
              @TimedEventInput McpTimedParamsT
                (tp_dst p)
                (MInputOpenSlot (buffered_mcp_message_slot buffered))
                open_outputs open_packets open_timer_commands;
          |}.
        split.
        {
          rewrite Htr_open.
          apply in_app_iff.
          right.
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hin_event.
        }
      }
      split.
      {
        exact Hin_event.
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
        exact Hreplay_body.
      }
      {
        exact Hsent_at.
      }
    }
  Qed.

  (**
    Delivering a local replay envelope executes exactly the ordinary Chorus
    receive handler for the buffered payload and its recorded transport source.
    The remaining witnesses are the standard timed-network delivery split and
    packet tags, so existing handler lemmas can consume this result directly.
  *)
  Lemma mcp_reactive_honest_replay_delivery_runs_original_handler_with_tags
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgBufferedReplay original_src buffered ->
    exists pre post net_before net_after
      st_before st_after sent next_id next_id',
      tr = pre ++ ev :: post /\
      @timed_step_star McpTimedParamsT
        (@timed_init_network McpTimedParamsT) net_before pre /\
      @timed_step McpTimedParamsT net_before net_after ev /\
      @timed_step_star McpTimedParamsT net_after net post /\
      tn_state net_before (tp_dst p) = McpHonestState st_before /\
      tn_state net_after (tp_dst p) = McpHonestState st_after /\
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_fallback_vote valid_mvba_input
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        (local_clock (tp_dst p) (te_time ev))
        (tp_dst p) original_src
        (buffered_mcp_message_payload buffered) st_before =
      (outputs, st_after, sent) /\
      @tag_packets_from McpTimedParamsT
        (te_time ev) next_id (tp_dst p) sent =
      (new_packets, next_id').
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver Hbody.
    destruct p as
      [packet_id packet_sender packet_src packet_dst packet_body packet_sent_at].
    cbn in *.
    subst packet_body.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net)
         (p:=
            (@mkTimedPacket McpTimedParamsT
               packet_id packet_sender packet_src packet_dst
               (MMsgBufferedReplay original_src buffered) packet_sent_at))
         (outputs:=outputs) (new_packets:=new_packets) ev
         Hexec Hhonest_dst Hin Hdeliver)
      as (pre & post & net_before & net_after
        & st_before & st_after & sent & next_id & next_id'
        & Htr & Hprefix & Hstep & Hsuffix
        & Hstate_before & Hstate_after & Hhandler & Htag).
    exists pre, post, net_before, net_after,
      st_before, st_after, sent, next_id, next_id'.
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
      destruct buffered; exact Hhandler.
    }
    {
      exact Htag.
    }
  Qed.

  Variable slot_at : nat -> SlotT.

  (**
    Once a canonical slot has been opened, its local state remains active at a
    later event unless that validator has completed or skipped the slot.

    This is the environment-free form needed by recovery: canonicality of
    honest openings is supplied directly, rather than through the steady-state
    [McpLivenessEnvironment].
  *)
  Lemma mcp_reactive_later_state_active_from_open
      (tr : list McpEventT) (net : McpNetworkT)
      (dst : Validator) (s : SlotT)
      (ev_open ev_later : McpEventT)
      (pre_later post_later : list McpEventT)
      (net_before_later net_after_later : McpNetworkT)
      (st_before : McpLocalStateT) :
    @honest_node Validator node_is_honest dst ->
    In ev_open tr ->
    mcp_event_outputs dst (MOutputOpened s) ev_open ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT net_after_later net post_later ->
    tn_state net_before_later dst = McpHonestState st_before ->
    te_time ev_open < te_time ev_later ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) dst opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (te_time ev_later) dst (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr (te_time ev_later) dst (slot_number s) ->
    active_participating s st_before = true.
  Proof.
    intros Hhonest_dst Hopen_in Hopened Htr Hprefix Hstep Hsuffix
      Hstate Hopen_before Hopenings_scheduled Hnot_completed Hnot_skipped.
    destruct
      (mcp_liveness_open_output_unresolved_state_components_by_time_bound
         (slot_at:=slot_at)
         (tr:=tr) (pre_later:=pre_later) (post_later:=post_later)
         (ev_later:=ev_later)
         (net_before_later:=net_before_later)
         (net_after_later:=net_after_later) (net_final:=net)
         (v:=dst) (st_later:=st_before)
         (bound:=te_time ev_later)
         ev_open s
         Hhonest_dst Hopen_in Hopened Htr Hprefix Hstep Hsuffix Hstate
         Hopen_before Hopenings_scheduled (le_n (te_time ev_later))
         Hnot_completed Hnot_skipped)
      as [_ [_ [_ Hactive]]].
    exact Hactive.
  Qed.

  (**
    A replayed first-round vote has the same persistent effect as an ordinary
    first-round vote delivery.  The implication records the executable
    handler's only protocol guard: the slot must be active when replay runs.
  *)
  Lemma mcp_reactive_replayed_vote_seen_persists_to_network
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (original_src : Validator)
      (vote : VoteMessageT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgBufferedReplay original_src (BufferedVote vote) ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    exists st_before,
      @active_participating
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert _
        (vote_message_slot vote) st_before = true ->
      exists st_final,
        tn_state net (tp_dst p) = McpHonestState st_final /\
        vote_seen vote
          (mss_votes
             (get_slot_state (vote_message_slot vote) st_final)) = true.
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver Hbody Hmember Hvalid.
    destruct
      (mcp_reactive_honest_replay_delivery_runs_original_handler_with_tags
         (tr:=tr) (net:=net) (p:=p)
         (outputs:=outputs) (new_packets:=new_packets)
         (original_src:=original_src) (buffered:=BufferedVote vote) ev
         Hexec Hhonest_dst Hin Hdeliver Hbody)
      as (pre & post & net_before & net_after
        & st_before & st_after & sent & next_id & next_id'
        & _Htr & _Hprefix & _Hstep & Hsuffix
        & _Hstate_before & Hstate_after & Hhandler & _Htag).
    exists st_before.
    intros Hactive.
    assert
      (Hseen_after :
        vote_seen vote
          (mss_votes
             (get_slot_state (vote_message_slot vote) st_after)) = true).
    {
      eapply mcp_liveness_honest_net_handler_vote_seen; eauto.
    }
    eapply mcp_liveness_timed_step_star_preserves_vote_seen.
    {
      exact Hhonest_dst.
    }
    {
      exact Hsuffix.
    }
    {
      exists st_after.
      split; assumption.
    }
  Qed.

  (**
    The corresponding replay fact for fallback votes.  Byzantine or duplicate
    evidence is still filtered by the ordinary fallback-vote verifier before
    this lemma can be applied.
  *)
  Lemma mcp_reactive_replayed_fallback_vote_seen_persists_to_network
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (original_src : Validator)
      (vote : FallbackVoteMessageT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p =
      MMsgBufferedReplay original_src (BufferedFallbackVote vote) ->
    validator_member validators (fallback_vote_voter vote) = true ->
    valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    exists st_before,
      @active_participating
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert _
        (fallback_vote_slot vote) st_before = true ->
      exists st_final,
        tn_state net (tp_dst p) = McpHonestState st_final /\
        fallback_vote_seen vote
          (mss_fallback_votes
             (get_slot_state (fallback_vote_slot vote) st_final)) = true.
  Proof.
    intros Hexec Hhonest_dst Hin Hdeliver Hbody Hmember Hvalid.
    destruct
      (mcp_reactive_honest_replay_delivery_runs_original_handler_with_tags
         (tr:=tr) (net:=net) (p:=p)
         (outputs:=outputs) (new_packets:=new_packets)
         (original_src:=original_src)
         (buffered:=BufferedFallbackVote vote) ev
         Hexec Hhonest_dst Hin Hdeliver Hbody)
      as (pre & post & net_before & net_after
        & st_before & st_after & sent & next_id & next_id'
        & _Htr & _Hprefix & _Hstep & Hsuffix
        & _Hstate_before & Hstate_after & Hhandler & _Htag).
    exists st_before.
    intros Hactive.
    assert
      (Hseen_after :
        fallback_vote_seen vote
          (mss_fallback_votes
             (get_slot_state (fallback_vote_slot vote) st_after)) = true).
    {
      eapply mcp_liveness_honest_net_handler_fallback_vote_seen; eauto.
    }
    eapply mcp_liveness_timed_step_star_preserves_fallback_vote_seen.
    {
      exact Hhonest_dst.
    }
    {
      exact Hsuffix.
    }
    {
      exists st_after.
      split; assumption.
    }
  Qed.

  (**
    A valid first-round vote delivered after the slot opening is recorded by
    the ordinary handler and remains recorded through the rest of the trace.
    The final unresolved hypotheses discharge the handler's active-slot guard.
  *)
  Lemma mcp_reactive_vote_delivered_after_open_seen
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open : McpEventT)
      (vote : VoteMessageT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgVote vote ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    In ev_open tr ->
    mcp_event_outputs
      (tp_dst p) (MOutputOpened (vote_message_slot vote)) ev_open ->
    te_time ev_open < te_time ev_delivery ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) (tp_dst p) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (tn_time net) (tp_dst p)
        (slot_number (vote_message_slot vote)) ->
    ~ mcp_slot_skipped_by_time
        tr (tn_time net) (tp_dst p)
        (slot_number (vote_message_slot vote)) ->
    exists st_final,
      tn_state net (tp_dst p) = McpHonestState st_final /\
      vote_seen vote
        (mss_votes
           (get_slot_state (vote_message_slot vote) st_final)) = true.
  Proof.
    intros Hexec Hhonest_dst Hin_delivery Hdelivery Hbody Hmember Hvalid
      Hin_open Hopened Hopen_before_delivery Hopenings_scheduled
      Hnot_completed Hnot_skipped.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev_delivery
         Hexec Hhonest_dst Hin_delivery Hdelivery)
      as (pre & post & net_before & net_after
        & st_before & st_after & sent & next_id & next_id'
        & Htr & Hprefix & Hstep & Hsuffix
        & Hstate_before & Hstate_after & Hhandler & _Htag).
    destruct p as [packet_id packet_sender packet_src packet_dst packet_body
      packet_sent_at].
    cbn in *.
    subst packet_body.
    assert
      (Hdelivery_time_le : te_time ev_delivery <= tn_time net).
    {
      eapply event_time_in_initialized_execution_le; eauto.
    }
    assert
      (Hnot_completed_delivery :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_delivery) packet_dst
            (slot_number (vote_message_slot vote))).
    {
      eapply mcp_slot_not_completed_by_later_time; eauto.
    }
    assert
      (Hnot_skipped_delivery :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_delivery) packet_dst
            (slot_number (vote_message_slot vote))).
    {
      eapply mcp_slot_not_skipped_by_later_time; eauto.
    }
    assert
      (Hactive :
        @active_participating
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert _
          (vote_message_slot vote) st_before = true).
    {
      eapply
        (mcp_reactive_later_state_active_from_open
           (tr:=tr) (net:=net) (dst:=packet_dst)
           (ev_later:=ev_delivery)
           (pre_later:=pre) (post_later:=post)
           (net_before_later:=net_before)
           (net_after_later:=net_after)
           (st_before:=st_before)
           (vote_message_slot vote) ev_open);
        eauto.
    }
    assert
      (Hseen_after :
        vote_seen vote
          (mss_votes
             (get_slot_state (vote_message_slot vote) st_after)) = true).
    {
      eapply mcp_liveness_honest_net_handler_vote_seen.
      {
        exact Hhandler.
      }
      all: assumption.
    }
    eapply mcp_liveness_timed_step_star_preserves_vote_seen.
    {
      exact Hhonest_dst.
    }
    {
      exact Hsuffix.
    }
    {
      exists st_after.
      split; assumption.
    }
  Qed.

  (**
    The corresponding post-open fact for a valid fallback vote.
  *)
  Lemma mcp_reactive_fallback_vote_delivered_after_open_seen
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open : McpEventT)
      (vote : FallbackVoteMessageT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgFallbackVote vote ->
    validator_member validators (fallback_vote_voter vote) = true ->
    valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    In ev_open tr ->
    mcp_event_outputs
      (tp_dst p) (MOutputOpened (fallback_vote_slot vote)) ev_open ->
    te_time ev_open < te_time ev_delivery ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) (tp_dst p) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (tn_time net) (tp_dst p)
        (slot_number (fallback_vote_slot vote)) ->
    ~ mcp_slot_skipped_by_time
        tr (tn_time net) (tp_dst p)
        (slot_number (fallback_vote_slot vote)) ->
    exists st_final,
      tn_state net (tp_dst p) = McpHonestState st_final /\
      fallback_vote_seen vote
        (mss_fallback_votes
           (get_slot_state (fallback_vote_slot vote) st_final)) = true.
  Proof.
    intros Hexec Hhonest_dst Hin_delivery Hdelivery Hbody Hmember Hvalid
      Hin_open Hopened Hopen_before_delivery Hopenings_scheduled
      Hnot_completed Hnot_skipped.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) ev_delivery
         Hexec Hhonest_dst Hin_delivery Hdelivery)
      as (pre & post & net_before & net_after
        & st_before & st_after & sent & next_id & next_id'
        & Htr & Hprefix & Hstep & Hsuffix
        & Hstate_before & Hstate_after & Hhandler & _Htag).
    destruct p as [packet_id packet_sender packet_src packet_dst packet_body
      packet_sent_at].
    cbn in *.
    subst packet_body.
    assert
      (Hdelivery_time_le : te_time ev_delivery <= tn_time net).
    {
      eapply event_time_in_initialized_execution_le; eauto.
    }
    assert
      (Hnot_completed_delivery :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_delivery) packet_dst
            (slot_number (fallback_vote_slot vote))).
    {
      eapply mcp_slot_not_completed_by_later_time; eauto.
    }
    assert
      (Hnot_skipped_delivery :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_delivery) packet_dst
            (slot_number (fallback_vote_slot vote))).
    {
      eapply mcp_slot_not_skipped_by_later_time; eauto.
    }
    assert
      (Hactive :
        @active_participating
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert _
          (fallback_vote_slot vote) st_before = true).
    {
      eapply
        (mcp_reactive_later_state_active_from_open
           (tr:=tr) (net:=net) (dst:=packet_dst)
           (ev_later:=ev_delivery)
           (pre_later:=pre) (post_later:=post)
           (net_before_later:=net_before)
           (net_after_later:=net_after)
           (st_before:=st_before)
           (fallback_vote_slot vote) ev_open);
        eauto.
    }
    assert
      (Hseen_after :
        fallback_vote_seen vote
          (mss_fallback_votes
             (get_slot_state (fallback_vote_slot vote) st_after)) = true).
    {
      eapply mcp_liveness_honest_net_handler_fallback_vote_seen.
      {
        exact Hhandler.
      }
      all: assumption.
    }
    eapply mcp_liveness_timed_step_star_preserves_fallback_vote_seen.
    {
      exact Hhonest_dst.
    }
    {
      exact Hsuffix.
    }
    {
      exists st_after.
      split; assumption.
    }
  Qed.

  (**
    A valid first-round vote delivered before slot opening is usable after the
    opening.  The original delivery may already process it, opening may
    complete from stronger retained evidence, or the reliable local replay
    records it through the ordinary vote handler.
  *)
  Lemma mcp_reactive_vote_before_open_seen_or_completed
      (GST : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open : McpEventT)
      (vote : VoteMessageT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In (vote_message_slot vote) watched_slots ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgVote vote ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    In ev_open tr ->
    te_time ev_delivery < te_time ev_open ->
    mcp_open_slot_input_event
      (tp_dst p) (vote_message_slot vote) ev_open ->
    mcp_event_outputs
      (tp_dst p) (MOutputOpened (vote_message_slot vote)) ev_open ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) (tp_dst p) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (tn_time net) (tp_dst p)
        (slot_number (vote_message_slot vote)) ->
    ~ mcp_slot_skipped_by_time
        tr (tn_time net) (tp_dst p)
        (slot_number (vote_message_slot vote)) ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open) <= tn_time net ->
    mcp_event_outputs
      (tp_dst p)
      (MOutputCompleted (slot_number (vote_message_slot vote))) ev_open \/
    exists st_final,
      tn_state net (tp_dst p) = McpHonestState st_final /\
      vote_seen vote
        (mss_votes
           (get_slot_state (vote_message_slot vote) st_final)) = true.
  Proof.
    intros Himplementation.
    intros Hexec Hreliable Hhonest_dst Hwatched Hin_delivery Hdelivery
      Hbody Hmember Hvalid Hin_open Hdelivery_before_open Hopen_input
      Hopened Hopenings_scheduled Hnot_completed Hnot_skipped
      Hreplay_deadline.
    destruct
      (mcp_reactive_delivery_before_open_active_completed_or_replayed
         (tr:=tr) (net:=net) (p:=p)
         (outputs:=outputs) (new_packets:=new_packets)
         ev_delivery ev_open (BufferedVote vote)
         Hexec (Himplementation _) Hhonest_dst Hin_delivery Hdelivery Hbody
         (conj Hmember Hvalid) Hin_open Hdelivery_before_open
         Hopen_input Hopened)
      as
        [(receiver_st_before & receiver_st_after & received_sent
          & pre_delivery & post_delivery
          & net_before_delivery & net_after_delivery
          & Htr_delivery & Hprefix_delivery & Hstep_delivery
          & Hstate_before & Hstate_after & Hsuffix
          & Hactive & Hhandler)
        | [Hcompleted
          | (replay_packet & Hreplay_sent & _Hreplay_in_open
             & Hreplay_sender & Hreplay_src & Hreplay_dst
             & Hreplay_body & Hreplay_sent_at)]].
    {
      right.
      assert
        (Hseen_after :
          vote_seen vote
            (mss_votes
               (get_slot_state
                  (vote_message_slot vote) receiver_st_after)) = true).
      {
        eapply mcp_liveness_honest_net_handler_vote_seen; eauto.
      }
      eapply mcp_liveness_timed_step_star_preserves_vote_seen.
      {
        exact Hhonest_dst.
      }
      {
        exact Hsuffix.
      }
      {
        exists receiver_st_after.
        split; assumption.
      }
    }
    {
      left.
      exact Hcompleted.
    }
    right.
    assert
      (Hreplay_reliable :
        mcp_reliable_packet replay_packet /\
        In (mcp_message_slot (tp_body replay_packet)) watched_slots).
    {
      split.
      {
        unfold mcp_reliable_packet.
        split.
        {
          unfold honest_node in Hhonest_dst |- *.
          pose proof
            (f_equal node_is_honest Hreplay_sender) as Hsender_honest.
          rewrite Hhonest_dst in Hsender_honest.
          exact Hsender_honest.
        }
        {
          unfold honest_node in Hhonest_dst |- *.
          pose proof
            (f_equal node_is_honest Hreplay_dst) as Hdst_honest.
          rewrite Hhonest_dst in Hdst_honest.
          exact Hdst_honest.
        }
      }
      {
        rewrite Hreplay_body.
        simpl.
        exact Hwatched.
      }
    }
    assert
      (Hreplay_deadline' :
        reliable_delivery_deadline
          GST network_delta (tp_sent_at replay_packet) <= tn_time net).
    {
      rewrite Hreplay_sent_at.
      exact Hreplay_deadline.
    }
    destruct
      (mcp_reactive_reliable_packet_delivery_event
         (GST:=GST)
         (reliable:=
            fun packet =>
              mcp_reliable_packet packet /\
              In (mcp_message_slot (tp_body packet)) watched_slots)
         (tr:=tr) (net:=net) (p:=replay_packet)
         Hexec Hreliable Hreplay_sent Hreplay_reliable Hreplay_deadline')
      as [delivered_replay [ev_replay [replay_outputs [replay_packets
        [Hsame [Hin_replay [Hdeliver_replay _Hreplay_time]]]]]]].
    unfold same_packet_contents in Hsame.
    destruct Hsame as
      [_Hsame_sender [_Hsame_src
        [Hsame_dst [Hsame_body Hsame_sent_at]]]].
    assert
      (Hdelivered_replay_body :
        tp_body delivered_replay =
          MMsgBufferedReplay (tp_src p) (BufferedVote vote)).
    {
      rewrite <- Hsame_body.
      exact Hreplay_body.
    }
    assert
      (Hdelivered_replay_dst :
        tp_dst delivered_replay = tp_dst p).
    {
      rewrite <- Hsame_dst.
      exact Hreplay_dst.
    }
    assert
      (Hhonest_replay_dst :
        @honest_node Validator node_is_honest (tp_dst delivered_replay)).
    {
      rewrite Hdelivered_replay_dst.
      exact Hhonest_dst.
    }
    assert (Hopen_before_replay : te_time ev_open < te_time ev_replay).
    {
      pose proof
        (mcp_liveness_delivery_event_after_packet_sent
           ev_replay Hexec Hin_replay Hdeliver_replay)
        as Hsent_before_delivery.
      assert
        (Hdelivered_sent_at :
          tp_sent_at delivered_replay = te_time ev_open).
      {
        transitivity (tp_sent_at replay_packet).
        {
          symmetry.
          exact Hsame_sent_at.
        }
        {
          exact Hreplay_sent_at.
        }
      }
      rewrite <- Hdelivered_sent_at.
      exact Hsent_before_delivery.
    }
    destruct
      (mcp_reactive_honest_replay_delivery_runs_original_handler_with_tags
         (tr:=tr) (net:=net) (p:=delivered_replay)
         (outputs:=replay_outputs) (new_packets:=replay_packets)
         (original_src:=tp_src p) (buffered:=BufferedVote vote)
         ev_replay Hexec Hhonest_replay_dst Hin_replay Hdeliver_replay
         Hdelivered_replay_body)
      as (pre_replay & post_replay & net_before_replay & net_after_replay
        & replay_st_before & replay_st_after & replay_sent
        & replay_next_id & replay_next_id'
        & Htr_replay & Hprefix_replay & Hstep_replay & Hsuffix_replay
        & Hstate_before_replay & Hstate_after_replay
        & Hhandler_replay & _Htag_replay).
    assert
      (Hreplay_time_le : te_time ev_replay <= tn_time net).
    {
      eapply event_time_in_initialized_execution_le; eauto.
    }
    assert
      (Hnot_completed_replay :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_replay) (tp_dst delivered_replay)
            (slot_number (vote_message_slot vote))).
    {
      rewrite Hdelivered_replay_dst.
      eapply mcp_slot_not_completed_by_later_time; eauto.
    }
    assert
      (Hnot_skipped_replay :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_replay) (tp_dst delivered_replay)
            (slot_number (vote_message_slot vote))).
    {
      rewrite Hdelivered_replay_dst.
      eapply mcp_slot_not_skipped_by_later_time; eauto.
    }
    assert
      (Hactive_replay :
        @active_participating
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert _
          (vote_message_slot vote) replay_st_before = true).
    {
      eapply
        (mcp_reactive_later_state_active_from_open
           (tr:=tr) (net:=net)
           (dst:=tp_dst delivered_replay)
           (ev_later:=ev_replay)
           (pre_later:=pre_replay) (post_later:=post_replay)
           (net_before_later:=net_before_replay)
           (net_after_later:=net_after_replay)
           (st_before:=replay_st_before)
           (vote_message_slot vote) ev_open).
      {
        exact Hhonest_replay_dst.
      }
      {
        exact Hin_open.
      }
      {
        rewrite Hdelivered_replay_dst.
        exact Hopened.
      }
      {
        exact Htr_replay.
      }
      {
        exact Hprefix_replay.
      }
      {
        exact Hstep_replay.
      }
      {
        exact Hsuffix_replay.
      }
      {
        exact Hstate_before_replay.
      }
      {
        exact Hopen_before_replay.
      }
      {
        intros opened Hopened_by_time.
        rewrite Hdelivered_replay_dst in Hopened_by_time.
        exact (Hopenings_scheduled opened Hopened_by_time).
      }
      {
        exact Hnot_completed_replay.
      }
      {
        exact Hnot_skipped_replay.
      }
    }
    assert
      (Hseen_replay :
        vote_seen vote
          (mss_votes
             (get_slot_state
                (vote_message_slot vote) replay_st_after)) = true).
    {
      eapply mcp_liveness_honest_net_handler_vote_seen; eauto.
    }
    eapply mcp_liveness_timed_step_star_preserves_vote_seen.
    {
      exact Hhonest_dst.
    }
    {
      exact Hsuffix_replay.
    }
    {
      exists replay_st_after.
      split.
      {
        rewrite <- Hdelivered_replay_dst.
        exact Hstate_after_replay.
      }
      {
        exact Hseen_replay.
      }
    }
  Qed.

  (**
    A valid fallback vote delivered before slot opening is likewise usable
    after the opening.  This is the fallback-phase counterpart of
    [mcp_reactive_vote_before_open_seen_or_completed].
  *)
  Lemma mcp_reactive_fallback_vote_before_open_seen_or_completed
      (GST : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open : McpEventT)
      (vote : FallbackVoteMessageT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In (fallback_vote_slot vote) watched_slots ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgFallbackVote vote ->
    validator_member validators (fallback_vote_voter vote) = true ->
    valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    In ev_open tr ->
    te_time ev_delivery < te_time ev_open ->
    mcp_open_slot_input_event
      (tp_dst p) (fallback_vote_slot vote) ev_open ->
    mcp_event_outputs
      (tp_dst p) (MOutputOpened (fallback_vote_slot vote)) ev_open ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) (tp_dst p) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (tn_time net) (tp_dst p)
        (slot_number (fallback_vote_slot vote)) ->
    ~ mcp_slot_skipped_by_time
        tr (tn_time net) (tp_dst p)
        (slot_number (fallback_vote_slot vote)) ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open) <= tn_time net ->
    mcp_event_outputs
      (tp_dst p)
      (MOutputCompleted (slot_number (fallback_vote_slot vote))) ev_open \/
    exists st_final,
      tn_state net (tp_dst p) = McpHonestState st_final /\
      fallback_vote_seen vote
        (mss_fallback_votes
           (get_slot_state (fallback_vote_slot vote) st_final)) = true.
  Proof.
    intros Himplementation.
    intros Hexec Hreliable Hhonest_dst Hwatched Hin_delivery Hdelivery
      Hbody Hmember Hvalid Hin_open Hdelivery_before_open Hopen_input
      Hopened Hopenings_scheduled Hnot_completed Hnot_skipped
      Hreplay_deadline.
    destruct
      (mcp_reactive_delivery_before_open_active_completed_or_replayed
         (tr:=tr) (net:=net) (p:=p)
         (outputs:=outputs) (new_packets:=new_packets)
         ev_delivery ev_open (BufferedFallbackVote vote)
         Hexec (Himplementation _) Hhonest_dst Hin_delivery Hdelivery Hbody
         (conj Hmember Hvalid) Hin_open Hdelivery_before_open
         Hopen_input Hopened)
      as
        [(receiver_st_before & receiver_st_after & received_sent
          & pre_delivery & post_delivery
          & net_before_delivery & net_after_delivery
          & Htr_delivery & Hprefix_delivery & Hstep_delivery
          & Hstate_before & Hstate_after & Hsuffix
          & Hactive & Hhandler)
        | [Hcompleted
          | (replay_packet & Hreplay_sent & _Hreplay_in_open
             & Hreplay_sender & Hreplay_src & Hreplay_dst
             & Hreplay_body & Hreplay_sent_at)]].
    {
      right.
      assert
        (Hseen_after :
          fallback_vote_seen vote
            (mss_fallback_votes
               (get_slot_state
                  (fallback_vote_slot vote) receiver_st_after)) = true).
      {
        eapply mcp_liveness_honest_net_handler_fallback_vote_seen; eauto.
      }
      eapply mcp_liveness_timed_step_star_preserves_fallback_vote_seen.
      {
        exact Hhonest_dst.
      }
      {
        exact Hsuffix.
      }
      {
        exists receiver_st_after.
        split; assumption.
      }
    }
    {
      left.
      exact Hcompleted.
    }
    right.
    assert
      (Hreplay_reliable :
        mcp_reliable_packet replay_packet /\
        In (mcp_message_slot (tp_body replay_packet)) watched_slots).
    {
      split.
      {
        unfold mcp_reliable_packet.
        split.
        {
          unfold honest_node in Hhonest_dst |- *.
          pose proof
            (f_equal node_is_honest Hreplay_sender) as Hsender_honest.
          rewrite Hhonest_dst in Hsender_honest.
          exact Hsender_honest.
        }
        {
          unfold honest_node in Hhonest_dst |- *.
          pose proof
            (f_equal node_is_honest Hreplay_dst) as Hdst_honest.
          rewrite Hhonest_dst in Hdst_honest.
          exact Hdst_honest.
        }
      }
      {
        rewrite Hreplay_body.
        simpl.
        exact Hwatched.
      }
    }
    assert
      (Hreplay_deadline' :
        reliable_delivery_deadline
          GST network_delta (tp_sent_at replay_packet) <= tn_time net).
    {
      rewrite Hreplay_sent_at.
      exact Hreplay_deadline.
    }
    destruct
      (mcp_reactive_reliable_packet_delivery_event
         (GST:=GST)
         (reliable:=
            fun packet =>
              mcp_reliable_packet packet /\
              In (mcp_message_slot (tp_body packet)) watched_slots)
         (tr:=tr) (net:=net) (p:=replay_packet)
         Hexec Hreliable Hreplay_sent Hreplay_reliable Hreplay_deadline')
      as [delivered_replay [ev_replay [replay_outputs [replay_packets
        [Hsame [Hin_replay [Hdeliver_replay _Hreplay_time]]]]]]].
    unfold same_packet_contents in Hsame.
    destruct Hsame as
      [_Hsame_sender [_Hsame_src
        [Hsame_dst [Hsame_body Hsame_sent_at]]]].
    assert
      (Hdelivered_replay_body :
        tp_body delivered_replay =
          MMsgBufferedReplay (tp_src p) (BufferedFallbackVote vote)).
    {
      rewrite <- Hsame_body.
      exact Hreplay_body.
    }
    assert
      (Hdelivered_replay_dst :
        tp_dst delivered_replay = tp_dst p).
    {
      rewrite <- Hsame_dst.
      exact Hreplay_dst.
    }
    assert
      (Hhonest_replay_dst :
        @honest_node Validator node_is_honest (tp_dst delivered_replay)).
    {
      rewrite Hdelivered_replay_dst.
      exact Hhonest_dst.
    }
    assert (Hopen_before_replay : te_time ev_open < te_time ev_replay).
    {
      pose proof
        (mcp_liveness_delivery_event_after_packet_sent
           ev_replay Hexec Hin_replay Hdeliver_replay)
        as Hsent_before_delivery.
      assert
        (Hdelivered_sent_at :
          tp_sent_at delivered_replay = te_time ev_open).
      {
        transitivity (tp_sent_at replay_packet).
        {
          symmetry.
          exact Hsame_sent_at.
        }
        {
          exact Hreplay_sent_at.
        }
      }
      rewrite <- Hdelivered_sent_at.
      exact Hsent_before_delivery.
    }
    destruct
      (mcp_reactive_honest_replay_delivery_runs_original_handler_with_tags
         (tr:=tr) (net:=net) (p:=delivered_replay)
         (outputs:=replay_outputs) (new_packets:=replay_packets)
         (original_src:=tp_src p) (buffered:=BufferedFallbackVote vote)
         ev_replay Hexec Hhonest_replay_dst Hin_replay Hdeliver_replay
         Hdelivered_replay_body)
      as (pre_replay & post_replay & net_before_replay & net_after_replay
        & replay_st_before & replay_st_after & replay_sent
        & replay_next_id & replay_next_id'
        & Htr_replay & Hprefix_replay & Hstep_replay & Hsuffix_replay
        & Hstate_before_replay & Hstate_after_replay
        & Hhandler_replay & _Htag_replay).
    assert
      (Hreplay_time_le : te_time ev_replay <= tn_time net).
    {
      eapply event_time_in_initialized_execution_le; eauto.
    }
    assert
      (Hnot_completed_replay :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_replay) (tp_dst delivered_replay)
            (slot_number (fallback_vote_slot vote))).
    {
      rewrite Hdelivered_replay_dst.
      eapply mcp_slot_not_completed_by_later_time; eauto.
    }
    assert
      (Hnot_skipped_replay :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_replay) (tp_dst delivered_replay)
            (slot_number (fallback_vote_slot vote))).
    {
      rewrite Hdelivered_replay_dst.
      eapply mcp_slot_not_skipped_by_later_time; eauto.
    }
    assert
      (Hactive_replay :
        @active_participating
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert _
          (fallback_vote_slot vote) replay_st_before = true).
    {
      eapply
        (mcp_reactive_later_state_active_from_open
           (tr:=tr) (net:=net)
           (dst:=tp_dst delivered_replay)
           (ev_later:=ev_replay)
           (pre_later:=pre_replay) (post_later:=post_replay)
           (net_before_later:=net_before_replay)
           (net_after_later:=net_after_replay)
           (st_before:=replay_st_before)
           (fallback_vote_slot vote) ev_open).
      {
        exact Hhonest_replay_dst.
      }
      {
        exact Hin_open.
      }
      {
        rewrite Hdelivered_replay_dst.
        exact Hopened.
      }
      {
        exact Htr_replay.
      }
      {
        exact Hprefix_replay.
      }
      {
        exact Hstep_replay.
      }
      {
        exact Hsuffix_replay.
      }
      {
        exact Hstate_before_replay.
      }
      {
        exact Hopen_before_replay.
      }
      {
        intros opened Hopened_by_time.
        rewrite Hdelivered_replay_dst in Hopened_by_time.
        exact (Hopenings_scheduled opened Hopened_by_time).
      }
      {
        exact Hnot_completed_replay.
      }
      {
        exact Hnot_skipped_replay.
      }
    }
    assert
      (Hseen_replay :
        fallback_vote_seen vote
          (mss_fallback_votes
             (get_slot_state
                (fallback_vote_slot vote) replay_st_after)) = true).
    {
      eapply mcp_liveness_honest_net_handler_fallback_vote_seen; eauto.
    }
    eapply mcp_liveness_timed_step_star_preserves_fallback_vote_seen.
    {
      exact Hhonest_dst.
    }
    {
      exact Hsuffix_replay.
    }
    {
      exists replay_st_after.
      split.
      {
        rewrite <- Hdelivered_replay_dst.
        exact Hstate_after_replay.
      }
      {
        exact Hseen_replay.
      }
    }
  Qed.

  (**
    A packet delivery event and an open-slot input event in one initialized
    execution cannot have the same physical timestamp.  Timed executions order
    events strictly, so equal timestamps identify the events; their event kinds
    then contradict one another.
  *)
  Lemma mcp_reactive_delivery_open_times_differ
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open : McpEventT)
      (v : Validator) (s : SlotT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    In ev_open tr ->
    mcp_open_slot_input_event v s ev_open ->
    te_time ev_delivery <> te_time ev_open.
  Proof.
    intros Hexec Hin_delivery Hdelivery Hin_open Hopen_input Hsame.
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT (@timed_init_network McpTimedParamsT)
         net tr ev_delivery Hexec Hin_delivery)
      as (pre & post & net_before & net_after
        & Htr & Hprefix & Hstep & Hsuffix).
    assert (Hevents_equal : ev_open = ev_delivery).
    {
      eapply mcp_liveness_event_at_split_time_is_split_event.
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
        exact Hin_open.
      }
      {
        symmetry.
        exact Hsame.
      }
    }
    subst ev_open.
    unfold mcp_open_slot_input_event, event_input in Hopen_input.
    destruct ev_delivery as [event_time event_kind].
    simpl in *.
    subst event_kind.
    contradiction.
  Qed.

  (**
    Order-independent first-round vote observation.  The vote may arrive before
    opening and be replayed, or after opening and be processed directly.  If
    the slot remains unresolved through the observed prefix, either route
    leaves the vote in the receiver's final local state.
  *)
  Lemma mcp_reactive_vote_delivered_seen_if_slot_unresolved
      (GST : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open : McpEventT)
      (vote : VoteMessageT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In (vote_message_slot vote) watched_slots ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgVote vote ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    In ev_open tr ->
    mcp_open_slot_input_event
      (tp_dst p) (vote_message_slot vote) ev_open ->
    mcp_event_outputs
      (tp_dst p) (MOutputOpened (vote_message_slot vote)) ev_open ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) (tp_dst p) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (tn_time net) (tp_dst p)
        (slot_number (vote_message_slot vote)) ->
    ~ mcp_slot_skipped_by_time
        tr (tn_time net) (tp_dst p)
        (slot_number (vote_message_slot vote)) ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open) <= tn_time net ->
    exists st_final,
      tn_state net (tp_dst p) = McpHonestState st_final /\
      vote_seen vote
        (mss_votes
           (get_slot_state (vote_message_slot vote) st_final)) = true.
  Proof.
    intros Himplementation.
    intros Hexec Hreliable Hhonest_dst Hwatched Hin_delivery Hdelivery
      Hbody Hmember Hvalid Hin_open Hopen_input Hopened
      Hopenings_scheduled Hnot_completed Hnot_skipped Hreplay_deadline.
    destruct
      (Nat.lt_trichotomy (te_time ev_delivery) (te_time ev_open))
      as [Hdelivery_before | [Hsame_time | Hopen_before]].
    {
      destruct
        (mcp_reactive_vote_before_open_seen_or_completed
           (GST:=GST)
           (tr:=tr) (net:=net) (p:=p)
           (outputs:=outputs) (new_packets:=new_packets)
           (vote:=vote) watched_slots ev_delivery ev_open
           Himplementation Hexec Hreliable Hhonest_dst Hwatched Hin_delivery Hdelivery
           Hbody Hmember Hvalid Hin_open Hdelivery_before Hopen_input
           Hopened Hopenings_scheduled Hnot_completed Hnot_skipped
           Hreplay_deadline)
        as [Hcompleted_open | Hseen].
      {
        exfalso.
        apply Hnot_completed.
        exists ev_open.
        repeat split; try assumption.
        eapply event_time_in_initialized_execution_le; eauto.
      }
      {
        exact Hseen.
      }
    }
    {
      exfalso.
      eapply
        (mcp_reactive_delivery_open_times_differ
           (tr:=tr) (net:=net) (p:=p)
           (outputs:=outputs) (new_packets:=new_packets)
           ev_delivery ev_open (tp_dst p) (vote_message_slot vote));
        eauto.
    }
    {
      eapply
        (mcp_reactive_vote_delivered_after_open_seen
           (tr:=tr) (net:=net) (p:=p)
           (outputs:=outputs) (new_packets:=new_packets)
           (vote:=vote) ev_delivery ev_open);
        eauto.
    }
  Qed.

  (**
    Order-independent fallback-vote observation, parallel to
    [mcp_reactive_vote_delivered_seen_if_slot_unresolved].
  *)
  Lemma mcp_reactive_fallback_vote_delivered_seen_if_slot_unresolved
      (GST : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open : McpEventT)
      (vote : FallbackVoteMessageT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In (fallback_vote_slot vote) watched_slots ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgFallbackVote vote ->
    validator_member validators (fallback_vote_voter vote) = true ->
    valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    In ev_open tr ->
    mcp_open_slot_input_event
      (tp_dst p) (fallback_vote_slot vote) ev_open ->
    mcp_event_outputs
      (tp_dst p) (MOutputOpened (fallback_vote_slot vote)) ev_open ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) (tp_dst p) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (tn_time net) (tp_dst p)
        (slot_number (fallback_vote_slot vote)) ->
    ~ mcp_slot_skipped_by_time
        tr (tn_time net) (tp_dst p)
        (slot_number (fallback_vote_slot vote)) ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open) <= tn_time net ->
    exists st_final,
      tn_state net (tp_dst p) = McpHonestState st_final /\
      fallback_vote_seen vote
        (mss_fallback_votes
           (get_slot_state (fallback_vote_slot vote) st_final)) = true.
  Proof.
    intros Himplementation.
    intros Hexec Hreliable Hhonest_dst Hwatched Hin_delivery Hdelivery
      Hbody Hmember Hvalid Hin_open Hopen_input Hopened
      Hopenings_scheduled Hnot_completed Hnot_skipped Hreplay_deadline.
    destruct
      (Nat.lt_trichotomy (te_time ev_delivery) (te_time ev_open))
      as [Hdelivery_before | [Hsame_time | Hopen_before]].
    {
      destruct
        (mcp_reactive_fallback_vote_before_open_seen_or_completed
           (GST:=GST)
           (tr:=tr) (net:=net) (p:=p)
           (outputs:=outputs) (new_packets:=new_packets)
           (vote:=vote) watched_slots ev_delivery ev_open
           Himplementation Hexec Hreliable Hhonest_dst Hwatched Hin_delivery Hdelivery
           Hbody Hmember Hvalid Hin_open Hdelivery_before Hopen_input
           Hopened Hopenings_scheduled Hnot_completed Hnot_skipped
           Hreplay_deadline)
        as [Hcompleted_open | Hseen].
      {
        exfalso.
        apply Hnot_completed.
        exists ev_open.
        repeat split; try assumption.
        eapply event_time_in_initialized_execution_le; eauto.
      }
      {
        exact Hseen.
      }
    }
    {
      exfalso.
      eapply
        (mcp_reactive_delivery_open_times_differ
           (tr:=tr) (net:=net) (p:=p)
           (outputs:=outputs) (new_packets:=new_packets)
           ev_delivery ev_open (tp_dst p) (fallback_vote_slot vote));
        eauto.
    }
    {
      eapply
        (mcp_reactive_fallback_vote_delivered_after_open_seen
           (tr:=tr) (net:=net) (p:=p)
           (outputs:=outputs) (new_packets:=new_packets)
           (vote:=vote) ev_delivery ev_open);
        eauto.
    }
  Qed.

  (**
    A phase-timer event and the input event that opened its slot cannot share
    one physical timestamp.  Initialized timed executions strictly order
    events; if the timestamps were equal, the two events would be identical,
    but one has timer kind and the other input kind.
  *)
  Lemma mcp_reactive_timer_open_times_differ
      (tr : list McpEventT) (net : McpNetworkT)
      (ev_timer ev_open : McpEventT)
      (v : Validator) (s : SlotT) (tm : McpTimerT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    In ev_timer tr ->
    @event_timer McpTimedParamsT v tm ev_timer ->
    In ev_open tr ->
    mcp_open_slot_input_event v s ev_open ->
    te_time ev_timer <> te_time ev_open.
  Proof.
    intros Hexec Hin_timer Htimer Hin_open Hopen_input Hsame.
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT (@timed_init_network McpTimedParamsT)
         net tr ev_timer Hexec Hin_timer)
      as (pre & post & net_before & net_after
        & Htr & Hprefix & Hstep & Hsuffix).
    assert (Hevents_equal : ev_open = ev_timer).
    {
      eapply mcp_liveness_event_at_split_time_is_split_event.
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
        exact Hin_open.
      }
      {
        symmetry.
        exact Hsame.
      }
    }
    subst ev_open.
    unfold mcp_open_slot_input_event, event_input in Hopen_input.
    unfold event_timer in Htimer.
    destruct ev_timer as [event_time event_kind].
    simpl in *.
    destruct event_kind; simpl in Htimer, Hopen_input; contradiction.
  Qed.

  (**
    Every honest validator that has opened an unresolved slot has emitted its
    first-round vote once the real one-shot vote timer has had time to fire.

    There are two executable cases.  If the validator has not voted before the
    timer event, that event emits the vote.  If an earlier message delivery
    already re-ran the stale phase and set [mss_own_vote_sent], the persistent
    state bit is traced back to the earlier packet that set it.  Thus this
    lemma does not assume that the timer itself was the vote-producing event.
  *)
  Lemma mcp_reactive_open_honest_vote_packet_sent
      (timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v dst : Validator)
      (ev_open : McpEventT) (progress_cutoff : GlobalTime) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @honest_node Validator node_is_honest v ->
    In s watched_slots ->
    In ev_open tr ->
    mcp_open_slot_input_event v s ev_open ->
    mcp_event_outputs v (MOutputOpened s) ev_open ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr progress_cutoff v (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr progress_cutoff v (slot_number s) ->
    Nat.max
        (te_time ev_open)
        (mcp_timer_deadline
           network_delta phase_gap clock_epsilon (MTimerVote s) +
         clock_epsilon) +
      timer_lag <= progress_cutoff ->
    progress_cutoff <= tn_time net ->
    (forall phase_slot slot_state,
      valid_vote_message v
        (vote_message_for decrypt_share sign_entry
           v phase_slot slot_state) = true) ->
    In dst validators ->
    exists ev_source p vote slot_state,
      In ev_source tr /\
      @sent_in_trace McpTimedParamsT p tr /\
      In p (@event_sent_packets McpTimedParamsT ev_source) /\
      tp_sender p = v /\
      tp_src p = v /\
      tp_dst p = dst /\
      tp_body p = MMsgVote vote /\
      vote = vote_message_for decrypt_share sign_entry
        v s slot_state /\
      vote_message_slot vote = s /\
      vote_message_voter vote = v /\
      valid_vote_message v vote = true /\
      tp_sent_at p = te_time ev_source /\
      slot_deadline s <= local_clock v (te_time ev_source) /\
      te_time ev_source <=
        Nat.max
          (te_time ev_open)
          (mcp_timer_deadline
             network_delta phase_gap clock_epsilon (MTimerVote s) +
           clock_epsilon) +
        timer_lag.
  Proof.
    intros Hexec Hclock Hhonest Hwatched Hin_open Hopen_input Hopened
      Hopenings_scheduled Hnot_completed Hnot_skipped Htimer_horizon
      Hcutoff_end Hvalid_own Hdst.
    destruct
      (mcp_reactive_open_phase_timer_fires
         (timer_lag:=timer_lag) (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=v)
         (tm:=MTimerVote s) ev_open
         Hexec Hclock Hhonest Hwatched Hin_open Hopen_input Hopened)
      as [ev_fire
        [Hin_fire [Htimer [Hopen_le
          [Hlocal_deadline Hfire_upper]]]]].
    {
      unfold mcp_slot_phase_timer_for.
      right.
      left.
      reflexivity.
    }
    {
      eapply Nat.le_trans.
      {
        exact Htimer_horizon.
      }
      {
        exact Hcutoff_end.
      }
    }
    assert (Hopen_before : te_time ev_open < te_time ev_fire).
    {
      assert (Htimes_differ : te_time ev_fire <> te_time ev_open).
      {
        eapply
          (mcp_reactive_timer_open_times_differ
             (tr:=tr) (net:=net)
             ev_fire ev_open v s (MTimerVote s));
          eauto.
      }
      lia.
    }
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT (@timed_init_network McpTimedParamsT)
         net tr ev_fire Hexec Hin_fire)
      as (pre_fire & post_fire & net_before_fire & net_after_fire
        & Htr & Hprefix & Hstep & Hsuffix).
    assert
      (Hinitial_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with
          (@initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert ByzantineData
             node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      unfold honest_node in Hhonest.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before_fire) (tr:=pre_fire)
         (st:=initial_mcp_local_state) v Hprefix Hinitial_state)
      as [st_before Hstate_before].
    assert (Hfire_le : te_time ev_fire <= progress_cutoff).
    {
      eapply Nat.le_trans.
      {
        exact Hfire_upper.
      }
      {
        exact Htimer_horizon.
      }
    }
    assert
      (Hnot_completed_fire :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_fire) v (slot_number s)).
    {
      eapply mcp_slot_not_completed_by_later_time.
      {
        exact Hfire_le.
      }
      {
        exact Hnot_completed.
      }
    }
    assert
      (Hnot_skipped_fire :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_fire) v (slot_number s)).
    {
      eapply mcp_slot_not_skipped_by_later_time.
      {
        exact Hfire_le.
      }
      {
        exact Hnot_skipped.
      }
    }
    assert (Hactive : active_participating s st_before = true).
    {
      eapply
        (mcp_reactive_later_state_active_from_open
           (tr:=tr) (net:=net) (dst:=v) s ev_open
           (ev_later:=ev_fire)
           (pre_later:=pre_fire) (post_later:=post_fire)
           (net_before_later:=net_before_fire)
           (net_after_later:=net_after_fire)
           (st_before:=st_before)).
      {
        exact Hhonest.
      }
      {
        exact Hin_open.
      }
      {
        exact Hopened.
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
        exact Hopen_before.
      }
      {
        exact Hopenings_scheduled.
      }
      {
        exact Hnot_completed_fire.
      }
      {
        exact Hnot_skipped_fire.
      }
    }
    assert
      (Hvote_deadline :
        slot_deadline s <= local_clock v (te_time ev_fire)).
    {
      cbn [mcp_timer_deadline] in Hlocal_deadline.
      lia.
    }
    destruct
      (mss_own_vote_sent (get_slot_state s st_before))
      eqn:Hown_vote.
    {
      destruct
        (mcp_liveness_initialized_own_vote_sent_source_packet
           (tr:=pre_fire) (net:=net_before_fire)
           (v:=v) (st:=st_before) slot_at dst s
           Hhonest Hprefix Hstate_before Hdst Hown_vote)
        as (ev_source & p & vote & slot_state
          & Hin_source & Hin_packet & Hsender & Hsrc & Hpacket_dst
          & Hbody & Hvote & Hslot & Hvoter & Hsent_at & _Hdeadline).
      assert (Hin_source_full : In ev_source tr).
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_source.
      }
      assert (Hsource_before : te_time ev_source < te_time ev_fire).
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             McpTimedParamsT
             (@timed_init_network McpTimedParamsT)
             net_before_fire pre_fire ev_source
             Hprefix Hin_source)
          as [_ Hsource_upper].
        pose proof (timed_step_time Hstep) as [Hstep_time _].
        exact (Nat.le_lt_trans _ _ _ Hsource_upper Hstep_time).
      }
      exists ev_source, p, vote, slot_state.
      repeat split; try assumption.
      {
        exists ev_source.
        split; assumption.
      }
      {
        rewrite Hvote.
        apply Hvalid_own.
      }
      {
        eapply Nat.le_trans.
        {
          exact
            (Nat.lt_le_incl
               (te_time ev_source) (te_time ev_fire) Hsource_before).
        }
        {
          exact Hfire_upper.
        }
      }
    }
    {
      destruct
        (mcp_vote_timer_step_sends_vote_packet
           (net_before:=net_before_fire) (net_after:=net_after_fire)
           (v:=v) dst s (ev:=ev_fire) (st_before:=st_before)
           Hhonest Hstep Hstate_before Htimer Hdst
           Hactive Hvote_deadline Hown_vote)
        as [p
          [Hin_packet [Hsender [Hsrc [Hpacket_dst [Hbody Hsent_at]]]]]].
      set
        (vote :=
          vote_message_for decrypt_share sign_entry
            v s (get_slot_state s st_before)).
      exists ev_fire, p, vote, (get_slot_state s st_before).
      repeat split; try assumption.
      {
        unfold sent_in_trace.
        exists ev_fire.
        split; assumption.
      }
      {
        subst vote.
        apply Hvalid_own.
      }
    }
  Qed.

  (**
    Event-witness form of first-round vote delivery.

    The existing state-reflection lemma below is convenient once all packets
    have arrived.  Recovery also needs to compare the quorum-forming delivery
    with the one-shot fallback timer.  This version therefore retains the
    concrete delivery event and its paper reliable-channel deadline.
  *)
  Lemma mcp_reactive_open_honest_vote_delivery_witness
      (GST timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v dst : Validator)
      (ev_open_v : McpEventT) (progress_cutoff : GlobalTime) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun p =>
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest v ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    In ev_open_v tr ->
    mcp_open_slot_input_event v s ev_open_v ->
    mcp_event_outputs v (MOutputOpened s) ev_open_v ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr progress_cutoff v (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr progress_cutoff v (slot_number s) ->
    Nat.max
        (te_time ev_open_v)
        (mcp_timer_deadline
           network_delta phase_gap clock_epsilon (MTimerVote s) +
         clock_epsilon) +
      timer_lag <= progress_cutoff ->
    progress_cutoff <= tn_time net ->
    reliable_delivery_deadline
        GST network_delta
        (Nat.max
           (te_time ev_open_v)
           (mcp_timer_deadline
              network_delta phase_gap clock_epsilon (MTimerVote s) +
            clock_epsilon) +
         timer_lag) <=
      tn_time net ->
    (forall phase_slot slot_state,
      valid_vote_message v
        (vote_message_for decrypt_share sign_entry
           v phase_slot slot_state) = true) ->
    exists vote delivered_packet deliver_ev outputs new_packets,
      vote_message_slot vote = s /\
      vote_message_voter vote = v /\
      valid_vote_message v vote = true /\
      In deliver_ev tr /\
      te_kind deliver_ev =
        @TimedEventDeliver
          McpTimedParamsT delivered_packet outputs new_packets /\
      tp_dst delivered_packet = dst /\
      tp_body delivered_packet = MMsgVote vote /\
      slot_deadline s <=
        local_clock v (tp_sent_at delivered_packet) /\
      te_time deliver_ev <=
        reliable_delivery_deadline
          GST network_delta
          (Nat.max
             (te_time ev_open_v)
             (mcp_timer_deadline
                network_delta phase_gap clock_epsilon (MTimerVote s) +
              clock_epsilon) +
           timer_lag).
  Proof.
    intros Himplementation.
    intros Hexec Hclock Hreliable Hhonest_v Hhonest_dst Hwatched
      Hin_open_v Hopen_input_v Hopened_v Hopenings_scheduled_v
      Hnot_completed_v Hnot_skipped_v Htimer_cutoff Hcutoff_end
      Hdelivery_horizon Hvalid_own.
    set
      (send_bound :=
        Nat.max
          (te_time ev_open_v)
          (mcp_timer_deadline
             network_delta phase_gap clock_epsilon (MTimerVote s) +
           clock_epsilon) +
        timer_lag).
    destruct
      (mcp_reactive_open_honest_vote_packet_sent
         (timer_lag:=timer_lag) (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) s dst ev_open_v
         (progress_cutoff:=progress_cutoff)
         Hexec Hclock Hhonest_v Hwatched
         Hin_open_v Hopen_input_v Hopened_v
         Hopenings_scheduled_v Hnot_completed_v Hnot_skipped_v
         Htimer_cutoff Hcutoff_end Hvalid_own (validators_all dst))
      as (ev_source & p & vote & slot_state
        & Hin_source & Hsent & Hin_packet & Hsender & Hsrc & Hdst
        & Hbody & Hvote & Hslot & Hvoter & Hvalid
        & Hsent_at & Hsource_deadline & Hsource_upper).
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
          unfold honest_node in Hhonest_v |- *.
          exact
            (eq_trans
               (f_equal node_is_honest Hsender)
               Hhonest_v).
        }
        {
          unfold honest_node in Hhonest_dst |- *.
          exact
            (eq_trans
               (f_equal node_is_honest Hdst)
               Hhonest_dst).
        }
      }
      {
        rewrite Hbody.
        simpl.
        rewrite Hslot.
        exact Hwatched.
      }
    }
    assert
      (Hpacket_deadline :
        reliable_delivery_deadline
          GST network_delta (tp_sent_at p) <= tn_time net).
    {
      eapply Nat.le_trans.
      {
        unfold reliable_delivery_deadline.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_l.
        rewrite Hsent_at.
        exact Hsource_upper.
      }
      {
        exact Hdelivery_horizon.
      }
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
      as (delivered_packet & deliver_ev & outputs & new_packets
        & Hsame & Hin_deliver & Hdeliver & Hdeliver_time).
    unfold same_packet_contents in Hsame.
    destruct Hsame as
      [Hsame_sender [Hsame_src
        [Hsame_dst [Hsame_body Hsame_sent_at]]]].
    exists vote, delivered_packet, deliver_ev, outputs, new_packets.
    repeat split; try assumption.
    {
      rewrite <- Hsame_dst.
      exact Hdst.
    }
    {
      rewrite <- Hsame_body.
      exact Hbody.
    }
    {
      rewrite <- Hsame_sent_at.
      rewrite Hsent_at.
      exact Hsource_deadline.
    }
    {
      eapply Nat.le_trans.
      {
        exact Hdeliver_time.
      }
      unfold reliable_delivery_deadline.
      apply Nat.add_le_mono_r.
      apply Nat.max_le_compat_l.
      rewrite Hsent_at.
      exact Hsource_upper.
    }
  Qed.

  (**
    First-round quorum knowledge in the exact pre-state of the one-shot
    fallback timer.

    Unlike [mcp_reactive_open_honest_vote_quorum_seen_in_prestate], this lemma
    does not require a delivery deadline to be below the prefix network's
    stored time.  Reliable delivery supplies a concrete delivery event in the
    full trace.  Phase spacing places that event strictly before the fallback
    timer, and the ordinary handler-preservation proof reflects it into the
    timer's exact pre-state.
  *)
  Lemma mcp_reactive_open_honest_vote_quorum_before_fallback_timer
      (GST timer_lag open_deadline : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (dst : Validator)
      (ev_fallback : McpEventT)
      (pre post : list McpEventT)
      (net_before net_after : McpNetworkT)
      (st_before : McpLocalStateT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun p =>
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) watched_slots)
      tr (tn_time net) ->
    mcp_honest_quorum validators node_is_honest ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    GST <= slot_deadline s ->
    open_deadline + clock_epsilon <= slot_deadline s ->
    network_delta + 2 * clock_epsilon + timer_lag + 1 <= phase_gap ->
    (forall v,
      In v validators ->
      @honest_node Validator node_is_honest v ->
      exists ev_open,
        In ev_open tr /\
        mcp_open_slot_input_event v s ev_open /\
        mcp_event_outputs v (MOutputOpened s) ev_open /\
        te_time ev_open <= open_deadline) ->
    (forall v opened,
      @honest_node Validator node_is_honest v ->
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_completed_by_time
          tr (te_time ev_fallback) v (slot_number s)) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_skipped_by_time
          tr (te_time ev_fallback) v (slot_number s)) ->
    (forall v phase_slot slot_state,
      @honest_node Validator node_is_honest v ->
      valid_vote_message v
        (vote_message_for decrypt_share sign_entry
           v phase_slot slot_state) = true) ->
    tr = pre ++ ev_fallback :: post ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before pre ->
    @timed_step McpTimedParamsT net_before net_after ev_fallback ->
    @timed_step_star McpTimedParamsT net_after net post ->
    tn_state net_before dst = McpHonestState st_before ->
    @event_timer McpTimedParamsT dst (MTimerFallback s) ev_fallback ->
    mcp_timer_deadline
      network_delta phase_gap clock_epsilon (MTimerFallback s) <=
      local_clock dst (te_time ev_fallback) ->
    vote_quorum_reached
      validators (mss_votes (get_slot_state s st_before)) = true.
  Proof using EqDecision1.
    intros Himplementation.
    intros Hexec Hclock Hreliable Hquorum Hhonest_dst Hwatched
      Hgst_deadline Hopen_before_deadline Hphase_gap
      Hopened_all Hopenings_scheduled Hnot_completed Hnot_skipped
      Hvalid_own Htr Hprefix Hstep Hsuffix Hstate_before
      Hfallback_timer Hfallback_local.
    assert (Hin_fallback : In ev_fallback tr).
    {
      rewrite Htr.
      apply in_app_iff.
      right.
      simpl.
      left.
      reflexivity.
    }
    assert (Hfallback_end : te_time ev_fallback <= tn_time net).
    {
      eapply event_time_in_initialized_execution_le.
      {
        exact Hexec.
      }
      {
        exact Hin_fallback.
      }
    }
    assert
      (Hfallback_global :
        slot_deadline s + phase_gap <= te_time ev_fallback).
    {
      pose proof
        (mcp_timer_clock_skew
           Hclock (h:=dst) (te_time ev_fallback) Hhonest_dst)
        as [Hclock_upper _Hclock_lower].
      change
        (local_clock dst (te_time ev_fallback) <=
          te_time ev_fallback + clock_epsilon)
        in Hclock_upper.
      cbn [mcp_timer_deadline] in Hfallback_local.
      lia.
    }
    apply
      (mcp_liveness_vote_quorum_reached_from_honest_voter_seen
         (node_is_honest:=node_is_honest)).
    {
      exact Hquorum.
    }
    intros v Hv_in Hhonest_v.
    destruct
      (Hopened_all v Hv_in Hhonest_v)
      as [ev_open_v
        [Hin_open_v [Hopen_input_v [Hopened_v Hopen_time_v]]]].
    destruct
      (Hopened_all dst (validators_all dst) Hhonest_dst)
      as [ev_open_dst
        [Hin_open_dst
          [Hopen_input_dst [Hopened_dst Hopen_time_dst]]]].
    set
      (send_bound :=
        Nat.max
          (te_time ev_open_v)
          (mcp_timer_deadline
             network_delta phase_gap clock_epsilon (MTimerVote s) +
           clock_epsilon) +
        timer_lag).
    assert (Hsend_before_fallback : send_bound <= te_time ev_fallback).
    {
      unfold send_bound.
      cbn [mcp_timer_deadline].
      lia.
    }
    assert
      (Hdelivery_deadline_before_fallback :
        reliable_delivery_deadline
          GST network_delta send_bound < te_time ev_fallback).
    {
      assert
        (Hmax_bound :
          Nat.max GST send_bound <=
            slot_deadline s + 2 * clock_epsilon + timer_lag).
      {
        apply Nat.max_lub.
        {
          lia.
        }
        {
          unfold send_bound.
          cbn [mcp_timer_deadline].
          lia.
        }
      }
      unfold reliable_delivery_deadline.
      lia.
    }
    assert
      (Hdelivery_horizon :
        reliable_delivery_deadline GST network_delta send_bound <=
          tn_time net).
    {
      eapply Nat.le_trans.
      {
        exact
          (Nat.lt_le_incl _ _ Hdelivery_deadline_before_fallback).
      }
      {
        exact Hfallback_end.
      }
    }
    destruct
      (mcp_reactive_open_honest_vote_delivery_witness
         (GST:=GST) (timer_lag:=timer_lag)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) s (v:=v) (dst:=dst)
         ev_open_v (progress_cutoff:=te_time ev_fallback)
         Himplementation Hexec Hclock Hreliable Hhonest_v Hhonest_dst Hwatched
         Hin_open_v Hopen_input_v Hopened_v
         (fun opened Hopened =>
            Hopenings_scheduled v opened Hhonest_v Hopened)
         (Hnot_completed v Hhonest_v)
         (Hnot_skipped v Hhonest_v)
         Hsend_before_fallback Hfallback_end Hdelivery_horizon
         (fun phase_slot slot_state =>
            Hvalid_own v phase_slot slot_state Hhonest_v))
      as (vote & delivered_packet & deliver_ev & outputs & new_packets
        & Hslot & Hvoter & Hvalid & Hin_delivery & Hdelivery
        & Hpacket_dst & Hbody & Hsource_local & Hdelivery_upper).
    assert
      (Hdelivery_before_fallback :
        te_time deliver_ev < te_time ev_fallback).
    {
      eapply Nat.le_lt_trans.
      {
        exact Hdelivery_upper.
      }
      {
        exact Hdelivery_deadline_before_fallback.
      }
    }
    assert
      (Hsend_before_delivery :
        tp_sent_at delivered_packet < te_time deliver_ev).
    {
      eapply
        (mcp_liveness_delivery_event_after_packet_sent
           (tr:=tr) (net:=net)
           (p:=delivered_packet) (outputs:=outputs)
           (new_packets:=new_packets) deliver_ev).
      {
        exact Hexec.
      }
      {
        exact Hin_delivery.
      }
      {
        exact Hdelivery.
      }
    }
    assert (Hopen_before_delivery : te_time ev_open_dst < te_time deliver_ev).
    {
      pose proof
        (mcp_timer_clock_skew
           Hclock (h:=v) (tp_sent_at delivered_packet) Hhonest_v)
        as [Hsource_clock_upper _Hsource_clock_lower].
      change
        (local_clock v (tp_sent_at delivered_packet) <=
          tp_sent_at delivered_packet + clock_epsilon)
        in Hsource_clock_upper.
      lia.
    }
    assert
      (Hmember :
        validator_member validators (vote_message_voter vote) = true).
    {
      rewrite Hvoter.
      apply validator_member_true_iff.
      exact Hv_in.
    }
    assert
      (Hhonest_packet_dst :
        @honest_node Validator node_is_honest
          (tp_dst delivered_packet)).
    {
      rewrite Hpacket_dst.
      exact Hhonest_dst.
    }
    assert
      (Hopened_packet_dst :
        mcp_event_outputs
          (tp_dst delivered_packet)
          (MOutputOpened (vote_message_slot vote)) ev_open_dst).
    {
      rewrite Hpacket_dst, Hslot.
      exact Hopened_dst.
    }
    assert
      (Hopened_schedule_packet_dst :
        forall opened,
          mcp_slot_opened_by_time
            tr (tn_time net) (tp_dst delivered_packet) opened ->
          mcp_slot_in_schedule slot_at opened).
    {
      intros opened Hopened.
      rewrite Hpacket_dst in Hopened.
      exact
        (Hopenings_scheduled dst opened Hhonest_dst Hopened).
    }
    assert
      (Hnot_completed_packet_dst :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_fallback) (tp_dst delivered_packet)
            (slot_number (vote_message_slot vote))).
    {
      rewrite Hpacket_dst, Hslot.
      exact (Hnot_completed dst Hhonest_dst).
    }
    assert
      (Hnot_skipped_packet_dst :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_fallback) (tp_dst delivered_packet)
            (slot_number (vote_message_slot vote))).
    {
      rewrite Hpacket_dst, Hslot.
      exact (Hnot_skipped dst Hhonest_dst).
    }
    assert
      (Hstate_packet_dst :
        tn_state net_before (tp_dst delivered_packet) =
          McpHonestState st_before).
    {
      rewrite Hpacket_dst.
      exact Hstate_before.
    }
    assert
      (Hvalid_voter :
        valid_vote_message (vote_message_voter vote) vote = true).
    {
      rewrite Hvoter.
      exact Hvalid.
    }
    pose proof
      (mcp_liveness_delivered_vote_seen_in_later_state_from_open_unresolved
         (tr:=tr) (net:=net)
         (p:=delivered_packet) (outputs:=outputs)
         (new_packets:=new_packets)
         deliver_ev ev_open_dst
         (ev_later:=ev_fallback) (vote:=vote)
         (bound:=te_time ev_fallback)
         (pre_later:=pre) (post_later:=post)
         (net_before_later:=net_before)
         (net_after_later:=net_after)
         (st_later:=st_before)
         Hexec Hhonest_packet_dst Htr Hprefix Hstep Hsuffix
         Hstate_packet_dst Hin_delivery Hdelivery Hbody Hmember Hvalid_voter
         Hin_open_dst Hopened_packet_dst Hopen_before_delivery
         Hdelivery_before_fallback Hopened_schedule_packet_dst
         (Nat.lt_le_incl _ _ Hdelivery_before_fallback)
         Hnot_completed_packet_dst Hnot_skipped_packet_dst)
      as Hseen.
    rewrite Hslot in Hseen.
    rewrite <- Hvoter.
    apply mcp_liveness_vote_seen_implies_vote_from_voter_seen.
    exact Hseen.
  Qed.

  (**
    Reliable delivery turns the emitted first-round vote into evidence in any
    honest receiver's final slot state.  The delivery deadline is computed
    from the proved upper bound on the actual send time, so this also covers a
    vote emitted before GST.
  *)
  Lemma mcp_reactive_open_honest_vote_seen_by_honest_validator
      (GST timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (v dst : Validator)
      (ev_open_v ev_open_dst : McpEventT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun p =>
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest v ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    In ev_open_v tr ->
    mcp_open_slot_input_event v s ev_open_v ->
    mcp_event_outputs v (MOutputOpened s) ev_open_v ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (tn_time net) v (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr (tn_time net) v (slot_number s) ->
    In ev_open_dst tr ->
    mcp_open_slot_input_event dst s ev_open_dst ->
    mcp_event_outputs dst (MOutputOpened s) ev_open_dst ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) dst opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (tn_time net) dst (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr (tn_time net) dst (slot_number s) ->
    reliable_delivery_deadline
        GST network_delta
        (Nat.max
           (te_time ev_open_dst)
           (Nat.max
              (te_time ev_open_v)
              (mcp_timer_deadline
                 network_delta phase_gap clock_epsilon (MTimerVote s) +
               clock_epsilon) +
            timer_lag)) <=
      tn_time net ->
    (forall phase_slot slot_state,
      valid_vote_message v
        (vote_message_for decrypt_share sign_entry
           v phase_slot slot_state) = true) ->
    exists vote st_final,
      vote_message_slot vote = s /\
      vote_message_voter vote = v /\
      valid_vote_message v vote = true /\
      tn_state net dst = McpHonestState st_final /\
      vote_seen vote
        (mss_votes (get_slot_state s st_final)) = true.
  Proof.
    intros Himplementation.
    intros Hexec Hclock Hreliable Hhonest_v Hhonest_dst Hwatched
      Hin_open_v Hopen_input_v Hopened_v Hopenings_scheduled_v
      Hnot_completed_v Hnot_skipped_v
      Hin_open_dst Hopen_input_dst Hopened_dst Hopenings_scheduled_dst
      Hnot_completed_dst Hnot_skipped_dst
      Hdelivery_horizon Hvalid_own.
    set
      (send_bound :=
        Nat.max
          (te_time ev_open_v)
          (mcp_timer_deadline
             network_delta phase_gap clock_epsilon (MTimerVote s) +
           clock_epsilon) +
        timer_lag).
    set
      (observation_bound :=
        Nat.max (te_time ev_open_dst) send_bound).
    assert (Htimer_horizon : send_bound <= tn_time net).
    {
      unfold reliable_delivery_deadline in Hdelivery_horizon.
      pose proof (Nat.le_max_r (te_time ev_open_dst) send_bound).
      pose proof (Nat.le_max_r GST observation_bound).
      lia.
    }
    destruct
      (mcp_reactive_open_honest_vote_packet_sent
         (timer_lag:=timer_lag) (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (v:=v) s dst ev_open_v
         (progress_cutoff:=tn_time net)
         Hexec Hclock Hhonest_v Hwatched
         Hin_open_v Hopen_input_v Hopened_v
         Hopenings_scheduled_v Hnot_completed_v Hnot_skipped_v
         Htimer_horizon (Nat.le_refl _) Hvalid_own (validators_all dst))
      as (ev_source & p & vote & slot_state
        & Hin_source & Hsent & Hin_packet & Hsender & Hsrc & Hdst
        & Hbody & Hvote & Hslot & Hvoter & Hvalid
        & Hsent_at & _Hsource_deadline & Hsource_upper).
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
          unfold honest_node in Hhonest_v |- *.
          exact
            (eq_trans
               (f_equal node_is_honest Hsender)
               Hhonest_v).
        }
        {
          unfold honest_node in Hhonest_dst |- *.
          exact
            (eq_trans
               (f_equal node_is_honest Hdst)
               Hhonest_dst).
        }
      }
      {
        rewrite Hbody.
        simpl.
        rewrite Hslot.
        exact Hwatched.
      }
    }
    assert
      (Hpacket_deadline :
        reliable_delivery_deadline
          GST network_delta (tp_sent_at p) <= tn_time net).
    {
      eapply Nat.le_trans.
      {
        unfold reliable_delivery_deadline.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_l.
        rewrite Hsent_at.
        change (te_time ev_source <= send_bound) in Hsource_upper.
        eapply Nat.le_trans.
        {
          exact Hsource_upper.
        }
        {
          apply Nat.le_max_r.
        }
      }
      {
        exact Hdelivery_horizon.
      }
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
      as (delivered_packet & deliver_ev & outputs & new_packets
        & Hsame & Hin_deliver & Hdeliver & _Hdeliver_time).
    unfold same_packet_contents in Hsame.
    destruct Hsame as
      [Hsame_sender [Hsame_src
        [Hsame_dst [Hsame_body _Hsame_sent_at]]]].
    assert (Hdelivered_dst : tp_dst delivered_packet = dst).
    {
      rewrite <- Hsame_dst.
      exact Hdst.
    }
    assert (Hdelivered_body : tp_body delivered_packet = MMsgVote vote).
    {
      rewrite <- Hsame_body.
      exact Hbody.
    }
    assert
      (Hmember : validator_member validators (vote_message_voter vote) = true).
    {
      rewrite Hvoter.
      apply validator_member_true_iff.
      apply validators_all.
    }
    assert
      (Hvalid_voter :
        valid_vote_message (vote_message_voter vote) vote = true).
    {
      rewrite Hvoter.
      exact Hvalid.
    }
    assert
      (Hreplay_deadline :
        reliable_delivery_deadline
          GST network_delta (te_time ev_open_dst) <= tn_time net).
    {
      unfold reliable_delivery_deadline in Hdelivery_horizon |- *.
      assert (Hopen_observation :
        te_time ev_open_dst <= observation_bound).
      {
        apply Nat.le_max_l.
      }
      pose proof
        (Nat.max_le_compat_l
           (te_time ev_open_dst) observation_bound GST
           Hopen_observation).
      lia.
    }
    assert
      (Hhonest_delivered_dst :
        @honest_node Validator node_is_honest (tp_dst delivered_packet)).
    {
      rewrite Hdelivered_dst.
      exact Hhonest_dst.
    }
    pose proof
      (mcp_reactive_vote_delivered_seen_if_slot_unresolved
         (GST:=GST) watched_slots
         (tr:=tr) (net:=net) (p:=delivered_packet)
         (outputs:=outputs) (new_packets:=new_packets)
         deliver_ev ev_open_dst (vote:=vote)
         Himplementation Hexec Hreliable Hhonest_delivered_dst
         (eq_rect _ (fun slot => In slot watched_slots)
            Hwatched _ (eq_sym Hslot))
         Hin_deliver Hdeliver Hdelivered_body Hmember Hvalid_voter
         Hin_open_dst)
      as Hseen.
    assert
      (Hopen_input_delivered :
        mcp_open_slot_input_event
          (tp_dst delivered_packet) (vote_message_slot vote) ev_open_dst).
    {
      rewrite Hdelivered_dst, Hslot.
      exact Hopen_input_dst.
    }
    assert
      (Hopened_delivered :
        mcp_event_outputs
          (tp_dst delivered_packet)
          (MOutputOpened (vote_message_slot vote)) ev_open_dst).
    {
      rewrite Hdelivered_dst, Hslot.
      exact Hopened_dst.
    }
    specialize
      (Hseen
         Hopen_input_delivered Hopened_delivered).
    assert
      (Hopenings_scheduled_delivered :
        forall opened,
          mcp_slot_opened_by_time
            tr (tn_time net) (tp_dst delivered_packet) opened ->
          mcp_slot_in_schedule slot_at opened).
    {
      rewrite Hdelivered_dst.
      exact Hopenings_scheduled_dst.
    }
    assert
      (Hnot_completed_delivered :
        ~ mcp_slot_completed_by_time
            tr (tn_time net) (tp_dst delivered_packet)
            (slot_number (vote_message_slot vote))).
    {
      rewrite Hdelivered_dst, Hslot.
      exact Hnot_completed_dst.
    }
    assert
      (Hnot_skipped_delivered :
        ~ mcp_slot_skipped_by_time
            tr (tn_time net) (tp_dst delivered_packet)
            (slot_number (vote_message_slot vote))).
    {
      rewrite Hdelivered_dst, Hslot.
      exact Hnot_skipped_dst.
    }
    destruct
      (Hseen
         Hopenings_scheduled_delivered
         Hnot_completed_delivered Hnot_skipped_delivered Hreplay_deadline)
      as [st_final [Hstate Hseen_vote]].
    exists vote, st_final.
    repeat split; try assumption.
    {
      rewrite Hdelivered_dst in Hstate.
      exact Hstate.
    }
    {
      rewrite Hslot in Hseen_vote.
      exact Hseen_vote.
    }
  Qed.

  (**
    Once every honest validator has opened the unresolved slot, the delivered
    first-round votes form the protocol's quorum in every honest receiver.
    [open_deadline] is only a common upper bound on the separately derived
    opening events; the events need not coincide.
  *)
  Lemma mcp_reactive_open_honest_vote_quorum_seen
      (GST timer_lag open_deadline : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (dst : Validator) (st_final : McpLocalStateT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun p =>
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) watched_slots)
      tr (tn_time net) ->
    mcp_honest_quorum validators node_is_honest ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    (forall v,
      In v validators ->
      @honest_node Validator node_is_honest v ->
      exists ev_open,
        In ev_open tr /\
        mcp_open_slot_input_event v s ev_open /\
        mcp_event_outputs v (MOutputOpened s) ev_open /\
        te_time ev_open <= open_deadline) ->
    (forall v opened,
      @honest_node Validator node_is_honest v ->
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_completed_by_time
          tr (tn_time net) v (slot_number s)) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_skipped_by_time
          tr (tn_time net) v (slot_number s)) ->
    reliable_delivery_deadline
        GST network_delta
        (Nat.max
           open_deadline
           (mcp_timer_deadline
              network_delta phase_gap clock_epsilon (MTimerVote s) +
            clock_epsilon) +
         timer_lag) <=
      tn_time net ->
    (forall v phase_slot slot_state,
      @honest_node Validator node_is_honest v ->
      valid_vote_message v
        (vote_message_for decrypt_share sign_entry
           v phase_slot slot_state) = true) ->
    tn_state net dst = McpHonestState st_final ->
    vote_quorum_reached
      validators (mss_votes (get_slot_state s st_final)) = true.
  Proof.
    intros Himplementation.
    intros Hexec Hclock Hreliable Hquorum Hhonest_dst Hwatched
      Hopened_all Hopenings_scheduled Hnot_completed Hnot_skipped
      Hdelivery_horizon Hvalid_own Hfinal_state.
    apply
      (mcp_liveness_vote_quorum_reached_from_honest_voter_seen
         (node_is_honest:=node_is_honest)).
    {
      exact Hquorum.
    }
    intros v Hv_in Hhonest_v.
    destruct
      (Hopened_all v Hv_in Hhonest_v)
      as [ev_open_v
        [Hin_open_v [Hopen_input_v [Hopened_v Hopen_time_v]]]].
    destruct
      (Hopened_all dst (validators_all dst) Hhonest_dst)
      as [ev_open_dst
        [Hin_open_dst
          [Hopen_input_dst [Hopened_dst Hopen_time_dst]]]].
    assert
      (Hactual_bound :
        Nat.max
            (te_time ev_open_dst)
            (Nat.max
               (te_time ev_open_v)
               (mcp_timer_deadline
                  network_delta phase_gap clock_epsilon (MTimerVote s) +
                clock_epsilon) +
             timer_lag) <=
          Nat.max
            open_deadline
            (mcp_timer_deadline
               network_delta phase_gap clock_epsilon (MTimerVote s) +
             clock_epsilon) +
          timer_lag).
    {
      apply Nat.max_lub.
      {
        eapply Nat.le_trans.
        {
          exact Hopen_time_dst.
        }
        {
          pose proof
            (Nat.le_max_l
               open_deadline
               (mcp_timer_deadline
                  network_delta phase_gap clock_epsilon (MTimerVote s) +
                clock_epsilon)).
          lia.
        }
      }
      {
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_r.
        exact Hopen_time_v.
      }
    }
    assert
      (Hactual_horizon :
        reliable_delivery_deadline
            GST network_delta
            (Nat.max
               (te_time ev_open_dst)
               (Nat.max
                  (te_time ev_open_v)
                  (mcp_timer_deadline
                     network_delta phase_gap clock_epsilon (MTimerVote s) +
                   clock_epsilon) +
                timer_lag)) <=
          tn_time net).
    {
      eapply Nat.le_trans.
      {
        unfold reliable_delivery_deadline.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_l.
        exact Hactual_bound.
      }
      {
        exact Hdelivery_horizon.
      }
    }
    destruct
      (mcp_reactive_open_honest_vote_seen_by_honest_validator
         (GST:=GST) (timer_lag:=timer_lag)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net)
         s (v:=v) (dst:=dst) ev_open_v ev_open_dst
         Himplementation Hexec Hclock Hreliable Hhonest_v Hhonest_dst Hwatched
         Hin_open_v Hopen_input_v Hopened_v
         (fun opened Hopened =>
            Hopenings_scheduled v opened Hhonest_v Hopened)
         (Hnot_completed v Hhonest_v)
         (Hnot_skipped v Hhonest_v)
         Hin_open_dst Hopen_input_dst Hopened_dst
         (fun opened Hopened =>
            Hopenings_scheduled dst opened Hhonest_dst Hopened)
         (Hnot_completed dst Hhonest_dst)
         (Hnot_skipped dst Hhonest_dst)
         Hactual_horizon
         (fun phase_slot slot_state =>
            Hvalid_own v phase_slot slot_state Hhonest_v))
      as [vote [st_seen
        [Hslot [Hvoter [Hvalid [Hstate_seen Hseen]]]]]].
    assert (Hstates_equal : st_seen = st_final).
    {
      rewrite Hfinal_state in Hstate_seen.
      inversion Hstate_seen.
      reflexivity.
    }
    subst st_seen.
    rewrite <- Hvoter.
    apply mcp_liveness_vote_seen_implies_vote_from_voter_seen.
    exact Hseen.
  Qed.

  (**
    Reliable delivery over a complete execution restricts to the prefix before
    an event.  The restricted contract only asks about packets whose delivery
    deadlines are no later than the prefix network time.  Any full-trace
    delivery witness for such a packet is physically earlier than the split
    event and therefore already belongs to the prefix.

    This bridge is what permits a phase-timer proof to reason about the exact
    handler pre-state while retaining the paper's full-trace partial-synchrony
    assumption.
  *)
  Lemma mcp_reactive_same_contents_reliable_delivery_prefix
      (GST Delta : nat)
      (reliable : @timed_packet McpTimedParamsT -> Prop)
      (tr : list McpEventT) (net : McpNetworkT)
      (ev_later : McpEventT)
      (pre post : list McpEventT)
      (net_before net_after : McpNetworkT) :
    tr = pre ++ ev_later :: post ->
    @timed_step McpTimedParamsT net_before net_after ev_later ->
    @timed_step_star McpTimedParamsT net_after net post ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST Delta reliable tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST Delta reliable pre (tn_time net_before).
  Proof.
    intros Htr Hstep Hsuffix Hreliable.
    unfold same_contents_reliable_delivery_across_gst in *.
    intros p Hsent_pre Hreliable_p Hdeadline.
    assert (Hsent_full : @sent_in_trace McpTimedParamsT p tr).
    {
      unfold sent_in_trace in Hsent_pre |- *.
      destruct Hsent_pre as [ev [Hin_ev Hsent_ev]].
      exists ev.
      split.
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_ev.
      }
      {
        exact Hsent_ev.
      }
    }
    assert (Hdeadline_full :
      reliable_delivery_deadline GST Delta (tp_sent_at p) <= tn_time net).
    {
      pose proof (timed_step_time Hstep) as [Hbefore_time Hafter_time].
      pose proof (timed_step_star_time_monotone Hsuffix) as Hsuffix_time.
      lia.
    }
    destruct
      (Hreliable p Hsent_full Hreliable_p Hdeadline_full)
      as [delivered [Hsame [ev_delivery
        [Hin_delivery [Hdelivered Hdelivery_time]]]]].
    exists delivered.
    split.
    {
      exact Hsame.
    }
    exists ev_delivery.
    split.
    {
      eapply mcp_liveness_event_strictly_before_split_in_prefix.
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
        exact Hin_delivery.
      }
      {
        pose proof (timed_step_time Hstep) as [Hbefore _].
        eapply Nat.le_lt_trans.
        {
          exact Hdelivery_time.
        }
        eapply Nat.le_lt_trans.
        {
          exact Hdeadline.
        }
        {
          exact Hbefore.
        }
      }
    }
    split.
    {
      exact Hdelivered.
    }
    {
      exact Hdelivery_time.
    }
  Qed.

  (**
    The watched one-shot timer contract likewise restricts to an execution
    prefix.  A firing supplied by full-trace fairness before the prefix network
    time is necessarily before the split event.  Conversely, a firing that
    would make the timer non-pending in the full trace before its due time
    would also already occur in the prefix.
  *)
  Lemma mcp_reactive_timer_clock_environment_prefix
      (timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (ev_later : McpEventT)
      (pre post : list McpEventT)
      (net_before net_after : McpNetworkT) :
    tr = pre ++ ev_later :: post ->
    @timed_step McpTimedParamsT net_before net_after ev_later ->
    @timed_step_star McpTimedParamsT net_after net post ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots pre (tn_time net_before).
  Proof.
    intros Htr Hstep Hsuffix Hclock.
    constructor.
    {
      exact (mcp_timer_clock_skew Hclock).
    }
    {
      exact (mcp_timer_clock_monotone Hclock).
    }
    {
      intros h tm ev Hhonest Htracked Hin_pre Htimer.
      eapply mcp_timer_clock_not_early.
      {
        exact Hclock.
      }
      {
        exact Hhonest.
      }
      {
        exact Htracked.
      }
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_pre.
      }
      {
        exact Htimer.
      }
    }
    {
      pose proof (mcp_timer_clock_fairness Hclock) as Hfair.
      unfold bounded_local_timer_fairness_for in Hfair |- *.
      intros h deadline tm ev_sched due_time
        Hhonest Htracked Hin_sched Hschedules
        Hsched_due Hdeadline_due Hpending_prefix Hdue_prefix.
      assert (Hin_sched_full : In ev_sched tr).
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_sched.
      }
      assert
        (Hpending_full :
          ~ @timer_fired_after_schedule_before McpTimedParamsT
              h tm due_time ev_sched tr).
      {
        intros Hfired.
        apply Hpending_prefix.
        unfold timer_fired_after_schedule_before in Hfired |- *.
        destruct Hfired as
          [ev_fire [Hin_fire [Htimer [Hafter Hbefore_due]]]].
        exists ev_fire.
        repeat split; try assumption.
        eapply mcp_liveness_event_strictly_before_split_in_prefix.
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
          exact Hin_fire.
        }
        {
          pose proof (timed_step_time Hstep) as [Hbefore_split _].
          assert (Hdue_before_split : due_time < te_time ev_later).
          {
            eapply Nat.le_lt_trans.
            {
              eapply Nat.le_trans.
              {
                apply Nat.le_add_r.
              }
              {
                exact Hdue_prefix.
              }
            }
            {
              exact Hbefore_split.
            }
          }
          exact (Nat.lt_trans _ _ _ Hbefore_due Hdue_before_split).
        }
      }
      assert (Hdue_full : due_time + timer_lag <= tn_time net).
      {
        pose proof (timed_step_time Hstep) as
          [Hbefore_split Hafter_time].
        pose proof (timed_step_star_time_monotone Hsuffix) as Hsuffix_time.
        lia.
      }
      destruct
        (Hfair h deadline tm ev_sched due_time
           Hhonest Htracked Hin_sched_full Hschedules
           Hsched_due Hdeadline_due Hpending_full Hdue_full)
        as [ev_fire [Hin_fire [Htimer [Hafter_due Hbefore_lag]]]].
      exists ev_fire.
      repeat split; try assumption.
      eapply mcp_liveness_event_strictly_before_split_in_prefix.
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
        exact Hin_fire.
      }
      {
        pose proof (timed_step_time Hstep) as [Hbefore_split _].
        eapply Nat.le_lt_trans.
        {
          exact Hbefore_lag.
        }
        {
          exact
            (Nat.le_lt_trans _ _ _ Hdue_prefix Hbefore_split).
        }
      }
    }
  Qed.

  (**
    First-round quorum knowledge in the exact pre-state of a later event.

    All openings, timer firings, and packet deliveries are still obtained from
    the executable prefix.  The two prefix-restriction lemmas above merely
    expose the full-trace clock and reliable-channel assumptions at that
    earlier observation point.
  *)
  (** Retained certificates are monotone, so implementation correctness at the
      end of an execution also covers each earlier cache. *)
  Lemma mcp_reactive_recovery_implementation_prefix
      (net net' : McpNetworkT) (suffix : list McpEventT) :
    (forall s, mcp_recovery_implementation_for_slot net' s) ->
    timed_step_star net net' suffix ->
    forall s, mcp_recovery_implementation_for_slot net s.
  Proof.
    intros Himplementation Hsuffix s v st cert Hstate Hin Hslot.
    eapply (mcp_recovery_implementation_before_suffix slot_at v cert).
    { exact (Himplementation s). }
    { exact Hsuffix. }
    { exact Hstate. }
    { exact Hin. }
    { exact Hslot. }
  Qed.

  Lemma mcp_reactive_open_honest_vote_quorum_seen_in_prestate
      (GST timer_lag open_deadline : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (dst : Validator)
      (ev_later : McpEventT)
      (pre post : list McpEventT)
      (net_before net_after : McpNetworkT)
      (st_before : McpLocalStateT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun p =>
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) watched_slots)
      tr (tn_time net) ->
    mcp_honest_quorum validators node_is_honest ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    (forall v,
      In v validators ->
      @honest_node Validator node_is_honest v ->
      exists ev_open,
        In ev_open pre /\
        mcp_open_slot_input_event v s ev_open /\
        mcp_event_outputs v (MOutputOpened s) ev_open /\
        te_time ev_open <= open_deadline) ->
    (forall v opened,
      @honest_node Validator node_is_honest v ->
      mcp_slot_opened_by_time
        pre (tn_time net_before) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_completed_by_time
          pre (tn_time net_before) v (slot_number s)) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_skipped_by_time
          pre (tn_time net_before) v (slot_number s)) ->
    reliable_delivery_deadline
        GST network_delta
        (Nat.max
           open_deadline
           (mcp_timer_deadline
              network_delta phase_gap clock_epsilon (MTimerVote s) +
            clock_epsilon) +
         timer_lag) <=
      tn_time net_before ->
    (forall v phase_slot slot_state,
      @honest_node Validator node_is_honest v ->
      valid_vote_message v
        (vote_message_for decrypt_share sign_entry
           v phase_slot slot_state) = true) ->
    tr = pre ++ ev_later :: post ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before pre ->
    @timed_step McpTimedParamsT net_before net_after ev_later ->
    @timed_step_star McpTimedParamsT net_after net post ->
    tn_state net_before dst = McpHonestState st_before ->
    vote_quorum_reached
      validators (mss_votes (get_slot_state s st_before)) = true.
  Proof.
    intros Himplementation.
    intros Hclock Hreliable Hquorum Hhonest_dst Hwatched
      Hopened_all Hopenings_scheduled Hnot_completed Hnot_skipped
      Hdelivery_horizon Hvalid_own Htr Hprefix Hstep Hsuffix Hstate.
    assert
      (Hclock_prefix :
        McpLocalTimerClockEnvironment
          timer_lag watched_slots pre (tn_time net_before)).
    {
      eapply mcp_reactive_timer_clock_environment_prefix; eauto.
    }
    assert
      (Hreliable_prefix :
        @same_contents_reliable_delivery_across_gst McpTimedParamsT
          GST network_delta
          (fun p =>
            mcp_reliable_packet p /\
            In (mcp_message_slot (tp_body p)) watched_slots)
          pre (tn_time net_before)).
    {
      eapply mcp_reactive_same_contents_reliable_delivery_prefix; eauto.
    }
    eapply
      (mcp_reactive_open_honest_vote_quorum_seen
         (GST:=GST) (timer_lag:=timer_lag)
         (open_deadline:=open_deadline)
         (watched_slots:=watched_slots)
         (tr:=pre) (net:=net_before)
         s);
      eauto.
    eapply mcp_reactive_recovery_implementation_prefix.
    { exact Himplementation. }
    { econstructor; [exact Hstep|exact Hsuffix]. }
  Qed.

  (**
    The vote substep cannot destroy an existing first-round quorum.  It either
    leaves the vote list unchanged or prepends the validator's own vote before
    the fallback substep examines that list.
  *)
  Lemma mcp_reactive_slot_vote_phase_step_preserves_vote_quorum
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator * McpMessageT)) :
    slot_vote_phase_step validators decrypt_share sign_entry
      me now s slot_state = (slot_state', sent) ->
    vote_quorum_reached validators (mss_votes slot_state) = true ->
    vote_quorum_reached validators (mss_votes slot_state') = true.
  Proof.
    intros Hstep Hquorum.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false));
      inversion Hstep; subst; clear Hstep.
    {
      unfold vote_quorum_reached in Hquorum |- *.
      apply decidable.bool_decide_eq_true_1 in Hquorum.
      apply decidable.bool_decide_eq_true_2.
      eapply Nat.le_trans.
      {
        exact Hquorum.
      }
      apply filter_length_le_by_imp.
      intros v Hseen.
      simpl.
      rewrite Hseen.
      apply Bool.orb_true_r.
    }
    {
      exact Hquorum.
    }
  Qed.

  (**
    If the fallback guard holds before [slot_phase_step], its vote substep
    preserves the guard's path and quorum facts, the fallback substep selects
    [PathVoteFallback], and the MVBA substep preserves that choice.
  *)
  Lemma mcp_reactive_slot_phase_step_fallback_guard_sets_path
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    slot_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    active_participating s st = true ->
    slot_deadline s + phase_gap <= now ->
    mss_path_vote (get_slot_state s st) = PathVoteNone ->
    vote_quorum_reached
      validators (mss_votes (get_slot_state s st)) = true ->
    mss_path_vote (get_slot_state s st') = PathVoteFallback.
  Proof.
    intros Hstep Hactive Hdeadline Hpath Hquorum.
    unfold slot_phase_step in Hstep.
    rewrite Hactive in Hstep.
    destruct
      (@slot_vote_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators decrypt_share sign_entry
         me now s (get_slot_state s st))
      as [slot_state_after_vote sent_vote] eqn:Hvote_step.
    assert
      (Hpath_after_vote :
        mss_path_vote slot_state_after_vote = PathVoteNone).
    {
      pose proof
        (mcp_liveness_slot_vote_phase_step_preserves_path_vote
           validators decrypt_share sign_entry me now s
           (get_slot_state s st) Hvote_step)
        as Hpath_eq.
      rewrite Hpath_eq.
      exact Hpath.
    }
    assert
      (Hquorum_after_vote :
        vote_quorum_reached validators
          (mss_votes slot_state_after_vote) = true).
    {
      eapply mcp_reactive_slot_vote_phase_step_preserves_vote_quorum.
      {
        exact Hvote_step.
      }
      {
        exact Hquorum.
      }
    }
    unfold slot_fallback_phase_step in Hstep.
    rewrite decidable.bool_decide_eq_true_2 in Hstep.
    {
      destruct
        (@fallback_vote_and_messages_for
           Validator Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           me s slot_state_after_vote)
        as [fallback_vote sent_chunks].
      destruct
        (@slot_mvba_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig _
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s
           {|
             mss_slot :=
               mss_slot
                 (record_fallback_vote fallback_vote slot_state_after_vote);
             mss_chunks :=
               mss_chunks
                 (record_fallback_vote fallback_vote slot_state_after_vote);
             mss_vote_chunks :=
               mss_vote_chunks
                 (record_fallback_vote fallback_vote slot_state_after_vote);
             mss_votes :=
               mss_votes
                 (record_fallback_vote fallback_vote slot_state_after_vote);
             mss_own_vote_sent :=
               mss_own_vote_sent
                 (record_fallback_vote fallback_vote slot_state_after_vote);
             mss_fast_block_sent :=
               mss_fast_block_sent
                 (record_fallback_vote fallback_vote slot_state_after_vote);
             mss_evidence :=
               mss_evidence
                 (record_fallback_vote fallback_vote slot_state_after_vote);
             mss_fallback_votes :=
               mss_fallback_votes
                 (record_fallback_vote fallback_vote slot_state_after_vote);
             mss_commit_votes :=
               mss_commit_votes
                 (record_fallback_vote fallback_vote slot_state_after_vote);
             mss_fallback_commit_votes :=
               mss_fallback_commit_votes
                 (record_fallback_vote fallback_vote slot_state_after_vote);
             mss_path_vote := PathVoteFallback;
             mss_mvba_invoked :=
               mss_mvba_invoked
                 (record_fallback_vote fallback_vote slot_state_after_vote);
             mss_pending_mvba_decision :=
               mss_pending_mvba_decision
                 (record_fallback_vote fallback_vote slot_state_after_vote);
             mss_buffered_messages :=
               mss_buffered_messages
                 (record_fallback_vote fallback_vote slot_state_after_vote);
             mss_finalized :=
               mss_finalized
                 (record_fallback_vote fallback_vote slot_state_after_vote)
           |})
        as [slot_state_after_mvba outs_mvba] eqn:Hmvba_step.
      inversion Hstep; subst; clear Hstep.
      rewrite mcp_liveness_get_put_slot_state_eq.
      pose proof
        (mcp_liveness_slot_mvba_phase_step_preserves_path_vote
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s _ Hmvba_step)
        as Hmvba_path.
      rewrite Hmvba_path.
      reflexivity.
    }
    {
      repeat split; assumption.
    }
  Qed.

  (**
    Once the fallback deadline is due, an executable phase step cannot retain
    both an undecided path and a first-round quorum.  This is the local
    order-independence fact needed for stale one-shot timers: whether the timer
    or the quorum-forming vote is handled last, that last handler runs
    [slot_phase_step] with the fallback guard enabled.
  *)
  Lemma mcp_reactive_slot_phase_step_due_none_has_no_quorum
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    slot_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outs, st', sent) ->
    active_participating s st = true ->
    slot_deadline s + phase_gap <= now ->
    mss_path_vote (get_slot_state s st') = PathVoteNone ->
    vote_quorum_reached
      validators (mss_votes (get_slot_state s st')) = false.
  Proof using Type.
    intros Hstep Hactive Hdeadline Hpath_after.
    unfold slot_phase_step in Hstep.
    rewrite Hactive in Hstep.
    destruct
      (@slot_vote_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators decrypt_share sign_entry
         me now s (get_slot_state s st))
      as [slot_state_after_vote sent_vote] eqn:Hvote_step.
    destruct
      (@slot_fallback_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry sign_fallback_slot
         me now s slot_state_after_vote)
      as [slot_state_after_fallback sent_fallback] eqn:Hfallback_step.
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig _
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state_after_fallback)
      as [slot_state_after_mvba outs_mvba] eqn:Hmvba_step.
    inversion Hstep; subst; clear Hstep.
    rewrite mcp_liveness_get_put_slot_state_eq in Hpath_after |- *.
    pose proof
      (mcp_liveness_slot_mvba_phase_step_preserves_path_vote
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s
         slot_state_after_fallback Hmvba_step)
      as Hmvba_path.
    rewrite Hmvba_path in Hpath_after.
    assert
      (Hmvba_votes :
        mss_votes slot_state_after_mvba =
        mss_votes slot_state_after_fallback).
    {
      unfold slot_mvba_phase_step in Hmvba_step.
      destruct
        (decidable.bool_decide
           (slot_deadline s + 2 * phase_gap <= now /\
            mss_mvba_invoked slot_state_after_fallback = false)).
      {
        destruct
          (try_fallback_metablock
             s (mss_fallback_votes slot_state_after_fallback))
          as [fallback_mb |].
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s fallback_mb = true /\
                valid_mvba_input fallback_mb = true)).
          all:
            destruct
              (fast_metablock_from_evidence
                 s (mss_evidence slot_state_after_fallback))
              as [fast_mb |].
          all:
            try
              destruct
                (decidable.bool_decide
                   (valid_fast_metablock fast_mb = true /\
                    valid_mvba_input fast_mb = true)).
          all: inversion Hmvba_step; reflexivity.
        }
        {
          destruct
            (fast_metablock_from_evidence
               s (mss_evidence slot_state_after_fallback))
            as [fast_mb |].
          {
            destruct
              (decidable.bool_decide
                 (valid_fast_metablock fast_mb = true /\
                  valid_mvba_input fast_mb = true));
              inversion Hmvba_step; reflexivity.
          }
          {
            inversion Hmvba_step.
            reflexivity.
          }
        }
      }
      {
        inversion Hmvba_step.
        reflexivity.
      }
    }
    rewrite Hmvba_votes.
    unfold slot_fallback_phase_step in Hfallback_step.
    destruct
      (decidable.bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state_after_vote = PathVoteNone /\
          vote_quorum_reached
            validators (mss_votes slot_state_after_vote) = true))
      eqn:Hguard.
    {
      destruct
        (fallback_vote_and_messages_for
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           me s slot_state_after_vote)
        as [fallback_vote sent_chunks].
      inversion Hfallback_step; subst; clear Hfallback_step.
      discriminate.
    }
    {
      inversion Hfallback_step; subst; clear Hfallback_step.
      apply decidable.bool_decide_eq_false_1 in Hguard.
      destruct
        (vote_quorum_reached
           validators (mss_votes slot_state_after_fallback))
        eqn:Hquorum.
      {
        exfalso.
        apply Hguard.
        repeat split; assumption.
      }
      {
        reflexivity.
      }
    }
  Qed.

  (**
    The same due-phase fact specialized to a valid first-round vote receive.
    The receive handler first records the vote and then either takes the fast
    path or runs [slot_phase_step].  Consequently a receive that returns with
    [PathVoteNone] cannot also leave a quorum behind.  The explicit
    [mss_fast_block_sent = false] premise is a reachable-state fact: the only
    handler that sets this flag also selects a path.  Keeping that invariant
    separate prevents this local handler lemma from silently assuming
    reachability.
  *)
  Lemma mcp_reactive_honest_vote_handler_due_none_has_no_quorum
      (now : LocalTime) (me src : Validator)
      (vote : VoteMessageT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src (MMsgVote vote) st = (outputs, st', sent) ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    active_participating (vote_message_slot vote) st = true ->
    mss_fast_block_sent
      (get_slot_state (vote_message_slot vote) st) = false ->
    slot_deadline (vote_message_slot vote) + phase_gap <= now ->
    mss_path_vote
      (get_slot_state (vote_message_slot vote) st') = PathVoteNone ->
    vote_quorum_reached validators
      (mss_votes (get_slot_state (vote_message_slot vote) st')) = false.
  Proof using Type.
    intros Hhandler Hmember Hvalid Hactive Hfast_not_sent
      Hdeadline Hpath_after.
    unfold honest_net_handler in Hhandler.
    simpl in Hhandler.
    rewrite decidable.bool_decide_eq_true_2 in Hhandler
      by (repeat split; assumption).
    set (s := vote_message_slot vote) in *.
    set (slot_state0 := get_slot_state s st) in *.
    set
      (slot_state :=
         if vote_seen vote (mss_votes slot_state0)
         then
           (record_valid_vote_chunks
              valid_chunk_message
              (decidable.bool_decide (now <= slot_deadline s))
              (vote_message_chunks vote) slot_state0)
         else
           record_vote vote
             (record_valid_vote_chunks
                valid_chunk_message
                (decidable.bool_decide (now <= slot_deadline s))
                (vote_message_chunks vote) slot_state0)) in *.
    assert (Hslot_state_finalized :
      mss_finalized slot_state = mss_finalized slot_state0).
    {
      unfold slot_state.
      destruct (vote_seen vote (mss_votes slot_state0)).
      {
        apply mcp_liveness_record_valid_vote_chunks_preserves_finalized.
      }
      {
        rewrite mcp_liveness_record_vote_preserves_finalized.
        apply mcp_liveness_record_valid_vote_chunks_preserves_finalized.
      }
    }
    assert
      (Hslot_state_fast_not_sent :
        mss_fast_block_sent slot_state = false).
    {
      unfold slot_state.
      destruct (vote_seen vote (mss_votes slot_state0)).
      {
        rewrite mcp_reactive_record_valid_vote_chunks_preserves_fast_block_sent.
        exact Hfast_not_sent.
      }
      {
        rewrite mcp_reactive_record_vote_preserves_fast_block_sent.
        rewrite
          mcp_reactive_record_valid_vote_chunks_preserves_fast_block_sent.
        exact Hfast_not_sent.
      }
    }
    assert
      (Hactive_recorded :
        active_participating s (put_slot_state s slot_state st) = true).
    {
      unfold active_participating, slot_opened, slot_finalized, slot_skipped
        in Hactive |- *.
      simpl.
      rewrite mcp_liveness_get_put_slot_state_eq.
      rewrite Hslot_state_finalized.
      exact Hactive.
    }
    destruct (try_fast_metablock s (mss_votes slot_state))
      as [mb |] eqn:Hfast.
    {
      destruct
        (decidable.bool_decide
           (metablock_for_slot s mb = true /\
            valid_fast_metablock mb = true))
        eqn:Hfast_valid.
      {
        destruct
          (@process_fast_metablock_and_due_mvba
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _
             validators phase_gap decrypt_share recover_proposals
             sign_commit_entries valid_fast_metablock valid_commit_vote
             valid_mvba_input try_fallback_metablock
             me now s mb slot_state)
          as [[slot_state_after outs_fast] sent_fast] eqn:Hprocess.
        pose proof
          (mcp_reactive_continue_after_chunk_progress_preserves_path_vote
             me s s outs_fast
             (put_slot_state s slot_state_after st) sent_fast Hhandler)
          as Hcontinue_path.
        rewrite Hcontinue_path in Hpath_after.
        pose proof
          (mcp_reactive_continue_after_chunk_progress_preserves_votes
             me s outs_fast
             (put_slot_state s slot_state_after st) sent_fast Hhandler)
          as Hcontinue_votes.
        rewrite Hcontinue_votes.
        rewrite mcp_liveness_get_put_slot_state_eq in Hpath_after.
        unfold process_fast_metablock_and_due_mvba in Hprocess.
        destruct
          (process_fast_metablock
             validators decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote
             me s mb slot_state)
          as [[slot_state_fast outs_process] sent_process]
          eqn:Hprocess_fast.
        destruct
          (slot_mvba_phase_step
             phase_gap valid_fast_metablock valid_mvba_input
             try_fallback_metablock now s slot_state_fast)
          as [slot_state_mvba outs_mvba] eqn:Hprocess_mvba.
        inversion Hprocess; subst; clear Hprocess.
        pose proof
          (mcp_liveness_slot_mvba_phase_step_preserves_path_vote
             phase_gap valid_fast_metablock valid_mvba_input
             try_fallback_metablock now s
             slot_state_fast Hprocess_mvba)
          as Hmvba_path.
        rewrite Hmvba_path in Hpath_after.
        unfold process_fast_metablock in Hprocess_fast.
        cbn in Hprocess_fast.
        destruct
          (decidable.bool_decide
             (mss_fast_block_sent slot_state = false))
          eqn:Hfast_unsent.
        {
          destruct
            (decidable.bool_decide
               (mss_path_vote slot_state = PathVoteNone))
            eqn:Hpath_none.
          {
            inversion Hprocess_fast; subst; clear Hprocess_fast.
            discriminate.
          }
          {
            inversion Hprocess_fast; subst; clear Hprocess_fast.
            apply decidable.bool_decide_eq_false_1 in Hpath_none.
            cbn in Hpath_after.
            exfalso.
            exact (Hpath_none Hpath_after).
          }
        }
        {
          inversion Hprocess_fast; subst; clear Hprocess_fast.
          apply decidable.bool_decide_eq_false_1 in Hfast_unsent.
          exfalso.
          apply Hfast_unsent.
          exact Hslot_state_fast_not_sent.
        }
      }
      {
        destruct
          (slot_phase_step
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock me now s
             (put_slot_state s slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        pose proof
          (mcp_reactive_continue_after_chunk_progress_preserves_path_vote
             me s s phase_outputs phase_state phase_sent Hhandler)
          as Hcontinue_path.
        rewrite Hcontinue_path in Hpath_after.
        pose proof
          (mcp_reactive_continue_after_chunk_progress_preserves_votes
             me s phase_outputs phase_state phase_sent Hhandler)
          as Hcontinue_votes.
        rewrite Hcontinue_votes.
        eapply mcp_reactive_slot_phase_step_due_none_has_no_quorum.
        {
          exact Hphase.
        }
        {
          exact Hactive_recorded.
        }
        {
          exact Hdeadline.
        }
        {
          exact Hpath_after.
        }
      }
    }
    {
      destruct
        (slot_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock me now s
           (put_slot_state s slot_state st))
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
      pose proof
        (mcp_reactive_continue_after_chunk_progress_preserves_path_vote
           me s s phase_outputs phase_state phase_sent Hhandler)
        as Hcontinue_path.
      rewrite Hcontinue_path in Hpath_after.
      pose proof
        (mcp_reactive_continue_after_chunk_progress_preserves_votes
           me s phase_outputs phase_state phase_sent Hhandler)
        as Hcontinue_votes.
      rewrite Hcontinue_votes.
      eapply mcp_reactive_slot_phase_step_due_none_has_no_quorum.
      {
        exact Hphase.
      }
      {
        exact Hactive_recorded.
      }
      {
        exact Hdeadline.
      }
      {
        exact Hpath_after.
      }
    }
  Qed.

  (**
    Reachable slot states never remember that a fast block was broadcast while
    still claiming that no commit path was selected.  The implication allows a
    validator that had already selected fallback to relay a later fast block,
    exactly as the executable handler does.
  *)
  Definition mcp_reactive_fast_sent_has_path
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) : Prop :=
    mss_fast_block_sent slot_state = true ->
    mss_path_vote slot_state <> PathVoteNone.

  Definition mcp_reactive_state_fast_sent_has_path
      (st : McpLocalStateT) : Prop :=
    forall s,
      mcp_reactive_fast_sent_has_path (get_slot_state s st).

  Lemma mcp_reactive_fast_sent_has_path_not_sent
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mcp_reactive_fast_sent_has_path slot_state ->
    mss_path_vote slot_state = PathVoteNone ->
    mss_fast_block_sent slot_state = false.
  Proof.
    intros Hinvariant Hpath.
    destruct (mss_fast_block_sent slot_state) eqn:Hsent.
    {
      exfalso.
      exact (Hinvariant Hsent Hpath).
    }
    {
      reflexivity.
    }
  Qed.

  Lemma mcp_reactive_initial_state_fast_sent_has_path :
    mcp_reactive_state_fast_sent_has_path
      (initial_mcp_local_state : McpLocalStateT).
  Proof.
    intros s.
    unfold mcp_reactive_fast_sent_has_path.
    unfold initial_mcp_local_state, get_slot_state.
    simpl.
    discriminate.
  Qed.

  Lemma mcp_reactive_put_slot_state_fast_sent_has_path
      (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (st : McpLocalStateT) :
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_state_fast_sent_has_path
      (put_slot_state s slot_state st).
  Proof.
    intros Hstate Hslot target.
    destruct (decide (target = s)) as [Heq | Hneq].
    {
      subst target.
      rewrite mcp_liveness_get_put_slot_state_eq.
      exact Hslot.
    }
    {
      rewrite mcp_liveness_get_put_slot_state_neq by exact Hneq.
      exact (Hstate target).
    }
  Qed.

  Lemma mcp_reactive_slot_vote_phase_fast_sent_has_path
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator * McpMessageT)) :
    slot_vote_phase_step validators decrypt_share sign_entry
      me now s slot_state = (slot_state', sent) ->
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path slot_state'.
  Proof.
    intros Hstep Hinvariant.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false));
      inversion Hstep; subst; clear Hstep;
      exact Hinvariant.
  Qed.

  Lemma mcp_reactive_slot_fallback_phase_fast_sent_has_path
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator * McpMessageT)) :
    slot_fallback_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      sign_fallback_entry sign_fallback_slot
      me now s slot_state = (slot_state', sent) ->
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path slot_state'.
  Proof.
    intros Hstep Hinvariant.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true)).
    {
      destruct
        (fallback_vote_and_messages_for
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           me s slot_state)
        as [fallback_vote sent_chunks].
      inversion Hstep; subst; clear Hstep.
      unfold mcp_reactive_fast_sent_has_path.
      intros _ Hpath.
      discriminate.
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hinvariant.
    }
  Qed.

  Lemma mcp_reactive_slot_mvba_phase_preserves_fast_sent
      (now : LocalTime) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list McpOutputT) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state = (slot_state', outputs) ->
    mss_fast_block_sent slot_state' =
      mss_fast_block_sent slot_state.
  Proof.
    intros Hstep.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false));
      repeat match goal with
      | |- context [try_fallback_metablock ?slot ?votes] =>
          destruct (try_fallback_metablock slot votes)
      | H : context [try_fallback_metablock ?slot ?votes] |- _ =>
          destruct (try_fallback_metablock slot votes)
      | |- context [decidable.bool_decide ?P] =>
          destruct (decidable.bool_decide P)
      | H : context [decidable.bool_decide ?P] |- _ =>
          destruct (decidable.bool_decide P)
      | |- context [fast_metablock_from_evidence ?slot ?evidence] =>
          destruct (fast_metablock_from_evidence slot evidence)
      | H : context [fast_metablock_from_evidence ?slot ?evidence] |- _ =>
          destruct (fast_metablock_from_evidence slot evidence)
      end;
      inversion Hstep;
      reflexivity.
  Qed.

  Lemma mcp_reactive_slot_mvba_phase_fast_sent_has_path
      (now : LocalTime) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list McpOutputT) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state = (slot_state', outputs) ->
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path slot_state'.
  Proof.
    intros Hstep Hinvariant.
    unfold mcp_reactive_fast_sent_has_path in Hinvariant |- *.
    pose proof
      (mcp_reactive_slot_mvba_phase_preserves_fast_sent
         now s slot_state Hstep)
      as Hsent.
    pose proof
      (mcp_liveness_slot_mvba_phase_step_preserves_path_vote
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state Hstep)
      as Hpath.
    rewrite Hsent, Hpath.
    exact Hinvariant.
  Qed.

  Lemma mcp_reactive_slot_phase_fast_sent_has_path
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    slot_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path st'.
  Proof.
    intros Hstep Hstate.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step validators decrypt_share sign_entry
           me now s (get_slot_state s st))
        as [slot_state_after_vote sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           me now s slot_state_after_vote)
        as [slot_state_after_fallback sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state_after_fallback)
        as [slot_state_after_mvba outs_mvba] eqn:Hmvba.
      inversion Hstep; subst; clear Hstep.
      eapply mcp_reactive_put_slot_state_fast_sent_has_path.
      {
        exact Hstate.
      }
      {
        eapply mcp_reactive_slot_mvba_phase_fast_sent_has_path.
        {
          exact Hmvba.
        }
        eapply mcp_reactive_slot_fallback_phase_fast_sent_has_path.
        {
          exact Hfallback.
        }
        eapply mcp_reactive_slot_vote_phase_fast_sent_has_path.
        {
          exact Hvote.
        }
        exact (Hstate s).
      }
    }
    {
      inversion Hstep; subst; clear Hstep.
      exact Hstate.
    }
  Qed.

  Lemma mcp_reactive_process_fast_metablock_fast_sent_has_path
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    process_fast_metablock
      validators decrypt_share recover_proposals sign_commit_entries
      valid_fast_metablock valid_commit_vote
      me s mb slot_state = (slot_state', outputs, sent) ->
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path slot_state'.
  Proof.
    intros Hprocess Hinvariant.
    unfold process_fast_metablock in Hprocess.
    cbn in Hprocess.
    destruct
      (decidable.bool_decide
         (mss_fast_block_sent slot_state = false))
      eqn:Hfast_sent.
    {
      destruct
        (decidable.bool_decide
           (mss_path_vote slot_state = PathVoteNone))
        eqn:Hpath.
      {
        inversion Hprocess; subst; clear Hprocess.
        unfold mcp_reactive_fast_sent_has_path.
        intros _ Hpath_after.
        discriminate.
      }
      {
        inversion Hprocess; subst; clear Hprocess.
        apply decidable.bool_decide_eq_false_1 in Hpath.
        unfold mcp_reactive_fast_sent_has_path in Hinvariant |- *.
        cbn.
        intros _.
        exact Hpath.
      }
    }
    {
      inversion Hprocess; subst; clear Hprocess.
      unfold mcp_reactive_fast_sent_has_path in Hinvariant |- *.
      cbn.
      exact Hinvariant.
    }
  Qed.

  Lemma mcp_reactive_process_fast_and_mvba_fast_sent_has_path
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap decrypt_share recover_proposals sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outputs, sent) ->
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path slot_state'.
  Proof.
    intros Hprocess Hinvariant.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock
         validators decrypt_share recover_proposals sign_commit_entries
         valid_fast_metablock valid_commit_vote
         me s mb slot_state)
      as [[slot_state_after_fast outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state_after_fast)
      as [slot_state_after_mvba outputs_mvba] eqn:Hmvba.
    inversion Hprocess; subst; clear Hprocess.
    eapply mcp_reactive_slot_mvba_phase_fast_sent_has_path.
    {
      exact Hmvba.
    }
    eapply mcp_reactive_process_fast_metablock_fast_sent_has_path.
    {
      exact Hfast.
    }
    exact Hinvariant.
  Qed.

  Lemma mcp_reactive_fast_path_fields_preserve_invariant
      (before after :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mss_fast_block_sent after = mss_fast_block_sent before ->
    mss_path_vote after = mss_path_vote before ->
    mcp_reactive_fast_sent_has_path before ->
    mcp_reactive_fast_sent_has_path after.
  Proof.
    intros Hsent Hpath Hinvariant.
    unfold mcp_reactive_fast_sent_has_path in Hinvariant |- *.
    rewrite Hsent, Hpath.
    exact Hinvariant.
  Qed.

  Lemma mcp_reactive_record_chunk_fast_sent_has_path
      (eligible : bool) (chunk : ChunkMessageT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path
      (record_chunk eligible chunk slot_state).
  Proof.
    intro Hinvariant.
    eapply mcp_reactive_fast_path_fields_preserve_invariant.
    {
      unfold record_chunk.
      destruct (chunk_seen chunk (mss_chunks slot_state)); reflexivity.
    }
    {
      apply mcp_liveness_record_chunk_preserves_path_vote.
    }
    {
      exact Hinvariant.
    }
  Qed.

  Lemma mcp_reactive_record_valid_vote_chunks_fast_sent_has_path
      (eligible : bool) (chunks : list ChunkMessageT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path
      (record_valid_vote_chunks
         valid_chunk_message eligible chunks slot_state).
  Proof.
    revert slot_state.
    induction chunks as [|chunk chunks IH]; intros slot_state Hstate; simpl.
    {
      exact Hstate.
    }
    {
      destruct (valid_chunk_message chunk).
      {
        apply IH.
        apply mcp_reactive_record_chunk_fast_sent_has_path.
        exact Hstate.
      }
      {
        apply IH.
        exact Hstate.
      }
    }
  Qed.

  Lemma mcp_reactive_record_vote_fast_sent_has_path
      (vote : VoteMessageT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path (record_vote vote slot_state).
  Proof.
    intro Hinvariant.
    eapply mcp_reactive_fast_path_fields_preserve_invariant.
    {
      unfold record_vote.
      destruct (vote_seen vote (mss_votes slot_state)); reflexivity.
    }
    {
      apply mcp_liveness_record_vote_preserves_path_vote.
    }
    {
      exact Hinvariant.
    }
  Qed.

  Lemma mcp_reactive_record_commit_vote_fast_sent_has_path
      (vote : CommitVoteRecordT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path (record_commit_vote vote slot_state).
  Proof.
    intro Hinvariant.
    eapply mcp_reactive_fast_path_fields_preserve_invariant.
    {
      unfold record_commit_vote.
      destruct (commit_vote_seen vote (mss_commit_votes slot_state));
        reflexivity.
    }
    {
      apply mcp_liveness_record_commit_vote_preserves_path_vote.
    }
    {
      exact Hinvariant.
    }
  Qed.

  Lemma mcp_reactive_record_fallback_vote_fast_sent_has_path
      (vote : FallbackVoteMessageT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path (record_fallback_vote vote slot_state).
  Proof.
    intro Hinvariant.
    eapply mcp_reactive_fast_path_fields_preserve_invariant.
    {
      unfold record_fallback_vote.
      destruct (fallback_vote_seen vote (mss_fallback_votes slot_state));
        reflexivity.
    }
    {
      apply mcp_liveness_record_fallback_vote_preserves_path_vote.
    }
    {
      exact Hinvariant.
    }
  Qed.

  Lemma mcp_reactive_record_fallback_commit_vote_fast_sent_has_path
      (vote :
        @FallbackCommitVoteRecord Validator Root Share Sig)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path
      (record_fallback_commit_vote vote slot_state).
  Proof.
    intro Hinvariant.
    eapply mcp_reactive_fast_path_fields_preserve_invariant.
    {
      unfold record_fallback_commit_vote.
      destruct
        (fallback_commit_vote_seen
           vote (mss_fallback_commit_votes slot_state));
        reflexivity.
    }
    {
      unfold record_fallback_commit_vote.
      destruct
        (fallback_commit_vote_seen
           vote (mss_fallback_commit_votes slot_state));
        reflexivity.
    }
    {
      exact Hinvariant.
    }
  Qed.

  Lemma mcp_reactive_mark_finalized_fast_sent_has_path
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path (mark_slot_finalized slot_state).
  Proof.
    intro Hinvariant.
    eapply mcp_reactive_fast_path_fields_preserve_invariant.
    {
      reflexivity.
    }
    {
      reflexivity.
    }
    {
      exact Hinvariant.
    }
  Qed.

  Lemma mcp_reactive_set_buffer_fast_sent_has_path
      (messages :
        list
          (Validator *
           @BufferedMcpMessage
             Validator Root Chunk MerkleProof Share Sig))
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path
      (set_buffered_messages messages slot_state).
  Proof.
    exact (fun Hinvariant => Hinvariant).
  Qed.

  Lemma mcp_reactive_buffer_message_fast_sent_has_path
      (should_buffer : bool) (s : SlotT) (src : Validator)
      (msg :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (st : McpLocalStateT) :
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path
      (buffer_message_for_slot should_buffer s src msg st).
  Proof.
    intro Hstate.
    unfold buffer_message_for_slot.
    eapply mcp_reactive_put_slot_state_fast_sent_has_path.
    {
      exact Hstate.
    }
    {
      apply mcp_reactive_set_buffer_fast_sent_has_path.
      exact (Hstate s).
    }
  Qed.

  Lemma mcp_reactive_finalize_retained_fast_sent_has_path
      (cert :
        @RetainedFinalizationCertificate Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path st'.
  Proof.
    intros Hfinalize Hstate.
    intros target.
    destruct
      (mcp_liveness_finalize_retained_certificate_slot_state_transition
         validators recover_proposals fast_certificate_shares cert st
         Hfinalize target)
      as [Hsame | Hmarked].
    {
      rewrite Hsame.
      exact (Hstate target).
    }
    {
      rewrite Hmarked.
      apply mcp_reactive_mark_finalized_fast_sent_has_path.
      exact (Hstate target).
    }
  Qed.

  Lemma mcp_reactive_remember_certificate_fast_sent_has_path
      (cert :
        @RetainedFinalizationCertificate Validator Root Share Sig FastCommitCert)
      (st : McpLocalStateT) :
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path
      (remember_finalization_certificate cert st).
  Proof using Type.
    exact (fun Hstate => Hstate).
  Qed.

  Lemma mcp_reactive_process_retained_fast_sent_has_path
      (cert :
        @RetainedFinalizationCertificate Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    process_retained_finalization_certificate
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path st'.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate cert st).
    {
      eapply mcp_reactive_finalize_retained_fast_sent_has_path.
    }
    {
      intros Hhandler Hstate.
      inversion Hhandler; subst.
      exact Hstate.
    }
  Qed.

  Lemma mcp_reactive_set_pending_mvba_fast_sent_has_path
      (mb : MetaBlockT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path
      (set_pending_mvba_decision mb slot_state).
  Proof.
    exact (fun Hstate => Hstate).
  Qed.

  Lemma mcp_reactive_try_emit_pending_fast_sent_has_path
      (me : Validator) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator * McpMessageT)) :
    try_emit_pending_fallback_commit
      validators decrypt_share sign_fallback_entry sign_commit_entries
      me s slot_state = (slot_state', sent) ->
    mcp_reactive_fast_sent_has_path slot_state ->
    mcp_reactive_fast_sent_has_path slot_state'.
  Proof.
    intros Hhandler Hstate.
    pose proof
      (mcp_liveness_try_emit_pending_fallback_commit_state_shape
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s slot_state Hhandler) as [-> | ->];
      exact Hstate.
  Qed.

  Lemma mcp_reactive_retry_retained_fast_sent_has_path
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    retry_retained_finalization
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path st'.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler Hstate. inversion Hhandler; subst; exact Hstate. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler Hstate. inversion Hhandler; subst; exact Hstate. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate s st
         (mls_finalization_certificates st)) as [cert|]; simpl.
    2: { intros Hhandler Hstate. inversion Hhandler; subst; exact Hstate. }
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate cert st); simpl.
    {
      eapply mcp_reactive_finalize_retained_fast_sent_has_path.
    }
    {
      intros Hhandler Hstate.
      inversion Hhandler; subst; exact Hstate.
    }
  Qed.

  Lemma mcp_reactive_continue_after_chunk_fast_sent_has_path
      (me : Validator) (s : SlotT)
      (initial_outputs : list McpOutputT) (st st' : McpLocalStateT)
      (initial_sent sent : list (Validator * McpMessageT))
      (outputs : list McpOutputT) :
    continue_after_chunk_progress
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me s (initial_outputs, st, initial_sent) = (outputs, st', sent) ->
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path st'.
  Proof.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state' fallback_sent] eqn:Hfallback.
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         s (put_slot_state s slot_state' st))
      as [[recovery_outputs recovery_state] recovery_sent] eqn:Hretry.
    intros Hhandler Hstate.
    inversion Hhandler; subst; clear Hhandler.
    eapply mcp_reactive_retry_retained_fast_sent_has_path.
    {
      exact Hretry.
    }
    eapply mcp_reactive_put_slot_state_fast_sent_has_path.
    {
      exact Hstate.
    }
    eapply mcp_reactive_try_emit_pending_fast_sent_has_path.
    {
      exact Hfallback.
    }
    exact (Hstate s).
  Qed.

  Lemma mcp_reactive_honest_protocol_handler_fast_sent_has_path
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @honest_protocol_message_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path st'.
  Proof.
    intros Hhandler Hstate.
    destruct msg as
      [chunk | vote | s mb | vote | s entries cert | vote | vote
      | s entries cert | retained chunks | s mb cert | replay_src replay_msg];
      simpl in Hhandler.
    {
      destruct (valid_chunk_message chunk).
      {
        match type of Hhandler with
        | context [if ?condition then _ else _] =>
            destruct condition eqn:?
        end.
        {
          match type of Hhandler with
          | context [if ?condition then _ else _] =>
              destruct condition eqn:?
          end.
          {
            change
              (continue_after_chunk_progress
                 validators decrypt_share recover_proposals fast_certificate_shares
                 sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate me
                 (chunk_header_slot (chunk_message_header chunk))
                 ([],
                  put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (decidable.bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st,
                  []) =
               (outputs, st', sent)) in Hhandler.
            eapply mcp_reactive_continue_after_chunk_fast_sent_has_path.
            {
              exact Hhandler.
            }
            eapply mcp_reactive_put_slot_state_fast_sent_has_path.
            {
              exact Hstate.
            }
            {
              apply mcp_reactive_record_chunk_fast_sent_has_path.
              exact (Hstate _).
            }
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply mcp_reactive_put_slot_state_fast_sent_has_path.
            {
              exact Hstate.
            }
            {
              apply mcp_reactive_record_chunk_fast_sent_has_path.
              exact (Hstate _).
            }
          }
        }
        {
          match type of Hhandler with
          | context [if ?condition then _ else _] =>
              destruct condition eqn:?
          end.
          {
            change
              (continue_after_chunk_progress
                 validators decrypt_share recover_proposals fast_certificate_shares
                 sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate me
                 (chunk_header_slot (chunk_message_header chunk))
                 ([], st, []) = (outputs, st', sent)) in Hhandler.
            eapply mcp_reactive_continue_after_chunk_fast_sent_has_path;
              eauto.
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            exact Hstate.
          }
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hstate.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (get_slot_state (vote_message_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember
          (if vote_seen vote (mss_votes slot_state0)
           then
             (record_valid_vote_chunks
                valid_chunk_message
                (decidable.bool_decide
                   (now <= slot_deadline (vote_message_slot vote)))
                (vote_message_chunks vote) slot_state0)
           else
             record_vote vote
               (record_valid_vote_chunks
                  valid_chunk_message
                  (decidable.bool_decide
                     (now <= slot_deadline (vote_message_slot vote)))
                  (vote_message_chunks vote) slot_state0))
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_invariant :
            mcp_reactive_fast_sent_has_path slot_state).
        {
          subst slot_state.
          destruct (vote_seen vote (mss_votes slot_state0)).
          {
            apply mcp_reactive_record_valid_vote_chunks_fast_sent_has_path.
            subst slot_state0.
            exact (Hstate _).
          }
          {
            apply mcp_reactive_record_vote_fast_sent_has_path.
            apply mcp_reactive_record_valid_vote_chunks_fast_sent_has_path.
            subst slot_state0.
            exact (Hstate _).
          }
        }
        destruct
          (try_fast_metablock
             (vote_message_slot vote) (mss_votes slot_state))
          as [fast_mb |] eqn:Hfast.
        {
          match type of Hhandler with
          | context [if ?condition then _ else _] =>
              destruct condition eqn:?
          end.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock
                 me now (vote_message_slot vote) fast_mb slot_state)
              as [[slot_state' phase_outputs] phase_sent] eqn:Hprocess.
            eapply mcp_reactive_continue_after_chunk_fast_sent_has_path.
            {
              exact Hhandler.
            }
            eapply mcp_reactive_put_slot_state_fast_sent_has_path.
            {
              exact Hstate.
            }
            {
              eapply mcp_reactive_process_fast_and_mvba_fast_sent_has_path.
              {
                exact Hprocess.
              }
              {
                exact Hslot_invariant.
              }
            }
          }
          {
            destruct
              (slot_phase_step
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 sign_entry sign_fallback_entry sign_fallback_slot
                 valid_fast_metablock valid_mvba_input try_fallback_metablock
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st))
              as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
            eapply mcp_reactive_continue_after_chunk_fast_sent_has_path.
            {
              exact Hhandler.
            }
            eapply mcp_reactive_slot_phase_fast_sent_has_path.
            {
              exact Hphase.
            }
            eapply mcp_reactive_put_slot_state_fast_sent_has_path.
            {
              exact Hstate.
            }
            {
              exact Hslot_invariant.
            }
          }
        }
        {
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               sign_entry sign_fallback_entry sign_fallback_slot
               valid_fast_metablock valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          eapply mcp_reactive_continue_after_chunk_fast_sent_has_path.
          {
            exact Hhandler.
          }
          eapply mcp_reactive_slot_phase_fast_sent_has_path.
          {
            exact Hphase.
          }
          eapply mcp_reactive_put_slot_state_fast_sent_has_path.
          {
            exact Hstate.
          }
          {
            exact Hslot_invariant.
          }
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply mcp_reactive_buffer_message_fast_sent_has_path.
        exact Hstate.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock
             me now s mb (get_slot_state s st))
          as [[slot_state' phase_outputs] phase_sent] eqn:Hprocess.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply mcp_reactive_put_slot_state_fast_sent_has_path.
        {
          exact Hstate.
        }
        {
          eapply mcp_reactive_process_fast_and_mvba_fast_sent_has_path.
          {
            exact Hprocess.
          }
          {
            exact (Hstate s).
          }
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply mcp_reactive_buffer_message_fast_sent_has_path.
        exact Hstate.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (get_slot_state (commit_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember
          (record_commit_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hrecorded :
            mcp_reactive_state_fast_sent_has_path
              (put_slot_state (commit_vote_slot vote) slot_state st)).
        {
          eapply mcp_reactive_put_slot_state_fast_sent_has_path.
          {
            exact Hstate.
          }
          {
            subst slot_state.
            apply mcp_reactive_record_commit_vote_fast_sent_has_path.
            subst slot_state0.
            exact (Hstate _).
          }
        }
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state))
          as [fast_cert |] eqn:Hcert.
        {
          match type of Hhandler with
          | context [if ?condition then _ else _] =>
              destruct condition eqn:?
          end.
          {
            remember
              (@RetainedFastCommitCertificate
                 Validator Root Share Sig FastCommitCert
                 (commit_vote_slot vote) (commit_vote_entries vote) fast_cert)
              as retained.
            destruct
              (@process_retained_finalization_certificate
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _ _ _
                 validators recover_proposals fast_certificate_shares
                 sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate retained
                 (remember_finalization_certificate retained
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st)))
              as [[final_outputs final_state] final_sent] eqn:Hfinalize.
            subst retained.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply mcp_reactive_process_retained_fast_sent_has_path.
            {
              exact Hfinalize.
            }
            {
              apply mcp_reactive_remember_certificate_fast_sent_has_path.
              exact Hrecorded.
            }
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            exact Hrecorded.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hrecorded.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply mcp_reactive_buffer_message_fast_sent_has_path.
        exact Hstate.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (@RetainedFastCommitCertificate
             Validator Root Share Sig FastCommitCert s entries cert)
          as retained.
        remember
          (remember_finalization_certificate retained st)
          as retained_state eqn:Hretained_state.
        assert
          (Hretained :
            mcp_reactive_state_fast_sent_has_path retained_state).
        {
          subst retained_state.
          apply mcp_reactive_remember_certificate_fast_sent_has_path.
          exact Hstate.
        }
        destruct (active_participating s st).
        {
          destruct
            (@process_retained_finalization_certificate
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _
               validators recover_proposals fast_certificate_shares
               sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate
               retained retained_state)
            as [[final_outputs final_state] final_sent] eqn:Hfinalize.
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          eapply mcp_reactive_process_retained_fast_sent_has_path;
            eauto.
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hretained.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hstate.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (get_slot_state (fallback_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember
          (record_fallback_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hrecorded :
            mcp_reactive_state_fast_sent_has_path
              (put_slot_state (fallback_vote_slot vote) slot_state st)).
        {
          eapply mcp_reactive_put_slot_state_fast_sent_has_path.
          {
            exact Hstate.
          }
          {
            subst slot_state.
            apply mcp_reactive_record_fallback_vote_fast_sent_has_path.
            subst slot_state0.
            exact (Hstate _).
          }
        }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply mcp_reactive_slot_phase_fast_sent_has_path.
        {
          exact Hphase.
        }
        {
          exact Hrecorded.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply mcp_reactive_buffer_message_fast_sent_has_path.
        exact Hstate.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (get_slot_state (fallback_commit_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember
          (record_fallback_commit_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hrecorded :
            mcp_reactive_state_fast_sent_has_path
              (put_slot_state
                 (fallback_commit_vote_slot vote) slot_state st)).
        {
          eapply mcp_reactive_put_slot_state_fast_sent_has_path.
          {
            exact Hstate.
          }
          {
            subst slot_state.
            apply
              mcp_reactive_record_fallback_commit_vote_fast_sent_has_path.
            subst slot_state0.
            exact (Hstate _).
          }
        }
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state))
          as [fallback_cert |] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert).
          {
            remember
              (@RetainedFallbackCommitCertificate
                 Validator Root Share Sig FastCommitCert
                 (fallback_commit_vote_slot vote)
                 (fallback_commit_vote_entries vote) fallback_cert)
              as retained.
            destruct
              (@process_retained_finalization_certificate
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _ _ _
                 validators recover_proposals fast_certificate_shares
                 sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate retained
                 (remember_finalization_certificate retained
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[final_outputs final_state] final_sent] eqn:Hfinalize.
            subst retained.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply mcp_reactive_process_retained_fast_sent_has_path.
            {
              exact Hfinalize.
            }
            {
              apply mcp_reactive_remember_certificate_fast_sent_has_path.
              exact Hrecorded.
            }
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            exact Hrecorded.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hrecorded.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply mcp_reactive_buffer_message_fast_sent_has_path.
        exact Hstate.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (@RetainedFallbackCommitCertificate
             Validator Root Share Sig FastCommitCert s entries cert)
          as retained.
        remember
          (remember_finalization_certificate retained st)
          as retained_state eqn:Hretained_state.
        assert
          (Hretained :
            mcp_reactive_state_fast_sent_has_path retained_state).
        {
          subst retained_state.
          apply mcp_reactive_remember_certificate_fast_sent_has_path.
          exact Hstate.
        }
        destruct (active_participating s st).
        {
          destruct
            (@process_retained_finalization_certificate
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _
               validators recover_proposals fast_certificate_shares
               sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate
               retained retained_state)
            as [[final_outputs final_state] final_sent] eqn:Hfinalize.
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          eapply mcp_reactive_process_retained_fast_sent_has_path;
            eauto.
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hretained.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hstate.
      }
    }
    {
      match type of Hhandler with
      | context [if ?condition then _ else _] =>
          destruct condition eqn:?
      end.
      {
        remember
          (record_valid_vote_chunks
             valid_chunk_message false chunks
             (get_slot_state (retained_finalization_slot retained) st))
          as slot_state eqn:Hslot_state.
        remember
          (remember_finalization_certificate retained
             (put_slot_state
                (retained_finalization_slot retained) slot_state st))
          as retained_state eqn:Hretained_state.
        assert
          (Hretained :
            mcp_reactive_state_fast_sent_has_path retained_state).
        {
          subst retained_state.
          apply mcp_reactive_remember_certificate_fast_sent_has_path.
          eapply mcp_reactive_put_slot_state_fast_sent_has_path.
          {
            exact Hstate.
          }
          {
            subst slot_state.
            apply mcp_reactive_record_valid_vote_chunks_fast_sent_has_path.
            exact (Hstate _).
          }
        }
        destruct (active_participating (retained_finalization_slot retained) st).
        {
          destruct
            (@process_retained_finalization_certificate
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _
               validators recover_proposals fast_certificate_shares
               sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate
               retained retained_state)
            as [[final_outputs final_state] final_sent] eqn:Hfinalize.
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          eapply mcp_reactive_process_retained_fast_sent_has_path;
            eauto.
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hretained.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hstate.
      }
    }
    all:
      inversion Hhandler; subst outputs st' sent; clear Hhandler;
      exact Hstate.
  Qed.

  Lemma mcp_reactive_honest_net_handler_fast_sent_has_path
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path st'.
  Proof using Type.
    intros Hhandler Hstate.
    unfold honest_net_handler in Hhandler.
    eapply mcp_reactive_honest_protocol_handler_fast_sent_has_path;
      eauto.
  Qed.

  Lemma mcp_reactive_same_slots_fast_sent_has_path
      (st st' : McpLocalStateT) :
    mls_slots st' = mls_slots st ->
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path st'.
  Proof.
    intros Hslots Hstate s.
    unfold get_slot_state.
    rewrite Hslots.
    exact (Hstate s).
  Qed.

  Lemma mcp_reactive_add_open_slot_fast_sent_has_path
      (s : SlotT) (st : McpLocalStateT) :
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path (add_open_slot s st).
  Proof.
    intro Hstate.
    unfold add_open_slot.
    destruct (slot_opened s st).
    {
      exact Hstate.
    }
    {
      eapply mcp_reactive_same_slots_fast_sent_has_path.
      {
        reflexivity.
      }
      eapply mcp_reactive_put_slot_state_fast_sent_has_path.
      {
        exact Hstate.
      }
      {
        exact (Hstate s).
      }
    }
  Qed.

  Lemma mcp_reactive_open_slot_fast_sent_has_path
      (s : SlotT) (st : McpLocalStateT) :
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path
      (open_slot_and_skip_lower s st).
  Proof.
    intro Hstate.
    unfold open_slot_and_skip_lower, mark_skipped_many.
    eapply mcp_reactive_same_slots_fast_sent_has_path.
    {
      reflexivity.
    }
    apply mcp_reactive_add_open_slot_fast_sent_has_path.
    exact Hstate.
  Qed.

  Lemma mcp_reactive_honest_input_handler_fast_sent_has_path
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path st'.
  Proof.
    intros Hhandler Hstate.
    destruct inp as [proposal | s | s mb cert]; simpl in Hhandler.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)).
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply mcp_reactive_same_slots_fast_sent_has_path.
        {
          unfold add_pending_proposal.
          destruct
            (pending_proposal_seen proposal (mls_pending_proposals st));
            reflexivity.
        }
        {
          exact Hstate.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hstate.
      }
    }
    {
      unfold honest_open_slot_handler in Hhandler.
      destruct
        (slot_opened s st || slot_resolved s st) eqn:Hresolved.
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hstate.
      }
      {
        remember (open_slot_and_skip_lower s st)
          as st_open eqn:Hst_open.
        assert
          (Hopen :
            mcp_reactive_state_fast_sent_has_path st_open).
        {
          subst st_open.
          apply mcp_reactive_open_slot_fast_sent_has_path.
          exact Hstate.
        }
        destruct
          (ready_finalization_certificate_for
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate
             s st_open (mls_finalization_certificates st_open))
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
                 retained st_open) eqn:Hready.
            {
              destruct
                (@finalize_retained_certificate
                   Validator Payload Root Chunk MerkleProof Share Sig
                   FastCommitCert MvbaCert _
                   validators recover_proposals fast_certificate_shares retained st_open)
                as [[final_outputs final_state] final_sent] eqn:Hfinalize.
              inversion Hhandler; subst outputs st' sent; clear Hhandler.
              eapply
                (mcp_reactive_finalize_retained_fast_sent_has_path
                   retained (st:=st_open));
                eauto.
            }
            {
              inversion Hhandler; subst outputs st' sent; clear Hhandler.
              exact Hopen.
            }
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            exact Hopen.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hopen.
        }
      }
    }
    {
      destruct
        (decidable.bool_decide
           (valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = s /\
            active_participating s st = true /\
            mss_mvba_invoked (get_slot_state s st) = true /\
            slot_finalized s st = false)).
      {
        destruct
          (try_emit_pending_fallback_commit
             validators decrypt_share sign_fallback_entry sign_commit_entries
             me s (set_pending_mvba_decision mb (get_slot_state s st)))
          as [slot_state' fallback_sent] eqn:Hpending.
        inversion Hhandler; subst outputs st' sent; clear Hhandler;
        eapply mcp_reactive_put_slot_state_fast_sent_has_path.
        {
          exact Hstate.
        }
        eapply mcp_reactive_try_emit_pending_fast_sent_has_path.
        {
          exact Hpending.
        }
        apply mcp_reactive_set_pending_mvba_fast_sent_has_path.
        exact (Hstate s).
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hstate.
      }
    }
  Qed.

  Lemma mcp_reactive_slot_start_timer_fast_sent_has_path
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT)) :
    slot_start_timer_step
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root
      me now s st = (outputs, st', sent, commands) ->
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path st'.
  Proof.
    intros Hhandler Hstate.
    unfold slot_start_timer_step in Hhandler.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now s st (mls_pending_proposals st))
      as [remaining sent_proposals] eqn:Hpartition.
    inversion Hhandler; subst outputs st' sent commands; clear Hhandler.
    eapply mcp_reactive_same_slots_fast_sent_has_path.
    {
      reflexivity.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma mcp_reactive_honest_timer_handler_fast_sent_has_path
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT)) :
    @honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot valid_fast_metablock valid_mvba_input
      try_fallback_metablock
      now me tm st = (outputs, st', sent, commands) ->
    mcp_reactive_state_fast_sent_has_path st ->
    mcp_reactive_state_fast_sent_has_path st'.
  Proof.
    intros Hhandler Hstate.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s | s | s | s].
    {
      eapply mcp_reactive_slot_start_timer_fast_sent_has_path;
        eauto.
    }
    all:
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s st)
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst outputs st' sent commands; clear Hhandler;
      eapply mcp_reactive_slot_phase_fast_sent_has_path;
      eauto.
  Qed.

  Lemma mcp_reactive_timed_step_fast_sent_has_path
      (net net' : McpNetworkT) (ev : McpEventT) (v : Validator) :
    @honest_node Validator node_is_honest v ->
    @timed_step McpTimedParamsT net net' ev ->
    (exists st,
      tn_state net v = McpHonestState st /\
      mcp_reactive_state_fast_sent_has_path st) ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      mcp_reactive_state_fast_sent_has_path st'.
  Proof.
    intros Hhonest Hstep [st [Hstate Hstate_invariant]].
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers scheduled outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@honest_net_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _ _ _ _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries valid_chunk_message valid_vote_message
             valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote
             valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_reactive_honest_net_handler_fast_sent_has_path;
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
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_reactive_honest_input_handler_fast_sent_has_path;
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
          (@honest_input_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outputs' st_after] sent'] eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_reactive_honest_input_handler_fast_sent_has_path;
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
        exists st.
        split; [reflexivity | exact Hstate_invariant].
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
          (@honest_timer_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators network_delta phase_gap
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outputs' st_after] sent'] timer_commands']
          eqn:Hhonest_handler.
        inversion Hhandler; subst; clear Hhandler.
        exists st_after.
        split.
        {
          reflexivity.
        }
        {
          eapply mcp_reactive_honest_timer_handler_fast_sent_has_path;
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

  Lemma mcp_reactive_timed_step_star_fast_sent_has_path
      (net net' : McpNetworkT) (tr : list McpEventT) (v : Validator) :
    @honest_node Validator node_is_honest v ->
    @timed_step_star McpTimedParamsT net net' tr ->
    (exists st,
      tn_state net v = McpHonestState st /\
      mcp_reactive_state_fast_sent_has_path st) ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      mcp_reactive_state_fast_sent_has_path st'.
  Proof.
    intros Hhonest Hstar Hstate.
    induction Hstar as [net0 | net1 net2 net3 ev rest Hstep Hsuffix IH].
    {
      exact Hstate.
    }
    {
      apply IH.
      eapply mcp_reactive_timed_step_fast_sent_has_path;
        eauto.
    }
  Qed.

  Lemma mcp_reactive_reachable_fast_sent_has_path
      (net : McpNetworkT) (tr : list McpEventT) (v : Validator) :
    @honest_node Validator node_is_honest v ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT) net tr ->
    exists st,
      tn_state net v = McpHonestState st /\
      mcp_reactive_state_fast_sent_has_path st.
  Proof.
    intros Hhonest Hstar.
    eapply mcp_reactive_timed_step_star_fast_sent_has_path;
      [exact Hhonest | exact Hstar |].
    exists initial_mcp_local_state.
    split.
    {
      replace
        (tn_state (@timed_init_network McpTimedParamsT) v)
      with
        (@initial_node_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert ByzantineData
           node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state, honest_node in *.
      rewrite Hhonest.
      reflexivity.
    }
    {
      apply mcp_reactive_initial_state_fast_sent_has_path.
    }
  Qed.

  Lemma mcp_reactive_reachable_vote_handler_due_none_has_no_quorum
      (net : McpNetworkT) (pre : list McpEventT)
      (now : LocalTime) (me src : Validator)
      (vote : VoteMessageT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @honest_node Validator node_is_honest me ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT) net pre ->
    tn_state net me = McpHonestState st ->
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src (MMsgVote vote) st = (outputs, st', sent) ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    active_participating (vote_message_slot vote) st = true ->
    mss_path_vote
      (get_slot_state (vote_message_slot vote) st) = PathVoteNone ->
    slot_deadline (vote_message_slot vote) + phase_gap <= now ->
    mss_path_vote
      (get_slot_state (vote_message_slot vote) st') = PathVoteNone ->
    vote_quorum_reached validators
      (mss_votes (get_slot_state (vote_message_slot vote) st')) = false.
  Proof.
    intros Hhonest Hprefix Hstate Hhandler Hmember Hvalid Hactive
      Hpath_before Hdeadline Hpath_after.
    destruct
      (mcp_reactive_reachable_fast_sent_has_path
         (net:=net) (tr:=pre) (v:=me) Hhonest Hprefix)
      as [reachable_state [Hreachable_state Hinvariant]].
    rewrite Hstate in Hreachable_state.
    inversion Hreachable_state; subst reachable_state.
    eapply mcp_reactive_honest_vote_handler_due_none_has_no_quorum;
      eauto.
    eapply mcp_reactive_fast_sent_has_path_not_sent.
    {
      exact (Hinvariant (vote_message_slot vote)).
    }
    {
      exact Hpath_before.
    }
  Qed.

  Lemma mcp_reactive_reachable_due_vote_quorum_selects_path
      (net : McpNetworkT) (pre : list McpEventT)
      (now : LocalTime) (me src : Validator)
      (vote : VoteMessageT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @honest_node Validator node_is_honest me ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT) net pre ->
    tn_state net me = McpHonestState st ->
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src (MMsgVote vote) st = (outputs, st', sent) ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    active_participating (vote_message_slot vote) st = true ->
    mss_path_vote
      (get_slot_state (vote_message_slot vote) st) = PathVoteNone ->
    slot_deadline (vote_message_slot vote) + phase_gap <= now ->
    vote_quorum_reached validators
      (mss_votes (get_slot_state (vote_message_slot vote) st')) = true ->
    mss_path_vote
      (get_slot_state (vote_message_slot vote) st') <> PathVoteNone.
  Proof.
    intros Hhonest Hprefix Hstate Hhandler Hmember Hvalid Hactive
      Hpath_before Hdeadline Hquorum Hpath_after.
    pose proof
      (mcp_reactive_reachable_vote_handler_due_none_has_no_quorum
         (net:=net) (pre:=pre) (now:=now) (me:=me)
         (vote:=vote) (st:=st) (st':=st')
         (outputs:=outputs) (sent:=sent)
         src Hhonest Hprefix Hstate Hhandler Hmember Hvalid Hactive
         Hpath_before Hdeadline Hpath_after)
      as Hno_quorum.
    rewrite Hquorum in Hno_quorum.
    discriminate.
  Qed.

  (**
    An honest fallback-timer step with the executable fallback guard satisfied
    broadcasts one valid fallback vote to every validator.  The guard is stated
    over the exact handler pre-state; the preceding lemma supplies the only
    bridge needed across the handler's initial vote substep.
  *)
  Lemma mcp_reactive_fallback_timer_sends_valid_vote_packet
      (tr : list McpEventT)
      (net_before net_after : McpNetworkT)
      (s : SlotT) (v dst : Validator)
      (ev : McpEventT) (st_before : McpLocalStateT) :
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    mcp_honest_fallback_packets_verify tr ->
    @timed_step McpTimedParamsT net_before net_after ev ->
    tn_state net_before v = McpHonestState st_before ->
    @event_timer McpTimedParamsT v (MTimerFallback s) ev ->
    In dst validators ->
    active_participating s st_before = true ->
    slot_deadline s + phase_gap <= local_clock v (te_time ev) ->
    mss_path_vote (get_slot_state s st_before) = PathVoteNone ->
    vote_quorum_reached
      validators (mss_votes (get_slot_state s st_before)) = true ->
    exists vote p,
      fallback_vote_slot vote = s /\
      fallback_vote_voter vote = v /\
      In p (@event_sent_packets McpTimedParamsT ev) /\
      tp_sender p = v /\
      tp_src p = v /\
      tp_dst p = dst /\
      tp_body p = MMsgFallbackVote vote /\
      valid_fallback_vote v vote = true /\
      tp_sent_at p = te_time ev.
  Proof using All.
    intros Hhonest Hev_in Htrace Hstep Hstate_before Htimer Hdst Hactive
      Hdeadline Hpath Hquorum.
    destruct
      (mcp_honest_timer_step_event_runs_honest_handler_with_packet_tags
         (net_before:=net_before) (net_after:=net_after)
         (v:=v) (ev:=ev) (st_before:=st_before)
         (MTimerFallback s) Hhonest Hstep Hstate_before Htimer)
      as [outputs [st_after [sent [timer_commands [new_packets
        [next_id' [Hkind [Hhandler [Htag _Hstate_after]]]]]]]]].
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    remember
      (@slot_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input try_fallback_metablock
         v (local_clock v (te_time ev)) s st_before)
      as phase_result eqn:Hphase_step in Hhandler.
    destruct phase_result as [[outputs_phase st_after_phase] sent_phase].
    symmetry in Hphase_step.
    pose proof
      (f_equal
         (fun result =>
            let '(outs', st', sent') := result in
            (outs', st', sent',
             [] : list (timer_command McpTimerT)))
         Hphase_step)
      as Hphase_handler.
    cbn in Hphase_handler.
    assert
      (Hhandler_result :
        (outputs_phase, st_after_phase, sent_phase,
         [] : list (timer_command McpTimerT)) =
        (outputs, st_after, sent, timer_commands)).
    {
      etransitivity.
      {
        symmetry.
        exact Hphase_handler.
      }
      {
        exact Hhandler.
      }
    }
    inversion Hhandler_result; subst; clear Hhandler_result Hhandler.
    assert
      (Hpath_after :
        mss_path_vote (get_slot_state s st_after) =
          PathVoteFallback).
    {
      eapply mcp_reactive_slot_phase_step_fallback_guard_sets_path.
      {
        exact Hphase_step.
      }
      {
        exact Hactive.
      }
      {
        exact Hdeadline.
      }
      {
        exact Hpath.
      }
      {
        exact Hquorum.
      }
    }
    assert
      (Hnot_fallback :
        mss_path_vote (get_slot_state s st_before) <>
          PathVoteFallback).
    {
      rewrite Hpath.
      discriminate.
    }
    destruct
      (mcp_liveness_slot_phase_step_new_fallback_path_sends_guard
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input
         try_fallback_metablock
         v dst (local_clock v (te_time ev)) s st_before
         Hphase_step Hdst Hnot_fallback Hpath_after)
      as [fallback_vote [Hslot [Hvoter [Hsent _Hguard]]]].
    set (fallback_msg := (MMsgFallbackVote fallback_vote : McpMessageT)).
    destruct
      (@tag_packets_from_out McpTimedParamsT
         (te_time ev) (tn_next_id net_before) v sent new_packets next_id'
         dst fallback_msg Htag Hsent)
      as [p [Hp_in [Hsrc [Hdst_packet [Hbody Hsent_at]]]]].
    pose proof
      (@tag_packets_from_sender McpTimedParamsT
         (te_time ev) (tn_next_id net_before) v sent new_packets next_id'
         p Htag Hp_in)
      as Hsender.
    assert (Hvalid : valid_fallback_vote v fallback_vote = true).
    {
      assert
        (Hp_event :
          In p (@event_sent_packets McpTimedParamsT ev)).
      {
        unfold event_sent_packets.
        destruct ev as [event_time event_kind].
        simpl in Hkind |- *.
        inversion Hkind; subst event_kind.
        exact Hp_in.
      }
      assert
        (Hpacket_honest :
          @honest_node Validator node_is_honest (tp_sender p)).
      {
        rewrite Hsender.
        exact Hhonest.
      }
      destruct
        (Htrace ev p fallback_vote Hev_in Hp_event Hpacket_honest Hbody)
        as [_Hvoter_trace Hvalid_trace].
      rewrite <- Hsender.
      exact Hvalid_trace.
    }
    exists fallback_vote, p.
    repeat split.
    {
      exact Hslot.
    }
    {
      exact Hvoter.
    }
    {
      unfold event_sent_packets.
      destruct ev as [event_time event_kind].
      simpl in Hkind |- *.
      inversion Hkind; subst event_kind.
      exact Hp_in.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      unfold fallback_msg in Hbody.
      exact Hbody.
    }
    {
      exact Hvalid.
    }
    {
      exact Hsent_at.
    }
  Qed.

  (**
    At an honest validator's fallback timer, the executable path state gives
    exactly the provenance needed by the recovery proof.

    If the validator has not selected a path, the fallback guard emits a vote
    in the current timer event.  If it selected fallback earlier, the
    transition invariant exposes the earlier event that emitted its vote.  The
    remaining case is [PathVoteFast], which later contributes fast evidence
    instead of a fallback vote.  Thus no premise assumes that a vote occurred.
  *)
  Lemma mcp_reactive_fallback_timer_vote_source_or_fast
      (full_tr : list McpEventT)
      (net_before net_after : McpNetworkT)
      (pre : list McpEventT)
      (s : SlotT) (v dst : Validator)
      (ev : McpEventT) (st_before : McpLocalStateT) :
    @honest_node Validator node_is_honest v ->
    (forall ev_source,
      In ev_source (pre ++ [ev]) ->
      In ev_source full_tr) ->
    mcp_honest_fallback_packets_verify full_tr ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT) net_before pre ->
    @timed_step McpTimedParamsT net_before net_after ev ->
    tn_state net_before v = McpHonestState st_before ->
    @event_timer McpTimedParamsT v (MTimerFallback s) ev ->
    In dst validators ->
    active_participating s st_before = true ->
    slot_deadline s + phase_gap <= local_clock v (te_time ev) ->
    vote_quorum_reached
      validators (mss_votes (get_slot_state s st_before)) = true ->
    (exists ev_source vote p,
      In ev_source (pre ++ [ev]) /\
      In p (@event_sent_packets McpTimedParamsT ev_source) /\
      tp_sender p = v /\
      tp_src p = v /\
      tp_dst p = dst /\
      tp_body p = MMsgFallbackVote vote /\
      valid_fallback_vote v vote = true /\
      fallback_vote_slot vote = s /\
      fallback_vote_voter vote = v /\
      tp_sent_at p = te_time ev_source /\
      slot_deadline s + phase_gap <=
        local_clock v (te_time ev_source) /\
      te_time ev_source <= te_time ev) \/
    mss_path_vote (get_slot_state s st_before) = PathVoteFast.
  Proof using All.
    intros Hhonest Hsubtrace Htrace Hprefix Hstep Hstate Htimer Hdst Hactive
      Hdeadline Hquorum.
    destruct (mss_path_vote (get_slot_state s st_before))
      eqn:Hpath.
    {
      left.
      destruct
        (mcp_reactive_fallback_timer_sends_valid_vote_packet
           (tr:=full_tr)
           (net_before:=net_before) (net_after:=net_after)
           s dst
           Hhonest
           (Hsubtrace ev
              (in_or_app pre [ev] ev
                 (or_intror (or_introl eq_refl))))
           Htrace Hstep Hstate Htimer Hdst Hactive Hdeadline
           Hpath Hquorum)
        as [vote [p [Hslot [Hvoter [Hp_in [Hsender
          [Hsrc [Hpacket_dst [Hbody [Hvalid Hsent_at]]]]]]]]]].
      exists ev, vote, p.
      repeat split; try assumption.
      {
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      {
        reflexivity.
      }
    }
    {
      right.
      reflexivity.
    }
    {
      left.
      assert
        (Hinit_state :
          tn_state (@timed_init_network McpTimedParamsT) v =
            McpHonestState initial_mcp_local_state).
      {
        replace
          (tn_state (@timed_init_network McpTimedParamsT) v)
          with
            (@initial_node_state
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert ByzantineData
               node_is_honest byzantine_init v)
          by reflexivity.
        unfold initial_node_state.
        unfold honest_node in Hhonest.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinitial_not_fallback :
          mss_path_vote
            (get_slot_state s
               (initial_mcp_local_state : McpLocalStateT)) <>
          PathVoteFallback).
      {
        unfold initial_mcp_local_state, get_slot_state.
        simpl.
        discriminate.
      }
      destruct
        (mcp_liveness_timed_step_star_fallback_path_source_packet_guard
           (net:=@timed_init_network McpTimedParamsT)
           (net':=net_before) (tr:=pre)
           dst s
           (st:=initial_mcp_local_state) (st':=st_before)
           Hhonest Hprefix Hinit_state Hstate Hdst
           Hinitial_not_fallback Hpath)
        as [ev_source [vote [p
          [Hin_source [Hp_in [Hsender [Hsrc [Hpacket_dst
            [Hbody [Hslot [Hvoter
              [Hsent_at Hlocal_deadline]]]]]]]]]]]].
      assert (Hvalid : valid_fallback_vote v vote = true).
      {
        assert (Hsource_full : In ev_source full_tr).
        {
          apply Hsubtrace.
          apply in_or_app.
          left.
          exact Hin_source.
        }
        assert
          (Hpacket_honest :
            @honest_node Validator node_is_honest (tp_sender p)).
        {
          rewrite Hsender.
          exact Hhonest.
        }
        destruct
          (Htrace ev_source p vote Hsource_full Hp_in
             Hpacket_honest Hbody)
          as [_Hvoter_trace Hvalid_trace].
        rewrite <- Hsender.
        exact Hvalid_trace.
      }
      assert (Hsource_upper : te_time ev_source <= te_time ev).
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             McpTimedParamsT
             (@timed_init_network McpTimedParamsT)
             net_before pre ev_source Hprefix Hin_source)
          as [_ Hsource_time].
        pose proof (timed_step_time Hstep) as [Hstep_time _].
        exact
          (Nat.le_trans _ _ _
             Hsource_time (Nat.lt_le_incl _ _ Hstep_time)).
      }
      exists ev_source, vote, p.
      repeat split; try assumption.
      {
        apply in_app_iff.
        left.
        exact Hin_source.
      }
    }
  Qed.

  (**
    A traced honest fallback packet whose reliable-delivery deadline precedes
    a later event is already reflected in that receiver's exact pre-state.

    Delivery may precede slot opening: the executable buffering and replay
    path established above handles that ordering.  The packet identifier may
    change under Cadence-to-Chorus projection, so reliability is consumed
    through [same_packet_contents].
  *)
  Lemma mcp_reactive_fallback_packet_seen_in_prestate
      (GST : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (sender dst : Validator)
      (vote : FallbackVoteMessageT)
      (ev_source ev_open ev_later : McpEventT)
      (p : @timed_packet McpTimedParamsT)
      (pre post : list McpEventT)
      (net_before net_after : McpNetworkT)
      (st_before : McpLocalStateT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    tr = pre ++ ev_later :: post ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT) net_before pre ->
    @timed_step McpTimedParamsT net_before net_after ev_later ->
    @timed_step_star McpTimedParamsT net_after net post ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    In ev_source pre ->
    In p (@event_sent_packets McpTimedParamsT ev_source) ->
    tp_sender p = sender ->
    tp_src p = sender ->
    tp_dst p = dst ->
    tp_body p = MMsgFallbackVote vote ->
    tp_sent_at p = te_time ev_source ->
    fallback_vote_slot vote = s ->
    fallback_vote_voter vote = sender ->
    valid_fallback_vote sender vote = true ->
    In ev_open pre ->
    mcp_open_slot_input_event dst s ev_open ->
    mcp_event_outputs dst (MOutputOpened s) ev_open ->
    (forall opened,
      mcp_slot_opened_by_time
        pre (tn_time net_before) dst opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        pre (tn_time net_before) dst (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        pre (tn_time net_before) dst (slot_number s) ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_source) <= tn_time net_before ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open) <= tn_time net_before ->
    tn_state net_before dst = McpHonestState st_before ->
    fallback_vote_seen vote
      (mss_fallback_votes (get_slot_state s st_before)) = true.
  Proof using All.
    intros Himplementation.
    intros Htr Hprefix Hstep Hsuffix Hreliable
      Hhonest_sender Hhonest_dst Hwatched
      Hin_source Hp_in Hsender Hsrc Hpacket_dst Hbody Hsent_at
      Hslot Hvoter Hvalid Hin_open Hopen_input Hopened
      Hopenings_scheduled Hnot_completed Hnot_skipped
      Hpacket_deadline Hreplay_deadline Hstate_before.
    assert
      (Hreliable_prefix :
        @same_contents_reliable_delivery_across_gst McpTimedParamsT
          GST network_delta
          (fun packet =>
            mcp_reliable_packet packet /\
            In (mcp_message_slot (tp_body packet)) watched_slots)
          pre (tn_time net_before)).
    {
      eapply mcp_reactive_same_contents_reliable_delivery_prefix; eauto.
    }
    assert (Hsent : @sent_in_trace McpTimedParamsT p pre).
    {
      unfold sent_in_trace.
      exists ev_source.
      split; assumption.
    }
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
          unfold honest_node in Hhonest_sender |- *.
          exact
            (eq_trans
               (f_equal node_is_honest Hsender)
               Hhonest_sender).
        }
        {
          unfold honest_node in Hhonest_dst |- *.
          exact
            (eq_trans
               (f_equal node_is_honest Hpacket_dst)
               Hhonest_dst).
        }
      }
      {
        rewrite Hbody.
        simpl.
        rewrite Hslot.
        exact Hwatched.
      }
    }
    assert
      (Hpacket_deadline' :
        reliable_delivery_deadline
          GST network_delta (tp_sent_at p) <= tn_time net_before).
    {
      rewrite Hsent_at.
      exact Hpacket_deadline.
    }
    destruct
      (mcp_reactive_reliable_packet_delivery_event
         (GST:=GST)
         (reliable:=
            fun packet =>
              mcp_reliable_packet packet /\
              In (mcp_message_slot (tp_body packet)) watched_slots)
         (tr:=pre) (net:=net_before) (p:=p)
         Hprefix Hreliable_prefix Hsent Hpacket_reliable Hpacket_deadline')
      as (delivered_packet & deliver_ev & outputs & new_packets
        & Hsame & Hin_deliver & Hdeliver & _Hdeliver_time).
    unfold same_packet_contents in Hsame.
    destruct Hsame as
      [Hsame_sender [Hsame_src
        [Hsame_dst [Hsame_body _Hsame_sent_at]]]].
    assert (Hdelivered_dst : tp_dst delivered_packet = dst).
    {
      rewrite <- Hsame_dst.
      exact Hpacket_dst.
    }
    assert
      (Hdelivered_body :
        tp_body delivered_packet = MMsgFallbackVote vote).
    {
      rewrite <- Hsame_body.
      exact Hbody.
    }
    assert
      (Hmember :
        validator_member validators (fallback_vote_voter vote) = true).
    {
      rewrite Hvoter.
      apply validator_member_true_iff.
      apply validators_all.
    }
    assert
      (Hvalid_voter :
        valid_fallback_vote (fallback_vote_voter vote) vote = true).
    {
      rewrite Hvoter.
      exact Hvalid.
    }
    assert
      (Hhonest_delivered_dst :
        @honest_node Validator node_is_honest (tp_dst delivered_packet)).
    {
      rewrite Hdelivered_dst.
      exact Hhonest_dst.
    }
    pose proof
      (mcp_reactive_fallback_vote_delivered_seen_if_slot_unresolved
         (GST:=GST) watched_slots
         (tr:=pre) (net:=net_before) (p:=delivered_packet)
         (outputs:=outputs) (new_packets:=new_packets)
         deliver_ev ev_open (vote:=vote)
         ltac:(eapply mcp_reactive_recovery_implementation_prefix;
           [exact Himplementation|econstructor; eassumption])
         Hprefix Hreliable_prefix Hhonest_delivered_dst
         (eq_rect _ (fun slot => In slot watched_slots)
            Hwatched _ (eq_sym Hslot))
         Hin_deliver Hdeliver Hdelivered_body Hmember Hvalid_voter
         Hin_open)
      as Hseen.
    assert
      (Hopen_input_delivered :
        mcp_open_slot_input_event
          (tp_dst delivered_packet) (fallback_vote_slot vote) ev_open).
    {
      rewrite Hdelivered_dst, Hslot.
      exact Hopen_input.
    }
    assert
      (Hopened_delivered :
        mcp_event_outputs
          (tp_dst delivered_packet)
          (MOutputOpened (fallback_vote_slot vote)) ev_open).
    {
      rewrite Hdelivered_dst, Hslot.
      exact Hopened.
    }
    specialize (Hseen Hopen_input_delivered Hopened_delivered).
    assert
      (Hopenings_scheduled_delivered :
        forall opened_slot,
          mcp_slot_opened_by_time
            pre (tn_time net_before) (tp_dst delivered_packet) opened_slot ->
          mcp_slot_in_schedule slot_at opened_slot).
    {
      rewrite Hdelivered_dst.
      exact Hopenings_scheduled.
    }
    assert
      (Hnot_completed_delivered :
        ~ mcp_slot_completed_by_time
            pre (tn_time net_before) (tp_dst delivered_packet)
            (slot_number (fallback_vote_slot vote))).
    {
      rewrite Hdelivered_dst, Hslot.
      exact Hnot_completed.
    }
    assert
      (Hnot_skipped_delivered :
        ~ mcp_slot_skipped_by_time
            pre (tn_time net_before) (tp_dst delivered_packet)
            (slot_number (fallback_vote_slot vote))).
    {
      rewrite Hdelivered_dst, Hslot.
      exact Hnot_skipped.
    }
    destruct
      (Hseen Hopenings_scheduled_delivered
         Hnot_completed_delivered Hnot_skipped_delivered Hreplay_deadline)
      as [st_seen [Hstate_seen Hseen_vote]].
    rewrite Hdelivered_dst in Hstate_seen.
    rewrite Hstate_before in Hstate_seen.
    inversion Hstate_seen; subst st_seen.
    rewrite Hslot in Hseen_vote.
    exact Hseen_vote.
  Qed.

  (**
    Combine sender provenance with reliable delivery.  By the receiver's later
    event, an honest sender's fallback vote is present in the exact receiver
    pre-state, unless that sender had already selected [PathVoteFast].

    The source event may be either the supplied fallback timer or an earlier
    handler event.  The proof uses its derived time bound to place it in the
    receiver prefix; no relative ordering between different validators'
    timers is assumed.
  *)
  Lemma mcp_reactive_fallback_vote_seen_or_sender_fast
      (GST : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (sender dst : Validator)
      (ev_sender ev_open_dst ev_later : McpEventT)
      (pre_sender post_sender pre_later post_later : list McpEventT)
      (net_before_sender net_after_sender
       net_before_later net_after_later : McpNetworkT)
      (sender_st_before dst_st_before : McpLocalStateT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    tr = pre_sender ++ ev_sender :: post_sender ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_sender pre_sender ->
    @timed_step McpTimedParamsT
      net_before_sender net_after_sender ev_sender ->
    tn_state net_before_sender sender = McpHonestState sender_st_before ->
    @event_timer McpTimedParamsT sender (MTimerFallback s) ev_sender ->
    active_participating s sender_st_before = true ->
    slot_deadline s + phase_gap <=
      local_clock sender (te_time ev_sender) ->
    vote_quorum_reached
      validators
      (mss_votes (get_slot_state s sender_st_before)) = true ->
    mcp_honest_fallback_packets_verify tr ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT net_after_later net post_later ->
    tn_state net_before_later dst = McpHonestState dst_st_before ->
    In ev_open_dst pre_later ->
    mcp_open_slot_input_event dst s ev_open_dst ->
    mcp_event_outputs dst (MOutputOpened s) ev_open_dst ->
    (forall opened,
      mcp_slot_opened_by_time
        pre_later (tn_time net_before_later) dst opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        pre_later (tn_time net_before_later) dst (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        pre_later (tn_time net_before_later) dst (slot_number s) ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_sender) <= tn_time net_before_later ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open_dst) <= tn_time net_before_later ->
    (exists vote,
      fallback_vote_slot vote = s /\
      fallback_vote_voter vote = sender /\
      valid_fallback_vote sender vote = true /\
      fallback_vote_seen vote
        (mss_fallback_votes
           (get_slot_state s dst_st_before)) = true) \/
    mss_path_vote (get_slot_state s sender_st_before) = PathVoteFast.
  Proof using All.
    intros Himplementation.
    intros Hexec Hreliable Hhonest_sender Hhonest_dst Hwatched
      Htr_sender Hprefix_sender Hstep_sender Hstate_sender Htimer_sender
      Hactive_sender Hdeadline_sender Hquorum_sender Htrace
      Htr_later Hprefix_later Hstep_later Hsuffix_later Hstate_later
      Hin_open Hopen_input Hopened Hopenings_scheduled
      Hnot_completed Hnot_skipped Hsender_delivery_deadline
      Hopen_delivery_deadline.
    assert
      (Hsender_prefix_subtrace :
        forall ev_source,
          In ev_source (pre_sender ++ [ev_sender]) ->
          In ev_source tr).
    {
      intros ev_source Hin_source.
      rewrite Htr_sender.
      apply in_app_iff in Hin_source.
      destruct Hin_source as [Hin_source_pre | Hin_source_event].
      {
        apply in_app_iff.
        left.
        exact Hin_source_pre.
      }
      {
        simpl in Hin_source_event.
        destruct Hin_source_event as [Hsource_eq | Hin_source_nil].
        {
          subst ev_source.
          apply in_app_iff.
          right.
          simpl.
          left.
          reflexivity.
        }
        contradiction.
      }
    }
    destruct
      (mcp_reactive_fallback_timer_vote_source_or_fast
         (full_tr:=tr)
         (net_before:=net_before_sender) (net_after:=net_after_sender)
         (pre:=pre_sender) s dst
         (ev:=ev_sender) (st_before:=sender_st_before)
         Hhonest_sender Hsender_prefix_subtrace Htrace
         Hprefix_sender Hstep_sender Hstate_sender
         Htimer_sender (validators_all dst)
         Hactive_sender Hdeadline_sender Hquorum_sender)
      as [Hsource | Hfast].
    {
      left.
      destruct Hsource as
        (ev_source & vote & p
          & Hin_source_sender & Hp_in & Hsender & Hsrc & Hpacket_dst
          & Hbody & Hvalid & Hslot & Hvoter & Hsent_at
          & _Hsource_local & Hsource_upper).
      assert (Hin_source_full : In ev_source tr).
      {
        exact (Hsender_prefix_subtrace ev_source Hin_source_sender).
      }
      assert (Hsource_before_later : te_time ev_source < te_time ev_later).
      {
        pose proof (timed_step_time Hstep_later) as [Hlater_time _].
        unfold reliable_delivery_deadline in Hsender_delivery_deadline.
        pose proof
          (Nat.le_max_r GST (te_time ev_sender))
          as Hsender_before_deadline.
        lia.
      }
      assert (Hin_source_later : In ev_source pre_later).
      {
        eapply mcp_liveness_event_strictly_before_split_in_prefix.
        {
          exact Htr_later.
        }
        {
          exact Hstep_later.
        }
        {
          exact Hsuffix_later.
        }
        {
          exact Hin_source_full.
        }
        {
          exact Hsource_before_later.
        }
      }
      assert
        (Hsource_delivery_deadline :
          reliable_delivery_deadline
            GST network_delta (te_time ev_source) <=
          tn_time net_before_later).
      {
        eapply Nat.le_trans.
        {
          unfold reliable_delivery_deadline.
          apply Nat.add_le_mono_r.
          apply Nat.max_le_compat_l.
          exact Hsource_upper.
        }
        {
          exact Hsender_delivery_deadline.
        }
      }
      exists vote.
      split.
      {
        exact Hslot.
      }
      split.
      {
        exact Hvoter.
      }
      split.
      {
        exact Hvalid.
      }
      eapply
        (mcp_reactive_fallback_packet_seen_in_prestate
           (GST:=GST) watched_slots
           (tr:=tr) (net:=net)
           (s:=s) (sender:=sender) (dst:=dst) (vote:=vote)
           ev_source ev_open_dst
           (ev_later:=ev_later) p
           (pre:=pre_later) (post:=post_later)
           (net_before:=net_before_later)
           (net_after:=net_after_later)
           (st_before:=dst_st_before));
        eauto.
    }
    {
      right.
      exact Hfast.
    }
  Qed.

  (**
    Full-trace reliable delivery reflects an honest fallback vote into the
    receiver's exact later pre-state without assuming that the receiver
    prefix's stored time passed the packet deadline.

    The sender's executable fallback-path transition supplies the packet and
    its local phase-guard witness.  Bounded skew places that send after the
    receiver's opening, and the supplied phase-separation inequality places
    its reliable delivery strictly before [ev_later].  If the sender took the
    fast path instead, the disjunction exposes that protocol state unchanged.
  *)
  Lemma mcp_reactive_fallback_vote_seen_or_sender_fast_by_delivery_event
      (GST timer_lag open_deadline : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (sender dst : Validator)
      (ev_sender ev_open_dst ev_later : McpEventT)
      (pre_sender post_sender pre_later post_later : list McpEventT)
      (net_before_sender net_after_sender
       net_before_later net_after_later : McpNetworkT)
      (sender_st_before dst_st_before : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    tr = pre_sender ++ ev_sender :: post_sender ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_sender pre_sender ->
    @timed_step McpTimedParamsT
      net_before_sender net_after_sender ev_sender ->
    tn_state net_before_sender sender = McpHonestState sender_st_before ->
    @event_timer McpTimedParamsT sender (MTimerFallback s) ev_sender ->
    active_participating s sender_st_before = true ->
    slot_deadline s + phase_gap <=
      local_clock sender (te_time ev_sender) ->
    vote_quorum_reached
      validators
      (mss_votes (get_slot_state s sender_st_before)) = true ->
    mcp_honest_fallback_packets_verify tr ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT net_after_later net post_later ->
    tn_state net_before_later dst = McpHonestState dst_st_before ->
    In ev_open_dst tr ->
    mcp_event_outputs dst (MOutputOpened s) ev_open_dst ->
    te_time ev_open_dst <= open_deadline ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) dst opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (te_time ev_later) dst (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr (te_time ev_later) dst (slot_number s) ->
    open_deadline + clock_epsilon <= slot_deadline s ->
    network_delta + 2 * clock_epsilon + timer_lag + 1 <= phase_gap ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_sender) < te_time ev_later ->
    (exists vote,
      fallback_vote_slot vote = s /\
      fallback_vote_voter vote = sender /\
      valid_fallback_vote sender vote = true /\
      fallback_vote_seen vote
        (mss_fallback_votes
           (get_slot_state s dst_st_before)) = true) \/
    mss_path_vote (get_slot_state s sender_st_before) = PathVoteFast.
  Proof using All.
    intros Hexec Hclock Hreliable Hhonest_sender Hhonest_dst Hwatched
      Htr_sender Hprefix_sender Hstep_sender Hstate_sender Htimer_sender
      Hactive_sender Hdeadline_sender Hquorum_sender Htrace
      Htr_later Hprefix_later Hstep_later Hsuffix_later Hstate_later
      Hin_open Hopened Hopen_upper Hopenings_scheduled
      Hnot_completed Hnot_skipped Hopen_before_deadline Hphase_gap
      Hsender_delivery_before_later.
    assert
      (Hsender_prefix_subtrace :
        forall ev_source,
          In ev_source (pre_sender ++ [ev_sender]) ->
          In ev_source tr).
    {
      intros ev_source Hin_source.
      rewrite Htr_sender.
      apply in_app_iff in Hin_source.
      destruct Hin_source as [Hin_source_pre | Hin_source_event].
      {
        apply in_app_iff.
        left.
        exact Hin_source_pre.
      }
      {
        simpl in Hin_source_event.
        destruct Hin_source_event as [Hsource_eq | Hin_source_nil].
        {
          subst ev_source.
          apply in_app_iff.
          right.
          simpl.
          left.
          reflexivity.
        }
        contradiction.
      }
    }
    destruct
      (mcp_reactive_fallback_timer_vote_source_or_fast
         (full_tr:=tr)
         (net_before:=net_before_sender) (net_after:=net_after_sender)
         (pre:=pre_sender) s dst
         (ev:=ev_sender) (st_before:=sender_st_before)
         Hhonest_sender Hsender_prefix_subtrace Htrace
         Hprefix_sender Hstep_sender Hstate_sender
         Htimer_sender (validators_all dst)
         Hactive_sender Hdeadline_sender Hquorum_sender)
      as [Hsource | Hfast].
    {
      left.
      destruct Hsource as
        (ev_source & vote & packet
          & Hin_source_sender & Hpacket_sent & Hpacket_sender & Hpacket_src
          & Hpacket_dst & Hpacket_body & Hvalid & Hslot & Hvoter
          & Hsent_at & Hsource_local & Hsource_upper).
      assert (Hin_source : In ev_source tr).
      {
        exact (Hsender_prefix_subtrace ev_source Hin_source_sender).
      }
      assert
        (Hsent : @sent_in_trace McpTimedParamsT packet tr).
      {
        exists ev_source.
        split; assumption.
      }
      assert
        (Hpacket_reliable :
          mcp_reliable_packet packet /\
          In (mcp_message_slot (tp_body packet)) watched_slots).
      {
        split.
        {
          unfold mcp_reliable_packet.
          split.
          {
            unfold honest_node in Hhonest_sender |- *.
            exact
              (eq_trans
                 (f_equal node_is_honest Hpacket_sender)
                 Hhonest_sender).
          }
          {
            unfold honest_node in Hhonest_dst |- *.
            exact
              (eq_trans
                 (f_equal node_is_honest Hpacket_dst)
                 Hhonest_dst).
          }
        }
        {
          rewrite Hpacket_body.
          simpl.
          rewrite Hslot.
          exact Hwatched.
        }
      }
      assert
        (Hsource_delivery_before_later :
          reliable_delivery_deadline
            GST network_delta (tp_sent_at packet) < te_time ev_later).
      {
        rewrite Hsent_at.
        eapply Nat.le_lt_trans.
        {
          unfold reliable_delivery_deadline.
          apply Nat.add_le_mono_r.
          apply Nat.max_le_compat_l.
          exact Hsource_upper.
        }
        {
          exact Hsender_delivery_before_later.
        }
      }
      assert (Hin_later : In ev_later tr).
      {
        rewrite Htr_later.
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      assert (Hlater_end : te_time ev_later <= tn_time net).
      {
        eapply event_time_in_initialized_execution_le.
        {
          exact Hexec.
        }
        {
          exact Hin_later.
        }
      }
      assert
        (Hsource_delivery_end :
          reliable_delivery_deadline
            GST network_delta (tp_sent_at packet) <= tn_time net).
      {
        eapply Nat.le_trans.
        {
          exact
            (Nat.lt_le_incl _ _ Hsource_delivery_before_later).
        }
        {
          exact Hlater_end.
        }
      }
      destruct
        (mcp_reactive_reliable_packet_delivery_event
           (GST:=GST)
           (reliable:=
              fun candidate =>
                mcp_reliable_packet candidate /\
                In (mcp_message_slot (tp_body candidate)) watched_slots)
           (tr:=tr) (net:=net) (p:=packet)
           Hexec Hreliable Hsent Hpacket_reliable Hsource_delivery_end)
        as (delivered_packet & deliver_ev & outputs & new_packets
          & Hsame & Hin_delivery & Hdelivery & Hdelivery_upper).
      unfold same_packet_contents in Hsame.
      destruct Hsame as
        [Hsame_sender [Hsame_src
          [Hsame_dst [Hsame_body Hsame_sent_at]]]].
      assert
        (Hdelivery_before_later :
          te_time deliver_ev < te_time ev_later).
      {
        eapply Nat.le_lt_trans.
        {
          exact Hdelivery_upper.
        }
        {
          exact Hsource_delivery_before_later.
        }
      }
      assert
        (Hopen_before_source :
          te_time ev_open_dst < te_time ev_source).
      {
        pose proof
          (mcp_timer_clock_skew
             Hclock (h:=sender) (te_time ev_source) Hhonest_sender)
          as [Hsource_clock_upper _Hsource_clock_lower].
        change
          (local_clock sender (te_time ev_source) <=
            te_time ev_source + clock_epsilon)
          in Hsource_clock_upper.
        lia.
      }
      assert
        (Hsource_before_delivery :
          te_time ev_source < te_time deliver_ev).
      {
        pose proof
          (mcp_liveness_delivery_event_after_packet_sent
             (tr:=tr) (net:=net)
             (p:=delivered_packet) (outputs:=outputs)
             (new_packets:=new_packets) deliver_ev
             Hexec Hin_delivery Hdelivery)
          as Hsent_before_delivery.
        rewrite <- Hsent_at.
        rewrite Hsame_sent_at.
        exact Hsent_before_delivery.
      }
      assert
        (Hhonest_delivered_dst :
          @honest_node Validator node_is_honest
            (tp_dst delivered_packet)).
      {
        rewrite <- Hsame_dst.
        unfold honest_node in Hhonest_dst |- *.
        exact
          (eq_trans
             (f_equal node_is_honest Hpacket_dst)
             Hhonest_dst).
      }
      assert
        (Hstate_delivered_dst :
          tn_state net_before_later (tp_dst delivered_packet) =
            McpHonestState dst_st_before).
      {
        rewrite <- Hsame_dst.
        rewrite Hpacket_dst.
        exact Hstate_later.
      }
      assert
        (Hbody_delivered :
          tp_body delivered_packet = MMsgFallbackVote vote).
      {
        rewrite <- Hsame_body.
        exact Hpacket_body.
      }
      assert
        (Hmember :
          validator_member validators (fallback_vote_voter vote) = true).
      {
        rewrite Hvoter.
        apply validator_member_true_iff.
        apply validators_all.
      }
      assert
        (Hvalid_voter :
          valid_fallback_vote (fallback_vote_voter vote) vote = true).
      {
        rewrite Hvoter.
        exact Hvalid.
      }
      assert
        (Hopened_delivered :
          mcp_event_outputs
            (tp_dst delivered_packet)
            (MOutputOpened (fallback_vote_slot vote)) ev_open_dst).
      {
        rewrite <- Hsame_dst.
        rewrite Hpacket_dst, Hslot.
        exact Hopened.
      }
      assert
        (Hopenings_scheduled_delivered :
          forall opened,
            mcp_slot_opened_by_time
              tr (tn_time net) (tp_dst delivered_packet) opened ->
            mcp_slot_in_schedule slot_at opened).
      {
        rewrite <- Hsame_dst.
        rewrite Hpacket_dst.
        exact Hopenings_scheduled.
      }
      assert
        (Hnot_completed_delivered :
          ~ mcp_slot_completed_by_time
              tr (te_time ev_later) (tp_dst delivered_packet)
              (slot_number (fallback_vote_slot vote))).
      {
        rewrite <- Hsame_dst.
        rewrite Hpacket_dst, Hslot.
        exact Hnot_completed.
      }
      assert
        (Hnot_skipped_delivered :
          ~ mcp_slot_skipped_by_time
              tr (te_time ev_later) (tp_dst delivered_packet)
              (slot_number (fallback_vote_slot vote))).
      {
        rewrite <- Hsame_dst.
        rewrite Hpacket_dst, Hslot.
        exact Hnot_skipped.
      }
      pose proof
        (mcp_liveness_delivered_fallback_vote_seen_in_later_state_from_open_unresolved
           (tr:=tr) (net:=net)
           (p:=delivered_packet) (outputs:=outputs)
           (new_packets:=new_packets)
           deliver_ev ev_open_dst
           (ev_later:=ev_later) (vote:=vote)
           (bound:=te_time ev_later)
           (pre_later:=pre_later) (post_later:=post_later)
           (net_before_later:=net_before_later)
           (net_after_later:=net_after_later)
           (st_later:=dst_st_before)
           Hexec Hhonest_delivered_dst Htr_later Hprefix_later
           Hstep_later Hsuffix_later Hstate_delivered_dst
           Hin_delivery Hdelivery Hbody_delivered Hmember Hvalid_voter
           Hin_open Hopened_delivered
           (Nat.lt_trans _ _ _ Hopen_before_source Hsource_before_delivery)
           Hdelivery_before_later Hopenings_scheduled_delivered
           (Nat.lt_le_incl _ _ Hdelivery_before_later)
           Hnot_completed_delivered Hnot_skipped_delivered)
        as Hseen.
      exists vote.
      repeat split; try assumption.
      {
        rewrite Hslot in Hseen.
        exact Hseen.
      }
    }
    {
      right.
      exact Hfast.
    }
  Qed.

  (**
    An honest signed entry carried by an honest vote cannot be sent before the
    slot deadline on the signer's local clock.  Bounded skew converts that
    executable handler guard into the corresponding global-time inequality.
  *)
  Lemma mcp_reactive_signed_entry_sent_by_signer_deadline
      (timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (t : nat)
      (signed : @SignedEntry Validator Root Sig) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @honest_node Validator node_is_honest
      (signed_entry_voter signed) ->
    mcp_signed_entry_sent_by_signer_by_time tr t s signed ->
    slot_deadline s <= t + clock_epsilon.
  Proof using All.
    intros Hexec Hclock Hhonest_signed Hsent_by_time.
    destruct Hsent_by_time as [vote [Hcarries Hsent]].
    destruct Hcarries as [Hvote_slot [_Hin_signed Hsigned_voter]].
    destruct Hsent as [Hvoter Hsent].
    destruct Hsent as
      [ev [packet [Hev [Htime [Hpacket
        [Hsender_packet [Hsrc [Hbody Hsent_at]]]]]]]].
    assert
      (Hlocal_deadline :
        slot_deadline (vote_message_slot vote) <=
          local_clock (signed_entry_voter signed) (te_time ev)).
    {
      destruct
        (mcp_liveness_honest_sent_vote_packet_source
           (tr:=tr) (net:=net)
           (sender:=signed_entry_voter signed) (vote:=vote)
           ev packet Hexec Hhonest_signed Hev Hpacket Hsrc Hbody)
        as [_Hpacket_sender [_Hvote_voter [_Hsent_at Hdeadline]]].
      exact Hdeadline.
    }
    rewrite Hvote_slot in Hlocal_deadline.
    pose proof
      (mcp_timer_clock_skew
         Hclock (h:=signed_entry_voter signed) (te_time ev)
         Hhonest_signed)
      as [Hclock_upper _Hclock_lower].
    eapply Nat.le_trans.
    {
      exact Hlocal_deadline.
    }
    eapply Nat.le_trans.
    {
      exact Hclock_upper.
    }
    lia.
  Qed.

  (**
    A verifier-accepted fast block has an honest FastQC signer, so certificate
    causality and the preceding handler lemma place its source no earlier than
    the slot deadline, up to the configured clock skew.
  *)
  Lemma mcp_reactive_valid_fast_block_source_after_deadline
      (timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (ev : McpEventT) (packet : @timed_packet McpTimedParamsT)
      (sender : Validator) (s : SlotT) (mb : MetaBlockT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    mcp_fast_block_honest_vote_causality_for_slot tr s ->
    mcp_honest_quorum validators node_is_honest ->
    (exists proposer, In proposer (slot_proposers s)) ->
    (forall phase_slot candidate,
      valid_fast_metablock candidate = true ->
      metablock_slot candidate = phase_slot ->
      mcp_fast_metablock_fast_qc_shape
        validators phase_slot candidate) ->
    In ev tr ->
    In packet (@event_sent_packets McpTimedParamsT ev) ->
    tp_sender packet = sender ->
    tp_body packet = MMsgFastBlock s mb ->
    valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    slot_deadline s <= te_time ev + clock_epsilon.
  Proof using All.
    intros Hexec Hclock Hcausal Hhonest_quorum Hhas_proposer Hshape
      Hev Hpacket Hsender Hbody Hvalid Hslot.
    destruct Hhas_proposer as [proposer Hproposer].
    pose proof (Hshape s mb Hvalid Hslot) as Hfast_shape.
    unfold mcp_fast_metablock_fast_qc_shape in Hfast_shape.
    destruct Hfast_shape as [_Hshape_slot [_Hno_fallback Hfor_proposer]].
    destruct (Hfor_proposer proposer Hproposer)
      as [entry [votes Hqc]].
    destruct
      (mcp_liveness_fast_qc_for_entry_has_honest_signed_entry
         (s:=s) (entry:=entry) (votes:=votes)
         Hhonest_quorum)
      as [signed [Hsigned_in Hsigned_honest]].
    {
      destruct Hqc as [_ [_ [_ [_ Hfast_qc]]]].
      exact Hfast_qc.
    }
    eapply mcp_liveness_fast_block_source_after_deadline_from_causality.
    {
      exact Hcausal.
    }
    {
      exact Hev.
    }
    {
      exact Hpacket.
    }
    {
      exact Hsender.
    }
    {
      exact Hbody.
    }
    {
      exact Hvalid.
    }
    {
      exact Hqc.
    }
    {
      exact Hsigned_in.
    }
    {
      exact Hsigned_honest.
    }
    {
      intros t signed0 Hhonest_signed Hsent.
      eapply mcp_reactive_signed_entry_sent_by_signer_deadline.
      {
        exact Hexec.
      }
      {
        exact Hclock.
      }
      {
        exact Hhonest_signed.
      }
      {
        exact Hsent.
      }
    }
  Qed.

  (**
    Full-trace reliable delivery turns an honest sender's executable fast-path
    broadcast into usable evidence in the receiver's exact later pre-state.

    FastQC causality places the source after the opening cutoff, so this lemma
    needs no prefix-time delivery premise and no replay argument: the concrete
    reliable delivery event is after opening and strictly before [ev_later].
  *)
  Lemma
    mcp_reactive_sender_fast_path_usable_in_receiver_prestate_by_delivery_event
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot
              (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (fast_metablock_shape :
        forall phase_slot mb,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          mcp_fast_metablock_fast_qc_shape
            validators phase_slot mb)
      (GST timer_lag open_deadline : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (sender dst : Validator)
      (ev_sender ev_open_dst ev_later : McpEventT)
      (pre_sender post_sender pre_later post_later : list McpEventT)
      (net_before_sender net_after_sender
       net_before_later net_after_later : McpNetworkT)
      (sender_st_before dst_st_before : McpLocalStateT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    mcp_fast_block_honest_vote_causality_for_slot tr s ->
    mcp_honest_quorum validators node_is_honest ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    (exists proposer, In proposer (slot_proposers s)) ->
    tr = pre_sender ++ ev_sender :: post_sender ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_sender pre_sender ->
    @timed_step McpTimedParamsT
      net_before_sender net_after_sender ev_sender ->
    tn_state net_before_sender sender = McpHonestState sender_st_before ->
    mss_path_vote (get_slot_state s sender_st_before) = PathVoteFast ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT net_after_later net post_later ->
    tn_state net_before_later dst = McpHonestState dst_st_before ->
    In ev_open_dst tr ->
    mcp_event_outputs dst (MOutputOpened s) ev_open_dst ->
    te_time ev_open_dst <= open_deadline ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) dst opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (te_time ev_later) dst (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr (te_time ev_later) dst (slot_number s) ->
    open_deadline + clock_epsilon <= slot_deadline s ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_sender) < te_time ev_later ->
    usable_fast_metablock_state
      valid_fast_metablock s (get_slot_state s dst_st_before).
  Proof using All.
    intros Himplementation.
    intros Hexec Hclock Hreliable Hcausal Hhonest_quorum
      Hhonest_sender Hhonest_dst Hwatched Hhas_proposer
      Htr_sender Hprefix_sender Hstep_sender Hstate_sender Hpath_fast
      Htr_later Hprefix_later Hstep_later Hsuffix_later Hstate_later
      Hin_open Hopened Hopen_upper Hopenings_scheduled
      Hnot_completed Hnot_skipped Hopen_before_deadline
      Hsender_delivery_before_later.
    destruct
      (mcp_liveness_sender_fast_path_prefix_source_packet
         (pre:=pre_sender) (net_before:=net_before_sender)
         (sender:=sender)
         (sender_st_before:=sender_st_before)
         fast_metablock_merge_usable
         slot_at dst s Hhonest_sender Hprefix_sender Hstate_sender
         (validators_all dst) Hpath_fast)
      as (ev_source & mb & packet
        & Hin_source_sender & Hpacket_sent & Hpacket_sender & Hpacket_src
        & Hpacket_dst & Hpacket_body & Hslot & Hvalid & Hsent_at).
    assert (Hin_source : In ev_source tr).
    {
      rewrite Htr_sender.
      apply in_app_iff.
      left.
      exact Hin_source_sender.
    }
    assert (Hsource_upper : te_time ev_source <= te_time ev_sender).
    {
      pose proof
        (@event_time_in_timed_step_star_bounds
           McpTimedParamsT
           (@timed_init_network McpTimedParamsT)
           net_before_sender pre_sender ev_source
           Hprefix_sender Hin_source_sender)
        as [_ Hsource_time].
      pose proof (timed_step_time Hstep_sender) as [Hsender_time _].
      exact
        (Nat.le_trans _ _ (te_time ev_sender)
           Hsource_time (Nat.lt_le_incl _ _ Hsender_time)).
    }
    assert
      (Hsent : @sent_in_trace McpTimedParamsT packet tr).
    {
      exists ev_source.
      split; assumption.
    }
    assert
      (Hpacket_reliable :
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots).
    {
      split.
      {
        unfold mcp_reliable_packet.
        split.
        {
          unfold honest_node in Hhonest_sender |- *.
          exact
            (eq_trans
               (f_equal node_is_honest Hpacket_sender)
               Hhonest_sender).
        }
        {
          unfold honest_node in Hhonest_dst |- *.
          exact
            (eq_trans
               (f_equal node_is_honest Hpacket_dst)
               Hhonest_dst).
        }
      }
      {
        rewrite Hpacket_body.
        simpl.
        exact Hwatched.
      }
    }
    assert
      (Hsource_delivery_before_later :
        reliable_delivery_deadline
          GST network_delta (tp_sent_at packet) < te_time ev_later).
    {
      rewrite Hsent_at.
      eapply Nat.le_lt_trans.
      {
        unfold reliable_delivery_deadline.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_l.
        exact Hsource_upper.
      }
      {
        exact Hsender_delivery_before_later.
      }
    }
    assert (Hin_later : In ev_later tr).
    {
      rewrite Htr_later.
      apply in_app_iff.
      right.
      simpl.
      left.
      reflexivity.
    }
    assert (Hlater_end : te_time ev_later <= tn_time net).
    {
      eapply event_time_in_initialized_execution_le; eauto.
    }
    assert
      (Hsource_delivery_end :
        reliable_delivery_deadline
          GST network_delta (tp_sent_at packet) <= tn_time net).
    {
      eapply Nat.le_trans.
      {
        exact (Nat.lt_le_incl _ _ Hsource_delivery_before_later).
      }
      {
        exact Hlater_end.
      }
    }
    destruct
      (mcp_reactive_reliable_packet_delivery_event
         (GST:=GST)
         (reliable:=
            fun candidate =>
              mcp_reliable_packet candidate /\
              In (mcp_message_slot (tp_body candidate)) watched_slots)
         (tr:=tr) (net:=net) (p:=packet)
         Hexec Hreliable Hsent Hpacket_reliable Hsource_delivery_end)
      as (delivered_packet & deliver_ev & outputs & new_packets
        & Hsame & Hin_delivery & Hdelivery & Hdelivery_upper).
    unfold same_packet_contents in Hsame.
    destruct Hsame as
      [Hsame_sender [Hsame_src
        [Hsame_dst [Hsame_body Hsame_sent_at]]]].
    assert
      (Hdelivery_before_later :
        te_time deliver_ev < te_time ev_later).
    {
      eapply Nat.le_lt_trans.
      {
        exact Hdelivery_upper.
      }
      {
        exact Hsource_delivery_before_later.
      }
    }
    assert
      (Hsource_after_deadline :
        slot_deadline s <= te_time ev_source + clock_epsilon).
    {
      eapply
        (mcp_reactive_valid_fast_block_source_after_deadline
           (timer_lag:=timer_lag) (watched_slots:=watched_slots)
           (tr:=tr) (net:=net)
           (sender:=sender) (s:=s) (mb:=mb)
           ev_source packet);
        eauto.
    }
    assert
      (Hsource_before_delivery :
        te_time ev_source < te_time deliver_ev).
    {
      pose proof
        (mcp_liveness_delivery_event_after_packet_sent
           (tr:=tr) (net:=net)
           (p:=delivered_packet) (outputs:=outputs)
           (new_packets:=new_packets) deliver_ev
           Hexec Hin_delivery Hdelivery)
        as Hsent_before_delivery.
      assert
        (Heq_sent :
          te_time ev_source = tp_sent_at delivered_packet).
      {
        transitivity (tp_sent_at packet).
        {
          symmetry.
          exact Hsent_at.
        }
        {
          exact Hsame_sent_at.
        }
      }
      rewrite Heq_sent.
      exact Hsent_before_delivery.
    }
    assert
      (Hopen_before_delivery :
        te_time ev_open_dst < te_time deliver_ev).
    {
      lia.
    }
    assert (Hdelivered_dst : tp_dst delivered_packet = dst).
    {
      transitivity (tp_dst packet).
      {
        symmetry.
        exact Hsame_dst.
      }
      {
        exact Hpacket_dst.
      }
    }
    assert
      (Hdelivered_body :
        tp_body delivered_packet = MMsgFastBlock s mb).
    {
      transitivity (tp_body packet).
      {
        symmetry.
        exact Hsame_body.
      }
      {
        exact Hpacket_body.
      }
    }
    assert
      (Hhonest_delivered_dst :
        @honest_node Validator node_is_honest
          (tp_dst delivered_packet)).
    {
      rewrite Hdelivered_dst.
      exact Hhonest_dst.
    }
    assert
      (Hstate_delivered_dst :
        tn_state net_before_later (tp_dst delivered_packet) =
          McpHonestState dst_st_before).
    {
      rewrite Hdelivered_dst.
      exact Hstate_later.
    }
    assert
      (Hbody_delivered :
        tp_body delivered_packet = MMsgFastBlock s mb).
    {
      exact Hdelivered_body.
    }
    assert
      (Hopened_delivered :
        mcp_event_outputs
          (tp_dst delivered_packet) (MOutputOpened s) ev_open_dst).
    {
      rewrite Hdelivered_dst.
      exact Hopened.
    }
    assert
      (Hopenings_scheduled_delivered :
        forall opened,
          mcp_slot_opened_by_time
            tr (tn_time net) (tp_dst delivered_packet) opened ->
          mcp_slot_in_schedule slot_at opened).
    {
      rewrite Hdelivered_dst.
      exact Hopenings_scheduled.
    }
    assert
      (Hnot_completed_delivered :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_later) (tp_dst delivered_packet)
            (slot_number s)).
    {
      rewrite Hdelivered_dst.
      exact Hnot_completed.
    }
    assert
      (Hnot_skipped_delivered :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_later) (tp_dst delivered_packet)
            (slot_number s)).
    {
      rewrite Hdelivered_dst.
      exact Hnot_skipped.
    }
    eapply
      (mcp_liveness_delivered_fast_block_usable_in_later_state_from_open_unresolved
         fast_metablock_merge_usable
         (tr:=tr) (net:=net)
         (p:=delivered_packet) (outputs:=outputs)
         (new_packets:=new_packets)
         deliver_ev ev_open_dst (ev_later:=ev_later)
         (s:=s) (mb:=mb) (bound:=te_time ev_later)
         (pre_later:=pre_later) (post_later:=post_later)
         (net_before_later:=net_before_later)
         (net_after_later:=net_after_later)
         (st_later:=dst_st_before));
      eauto.
    exact (Nat.lt_le_incl _ _ Hdelivery_before_later).
  Qed.

  (**
    Replaying a valid buffered fast block through the ordinary handler creates
    usable fast evidence, which remains usable for the rest of the execution.
  *)
  Lemma mcp_reactive_replayed_fast_block_usable_persists_to_network
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot
              (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (original_src : Validator)
      (s : SlotT) (mb : MetaBlockT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev tr ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p =
      MMsgBufferedReplay original_src (BufferedFastBlock s mb) ->
    valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    exists st_before : McpLocalStateT,
      active_participating s st_before = true ->
      exists st_final,
        tn_state net (tp_dst p) = McpHonestState st_final /\
        usable_fast_metablock_state
          valid_fast_metablock s (get_slot_state s st_final).
  Proof using All.
    intros Hexec Hhonest_dst Hin Hdeliver Hbody Hvalid Hslot.
    destruct
      (mcp_reactive_honest_replay_delivery_runs_original_handler_with_tags
         (tr:=tr) (net:=net) (p:=p)
         (outputs:=outputs) (new_packets:=new_packets)
         (original_src:=original_src)
         (buffered:=BufferedFastBlock s mb) ev
         Hexec Hhonest_dst Hin Hdeliver Hbody)
      as (pre & post & net_before & net_after
        & st_before & st_after & sent & next_id & next_id'
        & _Htr & _Hprefix & _Hstep & Hsuffix
        & _Hstate_before & Hstate_after & Hhandler & _Htag).
    exists st_before.
    intros Hactive.
    assert
      (Husable_after :
        usable_fast_metablock_state
          valid_fast_metablock s (get_slot_state s st_after)).
    {
      unfold usable_fast_metablock_state, usable_fast_metablock_evidence.
      eapply mcp_liveness_honest_net_handler_fast_block_merge_usable.
      {
        exact fast_metablock_merge_usable.
      }
      {
        exact Hhandler.
      }
      {
        exact Hvalid.
      }
      {
        exact Hslot.
      }
      {
        exact Hactive.
      }
    }
    eapply
      (mcp_liveness_timed_step_star_preserves_usable_fast_state
         fast_metablock_merge_usable).
    {
      exact Hhonest_dst.
    }
    {
      exact Hsuffix.
    }
    {
      exists st_after.
      split; assumption.
    }
  Qed.

  (**
    A valid fast block delivered after opening is immediately merged into the
    active slot and remains usable through the rest of the trace.
  *)
  Lemma mcp_reactive_fast_block_delivered_after_open_usable
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot
              (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open : McpEventT)
      (s : SlotT) (mb : MetaBlockT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgFastBlock s mb ->
    valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    In ev_open tr ->
    mcp_event_outputs (tp_dst p) (MOutputOpened s) ev_open ->
    te_time ev_open < te_time ev_delivery ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) (tp_dst p) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (tn_time net) (tp_dst p) (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr (tn_time net) (tp_dst p) (slot_number s) ->
    exists st_final,
      tn_state net (tp_dst p) = McpHonestState st_final /\
      usable_fast_metablock_state
        valid_fast_metablock s (get_slot_state s st_final).
  Proof using All.
    intros Hexec Hhonest_dst Hin_delivery Hdelivery Hbody Hvalid Hslot
      Hin_open Hopened Hopen_before_delivery Hopenings_scheduled
      Hnot_completed Hnot_skipped.
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p)
         (outputs:=outputs) (new_packets:=new_packets) ev_delivery
         Hexec Hhonest_dst Hin_delivery Hdelivery)
      as (pre & post & net_before & net_after
        & st_before & st_after & sent & next_id & next_id'
        & Htr & Hprefix & Hstep & Hsuffix
        & Hstate_before & Hstate_after & Hhandler & _Htag).
    destruct p as
      [packet_id packet_sender packet_src packet_dst packet_body
        packet_sent_at].
    cbn in *.
    subst packet_body.
    assert
      (Hdelivery_time_le : te_time ev_delivery <= tn_time net).
    {
      eapply event_time_in_initialized_execution_le; eauto.
    }
    assert
      (Hnot_completed_delivery :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_delivery) packet_dst (slot_number s)).
    {
      eapply mcp_slot_not_completed_by_later_time; eauto.
    }
    assert
      (Hnot_skipped_delivery :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_delivery) packet_dst (slot_number s)).
    {
      eapply mcp_slot_not_skipped_by_later_time; eauto.
    }
    assert
      (Hactive :
        active_participating s st_before = true).
    {
      eapply
        (mcp_reactive_later_state_active_from_open
           (tr:=tr) (net:=net) (dst:=packet_dst)
           (ev_later:=ev_delivery)
           (pre_later:=pre) (post_later:=post)
           (net_before_later:=net_before)
           (net_after_later:=net_after)
           (st_before:=st_before) s ev_open);
        eauto.
    }
    assert
      (Husable_after :
        usable_fast_metablock_state
          valid_fast_metablock s (get_slot_state s st_after)).
    {
      unfold usable_fast_metablock_state, usable_fast_metablock_evidence.
      eapply mcp_liveness_honest_net_handler_fast_block_merge_usable.
      {
        exact fast_metablock_merge_usable.
      }
      {
        exact Hhandler.
      }
      {
        exact Hvalid.
      }
      {
        exact Hslot.
      }
      {
        exact Hactive.
      }
    }
    eapply
      (mcp_liveness_timed_step_star_preserves_usable_fast_state
         fast_metablock_merge_usable).
    {
      exact Hhonest_dst.
    }
    {
      exact Hsuffix.
    }
    {
      exists st_after.
      split; assumption.
    }
  Qed.

  (**
    A valid fast block delivered before opening is either consumed immediately,
    superseded by completion during opening, or replayed after opening and
    merged into usable fast evidence.
  *)
  Lemma mcp_reactive_fast_block_before_open_usable_or_completed
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot
              (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (GST : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open : McpEventT)
      (s : SlotT) (mb : MetaBlockT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In s watched_slots ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgFastBlock s mb ->
    valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    In ev_open tr ->
    te_time ev_delivery < te_time ev_open ->
    mcp_open_slot_input_event (tp_dst p) s ev_open ->
    mcp_event_outputs (tp_dst p) (MOutputOpened s) ev_open ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) (tp_dst p) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (tn_time net) (tp_dst p) (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr (tn_time net) (tp_dst p) (slot_number s) ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open) <= tn_time net ->
    mcp_event_outputs
      (tp_dst p) (MOutputCompleted (slot_number s)) ev_open \/
    exists st_final,
      tn_state net (tp_dst p) = McpHonestState st_final /\
      usable_fast_metablock_state
        valid_fast_metablock s (get_slot_state s st_final).
  Proof using All.
    intros Himplementation.
    intros Hexec Hreliable Hhonest_dst Hwatched
      Hin_delivery Hdelivery Hbody Hvalid Hslot
      Hin_open Hdelivery_before_open Hopen_input Hopened
      Hopenings_scheduled Hnot_completed Hnot_skipped Hreplay_deadline.
    destruct
      (mcp_reactive_delivery_before_open_active_completed_or_replayed
         (tr:=tr) (net:=net) (p:=p)
         (outputs:=outputs) (new_packets:=new_packets)
         ev_delivery ev_open (BufferedFastBlock s mb)
         Hexec (Himplementation _) Hhonest_dst Hin_delivery Hdelivery Hbody
         (conj Hvalid Hslot) Hin_open Hdelivery_before_open
         Hopen_input Hopened)
      as
        [(receiver_st_before & receiver_st_after & received_sent
          & pre_delivery & post_delivery
          & net_before_delivery & net_after_delivery
          & Htr_delivery & Hprefix_delivery & Hstep_delivery
          & Hstate_before & Hstate_after & Hsuffix
          & Hactive & Hhandler)
        | [Hcompleted
          | (replay_packet & Hreplay_sent & _Hreplay_in_open
             & Hreplay_sender & Hreplay_src & Hreplay_dst
             & Hreplay_body & Hreplay_sent_at)]].
    {
      right.
      assert
        (Husable_after :
          usable_fast_metablock_state
            valid_fast_metablock s
            (get_slot_state s receiver_st_after)).
      {
        unfold usable_fast_metablock_state, usable_fast_metablock_evidence.
        eapply mcp_liveness_honest_net_handler_fast_block_merge_usable.
        {
          exact fast_metablock_merge_usable.
        }
        {
          exact Hhandler.
        }
        {
          exact Hvalid.
        }
        {
          exact Hslot.
        }
        {
          exact Hactive.
        }
      }
      eapply
        (mcp_liveness_timed_step_star_preserves_usable_fast_state
           fast_metablock_merge_usable).
      {
        exact Hhonest_dst.
      }
      {
        exact Hsuffix.
      }
      {
        exists receiver_st_after.
        split; assumption.
      }
    }
    {
      left.
      exact Hcompleted.
    }
    {
      right.
      assert
        (Hreplay_reliable :
          mcp_reliable_packet replay_packet /\
          In (mcp_message_slot (tp_body replay_packet)) watched_slots).
      {
        split.
        {
          unfold mcp_reliable_packet.
          split.
          {
            unfold honest_node in Hhonest_dst |- *.
            pose proof
              (f_equal node_is_honest Hreplay_sender) as Hsender_honest.
            rewrite Hhonest_dst in Hsender_honest.
            exact Hsender_honest.
          }
          {
            unfold honest_node in Hhonest_dst |- *.
            pose proof
              (f_equal node_is_honest Hreplay_dst) as Hdst_honest.
            rewrite Hhonest_dst in Hdst_honest.
            exact Hdst_honest.
          }
        }
        {
          rewrite Hreplay_body.
          simpl.
          exact Hwatched.
        }
      }
      assert
        (Hreplay_deadline' :
          reliable_delivery_deadline
            GST network_delta (tp_sent_at replay_packet) <= tn_time net).
      {
        rewrite Hreplay_sent_at.
        exact Hreplay_deadline.
      }
      destruct
        (mcp_reactive_reliable_packet_delivery_event
           (GST:=GST)
           (reliable:=
              fun packet =>
                mcp_reliable_packet packet /\
                In (mcp_message_slot (tp_body packet)) watched_slots)
           (tr:=tr) (net:=net) (p:=replay_packet)
           Hexec Hreliable Hreplay_sent Hreplay_reliable Hreplay_deadline')
        as [delivered_replay [ev_replay [replay_outputs [replay_packets
          [Hsame [Hin_replay [Hdeliver_replay _Hreplay_time]]]]]]].
      unfold same_packet_contents in Hsame.
      destruct Hsame as
        [_Hsame_sender [_Hsame_src
          [Hsame_dst [Hsame_body Hsame_sent_at]]]].
      assert
        (Hdelivered_replay_body :
          tp_body delivered_replay =
            MMsgBufferedReplay (tp_src p) (BufferedFastBlock s mb)).
      {
        rewrite <- Hsame_body.
        exact Hreplay_body.
      }
      assert
        (Hdelivered_replay_dst :
          tp_dst delivered_replay = tp_dst p).
      {
        rewrite <- Hsame_dst.
        exact Hreplay_dst.
      }
      assert
        (Hhonest_replay_dst :
          @honest_node Validator node_is_honest
            (tp_dst delivered_replay)).
      {
        rewrite Hdelivered_replay_dst.
        exact Hhonest_dst.
      }
      assert (Hopen_before_replay : te_time ev_open < te_time ev_replay).
      {
        pose proof
          (mcp_liveness_delivery_event_after_packet_sent
             ev_replay Hexec Hin_replay Hdeliver_replay)
          as Hsent_before_delivery.
        assert
          (Hdelivered_sent_at :
            tp_sent_at delivered_replay = te_time ev_open).
        {
          transitivity (tp_sent_at replay_packet).
          {
            symmetry.
            exact Hsame_sent_at.
          }
          {
            exact Hreplay_sent_at.
          }
        }
        rewrite <- Hdelivered_sent_at.
        exact Hsent_before_delivery.
      }
      destruct
        (mcp_reactive_honest_replay_delivery_runs_original_handler_with_tags
           (tr:=tr) (net:=net) (p:=delivered_replay)
           (outputs:=replay_outputs) (new_packets:=replay_packets)
           (original_src:=tp_src p) (buffered:=BufferedFastBlock s mb)
           ev_replay Hexec Hhonest_replay_dst Hin_replay Hdeliver_replay
           Hdelivered_replay_body)
        as (pre_replay & post_replay
          & net_before_replay & net_after_replay
          & replay_st_before & replay_st_after & replay_sent
          & replay_next_id & replay_next_id'
          & Htr_replay & Hprefix_replay & Hstep_replay & Hsuffix_replay
          & Hstate_before_replay & Hstate_after_replay
          & Hhandler_replay & _Htag_replay).
      assert
        (Hreplay_time_le : te_time ev_replay <= tn_time net).
      {
        eapply event_time_in_initialized_execution_le; eauto.
      }
      assert
        (Hnot_completed_replay :
          ~ mcp_slot_completed_by_time
              tr (te_time ev_replay) (tp_dst delivered_replay)
              (slot_number s)).
      {
        rewrite Hdelivered_replay_dst.
        eapply mcp_slot_not_completed_by_later_time; eauto.
      }
      assert
        (Hnot_skipped_replay :
          ~ mcp_slot_skipped_by_time
              tr (te_time ev_replay) (tp_dst delivered_replay)
              (slot_number s)).
      {
        rewrite Hdelivered_replay_dst.
        eapply mcp_slot_not_skipped_by_later_time; eauto.
      }
      assert
        (Hactive_replay :
          active_participating s replay_st_before = true).
      {
        eapply
          (mcp_reactive_later_state_active_from_open
             (tr:=tr) (net:=net)
             (dst:=tp_dst delivered_replay)
             (ev_later:=ev_replay)
             (pre_later:=pre_replay) (post_later:=post_replay)
             (net_before_later:=net_before_replay)
             (net_after_later:=net_after_replay)
             (st_before:=replay_st_before) s ev_open).
        {
          exact Hhonest_replay_dst.
        }
        {
          exact Hin_open.
        }
        {
          rewrite Hdelivered_replay_dst.
          exact Hopened.
        }
        {
          exact Htr_replay.
        }
        {
          exact Hprefix_replay.
        }
        {
          exact Hstep_replay.
        }
        {
          exact Hsuffix_replay.
        }
        {
          exact Hstate_before_replay.
        }
        {
          exact Hopen_before_replay.
        }
        {
          intros opened_slot Hopened_by_time.
          rewrite Hdelivered_replay_dst in Hopened_by_time.
          exact (Hopenings_scheduled opened_slot Hopened_by_time).
        }
        {
          exact Hnot_completed_replay.
        }
        {
          exact Hnot_skipped_replay.
        }
      }
      assert
        (Husable_replay :
          usable_fast_metablock_state
            valid_fast_metablock s
            (get_slot_state s replay_st_after)).
      {
        unfold usable_fast_metablock_state, usable_fast_metablock_evidence.
        eapply mcp_liveness_honest_net_handler_fast_block_merge_usable.
        {
          exact fast_metablock_merge_usable.
        }
        {
          exact Hhandler_replay.
        }
        {
          exact Hvalid.
        }
        {
          exact Hslot.
        }
        {
          exact Hactive_replay.
        }
      }
      eapply
        (mcp_liveness_timed_step_star_preserves_usable_fast_state
           fast_metablock_merge_usable).
      {
        exact Hhonest_dst.
      }
      {
        exact Hsuffix_replay.
      }
      {
        exists replay_st_after.
        split.
        {
          rewrite <- Hdelivered_replay_dst.
          exact Hstate_after_replay.
        }
        {
          exact Husable_replay.
        }
      }
    }
  Qed.

  (**
    Order-independent fast-block observation.  A valid fast block may arrive
    before opening and be replayed, or arrive after opening and be processed
    directly.  If the slot remains unresolved, either route leaves usable fast
    evidence in the receiver's final local state.
  *)
  Lemma mcp_reactive_fast_block_delivered_usable_if_slot_unresolved
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot
              (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (GST : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open : McpEventT)
      (s : SlotT) (mb : MetaBlockT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest (tp_dst p) ->
    In s watched_slots ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgFastBlock s mb ->
    valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    In ev_open tr ->
    mcp_open_slot_input_event (tp_dst p) s ev_open ->
    mcp_event_outputs (tp_dst p) (MOutputOpened s) ev_open ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) (tp_dst p) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (tn_time net) (tp_dst p) (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr (tn_time net) (tp_dst p) (slot_number s) ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open) <= tn_time net ->
    exists st_final,
      tn_state net (tp_dst p) = McpHonestState st_final /\
      usable_fast_metablock_state
        valid_fast_metablock s (get_slot_state s st_final).
  Proof using All.
    intros Himplementation.
    intros Hexec Hreliable Hhonest_dst Hwatched
      Hin_delivery Hdelivery Hbody Hvalid Hslot
      Hin_open Hopen_input Hopened Hopenings_scheduled
      Hnot_completed Hnot_skipped Hreplay_deadline.
    destruct
      (Nat.lt_trichotomy (te_time ev_delivery) (te_time ev_open))
      as [Hdelivery_before | [Hsame_time | Hopen_before]].
    {
      destruct
        (mcp_reactive_fast_block_before_open_usable_or_completed
           fast_metablock_merge_usable
           (GST:=GST) watched_slots
           (tr:=tr) (net:=net) (p:=p)
           (outputs:=outputs) (new_packets:=new_packets)
           ev_delivery ev_open (s:=s) (mb:=mb)
           Himplementation Hexec Hreliable Hhonest_dst Hwatched
           Hin_delivery Hdelivery Hbody Hvalid Hslot
           Hin_open Hdelivery_before Hopen_input Hopened
           Hopenings_scheduled Hnot_completed Hnot_skipped Hreplay_deadline)
        as [Hcompleted_open | Husable].
      {
        exfalso.
        apply Hnot_completed.
        exists ev_open.
        repeat split; try assumption.
        eapply event_time_in_initialized_execution_le; eauto.
      }
      {
        exact Husable.
      }
    }
    {
      exfalso.
      eapply
        (mcp_reactive_delivery_open_times_differ
           (tr:=tr) (net:=net) (p:=p)
           (outputs:=outputs) (new_packets:=new_packets)
           ev_delivery ev_open (tp_dst p) s);
        eauto.
    }
    {
      eapply
        (mcp_reactive_fast_block_delivered_after_open_usable
           fast_metablock_merge_usable
           (tr:=tr) (net:=net) (p:=p)
           (outputs:=outputs) (new_packets:=new_packets)
           ev_delivery ev_open (s:=s) (mb:=mb));
        eauto.
    }
  Qed.

  (**
    A traced honest fast-block packet whose reliable-delivery deadline precedes
    a later event is reflected as usable evidence in that receiver's exact
    pre-state.  This is the fast-path counterpart of
    [mcp_reactive_fallback_packet_seen_in_prestate].
  *)
  Lemma mcp_reactive_fast_packet_usable_in_prestate
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot
              (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (GST : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (sender dst : Validator) (mb : MetaBlockT)
      (ev_source ev_open ev_later : McpEventT)
      (p : @timed_packet McpTimedParamsT)
      (pre post : list McpEventT)
      (net_before net_after : McpNetworkT)
      (st_before : McpLocalStateT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    tr = pre ++ ev_later :: post ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT) net_before pre ->
    @timed_step McpTimedParamsT net_before net_after ev_later ->
    @timed_step_star McpTimedParamsT net_after net post ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    In ev_source pre ->
    In p (@event_sent_packets McpTimedParamsT ev_source) ->
    tp_sender p = sender ->
    tp_src p = sender ->
    tp_dst p = dst ->
    tp_body p = MMsgFastBlock s mb ->
    tp_sent_at p = te_time ev_source ->
    metablock_slot mb = s ->
    valid_fast_metablock mb = true ->
    In ev_open pre ->
    mcp_open_slot_input_event dst s ev_open ->
    mcp_event_outputs dst (MOutputOpened s) ev_open ->
    (forall opened,
      mcp_slot_opened_by_time
        pre (tn_time net_before) dst opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        pre (tn_time net_before) dst (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        pre (tn_time net_before) dst (slot_number s) ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_source) <= tn_time net_before ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open) <= tn_time net_before ->
    tn_state net_before dst = McpHonestState st_before ->
    usable_fast_metablock_state
      valid_fast_metablock s (get_slot_state s st_before).
  Proof using All.
    intros Himplementation.
    intros Htr Hprefix Hstep Hsuffix Hreliable
      Hhonest_sender Hhonest_dst Hwatched
      Hin_source Hp_in Hsender Hsrc Hpacket_dst Hbody Hsent_at
      Hslot Hvalid Hin_open Hopen_input Hopened
      Hopenings_scheduled Hnot_completed Hnot_skipped
      Hpacket_deadline Hreplay_deadline Hstate_before.
    assert
      (Hreliable_prefix :
        @same_contents_reliable_delivery_across_gst McpTimedParamsT
          GST network_delta
          (fun packet =>
            mcp_reliable_packet packet /\
            In (mcp_message_slot (tp_body packet)) watched_slots)
          pre (tn_time net_before)).
    {
      eapply mcp_reactive_same_contents_reliable_delivery_prefix; eauto.
    }
    assert (Hsent : @sent_in_trace McpTimedParamsT p pre).
    {
      unfold sent_in_trace.
      exists ev_source.
      split; assumption.
    }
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
          unfold honest_node in Hhonest_sender |- *.
          exact
            (eq_trans
               (f_equal node_is_honest Hsender)
               Hhonest_sender).
        }
        {
          unfold honest_node in Hhonest_dst |- *.
          exact
            (eq_trans
               (f_equal node_is_honest Hpacket_dst)
               Hhonest_dst).
        }
      }
      {
        rewrite Hbody.
        simpl.
        exact Hwatched.
      }
    }
    assert
      (Hpacket_deadline' :
        reliable_delivery_deadline
          GST network_delta (tp_sent_at p) <= tn_time net_before).
    {
      rewrite Hsent_at.
      exact Hpacket_deadline.
    }
    destruct
      (mcp_reactive_reliable_packet_delivery_event
         (GST:=GST)
         (reliable:=
            fun packet =>
              mcp_reliable_packet packet /\
              In (mcp_message_slot (tp_body packet)) watched_slots)
         (tr:=pre) (net:=net_before) (p:=p)
         Hprefix Hreliable_prefix Hsent Hpacket_reliable Hpacket_deadline')
      as (delivered_packet & deliver_ev & outputs & new_packets
        & Hsame & Hin_deliver & Hdeliver & _Hdeliver_time).
    unfold same_packet_contents in Hsame.
    destruct Hsame as
      [_Hsame_sender [_Hsame_src
        [Hsame_dst [Hsame_body _Hsame_sent_at]]]].
    assert (Hdelivered_dst : tp_dst delivered_packet = dst).
    {
      rewrite <- Hsame_dst.
      exact Hpacket_dst.
    }
    assert
      (Hdelivered_body :
        tp_body delivered_packet = MMsgFastBlock s mb).
    {
      rewrite <- Hsame_body.
      exact Hbody.
    }
    assert
      (Hhonest_delivered_dst :
        @honest_node Validator node_is_honest (tp_dst delivered_packet)).
    {
      rewrite Hdelivered_dst.
      exact Hhonest_dst.
    }
    pose proof
      (mcp_reactive_fast_block_delivered_usable_if_slot_unresolved
         fast_metablock_merge_usable
         (GST:=GST) watched_slots
         (tr:=pre) (net:=net_before) (p:=delivered_packet)
         (outputs:=outputs) (new_packets:=new_packets)
         deliver_ev ev_open (s:=s) (mb:=mb)
         ltac:(eapply mcp_reactive_recovery_implementation_prefix;
           [exact Himplementation|econstructor; eassumption])
         Hprefix Hreliable_prefix Hhonest_delivered_dst Hwatched
         Hin_deliver Hdeliver Hdelivered_body Hvalid Hslot Hin_open)
      as Husable.
    assert
      (Hopen_input_delivered :
        mcp_open_slot_input_event
          (tp_dst delivered_packet) s ev_open).
    {
      rewrite Hdelivered_dst.
      exact Hopen_input.
    }
    assert
      (Hopened_delivered :
        mcp_event_outputs
          (tp_dst delivered_packet) (MOutputOpened s) ev_open).
    {
      rewrite Hdelivered_dst.
      exact Hopened.
    }
    specialize (Husable Hopen_input_delivered Hopened_delivered).
    assert
      (Hopenings_scheduled_delivered :
        forall opened_slot,
          mcp_slot_opened_by_time
            pre (tn_time net_before) (tp_dst delivered_packet) opened_slot ->
          mcp_slot_in_schedule slot_at opened_slot).
    {
      rewrite Hdelivered_dst.
      exact Hopenings_scheduled.
    }
    assert
      (Hnot_completed_delivered :
        ~ mcp_slot_completed_by_time
            pre (tn_time net_before) (tp_dst delivered_packet)
            (slot_number s)).
    {
      rewrite Hdelivered_dst.
      exact Hnot_completed.
    }
    assert
      (Hnot_skipped_delivered :
        ~ mcp_slot_skipped_by_time
            pre (tn_time net_before) (tp_dst delivered_packet)
            (slot_number s)).
    {
      rewrite Hdelivered_dst.
      exact Hnot_skipped.
    }
    destruct
      (Husable Hopenings_scheduled_delivered
         Hnot_completed_delivered Hnot_skipped_delivered Hreplay_deadline)
      as [st_seen [Hstate_seen Husable_fast]].
    rewrite Hdelivered_dst in Hstate_seen.
    rewrite Hstate_before in Hstate_seen.
    inversion Hstate_seen; subst st_seen.
    exact Husable_fast.
  Qed.

  (**
    An honest sender in [PathVoteFast] has previously broadcast valid fast
    evidence to every validator.  Reliable delivery therefore makes that
    evidence usable in an honest receiver's exact later pre-state.  The proof
    derives the source packet from the sender's executable history; it assumes
    neither a fast-block send nor receiver evidence as a progress premise.
  *)
  Lemma mcp_reactive_sender_fast_path_usable_in_receiver_prestate
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot
              (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (GST : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (sender dst : Validator)
      (ev_sender ev_open_dst ev_later : McpEventT)
      (pre_sender post_sender pre_later post_later : list McpEventT)
      (net_before_sender net_after_sender
       net_before_later net_after_later : McpNetworkT)
      (sender_st_before dst_st_before : McpLocalStateT) :
    (forall recovery_slot,
      mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    tr = pre_sender ++ ev_sender :: post_sender ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_sender pre_sender ->
    @timed_step McpTimedParamsT
      net_before_sender net_after_sender ev_sender ->
    tn_state net_before_sender sender = McpHonestState sender_st_before ->
    mss_path_vote (get_slot_state s sender_st_before) = PathVoteFast ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT net_after_later net post_later ->
    tn_state net_before_later dst = McpHonestState dst_st_before ->
    In ev_open_dst pre_later ->
    mcp_open_slot_input_event dst s ev_open_dst ->
    mcp_event_outputs dst (MOutputOpened s) ev_open_dst ->
    (forall opened,
      mcp_slot_opened_by_time
        pre_later (tn_time net_before_later) dst opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        pre_later (tn_time net_before_later) dst (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        pre_later (tn_time net_before_later) dst (slot_number s) ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_sender) <= tn_time net_before_later ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open_dst) <= tn_time net_before_later ->
    usable_fast_metablock_state
      valid_fast_metablock s (get_slot_state s dst_st_before).
  Proof using All.
    intros Himplementation.
    intros Hexec Hreliable Hhonest_sender Hhonest_dst Hwatched
      Htr_sender Hprefix_sender Hstep_sender Hstate_sender Hpath_fast
      Htr_later Hprefix_later Hstep_later Hsuffix_later Hstate_later
      Hin_open Hopen_input Hopened Hopenings_scheduled
      Hnot_completed Hnot_skipped Hsender_deadline Hopen_deadline.
    destruct
      (mcp_liveness_sender_fast_path_prefix_source_packet
         (pre:=pre_sender) (net_before:=net_before_sender)
         (sender:=sender)
         (sender_st_before:=sender_st_before)
         fast_metablock_merge_usable
         slot_at dst s Hhonest_sender Hprefix_sender Hstate_sender
         (validators_all dst) Hpath_fast)
      as (ev_source & mb & p
        & Hin_source_sender & Hp_in & Hsender & Hsrc & Hpacket_dst
        & Hbody & Hslot & Hvalid & Hsent_at).
    assert (Hin_source_full : In ev_source tr).
    {
      rewrite Htr_sender.
      apply in_app_iff.
      left.
      exact Hin_source_sender.
    }
    assert (Hsource_upper : te_time ev_source <= te_time ev_sender).
    {
      pose proof
        (@event_time_in_timed_step_star_bounds
           McpTimedParamsT
           (@timed_init_network McpTimedParamsT)
           net_before_sender pre_sender ev_source
           Hprefix_sender Hin_source_sender)
        as [_ Hsource_time].
      pose proof (timed_step_time Hstep_sender) as [Hsender_time _].
      exact
        (Nat.le_trans _ _
           (te_time ev_sender)
           Hsource_time (Nat.lt_le_incl _ _ Hsender_time)).
    }
    assert
      (Hsource_deadline :
        reliable_delivery_deadline
          GST network_delta (te_time ev_source) <= tn_time net_before_later).
    {
      eapply Nat.le_trans.
      {
        unfold reliable_delivery_deadline.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_l.
        exact Hsource_upper.
      }
      {
        exact Hsender_deadline.
      }
    }
    assert (Hsource_before_later : te_time ev_source < te_time ev_later).
    {
      pose proof (timed_step_time Hstep_later) as [Hlater_time _].
      unfold reliable_delivery_deadline in Hsource_deadline.
      pose proof
        (Nat.le_max_r GST (te_time ev_source))
        as Hsource_before_deadline.
      lia.
    }
    assert (Hin_source_later : In ev_source pre_later).
    {
      eapply mcp_liveness_event_strictly_before_split_in_prefix.
      {
        exact Htr_later.
      }
      {
        exact Hstep_later.
      }
      {
        exact Hsuffix_later.
      }
      {
        exact Hin_source_full.
      }
      {
        exact Hsource_before_later.
      }
    }
    eapply
      (mcp_reactive_fast_packet_usable_in_prestate
         fast_metablock_merge_usable
         (GST:=GST) watched_slots
         (tr:=tr) (net:=net)
         (s:=s) (sender:=sender) (dst:=dst) (mb:=mb)
         ev_source ev_open_dst (ev_later:=ev_later) p
         (pre:=pre_later) (post:=post_later)
         (net_before:=net_before_later)
         (net_after:=net_after_later)
         (st_before:=dst_st_before));
      eauto.
  Qed.

  (**
    By the receiver's MVBA-phase pre-state, every honest sender contributes a
    visible fallback vote when the receiver has no usable fast evidence.

    The sender handler offers exactly two executable outcomes: a fallback vote,
    or an earlier fast-path broadcast.  Reliable delivery makes the latter
    usable at the receiver, contradicting the receiver's no-fast branch after
    preservation through its vote and fallback substeps.  Thus the result
    assumes no vote-production or fast-evidence progress fact.
  *)
  Lemma mcp_reactive_fallback_vote_seen_after_receiver_steps
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot
              (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (fast_metablock_mvba_valid :
        forall mb,
          valid_fast_metablock mb = true ->
          valid_mvba_input mb = true)
      (fast_metablock_shape :
        forall phase_slot mb,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          mcp_fast_metablock_fast_qc_shape
            validators phase_slot mb)
      (GST timer_lag open_deadline : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (sender dst : Validator)
      (ev_sender ev_open_dst ev_later : McpEventT)
      (pre_sender post_sender pre_later post_later : list McpEventT)
      (net_before_sender net_after_sender
       net_before_later net_after_later : McpNetworkT)
      (sender_st_before dst_st_before : McpLocalStateT)
      (slot_state_after_vote slot_state_after_fallback :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent_vote sent_fallback : list (Validator * McpMessageT)) :
    (forall recovery_slot,
      mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    mcp_fast_block_honest_vote_causality_for_slot tr s ->
    mcp_honest_quorum validators node_is_honest ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    (exists proposer, In proposer (slot_proposers s)) ->
    tr = pre_sender ++ ev_sender :: post_sender ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_sender pre_sender ->
    @timed_step McpTimedParamsT
      net_before_sender net_after_sender ev_sender ->
    tn_state net_before_sender sender = McpHonestState sender_st_before ->
    @event_timer McpTimedParamsT sender (MTimerFallback s) ev_sender ->
    active_participating s sender_st_before = true ->
    slot_deadline s + phase_gap <=
      local_clock sender (te_time ev_sender) ->
    vote_quorum_reached
      validators
      (mss_votes (get_slot_state s sender_st_before)) = true ->
    mcp_honest_fallback_packets_verify tr ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT net_after_later net post_later ->
    tn_state net_before_later dst = McpHonestState dst_st_before ->
    In ev_open_dst tr ->
    mcp_event_outputs dst (MOutputOpened s) ev_open_dst ->
    te_time ev_open_dst <= open_deadline ->
    (forall opened,
      mcp_slot_opened_by_time
        tr (tn_time net) dst opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (te_time ev_later) dst (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr (te_time ev_later) dst (slot_number s) ->
    open_deadline + clock_epsilon <= slot_deadline s ->
    network_delta + 2 * clock_epsilon + timer_lag + 1 <= phase_gap ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_sender) < te_time ev_later ->
    slot_vote_phase_step validators decrypt_share sign_entry
      dst (local_clock dst (te_time ev_later)) s
      (get_slot_state s dst_st_before) =
      (slot_state_after_vote, sent_vote) ->
    slot_fallback_phase_step
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      sign_fallback_entry sign_fallback_slot
      dst (local_clock dst (te_time ev_later)) s
      slot_state_after_vote =
      (slot_state_after_fallback, sent_fallback) ->
    no_usable_fast_metablock
      valid_fast_metablock valid_mvba_input
      s (mss_evidence slot_state_after_fallback) ->
    exists vote,
      fallback_vote_slot vote = s /\
      fallback_vote_voter vote = sender /\
      valid_fallback_vote sender vote = true /\
      fallback_vote_seen vote
        (mss_fallback_votes slot_state_after_fallback) = true.
  Proof using All.
    intros Himplementation.
    intros Hexec Hclock Hreliable Hcausal Hhonest_quorum
      Hhonest_sender Hhonest_dst Hwatched Hhas_proposer
      Htr_sender Hprefix_sender Hstep_sender Hstate_sender Htimer_sender
      Hactive_sender Hdeadline_sender Hquorum_sender Htrace
      Htr_later Hprefix_later Hstep_later Hsuffix_later Hstate_later
      Hin_open Hopened Hopen_upper Hopenings_scheduled
      Hnot_completed Hnot_skipped Hopen_before_deadline Hphase_gap
      Hsender_delivery_before_later
      Hvote_step Hfallback_step Hno_usable.
    destruct
      (mcp_reactive_fallback_vote_seen_or_sender_fast_by_delivery_event
         (GST:=GST) (timer_lag:=timer_lag)
         (open_deadline:=open_deadline) (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) s (sender:=sender) (dst:=dst)
         (ev_sender:=ev_sender) ev_open_dst (ev_later:=ev_later)
         (pre_sender:=pre_sender) post_sender
         (pre_later:=pre_later) (post_later:=post_later)
         (net_before_sender:=net_before_sender)
         (net_after_sender:=net_after_sender)
         (net_before_later:=net_before_later)
         (net_after_later:=net_after_later)
         (sender_st_before:=sender_st_before)
         (dst_st_before:=dst_st_before)
         Hexec Hclock Hreliable Hhonest_sender Hhonest_dst Hwatched
         Htr_sender Hprefix_sender Hstep_sender Hstate_sender Htimer_sender
         Hactive_sender Hdeadline_sender Hquorum_sender Htrace
         Htr_later Hprefix_later Hstep_later Hsuffix_later Hstate_later
         Hin_open Hopened Hopen_upper Hopenings_scheduled
         Hnot_completed Hnot_skipped Hopen_before_deadline Hphase_gap
         Hsender_delivery_before_later)
      as [Hseen | Hpath_fast].
    {
      destruct Hseen as (vote & Hslot & Hvoter & Hvalid & Hseen).
      exists vote.
      repeat split; try assumption.
      eapply mcp_liveness_slot_fallback_phase_step_preserves_fallback_vote_seen.
      {
        exact Hfallback_step.
      }
      eapply mcp_liveness_slot_vote_phase_step_preserves_fallback_vote_seen.
      {
        exact Hvote_step.
      }
      exact Hseen.
    }
    {
      exfalso.
      eapply
        mcp_liveness_slot_vote_fallback_steps_no_usable_contradicts_pre_usable.
      {
        exact fast_metablock_mvba_valid.
      }
      {
        exact Hvote_step.
      }
      {
        exact Hfallback_step.
      }
      {
        exact Hno_usable.
      }
      eapply
        (mcp_reactive_sender_fast_path_usable_in_receiver_prestate_by_delivery_event
           fast_metablock_merge_usable fast_metablock_shape
           (GST:=GST) (timer_lag:=timer_lag)
           (open_deadline:=open_deadline) (watched_slots:=watched_slots)
           (tr:=tr) (net:=net) (sender:=sender) (dst:=dst)
           (ev_sender:=ev_sender) ev_open_dst (ev_later:=ev_later)
           (pre_sender:=pre_sender) post_sender
           (pre_later:=pre_later) (post_later:=post_later)
           (net_before_sender:=net_before_sender)
           (net_after_sender:=net_after_sender)
           (net_before_later:=net_before_later)
           (net_after_later:=net_after_later)
           (sender_st_before:=sender_st_before)
           (dst_st_before:=dst_st_before));
        eauto.
    }
  Qed.

  (**
    The executable MVBA timer emits a valid proposal once its post-vote state
    contains either usable fast evidence or a visible valid fallback quorum.

    The three non-execution premises are module or validator-set contracts:
    honest validators form a quorum, accepted fast meta-blocks are externally
    valid MVBA inputs, and the fallback aggregation helper returns an
    externally valid value from a fallback quorum.  The statement assumes no
    proposal, vote, certificate, or finalization event.
  *)
  Lemma
    mcp_reactive_mvba_timer_step_proposes_from_fast_or_visible_fallback
      (honest_quorum : mcp_honest_quorum validators node_is_honest)
      (fast_metablock_mvba_valid :
        forall mb,
          valid_fast_metablock mb = true ->
          valid_mvba_input mb = true)
      (fallback_aggregation_complete :
        forall phase_slot votes,
          @mcp_contains_fallback_quorum_for_slot
            Validator Root Sig validators valid_fallback_vote
            phase_slot votes ->
          exists mb,
            try_fallback_metablock phase_slot votes = Some mb /\
            metablock_for_slot phase_slot mb = true /\
            valid_mvba_input mb = true)
      (tr : list McpEventT)
      (v : Validator) (s : SlotT) (ev : McpEventT)
      (net_before_timer net_after_timer : McpNetworkT)
      (st_before : McpLocalStateT) :
    @honest_node Validator node_is_honest v ->
    In ev tr ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    @timed_step McpTimedParamsT net_before_timer net_after_timer ev ->
    tn_state net_before_timer v = McpHonestState st_before ->
    exists slot_state_after_vote sent_vote
      slot_state_after_fallback sent_fallback,
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        v (local_clock v (te_time ev)) s
        (get_slot_state s st_before) =
        (slot_state_after_vote, sent_vote) /\
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        v (local_clock v (te_time ev)) s slot_state_after_vote =
        (slot_state_after_fallback, sent_fallback) /\
      (@active_participating
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert _
         s st_before = true ->
       slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
       mss_mvba_invoked slot_state_after_fallback = false ->
       ((exists mb,
          fast_metablock_from_evidence
            s (mss_evidence slot_state_after_fallback) = Some mb /\
          valid_fast_metablock mb = true) \/
        (no_usable_fast_metablock
           valid_fast_metablock valid_mvba_input
           s (mss_evidence slot_state_after_fallback) /\
         (forall u,
           In u validators ->
           node_is_honest u = true ->
           exists expected,
             fallback_vote_slot expected = s /\
             fallback_vote_voter expected = u /\
             fallback_vote_seen expected
               (mss_fallback_votes slot_state_after_fallback) = true) /\
         fallback_votes_valid
           valid_fallback_vote
           (mss_fallback_votes slot_state_after_fallback))) ->
       exists mb,
         mcp_mvba_proposed_by_time tr (te_time ev) v s mb /\
         valid_mvba_input mb = true /\
         metablock_slot mb = s).
  Proof.
    intros Hhonest Hev_in Htimer Hstep_timer Hstate_timer.
    destruct
      (mcp_honest_timer_step_event_runs_honest_handler
         (net_before:=net_before_timer) (net_after:=net_after_timer)
         (v:=v) (MTimerMvba s) (ev:=ev) (st_before:=st_before)
         Hhonest Hstep_timer Hstate_timer Htimer)
      as [outputs [st_after [sent [timer_commands [new_packets
        [Hkind Hhandler]]]]]].
    remember
      (@slot_vote_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators decrypt_share sign_entry
         v (local_clock v (te_time ev)) s
         (get_slot_state s st_before))
      as vote_step eqn:Hvote_step.
    destruct vote_step as [slot_state_after_vote sent_vote].
    symmetry in Hvote_step.
    remember
      (@slot_fallback_phase_step
         Validator Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry sign_fallback_slot
         v (local_clock v (te_time ev)) s slot_state_after_vote)
      as fallback_step eqn:Hfallback_step.
    destruct fallback_step as [slot_state_after_fallback sent_fallback].
    symmetry in Hfallback_step.
    exists slot_state_after_vote, sent_vote.
    exists slot_state_after_fallback, sent_fallback.
    split.
    {
      reflexivity.
    }
    split.
    {
      exact Hfallback_step.
    }
    intros Hactive Hdeadline Hnot_invoked Hbranch.
    unfold honest_timer_handler in Hhandler.
    unfold slot_phase_timer_step in Hhandler.
    unfold slot_phase_step in Hhandler.
    rewrite Hactive in Hhandler.
    replace
      (slot_vote_phase_step
         validators decrypt_share sign_entry
         v (local_clock v (te_time ev)) s
         (get_slot_state s st_before))
      with (slot_state_after_vote, sent_vote) in Hhandler
      by (symmetry; exact Hvote_step).
    replace
      (slot_fallback_phase_step
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry sign_fallback_slot
         v (local_clock v (te_time ev)) s slot_state_after_vote)
      with (slot_state_after_fallback, sent_fallback) in Hhandler
      by (symmetry; exact Hfallback_step).
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig _
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock
         (local_clock v (te_time ev)) s slot_state_after_fallback)
      as [slot_state_after_mvba outs_mvba] eqn:Hmvba_step in Hhandler.
    assert (Houtputs : outputs = outs_mvba).
    {
      pose proof
        (f_equal
           (fun mvba_result =>
              let '(slot_state3, mvba_outputs) := mvba_result in
              (mvba_outputs,
               put_slot_state s slot_state3 st_before,
               sent_vote ++ sent_fallback))
           Hmvba_step)
        as Hphase_result.
      simpl in Hphase_result.
      pose proof
        (f_equal
           (fun handler_result =>
              let '(outs, st', sent') := handler_result in
              (outs, st', sent',
               ([] : list (timer_command McpTimerT))))
           Hphase_result)
        as Hhandler_result.
      simpl in Hhandler_result.
      assert
        (Hhandler_concrete :
          (outs_mvba,
           put_slot_state s slot_state_after_mvba st_before,
           sent_vote ++ sent_fallback,
           ([] : list (timer_command McpTimerT))) =
          (outputs, st_after, sent, timer_commands)).
      {
        exact (eq_trans (eq_sym Hhandler_result) Hhandler).
      }
      pose proof
        (f_equal
           (fun result =>
              let '(outs, _, _, _) := result in outs)
           Hhandler_concrete)
        as Hfirst.
      simpl in Hfirst.
      symmetry.
      exact Hfirst.
    }
    destruct Hbranch as
      [[mb [Hfast Hvalid_fast]]
      | [Hno_fast [Hseen Hvalid_votes]]].
    {
      destruct
        (@mcp_liveness_slot_mvba_phase_step_outputs_fast_mvba
           Validator Payload Root Chunk MerkleProof Share Sig _
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock fast_metablock_mvba_valid
           (local_clock v (te_time ev)) s
           slot_state_after_fallback slot_state_after_mvba outs_mvba mb
           Hmvba_step
           Hdeadline Hnot_invoked Hfast Hvalid_fast)
        as [Hvalid_mvba [Hin_output _]].
      assert (Hslot : metablock_slot mb = s).
      {
        unfold fast_metablock_from_evidence in Hfast.
        destruct
          (fast_evidence_for_proposers
             s (slot_proposers s)
             (mss_evidence slot_state_after_fallback))
          as [fast_evidence |] eqn:Hfast_evidence;
          inversion Hfast; subst; clear Hfast.
        reflexivity.
      }
      assert
        (Houtput :
          mcp_event_outputs v (MOutputMvbaPropose s mb) ev).
      {
        unfold mcp_event_outputs.
        destruct ev as [ev_time ev_kind].
        simpl in Hkind |- *.
        rewrite Hkind.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          rewrite Houtputs.
          exact Hin_output.
        }
      }
      exists mb.
      split.
      {
        exists ev.
        split.
        {
          exact Hev_in.
        }
        split.
        {
          reflexivity.
        }
        {
          exact Houtput.
        }
      }
      split.
      {
        exact Hvalid_mvba.
      }
      {
        exact Hslot.
      }
    }
    {
      assert
        (Hquorum :
          @mcp_contains_fallback_quorum_for_slot
            Validator Root Sig validators valid_fallback_vote
            s (mss_fallback_votes slot_state_after_fallback)).
      {
        refine
          (@mcp_liveness_contains_fallback_quorum_from_honest_seen_valid
             Validator Root Sig _ validators validators_nodup
             node_is_honest valid_fallback_vote s
             (mss_fallback_votes slot_state_after_fallback)
             honest_quorum Hseen _).
        {
          intros u vote Hin_u Hhonest_u Hin_vote _ Hvoter.
          rewrite <- Hvoter.
          exact (Hvalid_votes vote Hin_vote).
        }
      }
      destruct
        (@mcp_liveness_slot_mvba_phase_step_outputs_fallback_mvba
           Validator Payload Root Chunk MerkleProof Share Sig _
           validators phase_gap valid_fast_metablock valid_fallback_vote
           valid_mvba_input try_fallback_metablock
           fallback_aggregation_complete
           (local_clock v (te_time ev)) s
           slot_state_after_fallback slot_state_after_mvba outs_mvba
           Hmvba_step
           Hdeadline Hnot_invoked Hno_fast Hquorum)
        as [mb [Htry [Hslot_bool [Hvalid [Hin_output _]]]]].
      assert (Hslot : metablock_slot mb = s).
      {
        unfold metablock_for_slot in Hslot_bool.
        apply decidable.bool_decide_eq_true_1 in Hslot_bool.
        exact Hslot_bool.
      }
      assert
        (Houtput :
          mcp_event_outputs v (MOutputMvbaPropose s mb) ev).
      {
        unfold mcp_event_outputs.
        destruct ev as [ev_time ev_kind].
        simpl in Hkind |- *.
        rewrite Hkind.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          rewrite Houtputs.
          exact Hin_output.
        }
      }
      exists mb.
      split.
      {
        exists ev.
        split.
        {
          exact Hev_in.
        }
        split.
        {
          reflexivity.
        }
        {
          exact Houtput.
        }
      }
      split.
      {
        exact Hvalid.
      }
      {
        exact Hslot.
      }
    }
  Qed.

  (**
    Actual slot openings and generic timer fairness provide the one-shot
    fallback/MVBA timer pipeline needed by recovery.

    The conclusion retains the concrete timer events.  More importantly, every
    honest sender's fallback timer occurs early enough that a packet emitted by
    that event is due strictly before [dst]'s MVBA timer.  This is derived from
    clock skew and phase spacing; it is not an assumption about votes or
    fallback progress.
  *)
  Lemma mcp_reactive_open_timers_separate_fallback_delivery_from_mvba
      (GST timer_lag open_deadline : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (dst : Validator) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    GST <= slot_deadline s ->
    open_deadline + clock_epsilon <= slot_deadline s ->
    network_delta + 2 * clock_epsilon + timer_lag + 1 <= phase_gap ->
    (forall v,
      In v validators ->
      @honest_node Validator node_is_honest v ->
      exists ev_open,
        In ev_open tr /\
        mcp_open_slot_input_event v s ev_open /\
        mcp_event_outputs v (MOutputOpened s) ev_open /\
        te_time ev_open <= open_deadline) ->
    Nat.max
        open_deadline
        (mcp_timer_deadline
           network_delta phase_gap clock_epsilon (MTimerMvba s) +
         clock_epsilon) +
      timer_lag <= tn_time net ->
    exists ev_open_dst ev_mvba,
      In ev_open_dst tr /\
      mcp_open_slot_input_event dst s ev_open_dst /\
      mcp_event_outputs dst (MOutputOpened s) ev_open_dst /\
      te_time ev_open_dst <= open_deadline /\
      In ev_mvba tr /\
      @event_timer McpTimedParamsT dst (MTimerMvba s) ev_mvba /\
      te_time ev_open_dst <= te_time ev_mvba /\
      mcp_timer_deadline
        network_delta phase_gap clock_epsilon (MTimerMvba s) <=
        local_clock dst (te_time ev_mvba) /\
      te_time ev_mvba <=
        Nat.max
          (te_time ev_open_dst)
          (mcp_timer_deadline
             network_delta phase_gap clock_epsilon (MTimerMvba s) +
           clock_epsilon) +
        timer_lag /\
      forall sender,
        In sender validators ->
        @honest_node Validator node_is_honest sender ->
        exists ev_open_sender ev_fallback,
          In ev_open_sender tr /\
          mcp_open_slot_input_event sender s ev_open_sender /\
          mcp_event_outputs sender (MOutputOpened s) ev_open_sender /\
          te_time ev_open_sender <= open_deadline /\
          In ev_fallback tr /\
          @event_timer
            McpTimedParamsT sender (MTimerFallback s) ev_fallback /\
          te_time ev_open_sender <= te_time ev_fallback /\
          mcp_timer_deadline
            network_delta phase_gap clock_epsilon (MTimerFallback s) <=
            local_clock sender (te_time ev_fallback) /\
          te_time ev_fallback <=
            Nat.max
              (te_time ev_open_sender)
              (mcp_timer_deadline
                 network_delta phase_gap clock_epsilon (MTimerFallback s) +
               clock_epsilon) +
            timer_lag /\
          reliable_delivery_deadline
            GST network_delta (te_time ev_fallback) < te_time ev_mvba.
  Proof.
    intros Hexec Hclock Hhonest_dst Hwatched Hgst
      Hopen_before_deadline Hphase_gap Hopened_all Htrace_end.
    destruct
      (Hopened_all dst (validators_all dst) Hhonest_dst)
      as [ev_open_dst
        [Hin_open_dst [Hinput_dst [Hopened_dst Hopen_dst_upper]]]].
    assert
      (Hmvba_horizon :
        Nat.max
            (te_time ev_open_dst)
            (mcp_timer_deadline
               network_delta phase_gap clock_epsilon (MTimerMvba s) +
             clock_epsilon) +
          timer_lag <= tn_time net).
    {
      eapply Nat.le_trans.
      {
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_r.
        exact Hopen_dst_upper.
      }
      {
        exact Htrace_end.
      }
    }
    destruct
      (mcp_reactive_open_phase_timer_fires
         (timer_lag:=timer_lag) (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=dst)
         (tm:=MTimerMvba s) ev_open_dst
         Hexec Hclock Hhonest_dst Hwatched Hin_open_dst Hinput_dst
         Hopened_dst ltac:(unfold mcp_slot_phase_timer_for; tauto)
         Hmvba_horizon)
      as [ev_mvba
        [Hin_mvba [Htimer_mvba [Hopen_before_mvba
          [Hmvba_local Hmvba_upper]]]]].
    exists ev_open_dst, ev_mvba.
    repeat split; try assumption.
    intros sender Hsender_in Hhonest_sender.
    destruct
      (Hopened_all sender Hsender_in Hhonest_sender)
      as [ev_open_sender
        [Hin_open_sender
          [Hinput_sender [Hopened_sender Hopen_sender_upper]]]].
    assert
      (Hfallback_horizon :
        Nat.max
            (te_time ev_open_sender)
            (mcp_timer_deadline
               network_delta phase_gap clock_epsilon (MTimerFallback s) +
             clock_epsilon) +
          timer_lag <= tn_time net).
    {
      assert
        (Hfallback_due_le_mvba_due :
          mcp_timer_deadline
              network_delta phase_gap clock_epsilon (MTimerFallback s) +
            clock_epsilon <=
          mcp_timer_deadline
              network_delta phase_gap clock_epsilon (MTimerMvba s) +
            clock_epsilon).
      {
        cbn [mcp_timer_deadline].
        lia.
      }
      eapply Nat.le_trans.
      {
        apply Nat.add_le_mono_r.
        apply Nat.max_lub.
        {
          eapply Nat.le_trans.
          {
            exact Hopen_sender_upper.
          }
          {
            apply Nat.le_max_l.
          }
        }
        {
          eapply Nat.le_trans.
          {
            exact Hfallback_due_le_mvba_due.
          }
          {
            apply Nat.le_max_r.
          }
        }
      }
      {
        exact Htrace_end.
      }
    }
    destruct
      (mcp_reactive_open_phase_timer_fires
         (timer_lag:=timer_lag) (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=sender)
         (tm:=MTimerFallback s) ev_open_sender
         Hexec Hclock Hhonest_sender Hwatched Hin_open_sender Hinput_sender
         Hopened_sender ltac:(unfold mcp_slot_phase_timer_for; tauto)
         Hfallback_horizon)
      as [ev_fallback
        [Hin_fallback [Htimer_fallback [Hopen_before_fallback
          [Hfallback_local Hfallback_upper]]]]].
    exists ev_open_sender, ev_fallback.
    repeat split; try assumption.
    assert
      (Hmvba_global :
        slot_deadline s + 2 * phase_gap <= te_time ev_mvba).
    {
      pose proof
        (mcp_timer_clock_skew
           Hclock (h:=dst) (te_time ev_mvba) Hhonest_dst)
        as [Hclock_upper _Hclock_lower].
      change
        (local_clock dst (te_time ev_mvba) <=
          te_time ev_mvba + clock_epsilon)
        in Hclock_upper.
      cbn [mcp_timer_deadline] in Hmvba_local.
      lia.
    }
    assert
      (Hfallback_global_upper :
        te_time ev_fallback <=
          slot_deadline s + phase_gap +
            2 * clock_epsilon + timer_lag).
    {
      eapply Nat.le_trans.
      {
        exact Hfallback_upper.
      }
      cbn [mcp_timer_deadline].
      apply Nat.add_le_mono_r.
      apply Nat.max_lub; lia.
    }
    unfold reliable_delivery_deadline.
    assert
      (Hmax_upper :
        Nat.max GST (te_time ev_fallback) <=
          slot_deadline s + phase_gap +
            2 * clock_epsilon + timer_lag).
    {
      apply Nat.max_lub; lia.
    }
    lia.
  Qed.

  (**
    An unresolved slot opened by every honest validator reaches a concrete,
    externally valid MVBA proposal at [dst].

    Openings, timer firings, first-round votes, fallback votes, packet
    deliveries, and the final proposal are all obtained from executable
    events.  The premises that are not execution facts are validator-set,
    verifier/aggregation, clock, and reliable-network contracts.  The
    unresolved premises describe the branch in which progress still has to be
    proved; if a slot has already completed, the composed proof uses that
    completion directly.
  *)
  Lemma mcp_reactive_opened_slot_proposes_valid_mvba_by_cutoff
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot
              (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (fast_metablock_mvba_valid :
        forall mb,
          valid_fast_metablock mb = true ->
          valid_mvba_input mb = true)
      (fast_metablock_shape :
        forall phase_slot mb,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          mcp_fast_metablock_fast_qc_shape
            validators phase_slot mb)
      (fallback_aggregation_complete :
        forall phase_slot votes,
          @mcp_contains_fallback_quorum_for_slot
            Validator Root Sig validators valid_fallback_vote
            phase_slot votes ->
          exists mb,
            try_fallback_metablock phase_slot votes = Some mb /\
            metablock_for_slot phase_slot mb = true /\
            valid_mvba_input mb = true)
      (GST timer_lag open_deadline progress_cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (dst : Validator) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    mcp_fast_block_honest_vote_causality_for_slot tr s ->
    mcp_honest_quorum validators node_is_honest ->
    @honest_node Validator node_is_honest dst ->
    In s watched_slots ->
    (exists proposer, In proposer (slot_proposers s)) ->
    GST <= slot_deadline s ->
    open_deadline + clock_epsilon <= slot_deadline s ->
    network_delta + 2 * clock_epsilon + timer_lag + 1 <= phase_gap ->
    (forall v,
      In v validators ->
      @honest_node Validator node_is_honest v ->
      exists ev_open,
        In ev_open tr /\
        mcp_open_slot_input_event v s ev_open /\
        mcp_event_outputs v (MOutputOpened s) ev_open /\
        te_time ev_open <= open_deadline) ->
    (forall v opened,
      @honest_node Validator node_is_honest v ->
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_completed_by_time
          tr progress_cutoff v (slot_number s)) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_skipped_by_time
          tr progress_cutoff v (slot_number s)) ->
    (forall v phase_slot slot_state,
      @honest_node Validator node_is_honest v ->
      valid_vote_message v
        (vote_message_for decrypt_share sign_entry
           v phase_slot slot_state) = true) ->
    mcp_honest_fallback_packets_verify tr ->
    Nat.max
        open_deadline
        (mcp_timer_deadline
           network_delta phase_gap clock_epsilon (MTimerMvba s) +
         clock_epsilon) +
      timer_lag <= progress_cutoff ->
    progress_cutoff <= tn_time net ->
    mcp_mvba_valid_proposal_by_time tr progress_cutoff dst s.
  Proof using All.
    intros Himplementation.
    intros Hexec Hclock Hreliable Hcausal Hhonest_quorum Hhonest_dst
      Hwatched Hhas_proposer Hgst Hopen_before_deadline Hphase_gap
      Hopened_all Hopenings_scheduled Hnot_completed Hnot_skipped
      Hvalid_vote Htrace Htimer_cutoff Hcutoff_end.
    assert
      (Htimer_end :
        Nat.max
            open_deadline
            (mcp_timer_deadline
               network_delta phase_gap clock_epsilon (MTimerMvba s) +
             clock_epsilon) +
          timer_lag <= tn_time net).
    {
      lia.
    }
    destruct
      (mcp_reactive_open_timers_separate_fallback_delivery_from_mvba
         (GST:=GST) (timer_lag:=timer_lag)
         (open_deadline:=open_deadline) (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) s (dst:=dst)
         Hexec Hclock Hhonest_dst Hwatched Hgst Hopen_before_deadline
         Hphase_gap Hopened_all Htimer_end)
      as (ev_open_dst & ev_mvba
        & Hin_open_dst & Hinput_dst & Hopened_dst & Hopen_dst_upper
        & Hin_mvba & Htimer_mvba & Hopen_dst_le_mvba
        & Hmvba_local & Hmvba_upper & Hfallback_timers).
    destruct
      (mcp_liveness_honest_timer_event_split_with_state
         (tr:=tr) (net:=net) (v:=dst) (MTimerMvba s) ev_mvba
         Hexec Hhonest_dst Hin_mvba Htimer_mvba)
      as (pre_mvba & post_mvba & net_before_mvba & net_after_mvba
        & st_before_mvba & outputs_mvba & st_after_mvba & sent_mvba
        & timer_commands_mvba & new_packets_mvba
        & Htr_mvba & Hprefix_mvba & Hstep_mvba & Hsuffix_mvba
        & Hstate_mvba & _Hkind_mvba & _Hhandler_mvba).
    assert (Hmvba_le_cutoff : te_time ev_mvba <= progress_cutoff).
    {
      eapply Nat.le_trans.
      {
        exact Hmvba_upper.
      }
      eapply Nat.le_trans.
      {
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_r.
        exact Hopen_dst_upper.
      }
      exact Htimer_cutoff.
    }
    assert (Hopen_dst_before_mvba : te_time ev_open_dst < te_time ev_mvba).
    {
      assert (Htimes_differ : te_time ev_mvba <> te_time ev_open_dst).
      {
        eapply
          (mcp_reactive_timer_open_times_differ
             (tr:=tr) (net:=net)
             ev_mvba ev_open_dst dst s (MTimerMvba s));
          eauto.
      }
      lia.
    }
    assert
      (Hnot_completed_mvba :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_mvba) dst (slot_number s)).
    {
      eapply mcp_slot_not_completed_by_later_time.
      {
        exact Hmvba_le_cutoff.
      }
      {
        exact (Hnot_completed dst Hhonest_dst).
      }
    }
    assert
      (Hnot_skipped_mvba :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_mvba) dst (slot_number s)).
    {
      eapply mcp_slot_not_skipped_by_later_time.
      {
        exact Hmvba_le_cutoff.
      }
      {
        exact (Hnot_skipped dst Hhonest_dst).
      }
    }
    assert (Hactive_dst : active_participating s st_before_mvba = true).
    {
      eapply
        (mcp_reactive_later_state_active_from_open
           (tr:=tr) (net:=net) (dst:=dst)
           (ev_later:=ev_mvba)
           (pre_later:=pre_mvba) (post_later:=post_mvba)
           (net_before_later:=net_before_mvba)
           (net_after_later:=net_after_mvba)
           (st_before:=st_before_mvba) s ev_open_dst);
        eauto.
    }
    destruct
      (mcp_reactive_mvba_timer_step_proposes_from_fast_or_visible_fallback
         Hhonest_quorum fast_metablock_mvba_valid
         fallback_aggregation_complete
         tr (v:=dst) s (ev:=ev_mvba)
         (net_before_timer:=net_before_mvba)
         (net_after_timer:=net_after_mvba)
         (st_before:=st_before_mvba)
         Hhonest_dst Hin_mvba Htimer_mvba Hstep_mvba Hstate_mvba)
      as (slot_state_after_vote & sent_vote
        & slot_state_after_fallback & sent_fallback
        & Hvote_step & Hfallback_step & Hpropose).
    assert
      (Hpackage :
        forall mb,
          mcp_mvba_proposed_by_time tr (te_time ev_mvba) dst s mb ->
          valid_mvba_input mb = true ->
          metablock_slot mb = s ->
          mcp_mvba_valid_proposal_by_time tr progress_cutoff dst s).
    {
      intros mb Hproposed Hvalid Hslot.
      exists mb.
      split.
      {
        destruct Hproposed as [ev [Hin_ev [Hev_upper Houtput]]].
        exists ev.
        repeat split; try assumption.
        lia.
      }
      split; assumption.
    }
    assert
      (Hmvba_phase :
        slot_deadline s + 2 * phase_gap <=
        local_clock dst (te_time ev_mvba)).
    {
      cbn [mcp_timer_deadline] in Hmvba_local.
      lia.
    }
    destruct (mss_mvba_invoked slot_state_after_fallback)
      eqn:Hinvoked.
    {
      destruct
        (mcp_liveness_mvba_timer_intermediate_invoked_proposed_by_time
           (tr:=tr) net (v:=dst) s (ev_mvba_timer:=ev_mvba)
           (pre_timer:=pre_mvba) post_mvba
           (net_before_timer:=net_before_mvba)
           (net_after_timer:=net_after_mvba)
           (st_before:=st_before_mvba)
           (slot_state_after_vote:=slot_state_after_vote)
           (slot_state_after_fallback:=slot_state_after_fallback)
           (sent_vote:=sent_vote) (sent_fallback:=sent_fallback)
           Hhonest_dst Htr_mvba Hprefix_mvba Hstep_mvba Hstate_mvba
           Hvote_step Hfallback_step Hinvoked)
        as [mb [Hslot [Hvalid Hproposed]]].
      eapply Hpackage; eauto.
    }
    destruct
      (mcp_liveness_fast_metablock_or_no_usable
         valid_fast_metablock valid_mvba_input
         s (mss_evidence slot_state_after_fallback))
      as [Hfast | Hno_fast].
    {
      destruct
        (Hpropose Hactive_dst Hmvba_phase eq_refl (or_introl Hfast))
        as [mb [Hproposed [Hvalid Hslot]]].
      eapply Hpackage; eauto.
    }
    assert
      (Hseen :
        forall sender,
          In sender validators ->
          node_is_honest sender = true ->
          exists expected,
            fallback_vote_slot expected = s /\
            fallback_vote_voter expected = sender /\
            fallback_vote_seen expected
              (mss_fallback_votes slot_state_after_fallback) = true).
    {
      intros sender Hsender_in Hhonest_sender_bool.
      assert
        (Hhonest_sender :
          @honest_node Validator node_is_honest sender).
      {
        exact Hhonest_sender_bool.
      }
      destruct
        (Hfallback_timers sender Hsender_in Hhonest_sender)
        as (ev_open_sender & ev_fallback
          & Hin_open_sender & Hinput_sender & Hopened_sender
          & Hopen_sender_upper & Hin_fallback & Htimer_fallback
          & Hopen_sender_le_fallback & Hfallback_local
          & Hfallback_upper & Hfallback_delivery_before_mvba).
      destruct
        (mcp_liveness_honest_timer_event_split_with_state
           (tr:=tr) (net:=net) (v:=sender)
           (MTimerFallback s) ev_fallback
           Hexec Hhonest_sender Hin_fallback Htimer_fallback)
        as (pre_fallback & post_fallback
          & net_before_fallback & net_after_fallback
          & st_before_fallback & outputs_fallback & st_after_fallback
          & sent_fallback_event & timer_commands_fallback
          & new_packets_fallback
          & Htr_fallback & Hprefix_fallback & Hstep_fallback
          & Hsuffix_fallback & Hstate_fallback
          & _Hkind_fallback & _Hhandler_fallback).
      assert
        (Hfallback_le_cutoff :
          te_time ev_fallback <= progress_cutoff).
      {
        eapply Nat.le_trans.
        {
          exact Hfallback_upper.
        }
        eapply Nat.le_trans.
        {
          apply Nat.add_le_mono_r.
          apply Nat.max_lub.
          {
            eapply Nat.le_trans.
            {
              exact Hopen_sender_upper.
            }
            {
              apply Nat.le_max_l.
            }
          }
          {
            assert
              (Hfallback_due_le_mvba_due :
                mcp_timer_deadline
                    network_delta phase_gap clock_epsilon
                    (MTimerFallback s) +
                  clock_epsilon <=
                mcp_timer_deadline
                    network_delta phase_gap clock_epsilon (MTimerMvba s) +
                  clock_epsilon).
            {
              cbn [mcp_timer_deadline].
              lia.
            }
            eapply Nat.le_trans.
            {
              exact Hfallback_due_le_mvba_due.
            }
            {
              apply Nat.le_max_r.
            }
          }
        }
        exact Htimer_cutoff.
      }
      assert
        (Hopen_sender_before_fallback :
          te_time ev_open_sender < te_time ev_fallback).
      {
        assert
          (Htimes_differ :
            te_time ev_fallback <> te_time ev_open_sender).
        {
          eapply
            (mcp_reactive_timer_open_times_differ
               (tr:=tr) (net:=net)
               ev_fallback ev_open_sender sender s (MTimerFallback s));
            eauto.
        }
        lia.
      }
      assert
        (Hnot_completed_fallback :
          ~ mcp_slot_completed_by_time
              tr (te_time ev_fallback) sender (slot_number s)).
      {
        eapply mcp_slot_not_completed_by_later_time.
        {
          exact Hfallback_le_cutoff.
        }
        {
          exact (Hnot_completed sender Hhonest_sender).
        }
      }
      assert
        (Hnot_skipped_fallback :
          ~ mcp_slot_skipped_by_time
              tr (te_time ev_fallback) sender (slot_number s)).
      {
        eapply mcp_slot_not_skipped_by_later_time.
        {
          exact Hfallback_le_cutoff.
        }
        {
          exact (Hnot_skipped sender Hhonest_sender).
        }
      }
      assert
        (Hactive_sender :
          active_participating s st_before_fallback = true).
      {
        eapply
          (mcp_reactive_later_state_active_from_open
             (tr:=tr) (net:=net) (dst:=sender)
             (ev_later:=ev_fallback)
             (pre_later:=pre_fallback) (post_later:=post_fallback)
             (net_before_later:=net_before_fallback)
             (net_after_later:=net_after_fallback)
             (st_before:=st_before_fallback) s ev_open_sender);
          eauto.
      }
      assert
        (Hvote_quorum :
          vote_quorum_reached validators
            (mss_votes (get_slot_state s st_before_fallback)) = true).
      {
        eapply
          (mcp_reactive_open_honest_vote_quorum_before_fallback_timer
             (GST:=GST) (timer_lag:=timer_lag)
             (open_deadline:=open_deadline)
             (watched_slots:=watched_slots)
             (tr:=tr) (net:=net) s (dst:=sender)
             (ev_fallback:=ev_fallback)
             (pre:=pre_fallback) (post:=post_fallback)
             (net_before:=net_before_fallback)
             (net_after:=net_after_fallback)
             (st_before:=st_before_fallback));
          eauto.
        {
          intros v Hhonest_v.
          eapply mcp_slot_not_completed_by_later_time.
          {
            exact Hfallback_le_cutoff.
          }
          {
            exact (Hnot_completed v Hhonest_v).
          }
        }
        {
          intros v Hhonest_v.
          eapply mcp_slot_not_skipped_by_later_time.
          {
            exact Hfallback_le_cutoff.
          }
          {
            exact (Hnot_skipped v Hhonest_v).
          }
        }
      }
      assert
        (Hseen_valid :
          exists vote,
            fallback_vote_slot vote = s /\
            fallback_vote_voter vote = sender /\
            valid_fallback_vote sender vote = true /\
            fallback_vote_seen vote
              (mss_fallback_votes slot_state_after_fallback) = true).
      {
        eapply
          (mcp_reactive_fallback_vote_seen_after_receiver_steps
             fast_metablock_merge_usable fast_metablock_mvba_valid
             fast_metablock_shape
             (GST:=GST) (timer_lag:=timer_lag)
             (open_deadline:=open_deadline) (watched_slots:=watched_slots)
             (tr:=tr) (net:=net) (s:=s)
             (sender:=sender) (dst:=dst)
             (ev_sender:=ev_fallback) ev_open_dst (ev_later:=ev_mvba)
             (pre_sender:=pre_fallback) post_fallback
             (pre_later:=pre_mvba) (post_later:=post_mvba)
             (net_before_sender:=net_before_fallback)
             (net_after_sender:=net_after_fallback)
             (net_before_later:=net_before_mvba)
             (net_after_later:=net_after_mvba)
             (sender_st_before:=st_before_fallback)
             (dst_st_before:=st_before_mvba)
             (slot_state_after_vote:=slot_state_after_vote)
             (slot_state_after_fallback:=slot_state_after_fallback)
             (sent_vote:=sent_vote) (sent_fallback:=sent_fallback));
          eauto.
        cbn [mcp_timer_deadline] in Hfallback_local.
        lia.
      }
      destruct Hseen_valid
        as (vote & Hvote_slot & Hvote_voter & _Hvote_valid & Hvote_seen).
      exists vote.
      repeat split; assumption.
    }
    destruct
      (mcp_honest_timer_step_event_runs_honest_handler_with_packet_tags
         (net_before:=net_before_mvba) (net_after:=net_after_mvba)
         (v:=dst) (ev:=ev_mvba) (st_before:=st_before_mvba)
         (MTimerMvba s) Hhonest_dst Hstep_mvba Hstate_mvba Htimer_mvba)
      as (tagged_outputs & tagged_st_after & tagged_sent
        & tagged_timer_commands & tagged_packets & tagged_next
        & Htagged_kind & Htagged_handler & Htag & _Htagged_state).
    assert
      (Hvalid_before :
        fallback_votes_valid valid_fallback_vote
          (mss_fallback_votes (get_slot_state s st_before_mvba))).
    {
      destruct
        (mcp_liveness_initialized_fallback_votes_valid_state
           (full_tr:=tr) (tr:=pre_mvba)
           (net:=net_before_mvba) (v:=dst)
           Hhonest_dst Hprefix_mvba
           (fun ev Hin =>
             eq_ind_r
               (fun trace => In ev trace)
               (in_or_app pre_mvba (ev_mvba :: post_mvba) ev
                  (or_introl Hin))
               Htr_mvba)
           Htrace)
        as [st_valid [Hstate_valid Hvalid_state]].
      rewrite Hstate_mvba in Hstate_valid.
      inversion Hstate_valid; subst st_valid; clear Hstate_valid.
      exact (Hvalid_state s).
    }
    assert
      (Hvalid_after_vote :
        fallback_votes_valid valid_fallback_vote
          (mss_fallback_votes slot_state_after_vote)).
    {
      eapply mcp_liveness_slot_vote_phase_step_preserves_fallback_votes_valid;
        eauto.
    }
    assert
      (Hvalid_after_fallback :
        fallback_votes_valid valid_fallback_vote
          (mss_fallback_votes slot_state_after_fallback)).
    {
      assert (Hsent : tagged_sent = sent_vote ++ sent_fallback).
      {
        assert (Hsent_mvba : sent_mvba = sent_vote ++ sent_fallback).
        {
          pose proof _Hhandler_mvba as Hhandler_mvba_equation.
          unfold honest_timer_handler, slot_phase_timer_step
            in Hhandler_mvba_equation.
          unfold slot_phase_step in Hhandler_mvba_equation.
          rewrite Hactive_dst in Hhandler_mvba_equation.
          replace
            (slot_vote_phase_step
               validators decrypt_share sign_entry
               dst (local_clock dst (te_time ev_mvba)) s
               (get_slot_state s st_before_mvba))
            with (slot_state_after_vote, sent_vote)
            in Hhandler_mvba_equation by (symmetry; exact Hvote_step).
          replace
            (slot_fallback_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               fallback_decoded_root sign_fallback_entry sign_fallback_slot
               dst (local_clock dst (te_time ev_mvba)) s
               slot_state_after_vote)
            with (slot_state_after_fallback, sent_fallback)
            in Hhandler_mvba_equation by (symmetry; exact Hfallback_step).
          destruct
            (@slot_mvba_phase_step
               Validator Payload Root Chunk MerkleProof Share Sig _
               phase_gap valid_fast_metablock valid_mvba_input
               try_fallback_metablock
               (local_clock dst (te_time ev_mvba)) s
               slot_state_after_fallback)
            as [slot_state_after_mvba outs_mvba] eqn:Hmvba_step.
          replace
            (@slot_mvba_phase_step
               Validator Payload Root Chunk MerkleProof Share Sig _
               phase_gap valid_fast_metablock valid_mvba_input
               try_fallback_metablock
               (local_clock dst (te_time ev_mvba)) s
               slot_state_after_fallback)
            with (slot_state_after_mvba, outs_mvba)
            in Hhandler_mvba_equation by (symmetry; exact Hmvba_step).
          inversion Hhandler_mvba_equation.
          reflexivity.
        }
        assert (Htagged_sent : tagged_sent = sent_mvba).
        {
          rewrite _Hhandler_mvba in Htagged_handler.
          inversion Htagged_handler.
          reflexivity.
        }
        rewrite Htagged_sent.
        exact Hsent_mvba.
      }
      assert
        (Hsent_valid :
          forall packet_dst vote,
            In (packet_dst, MMsgFallbackVote vote) sent_fallback ->
            valid_fallback_vote (fallback_vote_voter vote) vote = true).
      {
        intros packet_dst vote Hin_sent.
        eapply
          (mcp_liveness_tagged_sent_fallback_vote_valid
             (full_tr:=tr)
             ev_mvba (te_time ev_mvba) (tn_next_id net_before_mvba)
             (src:=dst) tagged_sent
             (tagged:=tagged_packets) (next':=tagged_next)).
        {
          exact Hin_mvba.
        }
        {
          unfold event_sent_packets.
          rewrite Htagged_kind.
          reflexivity.
        }
        {
          exact Hhonest_dst.
        }
        {
          exact Htrace.
        }
        {
          exact Htag.
        }
        {
          rewrite Hsent.
          apply in_or_app.
          right.
          exact Hin_sent.
        }
      }
      eapply
        (mcp_liveness_slot_fallback_phase_step_preserves_fallback_votes_valid
           validators validators_all).
      {
        exact Hfallback_step.
      }
      {
        exact Hsent_valid.
      }
      {
        exact Hvalid_after_vote.
      }
    }
    destruct
      (Hpropose Hactive_dst Hmvba_phase eq_refl
         (or_intror
            (conj Hno_fast (conj Hseen Hvalid_after_fallback))))
      as [mb [Hproposed [Hvalid Hslot]]].
    eapply Hpackage; eauto.
  Qed.

  (**
    Once every honest validator has opened an unresolved slot, the executable
    one-shot Chorus handlers satisfy the premises of the distributed MVBA
    liveness contract.  Applying that third-party contract therefore yields
    one common certified decision.  In particular, neither participation nor
    valid proposal production is assumed here: both are derived from the open
    events, timers, packet delivery, and handlers above.
  *)
  Lemma mcp_reactive_opened_slot_reaches_common_mvba_decision
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot
              (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (fast_metablock_mvba_valid :
        forall mb,
          valid_fast_metablock mb = true ->
          valid_mvba_input mb = true)
      (fast_metablock_shape :
        forall phase_slot mb,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          mcp_fast_metablock_fast_qc_shape
            validators phase_slot mb)
      (fallback_aggregation_complete :
        forall phase_slot votes,
          @mcp_contains_fallback_quorum_for_slot
            Validator Root Sig validators valid_fallback_vote
            phase_slot votes ->
          exists mb,
            try_fallback_metablock phase_slot votes = Some mb /\
            metablock_for_slot phase_slot mb = true /\
            valid_mvba_input mb = true)
      (GST timer_lag open_deadline proposal_cutoff
       mvba_latency callback_deadline : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (participant : Validator) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    mcp_fast_block_honest_vote_causality_for_slot tr s ->
    mcp_honest_quorum validators node_is_honest ->
    @honest_node Validator node_is_honest participant ->
    In s watched_slots ->
    (exists proposer, In proposer (slot_proposers s)) ->
    GST <= slot_deadline s ->
    open_deadline + clock_epsilon <= slot_deadline s ->
    network_delta + 2 * clock_epsilon + timer_lag + 1 <= phase_gap ->
    (forall v,
      In v validators ->
      @honest_node Validator node_is_honest v ->
      exists ev_open,
        In ev_open tr /\
        mcp_open_slot_input_event v s ev_open /\
        mcp_event_outputs v (MOutputOpened s) ev_open /\
        te_time ev_open <= open_deadline) ->
    (forall v opened,
      @honest_node Validator node_is_honest v ->
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_completed_by_time
          tr proposal_cutoff v (slot_number s)) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_skipped_by_time
          tr proposal_cutoff v (slot_number s)) ->
    (forall v phase_slot slot_state,
      @honest_node Validator node_is_honest v ->
      valid_vote_message v
        (vote_message_for decrypt_share sign_entry
           v phase_slot slot_state) = true) ->
    mcp_honest_fallback_packets_verify tr ->
    Nat.max
        open_deadline
        (mcp_timer_deadline
           network_delta phase_gap clock_epsilon (MTimerMvba s) +
         clock_epsilon) +
      timer_lag <= proposal_cutoff ->
    proposal_cutoff <= tn_time net ->
    (forall phase_slot cutoff deadline,
      mcp_mvba_honest_participant_by_time
        tr cutoff phase_slot ->
      mcp_mvba_all_participating_honest_proposed_by_time
        tr cutoff phase_slot ->
      Nat.max cutoff GST + mvba_latency <= deadline ->
      exists mb,
        mcp_mvba_common_decision_between
          tr cutoff (Nat.max cutoff GST) deadline phase_slot mb) ->
    Nat.max proposal_cutoff GST + mvba_latency <= callback_deadline ->
    exists mb,
      mcp_mvba_common_decision_between
        tr proposal_cutoff (Nat.max proposal_cutoff GST)
        callback_deadline s mb.
  Proof using All.
    intros Himplementation.
    intros Hexec Hclock Hreliable Hcausal Hhonest_quorum
      Hhonest_participant Hwatched Hhas_proposer Hgst
      Hopen_before_deadline Hphase_gap Hopened_all Hopenings_scheduled
      Hnot_completed Hnot_skipped Hvalid_vote Htrace
      Hproposal_cutoff Hcutoff_end Hmvba Hcallback_deadline.
    assert
      (Hparticipant :
        mcp_mvba_participating_by_time
          tr proposal_cutoff participant s).
    {
      split.
      {
        destruct
          (Hopened_all participant
             (validators_all participant) Hhonest_participant)
          as [ev_open [Hin_open [_Hinput [Hopened Hopen_upper]]]].
        exists ev_open.
        split; [exact Hin_open |].
        split.
        {
          eapply Nat.le_trans.
          {
            exact Hopen_upper.
          }
          eapply Nat.le_trans.
          {
            apply Nat.le_max_l.
          }
          eapply Nat.le_trans.
          {
            apply Nat.le_add_r.
          }
          {
            exact Hproposal_cutoff.
          }
        }
        {
          exact Hopened.
        }
      }
      split.
      {
        exact (Hnot_completed participant Hhonest_participant).
      }
      {
        exact (Hnot_skipped participant Hhonest_participant).
      }
    }
    assert
      (Hhonest_participates :
        mcp_mvba_honest_participant_by_time
          tr proposal_cutoff s).
    {
      exists participant.
      split; assumption.
    }
    assert
      (Hall_proposed :
        mcp_mvba_all_participating_honest_proposed_by_time
          tr proposal_cutoff s).
    {
      intros v Hhonest_v _Hparticipating_v.
      eapply
        (mcp_reactive_opened_slot_proposes_valid_mvba_by_cutoff
           fast_metablock_merge_usable fast_metablock_mvba_valid
           fast_metablock_shape fallback_aggregation_complete
           (GST:=GST) (timer_lag:=timer_lag)
           (open_deadline:=open_deadline)
           (progress_cutoff:=proposal_cutoff)
           (watched_slots:=watched_slots)
           (tr:=tr) (net:=net) (dst:=v));
        eauto.
    }
    eapply Hmvba; eauto.
  Qed.

  (**
    A certified MVBA callback accepted by an unresolved honest participant
    executes the concrete callback handler and broadcasts that participant's
    fallback-commit vote.  The earlier valid proposal is used only to derive
    the handler's [mss_mvba_invoked] guard; the vote send is not assumed.
  *)
  Lemma mcp_reactive_mvba_callback_broadcasts_fallback_commit_vote
      (GST : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (sender dst : Validator)
      (mb : MetaBlockT) (cert : MvbaCert)
      (proposal_cutoff callback_start callback_deadline
       unresolved_cutoff : nat) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    In s watched_slots ->
    mcp_mvba_fallback_chunk_causality_for_slot
      GST network_delta callback_start tr s ->
    @honest_node Validator node_is_honest sender ->
    In dst validators ->
    mcp_mvba_valid_proposal_by_time
      tr proposal_cutoff sender s ->
    valid_mvba_input mb = true ->
    metablock_slot mb = s ->
    valid_mvba_certificate mb cert = true ->
    mcp_mvba_decision_input_between
      tr callback_start callback_deadline sender s mb cert ->
    (exists ev_open,
      In ev_open tr /\
      mcp_open_slot_input_event sender s ev_open /\
      mcp_event_outputs sender (MOutputOpened s) ev_open /\
      te_time ev_open <= proposal_cutoff) ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) sender opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall t,
      t <= unresolved_cutoff ->
      ~ mcp_slot_completed_by_time tr t sender (slot_number s)) ->
    (forall t,
      t <= unresolved_cutoff ->
      ~ mcp_slot_skipped_by_time tr t sender (slot_number s)) ->
    proposal_cutoff <= callback_start ->
    callback_deadline <= unresolved_cutoff ->
    exists p ev,
      In ev tr /\
      @sent_in_trace McpTimedParamsT p tr /\
      In p (@event_sent_packets McpTimedParamsT ev) /\
      tp_sender p = sender /\
      tp_src p = sender /\
      tp_dst p = dst /\
      tp_body p =
        MMsgFallbackCommitVote
          (mcp_liveness_fallback_commit_vote_for
             decrypt_share sign_fallback_entry sign_commit_entries
             s (metablock_entries mb) sender) /\
      callback_start <= tp_sent_at p /\
      tp_sent_at p <= callback_deadline /\
      forall proposer entry votes root,
        In (proposer, EvidenceFallbackQC entry votes)
          (metablock_evidence mb) ->
        entry_root entry = Some root ->
        exists chunk chunk_packet,
          In chunk_packet (@event_sent_packets McpTimedParamsT ev) /\
          tp_sender chunk_packet = sender /\
          tp_src chunk_packet = sender /\
          tp_dst chunk_packet = dst /\
          tp_body chunk_packet = MMsgChunk chunk /\
          mcp_message_slot (tp_body chunk_packet) = s /\
          valid_chunk_message chunk = true /\
          chunk_matches_entry_for_recipient entry sender chunk = true /\
          tp_sent_at chunk_packet = te_time ev.
  Proof using All.
    intros Hexec Hreliable Hwatched Hchunk_causality
      Hhonest_sender Hdst Hproposed Hvalid_mb Hslot_mb
      Hvalid_cert Hdecision Hopened Hopenings_scheduled
      Hnot_completed Hnot_skipped Hproposal_before_callback
      Hcallback_before_unresolved.
    destruct Hdecision as
      [ev [Hin_ev [Hev_lower [Hev_upper Hdecision]]]].
    assert
      (Hinput :
        @event_input McpTimedParamsT
          sender (MInputMvbaDecision s mb cert) ev).
    {
      unfold event_input.
      destruct ev as [event_time event_kind].
      simpl in Hdecision |- *.
      destruct event_kind as
        [p outputs new_packets
        | p outputs new_packets timer_commands
        | h inp outputs new_packets timer_commands
        | h outputs new_packets timer_commands
        | h timer outputs new_packets timer_commands
        | p_drop
        | ];
        simpl in Hdecision; try contradiction.
      destruct inp as [proposal | opened_slot | s' mb' cert'];
        try contradiction.
      destruct Hdecision as [Hh [Hs [Hmb Hcert_eq]]].
      subst h s' mb' cert'.
      split; reflexivity.
    }
    destruct
      (mcp_liveness_honest_input_event_split_with_packet_tags
         (tr:=tr) (net:=net) (v:=sender)
         (MInputMvbaDecision s mb cert) ev
         Hexec Hhonest_sender Hin_ev Hinput)
      as (pre & post & net_before & net_after & st_before & outputs &
          st_after & sent & timer_commands & new_packets & next_id & next_id' &
          Htr & Hprefix & Hstep & Hsuffix & Hstate & Hkind & Hhandler & Htag).
    destruct Hopened as
      [ev_open [Hin_open [Hopen_input [Hopened_output Hopen_upper]]]].
    assert (Hopen_before : te_time ev_open < te_time ev).
    {
      assert (Hopen_le : te_time ev_open <= te_time ev) by lia.
      destruct
        (mcp_liveness_event_before_or_at_split
           (tr:=tr) (pre:=pre) (post:=post) (ev_middle:=ev)
           (net_before_middle:=net_before) (net_after_middle:=net_after)
           (net_final:=net) ev_open Htr Hprefix Hstep Hsuffix
           Hin_open Hopen_le)
        as [Heq | Hlt].
      {
        subst ev_open.
        unfold mcp_open_slot_input_event in Hopen_input.
        unfold event_input in Hopen_input.
        rewrite Hkind in Hopen_input.
        simpl in Hopen_input.
        destruct Hopen_input as [_ Hdifferent_inputs].
        discriminate Hdifferent_inputs.
      }
      {
        exact Hlt.
      }
    }
    assert
      (Hnot_completed_ev :
        ~ mcp_slot_completed_by_time
            tr (te_time ev) sender (slot_number s)).
    {
      apply Hnot_completed.
      lia.
    }
    assert
      (Hnot_skipped_ev :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev) sender (slot_number s)).
    {
      apply Hnot_skipped.
      lia.
    }
    destruct
      (mcp_liveness_open_output_unresolved_state_components_by_time_bound
         (slot_at:=slot_at)
         (tr:=tr) (pre_later:=pre) (post_later:=post)
         (ev_later:=ev) (net_before_later:=net_before)
         (net_after_later:=net_after) (net_final:=net)
         (v:=sender) (st_later:=st_before) (bound:=te_time ev)
         ev_open s Hhonest_sender Hin_open Hopened_output
         Htr Hprefix Hstep Hsuffix Hstate Hopen_before
         Hopenings_scheduled (Nat.le_refl _)
         Hnot_completed_ev Hnot_skipped_ev)
      as [_Hcompleted_false
        [Hfinalized_false [_Hskipped_false Hactive]]].
    destruct Hproposed as
      [proposal_mb
        [[ev_proposal
          [Hin_proposal [Hproposal_upper Hproposal_output]]]
         [_Hproposal_valid _Hproposal_slot]]].
    assert (Hproposal_before : te_time ev_proposal < te_time ev).
    {
      assert (Hproposal_le : te_time ev_proposal <= te_time ev) by lia.
      destruct
        (mcp_liveness_event_before_or_at_split
           (tr:=tr) (pre:=pre) (post:=post) (ev_middle:=ev)
           (net_before_middle:=net_before) (net_after_middle:=net_after)
           (net_final:=net) ev_proposal Htr Hprefix Hstep Hsuffix
           Hin_proposal Hproposal_le)
        as [Heq | Hlt].
      {
        subst ev_proposal.
        exfalso.
        apply
          (mcp_liveness_mvba_decision_event_does_not_propose
             (tr:=tr) (net:=net) (v:=sender)
             s mb cert s proposal_mb ev
             Hexec Hhonest_sender Hin_ev Hinput).
        exact Hproposal_output.
      }
      {
        exact Hlt.
      }
    }
    assert
      (Hinvoked :
        mss_mvba_invoked (get_slot_state s st_before) = true).
    {
      eapply mcp_liveness_mvba_output_reflected_in_later_state.
      {
        exact Hexec.
      }
      {
        exact Hhonest_sender.
      }
      {
        exact Hin_proposal.
      }
      {
        exact Hproposal_output.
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
        exact Hstate.
      }
      {
        exact Hproposal_before.
      }
    }
    destruct
      (Hchunk_causality ev sender mb cert Hin_ev Hev_lower Hinput
         Hhonest_sender Hvalid_mb Hslot_mb)
      as [_Hevidence_bound Hchunk_sources].
    assert
      (Havailable :
        forall proposer entry votes root,
          In (proposer, EvidenceFallbackQC entry votes)
            (metablock_evidence mb) ->
          entry_root entry = Some root ->
          exists chunk,
            In chunk
              (mss_chunks (get_slot_state s st_before)) /\
            chunk_matches_entry_for_recipient entry sender chunk = true).
    {
      intros proposer entry votes root Hevidence Hroot.
      destruct
        (Hchunk_sources proposer entry votes root sender Hevidence Hroot
           (validators_all sender))
        as [source_event [source_packet [chunk
          [Hsource_event_in [Hsource_time
            [Hsource_packet_in [Hsource_honest
              [Hsource_dst [Hsource_body [Hsource_slot
                [Hchunk_valid [Hchunk_matches Hsource_deadline]]]]]]]]]]]].
      assert (Hsource_sent : sent_in_trace source_packet tr).
      {
        unfold sent_in_trace.
        exists source_event.
        split; assumption.
      }
      assert
        (Hsource_reliable :
          mcp_reliable_packet source_packet /\
          In (mcp_message_slot (tp_body source_packet)) watched_slots).
      {
        split.
        {
          unfold mcp_reliable_packet.
          split.
          {
            exact Hsource_honest.
          }
          {
            rewrite Hsource_dst.
            exact Hhonest_sender.
          }
        }
        {
          rewrite Hsource_slot.
          exact Hwatched.
        }
      }
      assert
        (Hsource_deadline_reached :
          reliable_delivery_deadline
            GST network_delta (tp_sent_at source_packet) <= tn_time net).
      {
        eapply Nat.le_trans.
        {
          exact Hsource_deadline.
        }
        {
          eapply event_time_in_initialized_execution_le; eauto.
        }
      }
      destruct
        (mcp_reactive_reliable_packet_delivery_event
           (GST:=GST)
           (reliable:=
              fun packet =>
                mcp_reliable_packet packet /\
                In (mcp_message_slot (tp_body packet)) watched_slots)
           (tr:=tr) (net:=net) (p:=source_packet)
           Hexec Hreliable Hsource_sent Hsource_reliable
           Hsource_deadline_reached)
        as [delivered_packet [deliver_ev [deliver_outputs
          [deliver_new_packets
            [Hsame [Hdeliver_in [Hdeliver_kind Hdeliver_time]]]]]]].
      unfold same_packet_contents in Hsame.
      destruct Hsame as
        [_Hsender_same [_Hsrc_same
          [Hdst_same [Hbody_same _Hsent_at_same]]]].
      assert (Hdeliver_before : te_time deliver_ev < te_time ev).
      {
        assert (Hdeliver_le : te_time deliver_ev <= te_time ev).
        {
          eapply Nat.le_trans; eauto.
        }
        destruct
          (mcp_liveness_event_before_or_at_split
             (tr:=tr) (pre:=pre) (post:=post) (ev_middle:=ev)
             (net_before_middle:=net_before)
             (net_after_middle:=net_after) (net_final:=net)
             deliver_ev Htr Hprefix Hstep Hsuffix Hdeliver_in Hdeliver_le)
        as [Heq | Hlt].
        {
          subst deliver_ev.
          pose proof (eq_trans (eq_sym Hkind) Hdeliver_kind) as Hcontra.
          discriminate Hcontra.
        }
        {
          exact Hlt.
        }
      }
      exists chunk.
      split.
      {
        assert
          (Hchunk_slot :
            chunk_header_slot (chunk_message_header chunk) = s).
        {
          rewrite Hsource_body in Hsource_slot.
          exact Hsource_slot.
        }
        assert (Hdelivered_dst : tp_dst delivered_packet = sender).
        {
          transitivity (tp_dst source_packet).
          {
            symmetry.
            exact Hdst_same.
          }
          {
            exact Hsource_dst.
          }
        }
        assert
          (Hdelivered_dst_honest :
            honest_node node_is_honest (tp_dst delivered_packet)).
        {
          rewrite Hdelivered_dst.
          exact Hhonest_sender.
        }
        assert
          (Hdelivered_state :
            tn_state net_before (tp_dst delivered_packet) =
              McpHonestState st_before).
        {
          rewrite Hdelivered_dst.
          exact Hstate.
        }
        assert
          (Hdelivered_body :
            tp_body delivered_packet = MMsgChunk chunk).
        {
          transitivity (tp_body source_packet).
          {
            symmetry.
            exact Hbody_same.
          }
          {
            exact Hsource_body.
          }
        }
        rewrite <- Hchunk_slot.
        exact
          (mcp_liveness_delivered_valid_chunk_present_in_later_state
             (tr:=tr) (net:=net)
             (p:=delivered_packet) (outputs:=deliver_outputs)
             (new_packets:=deliver_new_packets)
             (ev_later:=ev) (chunk:=chunk)
             (pre_later:=pre) (post_later:=post)
             (net_before_later:=net_before) (net_after_later:=net_after)
             (st_later:=st_before) deliver_ev
             Hexec Hdelivered_dst_honest Htr Hprefix Hstep Hsuffix
             Hdelivered_state Hdeliver_in Hdeliver_kind Hdelivered_body
             Hchunk_valid Hdeliver_before).
      }
      {
        exact Hchunk_matches.
      }
    }
    destruct
      (mcp_liveness_fallback_commit_assigned_chunks_complete
         sender (metablock_evidence mb)
         (mss_chunks (get_slot_state s st_before)) Havailable)
      as [selected Hselected].
    assert
      (Hlocal_chunks_valid :
        mcp_local_chunks_valid valid_chunk_message st_before).
    {
      destruct
        (mcp_liveness_initialized_honest_local_chunks_valid
           (valid_chunk_message:=valid_chunk_message)
           (tr:=pre) (net:=net_before) (v:=sender)
           Hprefix Hhonest_sender)
        as [valid_state [Hvalid_state Hvalid]].
      rewrite Hstate in Hvalid_state.
      inversion Hvalid_state; subst valid_state.
      exact Hvalid.
    }
    simpl in Hhandler.
    rewrite decidable.bool_decide_eq_true_2 in Hhandler.
    2: {
      repeat split; assumption.
    }
    unfold try_emit_pending_fallback_commit in Hhandler.
    simpl in Hhandler.
    rewrite decidable.bool_decide_eq_true_2 in Hhandler.
    2: {
      repeat split; assumption.
    }
    rewrite Hselected in Hhandler.
    inversion Hhandler; subst st_after outputs sent; clear Hhandler.
    set
      (vote :=
         (mcp_liveness_fallback_commit_vote_for
            decrypt_share sign_fallback_entry sign_commit_entries
            s (metablock_entries mb) sender)).
    set (vote_msg := (MMsgFallbackCommitVote vote : McpMessageT)).
    assert
      (Hsent :
        In (dst, vote_msg)
          (chunk_broadcasts validators (chunks_for_slot s selected) ++
           broadcast validators vote_msg)).
    {
      apply in_or_app.
      right.
      apply mcp_liveness_broadcast_in.
      exact Hdst.
    }
    destruct
      (@tag_packets_from_out McpTimedParamsT
         (te_time ev) next_id sender
         (chunk_broadcasts validators (chunks_for_slot s selected) ++
          broadcast validators vote_msg)
         new_packets next_id' dst vote_msg
         Htag Hsent)
      as [p [Hp_in [Hsrc [Hdst_packet [Hbody Hsent_at]]]]].
    pose proof
      (@tag_packets_from_sender McpTimedParamsT
         (te_time ev) next_id sender
         (chunk_broadcasts validators (chunks_for_slot s selected) ++
          broadcast validators vote_msg)
         new_packets next_id' p Htag Hp_in)
      as Hsender.
    assert (Hp_event : In p (@event_sent_packets McpTimedParamsT ev)).
    {
      destruct ev as [event_time event_kind].
      cbn in Hkind |- *.
      subst event_kind.
      simpl.
      exact Hp_in.
    }
    exists p, ev.
    repeat split.
    {
      exact Hin_ev.
    }
    {
      unfold sent_in_trace.
      exists ev.
      split; assumption.
    }
    {
      exact Hp_event.
    }
    {
      exact Hsender.
    }
    {
      exact Hsrc.
    }
    {
      exact Hdst_packet.
    }
    {
      subst vote_msg vote.
      exact Hbody.
    }
    {
      rewrite Hsent_at.
      exact Hev_lower.
    }
    {
      rewrite Hsent_at.
      exact Hev_upper.
    }
    {
      intros proposer entry votes root Hevidence Hroot.
      destruct
        (mcp_liveness_fallback_commit_assigned_chunk_selected
           sender proposer entry votes (root:=root)
           (metablock_evidence mb)
           (mss_chunks (get_slot_state s st_before))
           (selected:=selected)
           Hselected Hevidence Hroot)
        as [chunk [Hchunk_selected [Hchunk_local Hchunk_matches]]].
      assert (Hchunk_valid : valid_chunk_message chunk = true).
      {
        pose proof (Hlocal_chunks_valid s) as Hslot_valid.
        destruct Hslot_valid as [Hslot_valid _].
        rewrite List.forallb_forall in Hslot_valid.
        exact (Hslot_valid chunk Hchunk_local).
      }
      assert (Hentry_slot : entry_slot entry = s).
      {
        destruct
          (Hchunk_sources proposer entry votes root sender Hevidence Hroot
             (validators_all sender))
          as [source_event [source_packet [source_chunk
            [_Hsource_event_in [_Hsource_time
              [_Hsource_packet_in [_Hsource_honest
                [_Hsource_dst [Hsource_body [Hsource_slot
                  [_Hsource_valid [Hsource_matches _Hsource_deadline]]]]]]]]]]]].
        unfold chunk_matches_entry_for_recipient in Hsource_matches.
        rewrite Hroot in Hsource_matches.
        apply decidable.bool_decide_eq_true_1 in Hsource_matches.
        destruct Hsource_matches as
          [_Hsource_recipient [Hsource_entry_slot
            [_Hsource_proposer _Hsource_root]]].
        rewrite Hsource_body in Hsource_slot.
        simpl in Hsource_slot.
        rewrite <- Hsource_entry_slot.
        exact Hsource_slot.
      }
      assert
        (Hchunk_selected_for_slot :
          In chunk (chunks_for_slot s selected)).
      {
        unfold chunks_for_slot.
        apply List.filter_In.
        split; [exact Hchunk_selected |].
        apply decidable.bool_decide_eq_true_2.
        unfold chunk_matches_entry_for_recipient in Hchunk_matches.
        rewrite Hroot in Hchunk_matches.
        apply decidable.bool_decide_eq_true_1 in Hchunk_matches.
        destruct Hchunk_matches as
          [_Hchunk_recipient [Hchunk_entry_slot
            [_Hchunk_proposer _Hchunk_root]]].
        rewrite Hchunk_entry_slot.
        exact Hentry_slot.
      }
      assert
        (Hchunk_sent :
          In (dst, (MMsgChunk chunk : McpMessageT))
            (chunk_broadcasts validators (chunks_for_slot s selected) ++
             broadcast validators vote_msg)).
      {
        apply in_or_app.
        left.
        unfold chunk_broadcasts.
        apply in_flat_map.
        exists chunk.
        split; [exact Hchunk_selected_for_slot |].
        apply mcp_liveness_broadcast_in.
        exact Hdst.
      }
      destruct
        (@tag_packets_from_out McpTimedParamsT
           (te_time ev) next_id sender
           (chunk_broadcasts validators (chunks_for_slot s selected) ++
            broadcast validators vote_msg)
           new_packets next_id' dst (MMsgChunk chunk)
           Htag Hchunk_sent)
        as [chunk_packet [Hchunk_packet_in
          [Hchunk_src [Hchunk_dst [Hchunk_body Hchunk_sent_at]]]]].
      pose proof
        (@tag_packets_from_sender McpTimedParamsT
           (te_time ev) next_id sender
           (chunk_broadcasts validators (chunks_for_slot s selected) ++
            broadcast validators vote_msg)
           new_packets next_id' chunk_packet Htag Hchunk_packet_in)
        as Hchunk_sender.
      assert
        (Hchunk_packet_event :
          In chunk_packet (@event_sent_packets McpTimedParamsT ev)).
      {
        destruct ev as [event_time event_kind].
        cbn in Hkind |- *.
        subst event_kind.
        simpl.
        exact Hchunk_packet_in.
      }
      exists chunk, chunk_packet.
      repeat split; try assumption.
      rewrite Hchunk_body.
      simpl.
      unfold chunk_matches_entry_for_recipient in Hchunk_matches.
      rewrite Hroot in Hchunk_matches.
      apply decidable.bool_decide_eq_true_1 in Hchunk_matches.
      destruct Hchunk_matches as
        [_Hchunk_recipient [Hchunk_entry_slot
          [_Hchunk_proposer _Hchunk_root]]].
      rewrite Hchunk_entry_slot.
      exact Hentry_slot.
    }
  Qed.

  (**
    The reliable partially synchronous channel delivers the fallback-commit
    vote produced by a common MVBA callback.  [delivery_cutoff] is an explicit
    finite observation bound; the proof uses the packet's actual send time and
    does not assume a post-GST send.
  *)
  Lemma mcp_reactive_common_mvba_decision_vote_delivered
      (GST proposal_cutoff callback_start callback_deadline
       unresolved_cutoff delivery_cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (receiver sender : Validator) (mb : MetaBlockT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    In s watched_slots ->
    mcp_mvba_fallback_chunk_causality_for_slot
      GST network_delta callback_start tr s ->
    @honest_node Validator node_is_honest receiver ->
    @honest_node Validator node_is_honest sender ->
    In receiver validators ->
    mcp_mvba_participating_by_time
      tr proposal_cutoff sender s ->
    mcp_mvba_valid_proposal_by_time
      tr proposal_cutoff sender s ->
    mcp_mvba_common_decision_between
      tr proposal_cutoff callback_start callback_deadline s mb ->
    (exists ev_open,
      In ev_open tr /\
      mcp_open_slot_input_event sender s ev_open /\
      mcp_event_outputs sender (MOutputOpened s) ev_open /\
      te_time ev_open <= proposal_cutoff) ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) sender opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall t,
      t <= unresolved_cutoff ->
      ~ mcp_slot_completed_by_time tr t sender (slot_number s)) ->
    (forall t,
      t <= unresolved_cutoff ->
      ~ mcp_slot_skipped_by_time tr t sender (slot_number s)) ->
    proposal_cutoff <= callback_start ->
    callback_deadline <= unresolved_cutoff ->
    reliable_delivery_deadline
      GST network_delta callback_deadline <= delivery_cutoff ->
    delivery_cutoff <= tn_time net ->
    exists p ev outputs new_packets,
      In ev tr /\
      te_kind ev =
        @TimedEventDeliver McpTimedParamsT p outputs new_packets /\
      tp_sender p = sender /\
      tp_src p = sender /\
      tp_dst p = receiver /\
      tp_body p =
        MMsgFallbackCommitVote
          (mcp_liveness_fallback_commit_vote_for
             decrypt_share sign_fallback_entry sign_commit_entries
             s (metablock_entries mb) sender) /\
      callback_start <= tp_sent_at p /\
      te_time ev <= delivery_cutoff.
  Proof using All.
    intros Hexec Hreliable Hwatched Hchunk_causality
      Hhonest_receiver Hhonest_sender
      Hreceiver_in Hparticipating Hproposed Hcommon Hopened
      Hopenings_scheduled Hnot_completed Hnot_skipped
      Hproposal_before_callback Hcallback_before_unresolved
      Hdelivery_cutoff Hcutoff_end.
    destruct Hcommon as
      [Hvalid_mb [Hslot_mb [Hcallbacks _Hagreement]]].
    destruct
      (Hcallbacks sender Hhonest_sender Hparticipating)
      as [cert [Hvalid_cert Hdecision]].
    destruct
      (mcp_reactive_mvba_callback_broadcasts_fallback_commit_vote
         (GST:=GST) watched_slots
         (tr:=tr) (net:=net) (s:=s) (sender:=sender) receiver
         (mb:=mb) (cert:=cert)
         (proposal_cutoff:=proposal_cutoff)
         (callback_start:=callback_start)
         (callback_deadline:=callback_deadline)
         (unresolved_cutoff:=unresolved_cutoff)
         Hexec Hreliable Hwatched Hchunk_causality
         Hhonest_sender Hreceiver_in Hproposed
         Hvalid_mb Hslot_mb Hvalid_cert Hdecision Hopened
         Hopenings_scheduled Hnot_completed Hnot_skipped
         Hproposal_before_callback Hcallback_before_unresolved)
      as [sent_packet [callback_ev Hsent_packet]].
    destruct Hsent_packet as
      [Hin_callback [Hsent [Hin_sent
        [Hpacket_sender [Hpacket_src [Hpacket_dst
          [Hpacket_body [Hsent_lower
            [Hsent_upper _Hchunk_packets]]]]]]]]].
    assert
      (Hpacket_reliable :
        mcp_reliable_packet sent_packet /\
        In (mcp_message_slot (tp_body sent_packet)) watched_slots).
    {
      split.
      {
        unfold mcp_reliable_packet.
        split.
        {
          unfold honest_node in Hhonest_sender |- *.
          exact
            (eq_trans
               (f_equal node_is_honest Hpacket_sender)
               Hhonest_sender).
        }
        {
          unfold honest_node in Hhonest_receiver |- *.
          exact
            (eq_trans
               (f_equal node_is_honest Hpacket_dst)
               Hhonest_receiver).
        }
      }
      {
        rewrite Hpacket_body.
        simpl.
        exact Hwatched.
      }
    }
    assert
      (Hpacket_deadline :
        reliable_delivery_deadline
          GST network_delta (tp_sent_at sent_packet) <= tn_time net).
    {
      eapply Nat.le_trans.
      {
        unfold reliable_delivery_deadline.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_l.
        exact Hsent_upper.
      }
      {
        eapply Nat.le_trans.
        {
          exact Hdelivery_cutoff.
        }
        {
          exact Hcutoff_end.
        }
      }
    }
    destruct
      (mcp_reactive_reliable_packet_delivery_event
         (GST:=GST)
         (reliable:=
            fun packet =>
              mcp_reliable_packet packet /\
              In (mcp_message_slot (tp_body packet)) watched_slots)
         (tr:=tr) (net:=net) (p:=sent_packet)
         Hexec Hreliable Hsent Hpacket_reliable Hpacket_deadline)
      as (delivered_packet & deliver_ev & outputs & new_packets
        & Hsame & Hin_deliver & Hdeliver & Hdeliver_time).
    unfold same_packet_contents in Hsame.
    destruct Hsame as
      [Hsame_sender [Hsame_src
        [Hsame_dst [Hsame_body Hsame_sent_at]]]].
    exists delivered_packet, deliver_ev, outputs, new_packets.
    split.
    {
      exact Hin_deliver.
    }
    split.
    {
      exact Hdeliver.
    }
    split.
    {
      rewrite <- Hsame_sender.
      exact Hpacket_sender.
    }
    split.
    {
      rewrite <- Hsame_src.
      exact Hpacket_src.
    }
    split.
    {
      rewrite <- Hsame_dst.
      exact Hpacket_dst.
    }
    split.
    {
      rewrite <- Hsame_body.
      exact Hpacket_body.
    }
    split.
    {
      rewrite <- Hsame_sent_at.
      exact Hsent_lower.
    }
    {
      eapply Nat.le_trans.
      {
        exact Hdeliver_time.
      }
      eapply Nat.le_trans.
      {
        unfold reliable_delivery_deadline.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_l.
        exact Hsent_upper.
      }
      {
        exact Hdelivery_cutoff.
      }
    }
  Qed.

  Definition mcp_reactive_fallback_commit_delivery
      (callback_start : nat)
      (tr : list McpEventT) (s : SlotT) (entries : list EntryT)
      (receiver sender : Validator) (ev : McpEventT) : Prop :=
    exists p outputs new_packets,
      In ev tr /\
      te_kind ev =
        @TimedEventDeliver McpTimedParamsT p outputs new_packets /\
      tp_sender p = sender /\
      tp_src p = sender /\
      tp_dst p = receiver /\
      tp_body p =
        MMsgFallbackCommitVote
          (mcp_liveness_fallback_commit_vote_for
             decrypt_share sign_fallback_entry sign_commit_entries
             s entries sender) /\
      callback_start <= tp_sent_at p.

  (**
    Collect one concrete fallback-commit-vote delivery for every honest sender.
    The resulting event list contains no invented observations: both directions
    relate each member to an actual delivery in [tr].
  *)
  Lemma mcp_reactive_common_mvba_decision_delivery_witnesses
      (GST proposal_cutoff callback_start callback_deadline
       unresolved_cutoff delivery_cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (receiver : Validator) (mb : MetaBlockT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    In s watched_slots ->
    mcp_mvba_fallback_chunk_causality_for_slot
      GST network_delta callback_start tr s ->
    @honest_node Validator node_is_honest receiver ->
    In receiver validators ->
    mcp_mvba_common_decision_between
      tr proposal_cutoff callback_start callback_deadline s mb ->
    (forall sender,
      @honest_node Validator node_is_honest sender ->
      mcp_mvba_participating_by_time
        tr proposal_cutoff sender s) ->
    (forall sender,
      @honest_node Validator node_is_honest sender ->
      mcp_mvba_valid_proposal_by_time
        tr proposal_cutoff sender s) ->
    (forall sender,
      @honest_node Validator node_is_honest sender ->
      exists ev_open,
        In ev_open tr /\
        mcp_open_slot_input_event sender s ev_open /\
        mcp_event_outputs sender (MOutputOpened s) ev_open /\
        te_time ev_open <= proposal_cutoff) ->
    (forall sender opened,
      @honest_node Validator node_is_honest sender ->
      mcp_slot_opened_by_time tr (tn_time net) sender opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall sender t,
      @honest_node Validator node_is_honest sender ->
      t <= unresolved_cutoff ->
      ~ mcp_slot_completed_by_time tr t sender (slot_number s)) ->
    (forall sender t,
      @honest_node Validator node_is_honest sender ->
      t <= unresolved_cutoff ->
      ~ mcp_slot_skipped_by_time tr t sender (slot_number s)) ->
    proposal_cutoff <= callback_start ->
    callback_deadline <= unresolved_cutoff ->
    reliable_delivery_deadline
      GST network_delta callback_deadline <= delivery_cutoff ->
    delivery_cutoff <= tn_time net ->
    exists events,
      (forall sender,
        In sender (List.filter node_is_honest validators) ->
        exists ev,
          In ev events /\
          mcp_reactive_fallback_commit_delivery
            callback_start tr s (metablock_entries mb)
            receiver sender ev) /\
      (forall ev,
        In ev events ->
        exists sender,
          In sender (List.filter node_is_honest validators) /\
          mcp_reactive_fallback_commit_delivery
            callback_start tr s (metablock_entries mb)
            receiver sender ev) /\
      forall ev,
        In ev events ->
        te_time ev <= delivery_cutoff.
  Proof using All.
    intros Hexec Hreliable Hwatched Hchunk_causality
      Hhonest_receiver Hreceiver_in
      Hcommon Hparticipating Hproposed Hopened Hopenings_scheduled
      Hnot_completed Hnot_skipped Hproposal_before_callback
      Hcallback_before_unresolved Hdelivery_cutoff Hcutoff_end.
    set (honest_validators := List.filter node_is_honest validators).
    assert
      (Hall_honest :
        forall sender,
          In sender honest_validators ->
          @honest_node Validator node_is_honest sender).
    {
      intros sender Hsender.
      subst honest_validators.
      apply List.filter_In in Hsender as [_ Hsender_honest].
      exact Hsender_honest.
    }
    induction honest_validators as [|sender rest IH].
    {
      exists [].
      repeat split; intros; contradiction.
    }
    assert
      (Hhonest_sender :
        @honest_node Validator node_is_honest sender).
    {
      apply Hall_honest.
      simpl.
      auto.
    }
    destruct
      (mcp_reactive_common_mvba_decision_vote_delivered
         (GST:=GST) (proposal_cutoff:=proposal_cutoff)
         (callback_start:=callback_start)
         (callback_deadline:=callback_deadline)
         (unresolved_cutoff:=unresolved_cutoff)
         (delivery_cutoff:=delivery_cutoff)
         watched_slots
         (tr:=tr) (net:=net) (s:=s)
         (receiver:=receiver) (sender:=sender) (mb:=mb)
         Hexec Hreliable Hwatched Hchunk_causality
         Hhonest_receiver Hhonest_sender
         Hreceiver_in
         (Hparticipating sender Hhonest_sender)
         (Hproposed sender Hhonest_sender)
         Hcommon
         (Hopened sender Hhonest_sender)
         (fun opened =>
            Hopenings_scheduled sender opened Hhonest_sender)
         (fun t =>
            Hnot_completed sender t Hhonest_sender)
         (fun t =>
            Hnot_skipped sender t Hhonest_sender)
         Hproposal_before_callback Hcallback_before_unresolved
         Hdelivery_cutoff Hcutoff_end)
      as [p [deliver_ev [outputs [new_packets Hdelivery]]]].
    destruct Hdelivery as
      [Hin_deliver [Hdeliver [Hsender [Hsrc [Hdst
        [Hbody [Hsent_lower Hdeliver_time]]]]]]].
    destruct IH as [rest_events [Hrest_witness [Hrest_source Hrest_time]]].
    {
      intros other Hother.
      apply Hall_honest.
      simpl.
      auto.
    }
    exists (deliver_ev :: rest_events).
    split.
    {
      intros other Hother.
      simpl in Hother.
      destruct Hother as [Heq | Hother].
      {
        subst other.
        exists deliver_ev.
        split.
        {
          simpl.
          auto.
        }
        {
          exists p, outputs, new_packets.
          repeat split; assumption.
        }
      }
      {
        destruct (Hrest_witness other Hother)
          as [ev [Hin_ev Hdelivery_ev]].
        exists ev.
        split.
        {
          simpl.
          auto.
        }
        {
          exact Hdelivery_ev.
        }
      }
    }
    split.
    {
      intros ev Hin_ev.
      simpl in Hin_ev.
      destruct Hin_ev as [Heq | Hin_ev].
      {
        subst ev.
        exists sender.
        split.
        {
          simpl.
          auto.
        }
        {
          exists p, outputs, new_packets.
          repeat split; assumption.
        }
      }
      {
        destruct (Hrest_source ev Hin_ev)
          as [other [Hother Hdelivery_ev]].
        exists other.
        split.
        {
          simpl.
          auto.
        }
        {
          exact Hdelivery_ev.
        }
      }
    }
    {
      intros ev Hin_ev.
      simpl in Hin_ev.
      destruct Hin_ev as [Heq | Hin_ev].
      {
        subst ev.
        exact Hdeliver_time.
      }
      {
        exact (Hrest_time ev Hin_ev).
      }
    }
  Qed.

  (**
    Once every honest MVBA participant has received the common certified
    decision, reliable delivery of their concrete fallback-commit broadcasts
    makes an honest receiver complete the slot.

    The unresolved hypotheses cover only the callback interval: they ensure
    that the callbacks execute the fallback-commit branch.  The conclusion is
    allowed to occur later, at [delivery_cutoff].  The separate no-skip fact at
    that cutoff is supplied by the surrounding Conductor proof.
  *)
  Lemma mcp_reactive_common_mvba_decision_completes_receiver
      (GST proposal_cutoff callback_start callback_deadline
       unresolved_cutoff delivery_cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (receiver : Validator) (mb : MetaBlockT) :
    (forall recovery_slot,
      mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    In s watched_slots ->
    mcp_mvba_fallback_chunk_causality_for_slot
      GST network_delta callback_start tr s ->
    mcp_liveness_recovery_chunk_delivery_witnesses
      tr callback_start delivery_cutoff receiver mb ->
    @honest_node Validator node_is_honest receiver ->
    In receiver validators ->
    mcp_honest_quorum validators node_is_honest ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      valid_commit_vote v
        (mkCommitVoteRecord
           s v (metablock_entries mb)
           (sign_commit_entries v s (metablock_entries mb))
           (decrypt_share v s)) = true) ->
    mcp_mvba_common_decision_between
      tr proposal_cutoff callback_start callback_deadline s mb ->
    (forall sender,
      @honest_node Validator node_is_honest sender ->
      mcp_mvba_participating_by_time
        tr proposal_cutoff sender s) ->
    (forall sender,
      @honest_node Validator node_is_honest sender ->
      mcp_mvba_valid_proposal_by_time
        tr proposal_cutoff sender s) ->
    (forall sender,
      @honest_node Validator node_is_honest sender ->
      exists ev_open,
        In ev_open tr /\
        mcp_open_slot_input_event sender s ev_open /\
        mcp_event_outputs sender (MOutputOpened s) ev_open /\
        te_time ev_open <= proposal_cutoff) ->
    (forall sender opened,
      @honest_node Validator node_is_honest sender ->
      mcp_slot_opened_by_time tr (tn_time net) sender opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall sender t,
      @honest_node Validator node_is_honest sender ->
      t <= unresolved_cutoff ->
      ~ mcp_slot_completed_by_time tr t sender (slot_number s)) ->
    (forall sender t,
      @honest_node Validator node_is_honest sender ->
      t <= unresolved_cutoff ->
      ~ mcp_slot_skipped_by_time tr t sender (slot_number s)) ->
    ~ mcp_slot_skipped_by_time
        tr delivery_cutoff receiver (slot_number s) ->
    proposal_cutoff <= callback_start ->
    callback_deadline <= unresolved_cutoff ->
    reliable_delivery_deadline
      GST network_delta callback_deadline <= delivery_cutoff ->
    delivery_cutoff <= tn_time net ->
    mcp_slot_completed_by_time
      tr delivery_cutoff receiver (slot_number s).
  Proof using All.
    intros Himplementation.
    intros Hexec Hreliable Hwatched Hchunk_causality Hrecovery_chunks
      Hreceiver_honest Hreceiver_in Hquorum Hvalid_commit Hcommon
      Hparticipating Hproposed Hopened Hopenings_scheduled
      Hnot_completed_callback Hnot_skipped_callback Hnot_skipped
      Hproposal_before_callback Hcallback_before_unresolved
      Hdelivery_cutoff Hcutoff_end.
    destruct
      (mcp_slot_completed_by_time_decision
         tr delivery_cutoff receiver (slot_number s))
      as [Hcompleted | Hnot_completed].
    {
      exact Hcompleted.
    }
    destruct Hrecovery_chunks as
      [chunk_events [Hchunk_witness Hchunk_source]].
    destruct
      (mcp_reactive_common_mvba_decision_delivery_witnesses
         (GST:=GST) (proposal_cutoff:=proposal_cutoff)
         (callback_start:=callback_start)
         (callback_deadline:=callback_deadline)
         (unresolved_cutoff:=unresolved_cutoff)
         (delivery_cutoff:=delivery_cutoff)
         watched_slots
         (tr:=tr) (net:=net) (s:=s)
         (receiver:=receiver) (mb:=mb)
         Hexec Hreliable Hwatched Hchunk_causality
         Hreceiver_honest Hreceiver_in Hcommon
         Hparticipating Hproposed Hopened Hopenings_scheduled
         Hnot_completed_callback Hnot_skipped_callback
         Hproposal_before_callback Hcallback_before_unresolved
         Hdelivery_cutoff Hcutoff_end)
      as [vote_events [Hvote_witness [Hvote_source Hvote_time]]].
    assert
      (Hreceiver_filter :
        In receiver (List.filter node_is_honest validators)).
    {
      apply List.filter_In.
      split.
      {
        exact Hreceiver_in.
      }
      {
        exact Hreceiver_honest.
      }
    }
    destruct (Hvote_witness receiver Hreceiver_filter)
      as [receiver_ev [Hreceiver_ev_in _Hreceiver_delivery]].
    set (events := vote_events ++ chunk_events).
    assert (Hevents_nonempty : events <> []).
    {
      intros Heq.
      assert (Hin_all : In receiver_ev events).
      {
        subst events.
        apply List.in_or_app.
        left.
        exact Hreceiver_ev_in.
      }
      rewrite Heq in Hin_all.
      contradiction.
    }
    destruct (mcp_liveness_event_list_latest Hevents_nonempty)
      as [latest [Hlatest_in_events Hlatest_max]].
    assert
      (Hlatest_parts : In latest vote_events \/ In latest chunk_events).
    {
      subst events.
      apply List.in_app_iff in Hlatest_in_events.
      exact Hlatest_in_events.
    }
    destruct Hlatest_parts as
      [Hlatest_vote_event | Hlatest_chunk_event].
    2: {
      destruct (Hchunk_source latest Hlatest_chunk_event)
        as [chunk_proposer [chunk_evidence [chunk_recipient
          [Hlatest_evidence Hlatest_chunk_delivery]]]].
      destruct Hlatest_chunk_delivery as
        [p [outputs [new_packets [chunk Hlatest_chunk_delivery]]]].
      destruct Hlatest_chunk_delivery as
        [Hlatest_in [Hlatest_kind [Hpacket_dst [Hpacket_body
          [Hchunk_valid [Hchunk_matches
            [Hchunk_lower Hlatest_time]]]]]]].
      assert
        (Hpacket_dst_honest : honest_node node_is_honest (tp_dst p)).
      { rewrite Hpacket_dst; exact Hreceiver_honest. }
      destruct
        (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
           (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
           (new_packets:=new_packets) latest
           Hexec Hpacket_dst_honest Hlatest_in Hlatest_kind)
        as [pre [post [net_before [net_after [st_before [st_after
          [sent [next_id [next_id' Hsplit]]]]]]]]].
      destruct Hsplit as
        [Htr [Hprefix [Hstep [Hsuffix
          [Hstate_before [Hstate_after [Hhandler _Htag]]]]]]].
      destruct (Hopened receiver Hreceiver_honest)
        as [ev_open [Hopen_in [_Hopen_input
          [Hopened_output Hopen_upper]]]].
      assert (Hopen_before_latest : te_time ev_open < te_time latest) by lia.
      assert
        (Hactive : active_participating s st_before = true).
      {
        rewrite Hpacket_dst in Hstate_before.
        destruct
          (mcp_liveness_open_output_unresolved_state_components_by_time_bound
             (tr:=tr) (pre_later:=pre) (post_later:=post)
             (ev_later:=latest) (net_before_later:=net_before)
             (net_after_later:=net_after) (net_final:=net)
             (v:=receiver) (st_later:=st_before) (bound:=delivery_cutoff)
             ev_open s Hreceiver_honest Hopen_in Hopened_output
             Htr Hprefix Hstep
             Hsuffix Hstate_before Hopen_before_latest
             (fun opened Hopened_by_time =>
                Hopenings_scheduled
                  receiver opened Hreceiver_honest Hopened_by_time)
             Hlatest_time Hnot_completed Hnot_skipped)
          as [_Hcompleted_false [_Hfinalized_false
            [_Hskipped_false Hactive]]].
        exact Hactive.
      }
      assert (Hvote_events_nonempty : vote_events <> []).
      {
        intros Heq.
        rewrite Heq in Hreceiver_ev_in.
        contradiction.
      }
      destruct (mcp_liveness_event_list_latest Hvote_events_nonempty)
        as [latest_vote [Hlatest_vote_in Hlatest_vote_max]].
      destruct (Hvote_source latest_vote Hlatest_vote_in)
        as [latest_sender [Hlatest_sender_filter Hlatest_vote_delivery]].
      destruct Hlatest_vote_delivery as
        [vote_packet [vote_outputs [vote_new_packets Hlatest_vote_delivery]]].
      destruct Hlatest_vote_delivery as
        [Hlatest_vote_trace [Hlatest_vote_kind
          [Hvote_packet_sender [Hvote_packet_src
            [Hvote_packet_dst [Hvote_packet_body Hvote_packet_sent_lower]]]]]].
      assert (Hlatest_vote_before : te_time latest_vote < te_time latest).
      {
        destruct
          (mcp_liveness_event_before_or_at_split
             (tr:=tr) (pre:=pre) (post:=post) (ev_middle:=latest)
             (net_before_middle:=net_before) (net_after_middle:=net_after)
             (net_final:=net) latest_vote Htr Hprefix Hstep Hsuffix
             Hlatest_vote_trace
             (Hlatest_max latest_vote
                (List.in_or_app _ _ _ (or_introl Hlatest_vote_in))))
          as [Heq | Hbefore].
        {
          subst latest_vote.
          pose proof
            (eq_trans (eq_sym Hlatest_kind) Hlatest_vote_kind)
            as Hkind_eq.
          pose proof
            (f_equal
               (fun kind =>
                  match kind with
                  | TimedEventDeliver packet _ _ => Some packet
                  | _ => None
                  end)
               Hkind_eq) as Hpacket_eq.
          simpl in Hpacket_eq.
          inversion Hpacket_eq.
          subst vote_packet.
          pose proof
            (eq_trans (eq_sym Hpacket_body) Hvote_packet_body)
            as Hmessage_eq.
          discriminate Hmessage_eq.
        }
        exact Hbefore.
      }
      assert (Hlatest_vote_in_pre : In latest_vote pre).
      {
        eapply mcp_liveness_event_strictly_before_split_in_prefix; eauto.
      }
      destruct
        (@timed_step_star_event_step
           McpTimedParamsT (@timed_init_network McpTimedParamsT)
           net_before pre latest_vote Hprefix Hlatest_vote_in_pre)
        as [pre_vote [between [net_before_vote [net_after_vote
          [Hpre [Hprefix_vote [Hstep_vote Hbetween]]]]]]].
      assert
        (Hinit_state :
          tn_state (@timed_init_network McpTimedParamsT) receiver =
            McpHonestState initial_mcp_local_state).
      {
        replace (tn_state (@timed_init_network McpTimedParamsT) receiver)
          with (@initial_node_state
            Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
            ByzantineData node_is_honest byzantine_init receiver)
          by reflexivity.
        unfold initial_node_state, honest_node in *.
        rewrite Hreceiver_honest.
        reflexivity.
      }
      destruct
        (mcp_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network McpTimedParamsT)
           (net':=net_before_vote) (tr:=pre_vote)
           receiver (st:=initial_mcp_local_state)
           Hprefix_vote Hinit_state)
        as [vote_st_before Hvote_state_before].
      assert
        (Hvote_packet_dst_honest :
          honest_node node_is_honest (tp_dst vote_packet)).
      { rewrite Hvote_packet_dst; exact Hreceiver_honest. }
      assert
        (Hvote_state_before_dst :
          tn_state net_before_vote (tp_dst vote_packet) =
            McpHonestState vote_st_before).
      { rewrite Hvote_packet_dst; exact Hvote_state_before. }
      destruct
        (mcp_honest_deliver_step_runs_honest_handler_with_packet_tags
           (net_before:=net_before_vote) (net_after:=net_after_vote)
           (p:=vote_packet) (outputs:=vote_outputs)
           (new_packets:=vote_new_packets) (ev:=latest_vote)
           (st_before:=vote_st_before)
           Hvote_packet_dst_honest Hstep_vote Hvote_state_before_dst
           Hlatest_vote_kind)
        as [vote_st_after [vote_sent [vote_next_id'
          [Hvote_state_after [Hvote_handler _Hvote_tag]]]]].
      assert
        (Htr_vote :
          tr = pre_vote ++ latest_vote :: between ++ latest :: post).
      {
        rewrite Htr, Hpre.
        rewrite <- app_assoc.
        reflexivity.
      }
      assert
        (Hsuffix_vote :
          @timed_step_star McpTimedParamsT net_after_vote net
            (between ++ latest :: post)).
      {
        eapply mcp_timed_step_star_app.
        { exact Hbetween. }
        econstructor; eauto.
      }
      assert (Hopen_before_vote : te_time ev_open < te_time latest_vote).
      {
        assert (Hsent_before_delivery :
          tp_sent_at vote_packet < te_time latest_vote).
        {
          eapply mcp_liveness_delivery_event_after_packet_sent.
          { exact Hexec. }
          { exact Hlatest_vote_trace. }
          { exact Hlatest_vote_kind. }
        }
        unfold mcp_liveness_mvba_proposal_cutoff in Hvote_packet_sent_lower.
        lia.
      }
      assert (Hlatest_vote_time : te_time latest_vote <= delivery_cutoff).
      {
        exact (Hvote_time latest_vote Hlatest_vote_in).
      }
      assert
        (Hactive_vote : active_participating s vote_st_before = true).
      {
        rewrite Hvote_packet_dst in Hvote_state_before_dst.
        destruct
          (mcp_liveness_open_output_unresolved_state_components_by_time_bound
             (tr:=tr) (pre_later:=pre_vote)
             (post_later:=between ++ latest :: post)
             (ev_later:=latest_vote) (net_before_later:=net_before_vote)
             (net_after_later:=net_after_vote) (net_final:=net)
             (v:=receiver) (st_later:=vote_st_before) (bound:=delivery_cutoff)
             ev_open s Hreceiver_honest Hopen_in Hopened_output Htr_vote
             Hprefix_vote Hstep_vote Hsuffix_vote Hvote_state_before_dst
             Hopen_before_vote
             (fun opened Hopened_by_time =>
                Hopenings_scheduled
                  receiver opened Hreceiver_honest Hopened_by_time)
             Hlatest_vote_time Hnot_completed Hnot_skipped)
          as [_Hcompleted_false [_Hfinalized_false
            [_Hskipped_false Hactive_vote]]].
        exact Hactive_vote.
      }
      assert
        (Hlatest_sender_in : In latest_sender validators).
      {
        apply List.filter_In in Hlatest_sender_filter as [Hmember _].
        exact Hmember.
      }
      assert
        (Hlatest_sender_honest :
          honest_node node_is_honest latest_sender).
      {
        apply List.filter_In in Hlatest_sender_filter as [_ Hhonest].
        exact Hhonest.
      }
      set (entries := metablock_entries mb).
      set
        (incoming :=
           mcp_liveness_fallback_commit_vote_for
             decrypt_share sign_fallback_entry sign_commit_entries
             s entries latest_sender).
      assert
        (Havailable_vote :
          forall v,
            In v validators ->
            node_is_honest v = true ->
            exists vote,
              In vote
                (mss_fallback_commit_votes
                   (record_fallback_commit_vote incoming
                      (get_slot_state s vote_st_before))) /\
              fallback_commit_vote_voter vote = v /\
              fallback_commit_vote_matches
                sign_fallback_entry sign_commit_entries valid_commit_vote
                s entries vote = true).
      {
        intros v Hv_in Hv_honest.
        assert (Hv_filter : In v (List.filter node_is_honest validators)).
        { apply List.filter_In; split; assumption. }
        destruct (Hvote_witness v Hv_filter)
          as [ev [Hev_in_events Hev_delivery]].
        destruct Hev_delivery as
          [p_v [outputs_v [new_packets_v Hev_delivery]]].
        destruct Hev_delivery as
          [Hev_in [Hev_kind [Hsender_v [Hsrc_v
            [Hdst_v [Hbody_v Hsent_lower_v]]]]]].
        destruct
          (mcp_liveness_event_before_or_at_split
             (tr:=tr) (pre:=pre_vote)
             (post:=between ++ latest :: post) (ev_middle:=latest_vote)
             (net_before_middle:=net_before_vote)
             (net_after_middle:=net_after_vote) (net_final:=net)
             ev Htr_vote Hprefix_vote Hstep_vote Hsuffix_vote Hev_in
             (Hlatest_vote_max ev Hev_in_events))
          as [Heq | Hev_before].
        {
          subst ev.
          rewrite Hlatest_vote_kind in Hev_kind.
          inversion Hev_kind; subst p_v.
          assert (Hv_latest : v = latest_sender) by congruence.
          subst v.
          exists
            (mcp_liveness_fallback_commit_vote_for
               decrypt_share sign_fallback_entry sign_commit_entries
               s entries latest_sender).
          split.
          {
            subst incoming.
            apply mcp_liveness_record_fallback_commit_vote_contains_incoming.
          }
          split.
          { simpl; symmetry; exact Hv_latest. }
          apply mcp_liveness_fallback_commit_vote_for_matches.
          subst entries.
            exact (Hvalid_commit latest_sender Hlatest_sender_honest).
        }
        {
          assert
            (Hmember_v : validator_member validators v = true).
          { apply validator_member_true_iff; exact Hv_in. }
          assert
            (Hvalid_v :
              valid_fallback_commit_vote
                sign_fallback_entry sign_commit_entries valid_commit_vote v
                (mcp_liveness_fallback_commit_vote_for
                   decrypt_share sign_fallback_entry sign_commit_entries
                   s entries v) = true).
          {
            apply mcp_liveness_fallback_commit_vote_for_valid.
            subst entries.
              exact (Hvalid_commit v Hv_honest).
          }
          assert (Hopen_before_v : te_time ev_open < te_time ev).
          {
            assert (Hsent_before_delivery : tp_sent_at p_v < te_time ev).
            {
              eapply mcp_liveness_delivery_event_after_packet_sent.
              { exact Hexec. }
              { exact Hev_in. }
              { exact Hev_kind. }
            }
            unfold mcp_liveness_mvba_proposal_cutoff in Hsent_lower_v.
            lia.
          }
          assert
            (Hpresent_v :
              mcp_liveness_fallback_commit_vote_present
                s (mcp_liveness_fallback_commit_vote_for
                     decrypt_share sign_fallback_entry sign_commit_entries
                     s entries v)
                vote_st_before).
          {
            eapply
              (mcp_liveness_delivered_fallback_commit_vote_present_in_later_state
                 (tr:=tr) (net:=net) (p:=p_v) (outputs:=outputs_v)
                 (new_packets:=new_packets_v) ev ev_open
                 (ev_later:=latest_vote)
                 (vote:=mcp_liveness_fallback_commit_vote_for
                   decrypt_share sign_fallback_entry sign_commit_entries
                   s entries v)
                 (bound:=delivery_cutoff) (pre_later:=pre_vote)
                 (post_later:=between ++ latest :: post)
                 (net_before_later:=net_before_vote)
                 (net_after_later:=net_after_vote)
                 (st_later:=vote_st_before)); eauto.
            { destruct Hdst_v; exact Hreceiver_honest. }
            { destruct Hdst_v; exact Hvote_state_before. }
            { simpl; destruct Hdst_v; exact Hopened_output. }
            {
              intros opened Hopened_by_time.
              destruct Hdst_v.
              exact
                (Hopenings_scheduled
                   (tp_dst p_v) opened Hreceiver_honest Hopened_by_time).
            }
            { simpl; destruct Hdst_v; exact Hnot_completed. }
            { simpl; destruct Hdst_v; exact Hnot_skipped. }
          }
          exists (mcp_liveness_fallback_commit_vote_for
            decrypt_share sign_fallback_entry sign_commit_entries
            s entries v).
          split.
          {
            apply mcp_liveness_record_fallback_commit_vote_contains_old.
            exact Hpresent_v.
          }
          split; [ reflexivity | ].
          apply mcp_liveness_fallback_commit_vote_for_matches.
          subst entries.
            exact (Hvalid_commit v Hv_honest).
        }
      }
      assert
        (Hmember_incoming :
          validator_member validators
            (fallback_commit_vote_voter incoming) = true).
      {
        subst incoming; simpl.
        apply validator_member_true_iff.
        exact Hlatest_sender_in.
      }
      assert
        (Hvalid_incoming :
          valid_fallback_commit_vote
            sign_fallback_entry sign_commit_entries valid_commit_vote
            (fallback_commit_vote_voter incoming) incoming = true).
      {
        subst incoming; simpl.
        apply mcp_liveness_fallback_commit_vote_for_valid.
        exact (Hvalid_commit latest_sender Hlatest_sender_honest).
      }
      assert
        (Hretained_after_vote :
          exists cert,
            fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries
              valid_commit_vote s entries cert = true /\
            In (RetainedFallbackCommitCertificate s entries cert)
              (mls_finalization_certificates vote_st_after)).
      {
        eapply
          (@mcp_liveness_honest_handler_fallback_commit_quorum_retains
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _ _ _ _
             validators validators_nodup node_is_honest phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries valid_chunk_message valid_vote_message
             valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote
             valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             (local_clock (tp_dst vote_packet) (te_time latest_vote))
             (tp_dst vote_packet) (tp_src vote_packet)
             incoming vote_st_before vote_st_after vote_outputs vote_sent).
        { exact Hmember_incoming. }
        { exact Hvalid_incoming. }
        { exact Hactive_vote. }
        { exact Hquorum. }
        { exact Havailable_vote. }
        {
          replace (MMsgFallbackCommitVote incoming)
            with (tp_body vote_packet).
          { exact Hvote_handler. }
        }
      }
      destruct Hretained_after_vote as
        [cert [Hcert_valid Hcert_after_vote]].
      destruct
        (mcp_liveness_timed_step_star_retained_certificates_incl_valid
           (net:=net_after_vote) (net':=net_before) (tr:=between)
           slot_at receiver (st:=vote_st_after)
           Hbetween)
        as [current_st [Hcurrent_state [Hcert_incl _Hvalid_preserved]]].
      { destruct Hvote_packet_dst; exact Hvote_state_after. }
      assert (Hcurrent_st_eq : current_st = st_before).
      {
        destruct Hpacket_dst.
        rewrite Hstate_before in Hcurrent_state.
        inversion Hcurrent_state.
        reflexivity.
      }
      subst current_st.
      assert
        (Hcert_before :
          In (RetainedFallbackCommitCertificate s entries cert)
            (mls_finalization_certificates st_before)).
      { exact (Hcert_incl _ Hcert_after_vote). }
      assert (Hmb_slot : metablock_slot mb = s).
      { exact (proj1 (proj2 Hcommon)). }
      assert
        (Hcurrent_chunk_slot :
          chunk_header_slot (chunk_message_header chunk) = s).
      {
        pose proof
          (Hchunk_witness chunk_proposer chunk_evidence Hlatest_evidence)
          as Hcurrent_witness.
        destruct (entry_root (evidence_entry chunk_evidence))
          as [root |] eqn:Hroot.
        2: {
          unfold chunk_matches_entry_for_recipient in Hchunk_matches.
          rewrite Hroot in Hchunk_matches.
          discriminate.
        }
        destruct Hcurrent_witness as [Hentry_slot _].
        unfold chunk_matches_entry_for_recipient in Hchunk_matches.
        rewrite Hroot in Hchunk_matches.
        apply decidable.bool_decide_eq_true_1 in Hchunk_matches.
        destruct Hchunk_matches as
          [_Hrecipient [Hchunk_entry_slot [_Hproposer _Hroot]]].
        rewrite Hchunk_entry_slot, Hentry_slot, Hmb_slot.
        reflexivity.
      }
      rewrite Hpacket_dst, Hpacket_body in Hhandler.
      change
        (@honest_protocol_message_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _ _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           (local_clock receiver (te_time latest)) receiver (tp_src p)
           (MMsgChunk chunk) st_before = (outputs, st_after, sent))
        in Hhandler.
      unfold honest_protocol_message_handler in Hhandler.
      rewrite Hchunk_valid in Hhandler.
      destruct
        (decidable.bool_decide
           (chunk_seen chunk
              (mss_chunks
                 (get_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    st_before)) = false)) eqn:Hnew.
      {
        set
          (recorded_st :=
             put_slot_state s
               (record_chunk
                  (decidable.bool_decide
                     (local_clock receiver (te_time latest) <= slot_deadline s))
                  chunk (get_slot_state s st_before)) st_before).
        assert
          (Hchunks_recorded :
            entries_chunk_quorums_reached
              validators (metablock_entries mb)
              (mss_chunks (get_slot_state s recorded_st)) = true).
        {
          eapply
            (mcp_liveness_entries_chunk_quorums_from_recipients
               validators_nodup).
          intros proposer evidence Hevidence.
          specialize (Hchunk_witness proposer evidence Hevidence).
          destruct (entry_root (evidence_entry evidence))
            as [root |] eqn:Hroot.
          2: { exact I. }
          destruct Hchunk_witness as
            [Hentry_slot [recipients [Hrecipients_nodup
              [Hrecipients_quorum Hrecipients]]]].
          exists recipients.
          split; [ exact Hrecipients_nodup | ].
          split; [ exact Hrecipients_quorum | ].
          intros recipient Hrecipient.
          destruct (Hrecipients recipient Hrecipient) as
            [Hrecipient_member Hchunk_presence].
          split; [ exact Hrecipient_member | ].
          destruct Hchunk_presence as
            [Hearly | [chunk_ev [Hchunk_ev_events Hchunk_delivery]]].
          {
            unfold mcp_liveness_recovery_chunk_present in Hearly.
            rewrite Hentry_slot, Hmb_slot in Hearly.
            destruct
              (Hearly Hnot_completed Hnot_skipped
                 net pre post latest net_before net_after st_before
                 Htr Hprefix Hstep Hsuffix Hcurrent_state
                 Hchunk_lower Hlatest_time)
              as [stored_chunk [Hstored Hmatches]].
            exists stored_chunk; split; [|exact Hmatches].
            subst recorded_st.
            rewrite mcp_liveness_get_put_slot_state_eq.
            apply mcp_liveness_record_chunk_preserves_chunks.
            exact Hstored.
          }
          destruct Hchunk_delivery as
            [chunk_packet [chunk_outputs [chunk_new_packets [delivered_chunk
              Hchunk_delivery]]]].
          destruct Hchunk_delivery as
            [Hchunk_ev_in [Hchunk_ev_kind [Hchunk_dst [Hchunk_body
              [Hdelivered_valid [Hdelivered_matches
                [_Hchunk_lower _Hchunk_upper]]]]]]].
          assert
            (Hdelivered_slot :
              chunk_header_slot (chunk_message_header delivered_chunk) = s).
          {
            unfold chunk_matches_entry_for_recipient in Hdelivered_matches.
            rewrite Hroot in Hdelivered_matches.
            apply decidable.bool_decide_eq_true_1 in Hdelivered_matches.
            destruct Hdelivered_matches as
              [_Hrecipient [Hchunk_entry_slot [_Hproposer _Hroot]]].
            rewrite Hchunk_entry_slot, Hentry_slot, Hmb_slot.
            reflexivity.
          }
          assert
            (Hpresent :
              In delivered_chunk
                (mss_chunks (get_slot_state s recorded_st))).
          {
            destruct
              (mcp_liveness_event_before_or_at_split
                 (tr:=tr) (pre:=pre) (post:=post) (ev_middle:=latest)
                 (net_before_middle:=net_before)
                 (net_after_middle:=net_after) (net_final:=net)
                 chunk_ev Htr Hprefix Hstep Hsuffix Hchunk_ev_in
                 (Hlatest_max chunk_ev
                    (List.in_or_app _ _ _ (or_intror Hchunk_ev_events))))
              as [Heq | Hbefore].
            {
              subst chunk_ev.
              rewrite Hlatest_kind in Hchunk_ev_kind.
              inversion Hchunk_ev_kind; subst chunk_packet.
              assert (Hdelivered_eq : delivered_chunk = chunk) by congruence.
              subst delivered_chunk.
              subst recorded_st.
              rewrite mcp_liveness_get_put_slot_state_eq.
              apply mcp_liveness_record_chunk_contains.
            }
            {
              assert
                (Hpresent_before :
                  In delivered_chunk
                    (mss_chunks
                       (get_slot_state
                          (chunk_header_slot
                             (chunk_message_header delivered_chunk))
                          st_before))).
              {
                eapply
                  (mcp_liveness_delivered_valid_chunk_present_in_later_state
                     (tr:=tr) (net:=net) (p:=chunk_packet)
                     (outputs:=chunk_outputs)
                     (new_packets:=chunk_new_packets)
                     chunk_ev (ev_later:=latest)
                     (chunk:=delivered_chunk) (pre_later:=pre)
                     (post_later:=post) (net_before_later:=net_before)
                     (net_after_later:=net_after) (st_later:=st_before));
                  eauto.
                { rewrite Hchunk_dst; exact Hreceiver_honest. }
                { rewrite Hchunk_dst.
                  exact Hcurrent_state. }
              }
              rewrite Hdelivered_slot in Hpresent_before.
              subst recorded_st.
              rewrite mcp_liveness_get_put_slot_state_eq.
              apply mcp_liveness_record_chunk_preserves_chunks.
              exact Hpresent_before.
            }
          }
          exists delivered_chunk.
          split; assumption.
        }
        assert
          (Hactive_recorded : active_participating s recorded_st = true).
        {
          unfold active_participating, slot_opened, slot_finalized,
            slot_skipped in Hactive |- *.
          subst recorded_st.
          simpl.
          rewrite mcp_liveness_get_put_slot_state_eq.
          rewrite mcp_liveness_record_chunk_preserves_finalized.
          exact Hactive.
        }
        assert
          (Hcert_recorded :
            In (RetainedFallbackCommitCertificate s entries cert)
              (mls_finalization_certificates recorded_st)).
        { subst recorded_st; simpl; exact Hcert_before. }
        assert
          (Hready_recorded :
            retained_finalization_recovery_ready
              validators sign_fallback_entry sign_commit_entries
              valid_commit_vote valid_fast_commit_certificate
              (RetainedFallbackCommitCertificate s entries cert)
              recorded_st = true).
        {
          unfold retained_finalization_recovery_ready.
          change
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote s entries cert &&
             entries_chunk_quorums_reached
               validators entries
               (mss_chunks (get_slot_state s recorded_st)) = true).
          subst entries.
          rewrite Hcert_valid, Hchunks_recorded.
          reflexivity.
        }
        rewrite Hcurrent_chunk_slot, Hactive in Hhandler.
        simpl in Hhandler.
        fold recorded_st in Hhandler.
        assert
          (Hcompleted_output :
            In (MOutputCompleted (slot_number s)) outputs).
        {
          eapply
            (mcp_liveness_continue_with_ready_retained_certificate_completes
               validators_nodup decrypt_share (s:=s)
               (valid_chunk_message:=valid_chunk_message)
               (st':=st_after) (outs:=outputs) (sent:=sent)
               receiver
               (RetainedFallbackCommitCertificate s entries cert)).
          { exact Hactive_recorded. }
          { exact Hcert_recorded. }
          { reflexivity. }
          { exact Hready_recorded. }
          {
            destruct (mcp_liveness_initialized_honest_local_chunks_valid
              (tr:=pre) (net:=net_before) (v:=receiver) Hprefix Hreceiver_honest)
              as [st_valid [Hstate_valid Hvalid]].
            change (@tn_state McpTimedParamsT net_before receiver =
              McpHonestState st_valid) in Hstate_valid.
            pose proof (eq_trans (eq_sym Hstate_valid) Hcurrent_state) as Heq.
            injection Heq as Heq. subst st_valid.
            subst recorded_st.
            eapply mcp_liveness_put_slot_state_preserves_local_chunks_valid.
            { exact Hvalid. }
            apply mcp_liveness_record_chunk_preserves_chunks_valid;
              [exact Hchunk_valid|apply Hvalid].
          }
          {
            intros selected Hselected Hselected_slot.
            eapply (mcp_recovery_implementation_before_suffix slot_at receiver selected);
              [exact (Himplementation s)| |exact Hcurrent_state|
               exact Hselected|exact Hselected_slot].
            econstructor; [exact Hstep|exact Hsuffix].
          }
          { exact Hhandler. }
        }
        exists latest.
        split; [ exact Hlatest_in | ].
        split; [ exact Hlatest_time | ].
        unfold mcp_event_outputs.
        destruct latest as [latest_time latest_kind].
        cbn in Hlatest_kind |- *.
        subst latest_kind.
        split; assumption.
      }
      {
        assert
          (Hchunks_before :
            entries_chunk_quorums_reached
              validators (metablock_entries mb)
              (mss_chunks (get_slot_state s st_before)) = true).
        {
          eapply
            (mcp_liveness_entries_chunk_quorums_from_recipients
               validators_nodup).
          intros proposer evidence Hevidence.
          specialize (Hchunk_witness proposer evidence Hevidence).
          destruct (entry_root (evidence_entry evidence))
            as [root |] eqn:Hroot.
          2: { exact I. }
          destruct Hchunk_witness as
            [Hentry_slot [recipients [Hrecipients_nodup
              [Hrecipients_quorum Hrecipients]]]].
          exists recipients.
          split; [ exact Hrecipients_nodup | ].
          split; [ exact Hrecipients_quorum | ].
          intros recipient Hrecipient.
          destruct (Hrecipients recipient Hrecipient) as
            [Hrecipient_member Hchunk_presence].
          split; [ exact Hrecipient_member | ].
          destruct Hchunk_presence as
            [Hearly | [chunk_ev [Hchunk_ev_events Hchunk_delivery]]].
          {
            unfold mcp_liveness_recovery_chunk_present in Hearly.
            rewrite Hentry_slot, Hmb_slot in Hearly.
            destruct
              (Hearly Hnot_completed Hnot_skipped
                 net pre post latest net_before net_after st_before
                 Htr Hprefix Hstep Hsuffix Hcurrent_state
                 Hchunk_lower Hlatest_time)
              as [stored_chunk [Hstored Hmatches]].
            exists stored_chunk; split; assumption.
          }
          destruct Hchunk_delivery as
            [chunk_packet [chunk_outputs [chunk_new_packets [delivered_chunk
              Hchunk_delivery]]]].
          destruct Hchunk_delivery as
            [Hchunk_ev_in [Hchunk_ev_kind [Hchunk_dst [Hchunk_body
              [Hdelivered_valid [Hdelivered_matches
                [_Hchunk_lower _Hchunk_upper]]]]]]].
          assert
            (Hdelivered_slot :
              chunk_header_slot (chunk_message_header delivered_chunk) = s).
          {
            unfold chunk_matches_entry_for_recipient in Hdelivered_matches.
            rewrite Hroot in Hdelivered_matches.
            apply decidable.bool_decide_eq_true_1 in Hdelivered_matches.
            destruct Hdelivered_matches as
              [_Hrecipient [Hchunk_entry_slot [_Hproposer _Hroot]]].
            rewrite Hchunk_entry_slot, Hentry_slot, Hmb_slot.
            reflexivity.
          }
          assert
            (Hpresent :
              In delivered_chunk
                (mss_chunks (get_slot_state s st_before))).
          {
            destruct
              (mcp_liveness_event_before_or_at_split
                 (tr:=tr) (pre:=pre) (post:=post) (ev_middle:=latest)
                 (net_before_middle:=net_before)
                 (net_after_middle:=net_after) (net_final:=net)
                 chunk_ev Htr Hprefix Hstep Hsuffix Hchunk_ev_in
                 (Hlatest_max chunk_ev
                    (List.in_or_app _ _ _ (or_intror Hchunk_ev_events))))
              as [Heq | Hbefore].
            {
              subst chunk_ev.
              rewrite Hlatest_kind in Hchunk_ev_kind.
              inversion Hchunk_ev_kind; subst chunk_packet.
              assert (Hdelivered_eq : delivered_chunk = chunk) by congruence.
              subst delivered_chunk.
              apply mcp_liveness_chunk_seen_true_in.
              destruct
                (chunk_seen chunk (mss_chunks (get_slot_state s st_before)))
                eqn:Hseen.
              { reflexivity. }
              exfalso.
              apply decidable.bool_decide_eq_false_1 in Hnew.
              rewrite Hcurrent_chunk_slot in Hnew.
              apply Hnew.
              exact Hseen.
            }
            {
              assert
                (Hpresent_before :
                  In delivered_chunk
                    (mss_chunks
                       (get_slot_state
                          (chunk_header_slot
                             (chunk_message_header delivered_chunk))
                          st_before))).
              {
                eapply
                  (mcp_liveness_delivered_valid_chunk_present_in_later_state
                     (tr:=tr) (net:=net) (p:=chunk_packet)
                     (outputs:=chunk_outputs)
                     (new_packets:=chunk_new_packets)
                     chunk_ev (ev_later:=latest)
                     (chunk:=delivered_chunk) (pre_later:=pre)
                     (post_later:=post) (net_before_later:=net_before)
                     (net_after_later:=net_after) (st_later:=st_before));
                  eauto.
                { rewrite Hchunk_dst; exact Hreceiver_honest. }
                { rewrite Hchunk_dst.
                  exact Hcurrent_state. }
              }
              rewrite Hdelivered_slot in Hpresent_before.
              exact Hpresent_before.
            }
          }
          exists delivered_chunk.
          split; assumption.
        }
        assert
          (Hready_before :
            retained_finalization_recovery_ready
              validators sign_fallback_entry sign_commit_entries
              valid_commit_vote valid_fast_commit_certificate
              (RetainedFallbackCommitCertificate s entries cert)
              st_before = true).
        {
          unfold retained_finalization_recovery_ready.
          change
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote s entries cert &&
             entries_chunk_quorums_reached
               validators entries
               (mss_chunks (get_slot_state s st_before)) = true).
          subst entries.
          rewrite Hcert_valid, Hchunks_before.
          reflexivity.
        }
        rewrite Hcurrent_chunk_slot, Hactive in Hhandler.
        simpl in Hhandler.
        assert
          (Hcompleted_output :
            In (MOutputCompleted (slot_number s)) outputs).
        {
          eapply
            (mcp_liveness_continue_with_ready_retained_certificate_completes
               validators_nodup decrypt_share (s:=s)
               (valid_chunk_message:=valid_chunk_message)
               (st':=st_after) (outs:=outputs) (sent:=sent)
               receiver
               (RetainedFallbackCommitCertificate s entries cert)).
          { exact Hactive. }
          { exact Hcert_before. }
          { reflexivity. }
          { exact Hready_before. }
          {
            destruct (mcp_liveness_initialized_honest_local_chunks_valid
              (tr:=pre) (net:=net_before) (v:=receiver) Hprefix Hreceiver_honest)
              as [st_valid [Hstate_valid Hvalid]].
            change (@tn_state McpTimedParamsT net_before receiver =
              McpHonestState st_valid) in Hstate_valid.
            pose proof (eq_trans (eq_sym Hstate_valid) Hcurrent_state) as Heq.
            injection Heq as Heq. subst st_valid. exact Hvalid.
          }
          {
            intros selected Hselected Hselected_slot.
            eapply (mcp_recovery_implementation_before_suffix slot_at receiver selected);
              [exact (Himplementation s)| |exact Hcurrent_state|
               exact Hselected|exact Hselected_slot].
            econstructor; [exact Hstep|exact Hsuffix].
          }
          { exact Hhandler. }
        }
        exists latest.
        split; [ exact Hlatest_in | ].
        split; [ exact Hlatest_time | ].
        unfold mcp_event_outputs.
        destruct latest as [latest_time latest_kind].
        cbn in Hlatest_kind |- *.
        subst latest_kind.
        split; assumption.
      }
    }
    destruct (Hvote_source latest Hlatest_vote_event)
      as [latest_sender [Hlatest_sender_filter Hlatest_delivery]].
    destruct Hlatest_delivery as
      [p [outputs [new_packets Hlatest_delivery]]].
    destruct Hlatest_delivery as
      [Hlatest_in [Hlatest_kind [Hpacket_sender [Hpacket_src
        [Hpacket_dst [Hpacket_body Hpacket_sent_lower]]]]]].
    assert
      (Hlatest_sender_in : In latest_sender validators).
    {
      apply List.filter_In in Hlatest_sender_filter as [Hmember _].
      exact Hmember.
    }
    assert
      (Hlatest_sender_honest :
        honest_node node_is_honest latest_sender).
    {
      apply List.filter_In in Hlatest_sender_filter as [_ Hhonest].
      exact Hhonest.
    }
    assert
      (Hpacket_dst_honest : honest_node node_is_honest (tp_dst p)).
    {
      rewrite Hpacket_dst.
      exact Hreceiver_honest.
    }
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=p) (outputs:=outputs)
         (new_packets:=new_packets) latest
         Hexec Hpacket_dst_honest Hlatest_in Hlatest_kind)
      as [pre [post [net_before [net_after [st_before [st_after
        [sent [next_id [next_id' Hsplit]]]]]]]]].
    destruct Hsplit as
      [Htr [Hprefix [Hstep [Hsuffix
        [Hstate_before [Hstate_after [Hhandler _Htag]]]]]]].
    destruct (Hopened receiver Hreceiver_honest)
      as [ev_open [Hopen_in [_Hopen_input
        [Hopened_output Hopen_upper]]]].
    assert (Hcallback_before_latest : callback_start < te_time latest).
    {
      assert (Hsent_before_delivery : tp_sent_at p < te_time latest).
      {
        eapply mcp_liveness_delivery_event_after_packet_sent.
        {
          exact Hexec.
        }
        {
          exact Hlatest_in.
        }
        {
          exact Hlatest_kind.
        }
      }
      lia.
    }
    assert (Hopen_before_latest : te_time ev_open < te_time latest) by lia.
    assert
      (Hlatest_time : te_time latest <= delivery_cutoff).
    {
      exact (Hvote_time latest Hlatest_vote_event).
    }
    assert
      (Hactive : active_participating s st_before = true).
    {
      destruct Hpacket_dst.
      destruct
        (mcp_liveness_open_output_unresolved_state_components_by_time_bound
           (tr:=tr) (pre_later:=pre) (post_later:=post)
           (ev_later:=latest) (net_before_later:=net_before)
           (net_after_later:=net_after) (net_final:=net)
           (v:=tp_dst p) (st_later:=st_before) (bound:=delivery_cutoff)
           ev_open s Hreceiver_honest Hopen_in Hopened_output Htr Hprefix Hstep
           Hsuffix Hstate_before Hopen_before_latest
           (fun opened Hopened_by_time =>
              Hopenings_scheduled
                (tp_dst p) opened Hreceiver_honest Hopened_by_time)
           Hlatest_time Hnot_completed Hnot_skipped)
        as [_Hcompleted_false [_Hfinalized_false
          [_Hskipped_false Hactive]]].
      exact Hactive.
    }
    set (entries := metablock_entries mb).
    set
      (incoming :=
         mcp_liveness_fallback_commit_vote_for
           decrypt_share sign_fallback_entry sign_commit_entries
           s entries latest_sender).
    assert
      (Havailable :
        forall v,
          In v validators ->
          node_is_honest v = true ->
          exists vote,
            In vote
              (mss_fallback_commit_votes
                 (record_fallback_commit_vote incoming
                    (get_slot_state s st_before))) /\
            fallback_commit_vote_voter vote = v /\
            fallback_commit_vote_matches
              sign_fallback_entry sign_commit_entries valid_commit_vote s entries vote = true).
    {
      intros v Hv_in Hv_honest.
      assert (Hv_filter : In v (List.filter node_is_honest validators)).
      {
        apply List.filter_In.
        split; assumption.
      }
      destruct (Hvote_witness v Hv_filter)
        as [ev [Hev_in_events Hev_delivery]].
      destruct Hev_delivery as
        [p_v [outputs_v [new_packets_v Hev_delivery]]].
      destruct Hev_delivery as
        [Hev_in [Hev_kind [Hsender_v [Hsrc_v
          [Hdst_v [Hbody_v Hsent_lower_v]]]]]].
      destruct
        (mcp_liveness_event_before_or_at_split
           (tr:=tr) (pre:=pre) (post:=post) (ev_middle:=latest)
           (net_before_middle:=net_before) (net_after_middle:=net_after)
           (net_final:=net) ev Htr Hprefix Hstep Hsuffix Hev_in
           (Hlatest_max ev (List.in_or_app _ _ _ (or_introl Hev_in_events))))
        as [Heq | Hev_before].
      {
        subst ev.
        rewrite Hlatest_kind in Hev_kind.
        inversion Hev_kind.
        subst p_v.
        clear Hev_kind.
        assert (Hv_latest : v = latest_sender) by congruence.
        subst v.
        assert
          (Hvote_eq :
            mcp_liveness_fallback_commit_vote_for
              decrypt_share sign_fallback_entry sign_commit_entries
              s entries latest_sender = incoming).
        {
          subst incoming entries.
          congruence.
        }
        exists
          (mcp_liveness_fallback_commit_vote_for
             decrypt_share sign_fallback_entry sign_commit_entries
             s entries latest_sender).
        split.
        {
          rewrite Hvote_eq.
          apply mcp_liveness_record_fallback_commit_vote_contains_incoming.
        }
        split.
        {
          simpl.
          symmetry.
          exact Hv_latest.
        }
        {
          apply mcp_liveness_fallback_commit_vote_for_matches.
          subst entries.
            exact (Hvalid_commit latest_sender Hlatest_sender_honest).
        }
      }
      {
        assert
          (Hmember_v :
            validator_member validators v = true).
        {
          apply validator_member_true_iff.
          exact Hv_in.
        }
        assert
          (Hvalid_v :
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote v
              (mcp_liveness_fallback_commit_vote_for
                 decrypt_share sign_fallback_entry sign_commit_entries
                 s entries v) = true).
        {
          apply mcp_liveness_fallback_commit_vote_for_valid.
          subst entries.
            exact (Hvalid_commit v Hv_honest).
        }
        assert (Hopen_before_v : te_time ev_open < te_time ev).
        {
          assert (Hsent_before_delivery : tp_sent_at p_v < te_time ev).
          {
            eapply mcp_liveness_delivery_event_after_packet_sent.
            {
              exact Hexec.
            }
            {
              exact Hev_in.
            }
            {
              exact Hev_kind.
            }
          }
          unfold mcp_liveness_mvba_proposal_cutoff in Hsent_lower_v.
          lia.
        }
        assert
          (Hpresent_v :
            mcp_liveness_fallback_commit_vote_present
              s (mcp_liveness_fallback_commit_vote_for
                   decrypt_share sign_fallback_entry sign_commit_entries
                   s entries v)
              st_before).
        {
          eapply
            (mcp_liveness_delivered_fallback_commit_vote_present_in_later_state
               (tr:=tr) (net:=net) (p:=p_v) (outputs:=outputs_v)
               (new_packets:=new_packets_v) ev ev_open
               (ev_later:=latest)
               (vote:=mcp_liveness_fallback_commit_vote_for
                 decrypt_share sign_fallback_entry sign_commit_entries
                 s entries v)
               (bound:=delivery_cutoff) (pre_later:=pre) (post_later:=post)
               (net_before_later:=net_before)
               (net_after_later:=net_after) (st_later:=st_before));
            eauto.
          {
            destruct Hdst_v.
            exact Hreceiver_honest.
          }
          {
            pose proof
              (eq_trans Hpacket_dst (eq_sym Hdst_v)) as Hdst_eq.
            exact
              (eq_trans
                 (eq_sym (f_equal (tn_state net_before) Hdst_eq))
                 Hstate_before).
          }
          {
            simpl.
            destruct Hdst_v.
            exact Hopened_output.
          }
          {
            intros opened Hopened_by_time.
            destruct Hdst_v.
            exact
              (Hopenings_scheduled
                 (tp_dst p_v) opened Hreceiver_honest Hopened_by_time).
          }
          {
            simpl.
            destruct Hdst_v.
            exact Hnot_completed.
          }
          {
            simpl.
            destruct Hdst_v.
            exact Hnot_skipped.
          }
        }
        exists (mcp_liveness_fallback_commit_vote_for
          decrypt_share sign_fallback_entry sign_commit_entries
          s entries v).
        split.
        {
          apply mcp_liveness_record_fallback_commit_vote_contains_old.
          exact Hpresent_v.
        }
        split.
        {
          reflexivity.
        }
        {
          apply mcp_liveness_fallback_commit_vote_for_matches.
          subst entries.
            exact (Hvalid_commit v Hv_honest).
        }
      }
    }
    assert (Hmb_slot : metablock_slot mb = s).
    {
      exact (proj1 (proj2 Hcommon)).
    }
    assert
      (Hchunks_before_latest :
        entries_chunk_quorums_reached
          validators (metablock_entries mb)
          (mss_chunks (get_slot_state s st_before)) = true).
    {
      eapply
        (mcp_liveness_entries_chunk_quorums_from_recipients
           validators_nodup).
      intros proposer evidence Hevidence.
      specialize (Hchunk_witness proposer evidence Hevidence).
      destruct (entry_root (evidence_entry evidence)) as [root |] eqn:Hroot.
      2: { exact I. }
      destruct Hchunk_witness as
        [Hentry_slot [recipients [Hrecipients_nodup
          [Hrecipients_quorum Hrecipients]]]].
      exists recipients.
      split.
      {
        exact Hrecipients_nodup.
      }
      split.
      {
        exact Hrecipients_quorum.
      }
      intros recipient Hrecipient.
      destruct (Hrecipients recipient Hrecipient) as
        [Hrecipient_member Hchunk_presence].
      split; [ exact Hrecipient_member | ].
      destruct Hchunk_presence as
        [Hearly | [chunk_ev [Hchunk_ev_events Hchunk_delivery]]].
      {
        unfold mcp_liveness_recovery_chunk_present in Hearly.
        rewrite Hentry_slot, Hmb_slot in Hearly.
        destruct
          (Hearly Hnot_completed Hnot_skipped
             net pre post latest net_before net_after st_before
             Htr Hprefix Hstep Hsuffix
             ltac:(destruct Hpacket_dst; exact Hstate_before)
             Hcallback_before_latest Hlatest_time)
          as [stored_chunk [Hstored Hmatches]].
        exists stored_chunk; split; assumption.
      }
      destruct Hchunk_delivery as
        [chunk_packet [chunk_outputs [chunk_new_packets [chunk
          Hchunk_delivery]]]].
      destruct Hchunk_delivery as
        [Hchunk_ev_in [Hchunk_ev_kind [Hchunk_dst [Hchunk_body
          [Hchunk_valid [Hchunk_matches
            [_Hchunk_lower Hchunk_upper]]]]]]].
      assert (Hchunk_ev_before : te_time chunk_ev < te_time latest).
      {
        destruct
          (mcp_liveness_event_before_or_at_split
             (tr:=tr) (pre:=pre) (post:=post) (ev_middle:=latest)
             (net_before_middle:=net_before) (net_after_middle:=net_after)
             (net_final:=net) chunk_ev Htr Hprefix Hstep Hsuffix
             Hchunk_ev_in
             (Hlatest_max chunk_ev
                (List.in_or_app _ _ _ (or_intror Hchunk_ev_events))))
          as [Heq | Hbefore].
        {
          subst chunk_ev.
          pose proof
            (eq_trans (eq_sym Hlatest_kind) Hchunk_ev_kind)
            as Hkind_eq.
          pose proof
            (f_equal
               (fun kind =>
                  match kind with
                  | TimedEventDeliver packet _ _ => Some packet
                  | _ => None
                  end)
               Hkind_eq) as Hpacket_eq.
          simpl in Hpacket_eq.
          inversion Hpacket_eq.
          subst chunk_packet.
          pose proof
            (eq_trans (eq_sym Hpacket_body) Hchunk_body)
            as Hmessage_eq.
          discriminate Hmessage_eq.
        }
        {
          exact Hbefore.
        }
      }
      assert
        (Hchunk_present :
          In chunk
            (mss_chunks
               (get_slot_state
                  (chunk_header_slot (chunk_message_header chunk))
                  st_before))).
      {
        eapply
          (mcp_liveness_delivered_valid_chunk_present_in_later_state
             (tr:=tr) (net:=net) (p:=chunk_packet)
             (outputs:=chunk_outputs) (new_packets:=chunk_new_packets)
             chunk_ev (ev_later:=latest)
             (chunk:=chunk) (pre_later:=pre) (post_later:=post)
             (net_before_later:=net_before) (net_after_later:=net_after)
             (st_later:=st_before)); eauto.
        {
          rewrite Hchunk_dst.
          exact Hreceiver_honest.
        }
        {
          pose proof
            (eq_trans Hpacket_dst (eq_sym Hchunk_dst)) as Hdst_eq.
          exact
            (eq_trans
               (eq_sym (f_equal (tn_state net_before) Hdst_eq))
               Hstate_before).
        }
      }
      assert
        (Hchunk_slot :
          chunk_header_slot (chunk_message_header chunk) = s).
      {
        unfold chunk_matches_entry_for_recipient in Hchunk_matches.
        rewrite Hroot in Hchunk_matches.
        apply decidable.bool_decide_eq_true_1 in Hchunk_matches.
        destruct Hchunk_matches as
          [_Hrecipient [Hchunk_entry_slot
            [_Hproposer _Hroot]]].
        rewrite Hchunk_entry_slot.
        rewrite Hentry_slot.
        exact Hmb_slot.
      }
      exists chunk.
      split.
      {
        rewrite Hchunk_slot in Hchunk_present.
        exact Hchunk_present.
      }
      {
        exact Hchunk_matches.
      }
    }
    assert
      (Hmember_incoming :
        validator_member validators
          (fallback_commit_vote_voter incoming) = true).
    {
      subst incoming.
      simpl.
      apply validator_member_true_iff.
      exact Hlatest_sender_in.
    }
    assert
      (Hvalid_incoming :
        valid_fallback_commit_vote
          sign_fallback_entry sign_commit_entries
          valid_commit_vote
          (fallback_commit_vote_voter incoming) incoming = true).
    {
      subst incoming.
      simpl.
      apply mcp_liveness_fallback_commit_vote_for_valid.
      exact (Hvalid_commit latest_sender Hlatest_sender_honest).
    }
    assert
      (Hcompleted_output :
        In (MOutputCompleted (slot_number s)) outputs).
    {
      eapply
        (@mcp_liveness_honest_handler_fallback_commit_quorum_completes
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _ _
           validators validators_nodup node_is_honest phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           (local_clock (tp_dst p) (te_time latest))
           (tp_dst p) (tp_src p) incoming st_before
           st_after outputs sent).
      { exact Hmember_incoming. }
      { exact Hvalid_incoming. }
      { exact Hactive. }
      { exact Hchunks_before_latest. }
      { exact Hquorum. }
      { exact Havailable. }
      {
        destruct (mcp_liveness_initialized_honest_local_chunks_valid
          (tr:=pre) (net:=net_before) (v:=tp_dst p) Hprefix
          ltac:(rewrite Hpacket_dst; exact Hreceiver_honest))
          as [st_valid [Hstate_valid Hvalid]].
        pose proof (eq_trans (eq_sym Hstate_valid) Hstate_before) as Heq.
        injection Heq as Heq. subst st_valid. exact Hvalid.
      }
      {
        intros selected Hselected Hselected_slot.
        eapply (mcp_recovery_implementation_before_suffix
          slot_at (tp_dst p) selected);
          [exact (Himplementation _)|exact Hsuffix|exact Hstate_after|
           exact Hselected|exact Hselected_slot].
      }
      {
        replace (MMsgFallbackCommitVote incoming) with (tp_body p).
        exact Hhandler.
      }
    }
    exists latest.
    split.
    {
      exact Hlatest_in.
    }
    split.
    {
      exact Hlatest_time.
    }
    {
      unfold mcp_event_outputs.
      destruct latest as [latest_time latest_kind].
      cbn in Hlatest_kind |-.
      subst latest_kind.
      split.
      {
        exact Hpacket_dst.
      }
      {
        exact Hcompleted_output.
      }
    }
  Qed.

  (**
    End-to-end unresolved-branch progress for one opened Chorus slot.

    Every honest validator has already opened [s].  If no honest validator has
    completed or skipped it through the MVBA callback horizon, the executable
    vote and fallback handlers construct valid MVBA inputs, the distributed
    MVBA contract returns one common certified value, and reliable delivery of
    the resulting fallback-commit votes makes [receiver] complete [s].

    The negative completion premises are a proof case, not environment
    assumptions: a caller first checks whether an earlier completion exists
    and uses commit-evidence propagation in that branch.
  *)
  Lemma mcp_reactive_opened_unresolved_slot_completes_receiver
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot
              (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (fast_metablock_mvba_valid :
        forall mb,
          valid_fast_metablock mb = true ->
          valid_mvba_input mb = true)
      (fast_metablock_shape :
        forall phase_slot mb,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          mcp_fast_metablock_fast_qc_shape
            validators phase_slot mb)
      (fallback_aggregation_complete :
        forall phase_slot votes,
          @mcp_contains_fallback_quorum_for_slot
            Validator Root Sig validators valid_fallback_vote
            phase_slot votes ->
          exists mb,
            try_fallback_metablock phase_slot votes = Some mb /\
            metablock_for_slot phase_slot mb = true /\
            valid_mvba_input mb = true)
      (GST timer_lag open_deadline proposal_cutoff
       mvba_latency callback_deadline delivery_cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (receiver : Validator) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    mcp_fast_block_honest_vote_causality_for_slot tr s ->
    mcp_mvba_fallback_chunk_causality_for_slot
      GST network_delta (Nat.max proposal_cutoff GST) tr s ->
    mcp_honest_quorum validators node_is_honest ->
    @honest_node Validator node_is_honest receiver ->
    In receiver validators ->
    In s watched_slots ->
    (exists proposer, In proposer (slot_proposers s)) ->
    GST <= slot_deadline s ->
    open_deadline + clock_epsilon <= slot_deadline s ->
    network_delta + 2 * clock_epsilon + timer_lag + 1 <= phase_gap ->
    (forall v,
      In v validators ->
      @honest_node Validator node_is_honest v ->
      exists ev_open,
        In ev_open tr /\
        mcp_open_slot_input_event v s ev_open /\
        mcp_event_outputs v (MOutputOpened s) ev_open /\
        te_time ev_open <= open_deadline) ->
    (forall v opened,
      @honest_node Validator node_is_honest v ->
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall v t,
      @honest_node Validator node_is_honest v ->
      t <= callback_deadline ->
      ~ mcp_slot_completed_by_time tr t v (slot_number s)) ->
    (forall v t,
      @honest_node Validator node_is_honest v ->
      t <= callback_deadline ->
      ~ mcp_slot_skipped_by_time tr t v (slot_number s)) ->
    ~ mcp_slot_skipped_by_time
        tr delivery_cutoff receiver (slot_number s) ->
    (forall v phase_slot slot_state,
      @honest_node Validator node_is_honest v ->
      valid_vote_message v
        (vote_message_for decrypt_share sign_entry
           v phase_slot slot_state) = true) ->
    (forall v phase_slot entries,
      @honest_node Validator node_is_honest v ->
      valid_commit_vote v
        (mkCommitVoteRecord
           phase_slot v entries
           (sign_commit_entries v phase_slot entries)
           (decrypt_share v phase_slot)) = true) ->
    mcp_honest_fallback_packets_verify tr ->
    Nat.max
        open_deadline
        (mcp_timer_deadline
           network_delta phase_gap clock_epsilon (MTimerMvba s) +
         clock_epsilon) +
      timer_lag <= proposal_cutoff ->
    proposal_cutoff <= callback_deadline ->
    callback_deadline <= tn_time net ->
    (forall phase_slot cutoff deadline,
      mcp_mvba_honest_participant_by_time
        tr cutoff phase_slot ->
      mcp_mvba_all_participating_honest_proposed_by_time
        tr cutoff phase_slot ->
      Nat.max cutoff GST + mvba_latency <= deadline ->
      exists mb,
        mcp_mvba_common_decision_between
          tr cutoff (Nat.max cutoff GST) deadline phase_slot mb) ->
    Nat.max proposal_cutoff GST + mvba_latency <= callback_deadline ->
    reliable_delivery_deadline
      GST network_delta callback_deadline <= delivery_cutoff ->
    delivery_cutoff <= tn_time net ->
    (forall mb,
      mcp_mvba_common_decision_between
        tr proposal_cutoff (Nat.max proposal_cutoff GST)
        callback_deadline s mb ->
      mcp_liveness_recovery_chunk_delivery_witnesses
        tr (Nat.max proposal_cutoff GST) delivery_cutoff receiver mb) ->
    mcp_slot_completed_by_time
      tr delivery_cutoff receiver (slot_number s).
  Proof using All.
    intros Himplementation.
    intros Hexec Hclock Hreliable Hcausal Hchunk_causality
      Hquorum Hreceiver_honest
      Hreceiver_in Hwatched Hproposer Hgst Hopen_before_deadline
      Hphase_gap Hopened Hopenings_scheduled Hnot_completed
      Hnot_skipped Hreceiver_not_skipped Hvalid_vote Hvalid_commit Htrace
      Hproposal_cutoff Hproposal_before_callback Hcallback_end
      Hmvba Hmvba_deadline Hdelivery_deadline Hdelivery_end Hrecovery.
    assert
      (Hnot_completed_proposal :
        forall v,
          @honest_node Validator node_is_honest v ->
          ~ mcp_slot_completed_by_time
              tr proposal_cutoff v (slot_number s)).
    {
      intros v Hhonest.
      exact
        (Hnot_completed
           v proposal_cutoff Hhonest Hproposal_before_callback).
    }
    assert
      (Hnot_skipped_proposal :
        forall v,
          @honest_node Validator node_is_honest v ->
          ~ mcp_slot_skipped_by_time
              tr proposal_cutoff v (slot_number s)).
    {
      intros v Hhonest.
      exact
        (Hnot_skipped
           v proposal_cutoff Hhonest Hproposal_before_callback).
    }
    assert
      (Hproposed :
        forall v,
          @honest_node Validator node_is_honest v ->
          mcp_mvba_valid_proposal_by_time
            tr proposal_cutoff v s).
    {
      intros v Hhonest.
      eapply
        (mcp_reactive_opened_slot_proposes_valid_mvba_by_cutoff
           fast_metablock_merge_usable fast_metablock_mvba_valid
           fast_metablock_shape fallback_aggregation_complete
           (GST:=GST) (timer_lag:=timer_lag)
           (open_deadline:=open_deadline)
           (progress_cutoff:=proposal_cutoff)
           (watched_slots:=watched_slots)
           (tr:=tr) (net:=net) (dst:=v));
        eauto.
      lia.
    }
    assert
      (Hparticipating :
        forall v,
          @honest_node Validator node_is_honest v ->
          mcp_mvba_participating_by_time
            tr proposal_cutoff v s).
    {
      intros v Hhonest.
      split.
      {
        destruct (Hopened v (validators_all v) Hhonest)
          as [ev_open
            [Hin_open [_Hinput [Hopened_output Hopen_upper]]]].
        exists ev_open.
        split; [exact Hin_open |].
        split.
        {
          eapply Nat.le_trans.
          {
            exact Hopen_upper.
          }
          eapply Nat.le_trans.
          {
            apply Nat.le_max_l.
          }
          eapply Nat.le_trans.
          {
            apply Nat.le_add_r.
          }
          {
            exact Hproposal_cutoff.
          }
        }
        {
          exact Hopened_output.
        }
      }
      split.
      {
        exact (Hnot_completed_proposal v Hhonest).
      }
      {
        exact (Hnot_skipped_proposal v Hhonest).
      }
    }
    destruct
      (mcp_reactive_opened_slot_reaches_common_mvba_decision
         fast_metablock_merge_usable fast_metablock_mvba_valid
         fast_metablock_shape fallback_aggregation_complete
         (GST:=GST) (timer_lag:=timer_lag)
         (open_deadline:=open_deadline)
         (proposal_cutoff:=proposal_cutoff)
         mvba_latency
         (callback_deadline:=callback_deadline)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (participant:=receiver)
         Himplementation Hexec Hclock Hreliable Hcausal Hquorum Hreceiver_honest
         Hwatched Hproposer Hgst Hopen_before_deadline Hphase_gap
         Hopened Hopenings_scheduled Hnot_completed_proposal
         Hnot_skipped_proposal Hvalid_vote Htrace
         Hproposal_cutoff
         (Nat.le_trans _ _ _
            Hproposal_before_callback Hcallback_end)
         Hmvba Hmvba_deadline)
      as [mb Hcommon].
    assert
      (Hopened_proposal :
        forall sender,
          @honest_node Validator node_is_honest sender ->
          exists ev_open,
            In ev_open tr /\
            mcp_open_slot_input_event sender s ev_open /\
            mcp_event_outputs sender (MOutputOpened s) ev_open /\
            te_time ev_open <= proposal_cutoff).
    {
      intros sender Hhonest.
      destruct (Hopened sender (validators_all sender) Hhonest)
        as [ev_open [Hin_open [Hinput [Hopened_output Hopen_upper]]]].
      exists ev_open.
      repeat split.
      {
        exact Hin_open.
      }
      {
        exact Hinput.
      }
      {
        exact Hopened_output.
      }
      {
        eapply Nat.le_trans.
        {
          exact Hopen_upper.
        }
        eapply Nat.le_trans.
        {
          apply Nat.le_max_l.
        }
        eapply Nat.le_trans.
        {
          apply Nat.le_add_r.
        }
        {
          exact Hproposal_cutoff.
        }
      }
    }
    exact
      (mcp_reactive_common_mvba_decision_completes_receiver
         (GST:=GST) (proposal_cutoff:=proposal_cutoff)
         (callback_start:=Nat.max proposal_cutoff GST)
         (callback_deadline:=callback_deadline)
         (unresolved_cutoff:=callback_deadline)
         (delivery_cutoff:=delivery_cutoff)
         watched_slots
         (tr:=tr) (net:=net) (s:=s)
         (receiver:=receiver) (mb:=mb)
         Himplementation Hexec Hreliable Hwatched Hchunk_causality
         (Hrecovery mb Hcommon) Hreceiver_honest Hreceiver_in
         Hquorum
         (fun v Hhonest =>
            Hvalid_commit v s (metablock_entries mb) Hhonest)
         Hcommon Hparticipating Hproposed Hopened_proposal
         Hopenings_scheduled Hnot_completed Hnot_skipped
         Hreceiver_not_skipped
         (Nat.le_max_l _ _) (Nat.le_refl _)
         Hdelivery_deadline Hdelivery_end).
  Qed.

  (**
    A completion output from an honest validator carries transferable commit
    evidence to another honest validator.  This version exposes only the
    generic reliable-channel contract and static certificate/schedule facts;
    unlike the older bridge in [mcp_liveness_proofs], it does not take the
    monolithic [McpLivenessEnvironment].

    Canonicality of the public schedule is used to turn the certificate's slot
    number back into the exact watched slot.  Reliable delivery covers the
    resulting packet even when the completion occurred before GST.
  *)
  Lemma mcp_reactive_completion_evidence_delivered
      (GST delivery_cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (sender receiver : Validator) (ev : McpEventT)
      (target_slot : SlotT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    mcp_slot_in_schedule slot_at target_slot ->
    In target_slot watched_slots ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest receiver ->
    (forall opened,
      mcp_slot_opened_by_time
        tr (tn_time net) sender opened ->
      mcp_slot_in_schedule slot_at opened) ->
    In ev tr ->
    mcp_event_outputs
      sender (MOutputCompleted (slot_number target_slot)) ev ->
    In receiver validators ->
    reliable_delivery_deadline
      GST network_delta (te_time ev) <= delivery_cutoff ->
    delivery_cutoff <= tn_time net ->
    exists delivered_packet deliver_ev outputs new_packets retained chunks,
      In deliver_ev tr /\
      te_kind deliver_ev =
        @TimedEventDeliver
          McpTimedParamsT delivered_packet outputs new_packets /\
      tp_dst delivered_packet = receiver /\
      tp_body delivered_packet = MMsgRecoveryBundle retained chunks /\
      recovery_bundle_valid
        validators sign_fallback_entry sign_commit_entries
        valid_chunk_message valid_commit_vote valid_fast_commit_certificate
        retained chunks = true /\
      retained_finalization_slot retained = target_slot /\
      te_time deliver_ev <= delivery_cutoff.
  Proof using All.
    intros Hexec Hreliable Htarget_scheduled Hwatched
      Hsender_honest Hreceiver_honest Hopenings_scheduled
      Hin_ev Hcompleted Hreceiver_in Hdelivery_deadline Hdelivery_end.
    destruct
      (mcp_completion_event_broadcasts_valid_commit_evidence_packet
         slot_at
         (tr:=tr) (net:=net) (v:=sender)
         receiver ev (slot_number target_slot)
         Hexec Hsender_honest Hin_ev Hcompleted Hreceiver_in)
      as (p & retained & chunks & Hsent & _Hp_event
        & Hpacket_sender & Hpacket_src & Hpacket_dst & Hbody
        & Hbundle_valid & Hevidence & Hsent_at & Hopened).
    assert
      (Hpacket_slot :
        mcp_message_slot (tp_body p) = target_slot).
    {
      eapply mcp_liveness_scheduled_same_number_eq.
      {
        exact Htarget_scheduled.
      }
      {
        eapply Hopenings_scheduled.
        eapply mcp_slot_opened_by_time_monotone.
        2: {
          exact Hopened.
        }
        eapply Nat.le_trans.
        {
          apply Nat.le_refl.
        }
        {
          exact
            (event_time_in_initialized_execution_le
               ev Hexec Hin_ev).
        }
      }
      {
        rewrite Hbody.
        destruct Hevidence as
          [[s [entries [cert [Hretained [_Hvalid Hslot_number]]]]]
          | [s [entries [cert [Hretained [_Hvalid Hslot_number]]]]]];
          subst retained;
          cbn;
          exact Hslot_number.
      }
    }
    assert (Hretained_slot : retained_finalization_slot retained = target_slot).
    {
      rewrite <- Hpacket_slot.
      rewrite Hbody.
      reflexivity.
    }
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
          rewrite Hpacket_sender.
          exact Hsender_honest.
        }
        {
          rewrite Hpacket_dst.
          exact Hreceiver_honest.
        }
      }
      {
        rewrite Hpacket_slot.
        exact Hwatched.
      }
    }
    assert
      (Hpacket_deadline :
        reliable_delivery_deadline
          GST network_delta (tp_sent_at p) <= tn_time net).
    {
      rewrite Hsent_at.
      eapply Nat.le_trans.
      {
        exact Hdelivery_deadline.
      }
      {
        exact Hdelivery_end.
      }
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
        [Hsame [Hin_deliver [Hdeliver_kind Hdeliver_time]]]]]]].
    unfold same_packet_contents in Hsame.
    destruct Hsame as
      [_Hsender_same [_Hsrc_same
        [Hdst_same [Hbody_same _Hsent_at_same]]]].
    exists delivered_packet, deliver_ev, outputs, new_packets,
      retained, chunks.
    split.
    {
      exact Hin_deliver.
    }
    split.
    {
      exact Hdeliver_kind.
    }
    split.
    {
      rewrite <- Hdst_same.
      exact Hpacket_dst.
    }
    split.
    {
      rewrite <- Hbody_same.
      exact Hbody.
    }
    split.
    {
      exact Hbundle_valid.
    }
    split.
    {
      exact Hretained_slot.
    }
    {
      eapply Nat.le_trans.
      {
        exact Hdeliver_time.
      }
      pose proof
        (f_equal
           (reliable_delivery_deadline GST network_delta)
           Hsent_at) as Hdeadline_eq.
      exact
        (eq_rect
           _
           (fun deadline => deadline <= delivery_cutoff)
           Hdelivery_deadline
           _
           (eq_sym Hdeadline_eq)).
    }
  Qed.

  (**
    Active-aware propagation of an honest completion.

    If the receiver has already opened the slot when the certificate arrives,
    its network handler completes immediately.  If delivery precedes opening,
    the handler retains the valid certificate and the later open handler
    consumes it.  Thus this lemma handles arbitrary delivery/open ordering
    without assuming a protocol retransmission.
  *)
  Lemma
    mcp_reactive_completion_event_propagates_to_honest_receiver
      (GST open_cutoff delivery_cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (sender receiver : Validator) (ev : McpEventT)
      (target_slot : SlotT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    mcp_slot_in_schedule slot_at target_slot ->
    In target_slot watched_slots ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest receiver ->
    In ev tr ->
    mcp_event_outputs
      sender (MOutputCompleted (slot_number target_slot)) ev ->
    In receiver validators ->
    reliable_delivery_deadline
      GST network_delta (te_time ev) <= delivery_cutoff ->
    delivery_cutoff <= tn_time net ->
    (exists ev_open,
      In ev_open tr /\
      mcp_open_slot_input_event receiver target_slot ev_open /\
      mcp_event_outputs receiver (MOutputOpened target_slot) ev_open /\
      te_time ev_open <= open_cutoff) ->
    open_cutoff <= delivery_cutoff ->
    (forall v opened,
      @honest_node Validator node_is_honest v ->
      mcp_slot_opened_by_time
        tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr delivery_cutoff receiver (slot_number target_slot) ->
    ~ mcp_slot_skipped_by_time
        tr delivery_cutoff receiver (slot_number target_slot) ->
    mcp_slot_completed_by_time
      tr delivery_cutoff receiver (slot_number target_slot).
  Proof using All.
    intros Himplementation.
    intros Hexec Hreliable Htarget_scheduled Hwatched
      Hsender_honest Hreceiver_honest
      Hin_ev Hcompleted Hreceiver_in Hdelivery_deadline Hdelivery_end
      Hopened Hopen_deadline Hopenings_scheduled
      Hnot_completed_deadline Hnot_skipped_deadline.
    destruct Hopened as
      [ev_open [Hopen_in [Hopen_input [Hopened_output Hopen_upper]]]].
    destruct
      (mcp_reactive_completion_evidence_delivered
         (GST:=GST) (delivery_cutoff:=delivery_cutoff)
         watched_slots
         (tr:=tr) (net:=net)
         (sender:=sender) (receiver:=receiver)
         ev (target_slot:=target_slot)
         Hexec Hreliable Htarget_scheduled Hwatched
         Hsender_honest Hreceiver_honest
         (fun opened Hopened_by_time =>
            Hopenings_scheduled
              sender opened Hsender_honest Hopened_by_time)
         Hin_ev Hcompleted Hreceiver_in Hdelivery_deadline Hdelivery_end)
      as [delivered_packet [deliver_ev [outputs [new_packets
        [retained [chunks
          [Hdeliver_in [Hdeliver_kind [Hpacket_dst [Hbody
            [Hbundle_valid [Hretained_slot Hdeliver_by_deadline]]]]]]]]]]]].
    assert
      (Hhonest_delivered_dst :
        @honest_node
          Validator node_is_honest (tp_dst delivered_packet)).
    {
      rewrite Hpacket_dst.
      exact Hreceiver_honest.
    }
    destruct
      (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
         (tr:=tr) (net:=net) (p:=delivered_packet)
         (outputs:=outputs) (new_packets:=new_packets)
         deliver_ev
         Hexec Hhonest_delivered_dst Hdeliver_in Hdeliver_kind)
      as [pre [post [net_before [net_after [st_before [st_after
        [sent [next_id [next_id' Hbridge]]]]]]]]].
    destruct Hbridge as
      [Htr [Hprefix [Hstep [Hsuffix
        [Hstate_before [Hstate_after [Hhandler _Htag]]]]]]].
    assert
      (Hstate_before_receiver :
        tn_state net_before receiver = McpHonestState st_before).
    {
      rewrite <- Hpacket_dst.
      exact Hstate_before.
    }
    assert
      (Hstate_after_receiver :
        tn_state net_after receiver = McpHonestState st_after).
    {
      rewrite <- Hpacket_dst.
      exact Hstate_after.
    }
    clear Hstate_before Hstate_after.
    rename Hstate_before_receiver into Hstate_before.
    rename Hstate_after_receiver into Hstate_after.
    destruct (mcp_liveness_initialized_honest_local_chunks_valid
      (tr:=pre) (net:=net_before) (v:=receiver) Hprefix Hreceiver_honest)
      as [st_valid [Hstate_valid Hchunks_before]].
    pose proof (eq_trans (eq_sym Hstate_valid) Hstate_before) as Heq.
    injection Heq as Heq. subst st_valid.
    clear Hstate_valid.
    destruct (mcp_liveness_unresolved_state_components_by_time_bound
      (tr:=tr) (pre:=pre) (post:=post) (ev:=deliver_ev)
      (net_before:=net_before) (net_after:=net_after) (net_final:=net)
      (v:=receiver) (st:=st_before) (bound:=delivery_cutoff) target_slot
      Htr Hprefix Hstep Hsuffix Hreceiver_honest Hstate_before
      Hdeliver_by_deadline Hnot_completed_deadline Hnot_skipped_deadline)
      as [Hretained_not_finalized Hretained_not_skipped].
    assert (Hretained_in_after :
      In retained (mls_finalization_certificates st_after)).
    {
      eapply mcp_recovery_bundle_handled_retains_certificate;
        [exact Hbundle_valid| | |].
      { rewrite Hretained_slot. exact Hretained_not_finalized. }
      { rewrite Hretained_slot. exact Hretained_not_skipped. }
      { rewrite <- Hbody. exact Hhandler. }
    }
    assert (Hretained_recoverable :
      mcp_certificate_recovery_complete validators recover_proposals
        fast_certificate_shares sign_fallback_entry sign_commit_entries
        valid_chunk_message valid_commit_vote valid_fast_commit_certificate retained).
    {
      eapply (mcp_recovery_implementation_before_suffix slot_at receiver retained);
        [exact (Himplementation target_slot)|exact Hsuffix|exact Hstate_after|
         exact Hretained_in_after|exact Hretained_slot].
    }
    pose proof (mcp_recovery_bundle_supplies_recovery_inputs
      validators_nodup chunks Hretained_recoverable Hchunks_before Hbundle_valid)
      as Hrecover_inputs.
    destruct
      (PeanoNat.Nat.lt_ge_cases
         (te_time ev_open) (te_time deliver_ev))
      as [Hopen_before | Hopen_ge].
    {
      destruct
        (mcp_liveness_open_output_unresolved_state_components_by_time_bound
           (tr:=tr) (pre_later:=pre) (post_later:=post)
           (ev_later:=deliver_ev)
           (net_before_later:=net_before)
           (net_after_later:=net_after) (net_final:=net)
           (v:=receiver) (st_later:=st_before)
           (bound:=delivery_cutoff)
           ev_open target_slot
           Hreceiver_honest Hopen_in Hopened_output
           Htr Hprefix Hstep Hsuffix Hstate_before Hopen_before
           (fun opened Hopened_by_time =>
              Hopenings_scheduled
                receiver opened Hreceiver_honest Hopened_by_time)
           Hdeliver_by_deadline
           Hnot_completed_deadline Hnot_skipped_deadline)
        as [_Hcompleted_state
          [Hnot_finalized [Hnot_skipped_number Hactive]]].
      assert
        (Hout :
          In
            (MOutputCompleted (slot_number target_slot))
            outputs).
      {
        pose proof
          (mcp_liveness_honest_net_handler_recovery_bundle_outputs_completed
             validators_nodup phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries valid_chunk_message valid_vote_message
             valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote
             valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             (local_clock (tp_dst delivered_packet) (te_time deliver_ev))
             (tp_dst delivered_packet) (tp_src delivered_packet)
             retained chunks st_before
             (st':=st_after) (outs:=outputs) (sent:=sent)
             Hrecover_inputs Hbundle_valid)
          as Hrecovery_completed.
        rewrite Hretained_slot in Hrecovery_completed.
        eapply Hrecovery_completed.
        {
          exact Hnot_finalized.
        }
        {
          exact Hnot_skipped_number.
        }
        {
          exact Hactive.
        }
        rewrite <- Hbody.
        exact Hhandler.
      }
      exists deliver_ev.
      split.
      {
        exact Hdeliver_in.
      }
      split.
      {
        exact Hdeliver_by_deadline.
      }
      {
        unfold mcp_event_outputs.
        destruct deliver_ev as [deliver_time deliver_kind].
        simpl in Hdeliver_kind |- *.
        inversion Hdeliver_kind; subst deliver_kind.
        simpl.
        split.
        {
          exact Hpacket_dst.
        }
        {
          exact Hout.
        }
      }
    }
    {
      destruct
        (PeanoNat.Nat.eq_dec
           (te_time ev_open) (te_time deliver_ev))
        as [Hsame_time | Hdifferent_time].
      {
        assert (Hevents : ev_open = deliver_ev).
        {
          eapply mcp_liveness_event_at_split_time_is_split_event.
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
            exact Hopen_in.
          }
          {
            exact Hsame_time.
          }
        }
        subst ev_open.
        unfold mcp_open_slot_input_event, event_input in Hopen_input.
        destruct deliver_ev as [deliver_time deliver_kind].
        simpl in Hdeliver_kind, Hopen_input.
        inversion Hdeliver_kind; subst deliver_kind.
        simpl in Hopen_input.
        contradiction.
      }
      {
        assert (Hdeliver_before : te_time deliver_ev < te_time ev_open)
          by lia.
        assert (Hopen_in_post : In ev_open post).
        {
          eapply mcp_liveness_event_strictly_after_split_in_suffix.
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
            exact Hopen_in.
          }
          {
            exact Hdeliver_before.
          }
        }
        destruct
          (@timed_step_star_event_step
             McpTimedParamsT net_after net post ev_open
             Hsuffix Hopen_in_post)
          as [between [post_open [net_before_open [net_after_open
            [Hpost [Hbetween [Hopen_step Hafter_open]]]]]]].
        destruct
          (mcp_liveness_unresolved_state_components_by_time_bound
             (tr:=tr) (pre:=pre) (post:=post) (ev:=deliver_ev)
             (net_before:=net_before) (net_after:=net_after)
             (net_final:=net) (v:=receiver)
             (st:=st_before) (bound:=delivery_cutoff) target_slot
             Htr Hprefix Hstep Hsuffix Hreceiver_honest Hstate_before
             Hdeliver_by_deadline Hnot_completed_deadline
             Hnot_skipped_deadline)
          as [Hnot_finalized Hnot_skipped].
        destruct (active_participating target_slot st_before)
          eqn:Hactive.
        {
          assert
            (Hout :
              In (MOutputCompleted (slot_number target_slot)) outputs).
          {
            pose proof
              (mcp_liveness_honest_net_handler_recovery_bundle_outputs_completed
                 validators_nodup phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
                 sign_entry sign_fallback_entry sign_fallback_slot
                 sign_commit_entries valid_chunk_message valid_vote_message
                 valid_fast_metablock valid_commit_vote
                 valid_fast_commit_certificate valid_fallback_vote
                 valid_mvba_input try_fast_metablock
                 try_fast_commit_certificate try_fallback_metablock
                 (local_clock
                    (tp_dst delivered_packet) (te_time deliver_ev))
                 (tp_dst delivered_packet) (tp_src delivered_packet)
                 retained chunks st_before
                 (st':=st_after) (outs:=outputs) (sent:=sent)
                 Hrecover_inputs Hbundle_valid)
              as Hrecovery_completed.
            rewrite Hretained_slot in Hrecovery_completed.
            eapply Hrecovery_completed.
            {
              exact Hnot_finalized.
            }
            {
              exact Hnot_skipped.
            }
            {
              exact Hactive.
            }
            rewrite <- Hbody.
            exact Hhandler.
          }
          exfalso.
          apply Hnot_completed_deadline.
          exists deliver_ev.
          repeat split; try assumption.
          unfold mcp_event_outputs.
          destruct deliver_ev as [deliver_time deliver_kind].
          simpl in Hdeliver_kind |- *.
          inversion Hdeliver_kind; subst deliver_kind.
          simpl.
          split; assumption.
        }
        assert
          (Hretained_after :
            In retained (mls_finalization_certificates st_after) /\
            retained_finalization_recovery_ready
              validators sign_fallback_entry sign_commit_entries
              valid_commit_vote valid_fast_commit_certificate
              retained st_after = true).
        {
          eapply
            mcp_liveness_honest_net_handler_recovery_bundle_inactive_retains_ready.
          {
            exact validators_nodup.
          }
          {
            exact Hbundle_valid.
          }
          {
            rewrite Hretained_slot.
            exact Hnot_finalized.
          }
          {
            rewrite Hretained_slot.
            exact Hnot_skipped.
          }
          {
            rewrite Hretained_slot.
            exact Hactive.
          }
          rewrite <- Hbody.
          exact Hhandler.
        }
        destruct Hretained_after as [Hretained_after Hready_after].
        destruct
          (mcp_liveness_timed_step_star_retained_certificates_incl_valid
             slot_at receiver Hbetween Hstate_after)
          as [st_open [Hstate_open
            [Hretained_incl _Hvalid_transform]]].
        assert
          (Hretained_open :
            In retained (mls_finalization_certificates st_open)).
        {
          apply Hretained_incl.
          exact Hretained_after.
        }
        destruct
          (mcp_liveness_timed_step_star_local_chunks_incl
             receiver Hbetween Hstate_after)
          as [st_open_chunks [Hstate_open_chunks Hchunks_incl]].
        rewrite Hstate_open in Hstate_open_chunks.
        inversion Hstate_open_chunks; subst st_open_chunks.
        assert
          (Hready_open :
            retained_finalization_recovery_ready
              validators sign_fallback_entry sign_commit_entries
              valid_commit_vote valid_fast_commit_certificate
              retained st_open = true).
        {
          eapply mcp_liveness_retained_recovery_ready_monotone.
          {
            exact validators_nodup.
          }
          {
            exact Hchunks_incl.
          }
          exact Hready_after.
        }
        set (pre_open := pre ++ deliver_ev :: between).
        assert
          (Hprefix_open :
            @timed_step_star
              McpTimedParamsT
              (@timed_init_network McpTimedParamsT)
              net_before_open pre_open).
        {
          subst pre_open.
          eapply mcp_timed_step_star_app.
          {
            exact Hprefix.
          }
          {
            econstructor.
            {
              exact Hstep.
            }
            {
              exact Hbetween.
            }
          }
        }
        destruct
          (mcp_honest_input_event_runs_honest_handler
             (tr:=tr) (net:=net)
             (v:=receiver)
             (MInputOpenSlot target_slot) ev_open
             Hexec Hreceiver_honest Hopen_in Hopen_input)
          as [st_event [open_outputs [st_event_after
            [sent_event [open_packets [open_commands
              [Hopen_kind _Hopen_event_handler]]]]]]].
        unfold mcp_event_outputs in Hopened_output.
        rewrite Hopen_kind in Hopened_output.
        simpl in Hopened_output.
        destruct Hopened_output as [_Hopen_dst Hopened_in].
        destruct
          (mcp_honest_input_step_runs_honest_handler
             (net_before:=net_before_open)
             (net_after:=net_after_open)
             (v:=receiver) (inp:=MInputOpenSlot target_slot)
             (outputs:=open_outputs) (new_packets:=open_packets)
             (timer_commands:=open_commands) (ev:=ev_open)
             (st_before:=st_open)
             Hreceiver_honest Hopen_step Hstate_open Hopen_kind)
          as [st_after_open [sent_open
            [_Hstate_after_open Hopen_handler]]].
        pose proof
          (mcp_liveness_honest_open_input_with_retained_certificate_completes
             validators_nodup decrypt_share
             (valid_chunk_message:=valid_chunk_message)
             valid_mvba_input valid_mvba_certificate
             receiver
             (s:=target_slot)
             (st:=st_open) (st':=st_after_open)
             (outs:=open_outputs) (sent:=sent_open)
             retained
             Hopen_handler Hopened_in Hretained_open
             Hretained_slot Hready_open)
          as Hcompleted_open.
        assert (Hchunks_open : mcp_local_chunks_valid valid_chunk_message st_open).
        {
          destruct (mcp_liveness_initialized_honest_local_chunks_valid
            (tr:=pre_open) (net:=net_before_open) (v:=receiver)
            Hprefix_open Hreceiver_honest)
            as [st_valid [Hstate_valid Hvalid]].
          pose proof (eq_trans (eq_sym Hstate_valid) Hstate_open) as Heq.
          injection Heq as Heq. subst st_valid. exact Hvalid.
        }
        specialize (Hcompleted_open Hchunks_open).
        assert (Hselected_complete : forall selected,
          In selected (mls_finalization_certificates st_open) ->
          retained_finalization_slot selected = target_slot ->
          mcp_certificate_recovery_complete validators recover_proposals
            fast_certificate_shares sign_fallback_entry sign_commit_entries
            valid_chunk_message valid_commit_vote valid_fast_commit_certificate selected).
        {
          intros selected Hselected Hslot.
          eapply (mcp_recovery_implementation_before_suffix slot_at receiver selected);
            [exact (Himplementation target_slot)| |exact Hstate_open|
             exact Hselected|exact Hslot].
          econstructor; [exact Hopen_step|exact Hafter_open].
        }
        specialize (Hcompleted_open Hselected_complete).
        exists ev_open.
        split.
        {
          exact Hopen_in.
        }
        split.
        {
          eapply Nat.le_trans.
          {
            exact Hopen_upper.
          }
          eapply Nat.le_trans.
          {
            exact Hopen_deadline.
          }
          {
            exact (Nat.le_refl delivery_cutoff).
          }
        }
        {
          unfold mcp_event_outputs.
          rewrite Hopen_kind.
          simpl.
          split.
          {
            reflexivity.
          }
          {
            exact Hcompleted_open.
          }
        }
      }
    }
  Qed.

  (**
    Eliminate the unresolved-case hypothesis from a receiver-progress proof.

    The finite validator list gives a constructive case split.  If an honest
    validator completed by [callback_cutoff], its certificate reaches and
    completes [receiver].  Otherwise the supplied unresolved-branch proof
    applies.  Callers instantiate that branch with
    [mcp_reactive_opened_unresolved_slot_completes_receiver], so this lemma
    introduces no protocol-progress assumption into a public theorem.
  *)
  Lemma mcp_reactive_completion_or_unresolved_progress
      (GST open_cutoff callback_cutoff delivery_cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (receiver : Validator) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    mcp_slot_in_schedule slot_at s ->
    In s watched_slots ->
    @honest_node Validator node_is_honest receiver ->
    In receiver validators ->
    (forall v,
      In v validators ->
      @honest_node Validator node_is_honest v ->
      exists ev_open,
        In ev_open tr /\
        mcp_open_slot_input_event v s ev_open /\
        mcp_event_outputs v (MOutputOpened s) ev_open /\
        te_time ev_open <= open_cutoff) ->
    open_cutoff <= delivery_cutoff ->
    (forall v opened,
      @honest_node Validator node_is_honest v ->
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_skipped_by_time
        tr delivery_cutoff receiver (slot_number s) ->
    reliable_delivery_deadline
      GST network_delta callback_cutoff <= delivery_cutoff ->
    delivery_cutoff <= tn_time net ->
    ((forall v,
        @honest_node Validator node_is_honest v ->
        ~ mcp_slot_completed_by_time
            tr callback_cutoff v (slot_number s)) ->
      mcp_slot_completed_by_time
        tr delivery_cutoff receiver (slot_number s)) ->
    mcp_slot_completed_by_time
      tr delivery_cutoff receiver (slot_number s).
  Proof using All.
    intros Himplementation.
    intros Hexec Hreliable Hscheduled Hwatched
      Hreceiver_honest Hreceiver_in
      Hopened Hopen_before_delivery Hopenings_scheduled
      Hreceiver_not_skipped Hdelivery_deadline Hdelivery_end
      Hunresolved_progress.
    destruct
      (mcp_slot_completed_by_time_decision
         tr delivery_cutoff receiver (slot_number s))
      as [Hreceiver_completed | Hreceiver_not_completed].
    {
      exact Hreceiver_completed.
    }
    assert
      (Hcompletion_case :
        (exists sender,
          @honest_node Validator node_is_honest sender /\
          mcp_slot_completed_by_time
            tr callback_cutoff sender (slot_number s)) \/
        (forall sender,
          @honest_node Validator node_is_honest sender ->
          ~ mcp_slot_completed_by_time
              tr callback_cutoff sender (slot_number s))).
    {
      assert
        (Hlist_case :
          forall remaining,
            (exists sender,
              In sender remaining /\
              @honest_node Validator node_is_honest sender /\
              mcp_slot_completed_by_time
                tr callback_cutoff sender (slot_number s)) \/
            (forall sender,
              In sender remaining ->
              @honest_node Validator node_is_honest sender ->
              ~ mcp_slot_completed_by_time
                  tr callback_cutoff sender (slot_number s))).
      {
        intros remaining.
        induction remaining as [|candidate rest IH].
        {
          right.
          intros sender Hin.
          contradiction.
        }
        {
          destruct (node_is_honest candidate) eqn:Hcandidate_honest.
          {
            destruct
              (mcp_slot_completed_by_time_decision
                 tr callback_cutoff candidate (slot_number s))
              as [Hcandidate_completed | Hcandidate_not_completed].
            {
              left.
              exists candidate.
              split.
              {
                simpl.
                auto.
              }
              split.
              {
                exact Hcandidate_honest.
              }
              {
                exact Hcandidate_completed.
              }
            }
            {
              destruct IH as [Hrest_completed | Hrest_not_completed].
              {
                left.
                destruct Hrest_completed as
                  [sender [Hin [Hhonest Hcompleted]]].
                exists sender.
                repeat split.
                {
                  simpl.
                  auto.
                }
                {
                  exact Hhonest.
                }
                {
                  exact Hcompleted.
                }
              }
              {
                right.
                intros sender Hin Hhonest.
                simpl in Hin.
                destruct Hin as [Heq | Hin].
                {
                  subst sender.
                  exact Hcandidate_not_completed.
                }
                {
                  exact (Hrest_not_completed sender Hin Hhonest).
                }
              }
            }
          }
          {
            destruct IH as [Hrest_completed | Hrest_not_completed].
            {
              left.
              destruct Hrest_completed as
                [sender [Hin [Hhonest Hcompleted]]].
              exists sender.
              repeat split.
              {
                simpl.
                auto.
              }
              {
                exact Hhonest.
              }
              {
                exact Hcompleted.
              }
            }
            {
              right.
              intros sender Hin Hhonest.
              simpl in Hin.
              destruct Hin as [Heq | Hin].
              {
                subst sender.
                unfold honest_node in Hhonest.
                rewrite Hcandidate_honest in Hhonest.
                discriminate.
              }
              {
                exact (Hrest_not_completed sender Hin Hhonest).
              }
            }
          }
        }
      }
      destruct (Hlist_case validators) as
        [Hsome_completed | Hnone_completed].
      {
        left.
        destruct Hsome_completed as
          [sender [_Hin [Hhonest Hcompleted]]].
        exists sender.
        split; assumption.
      }
      {
        right.
        intros sender Hhonest.
        exact
          (Hnone_completed sender (validators_all sender) Hhonest).
      }
    }
    destruct Hcompletion_case as
      [Hsome_completed | Hnone_completed].
    {
      destruct Hsome_completed as
        [sender [Hsender_honest Hcompleted]].
      destruct Hcompleted as
        [ev [Hin_ev [Hev_time Hcompleted_output]]].
      eapply
        (mcp_reactive_completion_event_propagates_to_honest_receiver
           (GST:=GST) (open_cutoff:=open_cutoff)
           (delivery_cutoff:=delivery_cutoff)
           watched_slots
           (tr:=tr) (net:=net)
           (sender:=sender) (receiver:=receiver)
           ev (target_slot:=s)).
      { exact Himplementation. }
      {
        exact Hexec.
      }
      {
        exact Hreliable.
      }
      {
        exact Hscheduled.
      }
      {
        exact Hwatched.
      }
      {
        exact Hsender_honest.
      }
      {
        exact Hreceiver_honest.
      }
      {
        exact Hin_ev.
      }
      {
        exact Hcompleted_output.
      }
      {
        exact Hreceiver_in.
      }
      {
        unfold reliable_delivery_deadline in *.
        eapply Nat.le_trans.
        {
          apply Nat.add_le_mono_r.
          apply Nat.max_le_compat_l.
          exact Hev_time.
        }
        {
          exact Hdelivery_deadline.
        }
      }
      {
        exact Hdelivery_end.
      }
      {
        exact
          (Hopened receiver Hreceiver_in Hreceiver_honest).
      }
      {
        exact Hopen_before_delivery.
      }
      {
        exact Hopenings_scheduled.
      }
      {
        exact Hreceiver_not_completed.
      }
      {
        exact Hreceiver_not_skipped.
      }
    }
    {
      exact (Hunresolved_progress Hnone_completed).
    }
  Qed.

  (**
    One concrete first-round-vote delivery from [sender] to [receiver].

    Recovery below collects one such event for every honest sender and chooses
    the latest one.  Keeping the actual delivery events, rather than merely
    asserting that the votes are present in a final state, lets the proof use
    the last delivery itself as the phase trigger when the one-shot fallback
    timer fired too early.
  *)
  Definition mcp_reactive_vote_delivery
      (tr : list McpEventT) (s : SlotT)
      (receiver sender : Validator) (ev : McpEventT) : Prop :=
    exists vote delivered_packet outputs new_packets,
      vote_message_slot vote = s /\
      vote_message_voter vote = sender /\
      valid_vote_message sender vote = true /\
      In ev tr /\
      te_kind ev =
        @TimedEventDeliver
          McpTimedParamsT delivered_packet outputs new_packets /\
      tp_dst delivered_packet = receiver /\
      tp_body delivered_packet = MMsgVote vote.

  (**
    An event at which the receiver actually runs the ordinary first-round-vote
    handler while the slot is active.

    The transport envelope may be either the original vote packet or the local
    replay packet emitted when a pre-open delivery is released from the receive
    buffer.  In both cases [Hhandler] below is the same executable
    [honest_net_handler] call on [MMsgVote vote].  Retaining its exact timed-step
    split lets the recovery proof use this event as the last quorum-forming
    phase trigger.
  *)
  Definition mcp_reactive_vote_processing_event
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator) (vote : VoteMessageT)
      (ev : McpEventT) : Prop :=
    exists transport_packet outputs new_packets original_src sent
      pre post net_before net_after st_before st_after,
      tr = pre ++ ev :: post /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before pre /\
      @timed_step McpTimedParamsT net_before net_after ev /\
      @timed_step_star McpTimedParamsT net_after net post /\
      tn_state net_before receiver = McpHonestState st_before /\
      tn_state net_after receiver = McpHonestState st_after /\
      te_kind ev =
        @TimedEventDeliver
          McpTimedParamsT transport_packet outputs new_packets /\
      tp_dst transport_packet = receiver /\
      (tp_body transport_packet = MMsgVote vote \/
       tp_body transport_packet =
         MMsgBufferedReplay original_src (BufferedVote vote)) /\
      active_participating (vote_message_slot vote) st_before = true /\
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        (local_clock receiver (te_time ev))
        receiver original_src (MMsgVote vote) st_before =
      (outputs, st_after, sent).

  (**
    Turn a delivered honest vote into the event that actually processes it.

    If the original packet arrives after opening, that delivery is the
    processing event.  If it arrives first, the open handler emits a reliable
    self-replay and the replay delivery is the processing event.  The remaining
    branch, where the original delivery was already processed before [ev_open],
    is retained as-is.  No ordering between the slot's stale phase timers and
    either delivery is assumed.
  *)
  Lemma mcp_reactive_vote_delivery_has_processing_event
      (GST cutoff : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (receiver sender : Validator)
      (ev_delivery ev_open : McpEventT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun p =>
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest receiver ->
    In s watched_slots ->
    mcp_reactive_vote_delivery tr s receiver sender ev_delivery ->
    In ev_open tr ->
    mcp_open_slot_input_event receiver s ev_open ->
    mcp_event_outputs receiver (MOutputOpened s) ev_open ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) receiver opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time tr cutoff receiver (slot_number s) ->
    ~ mcp_slot_skipped_by_time tr cutoff receiver (slot_number s) ->
    te_time ev_delivery <= cutoff ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open) <= cutoff ->
    cutoff <= tn_time net ->
    exists vote ev_process,
      vote_message_slot vote = s /\
      vote_message_voter vote = sender /\
      valid_vote_message sender vote = true /\
      (forall p outputs new_packets,
        te_kind ev_delivery =
          @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
        tp_body p = MMsgVote vote) /\
      mcp_reactive_vote_processing_event
        tr net receiver vote ev_process /\
      te_time ev_process <= cutoff.
  Proof using All.
    intros Himplementation.
    intros Hexec Hreliable Hreceiver_honest Hwatched Hdelivery
      Hin_open Hopen_input Hopened Hopenings_scheduled
      Hnot_completed Hnot_skipped Hdelivery_cutoff
      Hreplay_cutoff Hcutoff_end.
    destruct Hdelivery as
      (vote & delivered_packet & outputs & new_packets
       & Hslot & Hvoter & Hvalid & Hin_delivery & Hdelivery_kind
       & Hdelivery_dst & Hdelivery_body).
    assert
      (Hdelivery_payload :
        forall p outputs' new_packets',
          te_kind ev_delivery =
            @TimedEventDeliver McpTimedParamsT p outputs' new_packets' ->
          tp_body p = MMsgVote vote).
    {
      intros p outputs' new_packets' Hkind.
      rewrite Hdelivery_kind in Hkind.
      inversion Hkind; subst p.
      exact Hdelivery_body.
    }
    assert
      (Hmember :
        validator_member validators (vote_message_voter vote) = true).
    {
      apply validator_member_true_iff.
      apply validators_all.
    }
    assert
      (Hvalid_voter :
        valid_vote_message (vote_message_voter vote) vote = true).
    {
      rewrite Hvoter.
      exact Hvalid.
    }
    assert
      (Hdelivered_dst_honest :
        @honest_node
          Validator node_is_honest (tp_dst delivered_packet)).
    {
      rewrite Hdelivery_dst.
      exact Hreceiver_honest.
    }
    assert
      (Hopen_input_vote :
        mcp_open_slot_input_event
          (tp_dst delivered_packet) (vote_message_slot vote) ev_open).
    {
      rewrite Hdelivery_dst.
      rewrite Hslot.
      exact Hopen_input.
    }
    assert
      (Hopened_vote :
        mcp_event_outputs
          (tp_dst delivered_packet)
          (MOutputOpened (vote_message_slot vote)) ev_open).
    {
      rewrite Hdelivery_dst.
      rewrite Hslot.
      exact Hopened.
    }
    destruct
      (Nat.lt_trichotomy (te_time ev_delivery) (te_time ev_open))
      as [Hdelivery_before | [Hsame_time | Hopen_before]].
    {
      destruct
        (mcp_reactive_delivery_before_open_active_completed_or_replayed
           (tr:=tr) (net:=net) (p:=delivered_packet)
           (outputs:=outputs) (new_packets:=new_packets)
           ev_delivery ev_open (BufferedVote vote)
           Hexec (Himplementation _) Hdelivered_dst_honest
           Hin_delivery Hdelivery_kind Hdelivery_body
           (conj Hmember Hvalid_voter)
           Hin_open Hdelivery_before Hopen_input_vote Hopened_vote)
        as
          [(st_before & st_after & sent
            & pre & post & net_before & net_after
            & Htr & Hprefix & Hstep & Hstate_before & Hstate_after
            & Hsuffix & Hactive & Hhandler)
          | [Hcompleted_open
            | (replay_packet & Hreplay_sent & _Hreplay_in_open
               & Hreplay_sender & Hreplay_src & Hreplay_dst
               & Hreplay_body & Hreplay_sent_at)]].
      {
        exists vote, ev_delivery.
        repeat first [assumption | split].
        unfold mcp_reactive_vote_processing_event.
        exists delivered_packet, outputs, new_packets,
          (tp_src delivered_packet), sent,
          pre, post, net_before, net_after, st_before, st_after.
        repeat split; try assumption.
        {
          rewrite Hdelivery_dst in Hstate_before.
          exact Hstate_before.
        }
        {
          rewrite Hdelivery_dst in Hstate_after.
          exact Hstate_after.
        }
        {
          left.
          exact Hdelivery_body.
        }
        {
          rewrite Hdelivery_dst in Hhandler.
          exact Hhandler.
        }
      }
      {
        exfalso.
        apply Hnot_completed.
        exists ev_open.
        split.
        {
          exact Hin_open.
        }
        split.
        {
          eapply Nat.le_trans.
          {
            eapply Nat.le_trans.
            {
              apply Nat.le_max_r.
            }
            {
              apply Nat.le_add_r.
            }
          }
          {
            exact Hreplay_cutoff.
          }
        }
        {
          rewrite <- Hdelivery_dst.
          rewrite <- Hslot.
          exact Hcompleted_open.
        }
      }
      {
        assert
          (Hreplay_reliable :
            mcp_reliable_packet replay_packet /\
            In (mcp_message_slot (tp_body replay_packet)) watched_slots).
        {
          split.
          {
            unfold mcp_reliable_packet.
            split.
            {
              unfold honest_node in Hreceiver_honest |- *.
              exact
                (eq_trans
                   (f_equal node_is_honest Hreplay_sender)
                   (eq_trans
                      (f_equal node_is_honest Hdelivery_dst)
                      Hreceiver_honest)).
            }
            {
              unfold honest_node in Hreceiver_honest |- *.
              exact
                (eq_trans
                   (f_equal node_is_honest Hreplay_dst)
                   (eq_trans
                      (f_equal node_is_honest Hdelivery_dst)
                      Hreceiver_honest)).
            }
          }
          {
            rewrite Hreplay_body.
            simpl.
            rewrite Hslot.
            exact Hwatched.
          }
        }
        assert
          (Hreplay_deadline :
            reliable_delivery_deadline
              GST network_delta (tp_sent_at replay_packet) <= tn_time net).
        {
          rewrite Hreplay_sent_at.
          eapply Nat.le_trans; eauto.
        }
        destruct
          (mcp_reactive_reliable_packet_delivery_event
             (GST:=GST)
             (reliable:=
                fun p =>
                  mcp_reliable_packet p /\
                  In (mcp_message_slot (tp_body p)) watched_slots)
             (tr:=tr) (net:=net) (p:=replay_packet)
             Hexec Hreliable Hreplay_sent Hreplay_reliable Hreplay_deadline)
          as (replayed_packet & ev_replay & replay_outputs & replay_packets
            & Hsame & Hin_replay & Hreplay_kind & Hreplay_time).
        unfold same_packet_contents in Hsame.
        destruct Hsame as
          [_Hsame_sender [_Hsame_src
            [Hsame_dst [Hsame_body Hsame_sent_at]]]].
        assert
          (Hreplayed_dst : tp_dst replayed_packet = receiver).
        {
          rewrite <- Hsame_dst.
          rewrite Hreplay_dst.
          exact Hdelivery_dst.
        }
        assert
          (Hreplayed_body :
            tp_body replayed_packet =
              MMsgBufferedReplay
                (tp_src delivered_packet) (BufferedVote vote)).
        {
          rewrite <- Hsame_body.
          exact Hreplay_body.
        }
        assert (Hreplay_cutoff' : te_time ev_replay <= cutoff).
        {
          eapply Nat.le_trans.
          {
            exact Hreplay_time.
          }
          rewrite Hreplay_sent_at.
          exact Hreplay_cutoff.
        }
        destruct
          (mcp_reactive_honest_replay_delivery_runs_original_handler_with_tags
             (tr:=tr) (net:=net) (p:=replayed_packet)
             (outputs:=replay_outputs) (new_packets:=replay_packets)
             (original_src:=tp_src delivered_packet)
             (buffered:=BufferedVote vote) ev_replay
             Hexec
             (eq_ind_r
                (fun v => @honest_node Validator node_is_honest v)
                Hreceiver_honest Hreplayed_dst)
             Hin_replay Hreplay_kind Hreplayed_body)
          as (pre & post & net_before & net_after
            & st_before & st_after & sent & next_id & next_id'
            & Htr & Hprefix & Hstep & Hsuffix
            & Hstate_before & Hstate_after & Hhandler & _Htag).
        assert (Hopen_before_replay : te_time ev_open < te_time ev_replay).
        {
          assert
            (Hsent_before :
              tp_sent_at replayed_packet < te_time ev_replay).
          {
            exact
              (mcp_liveness_delivery_event_after_packet_sent
                 (tr:=tr) (net:=net) (p:=replayed_packet)
                 (outputs:=replay_outputs) (new_packets:=replay_packets)
                 ev_replay Hexec Hin_replay Hreplay_kind).
          }
          rewrite <- Hsame_sent_at in Hsent_before.
          rewrite Hreplay_sent_at in Hsent_before.
          exact Hsent_before.
        }
        assert
          (Hnot_completed_replay :
            ~ mcp_slot_completed_by_time
                tr (te_time ev_replay) receiver (slot_number s)).
        {
          eapply mcp_slot_not_completed_by_later_time; eauto.
        }
        assert
          (Hnot_skipped_replay :
            ~ mcp_slot_skipped_by_time
                tr (te_time ev_replay) receiver (slot_number s)).
        {
          eapply mcp_slot_not_skipped_by_later_time; eauto.
        }
        assert
          (Hactive :
            active_participating s st_before = true).
        {
          eapply
            (mcp_reactive_later_state_active_from_open
               (tr:=tr) (net:=net) (dst:=receiver)
               (ev_later:=ev_replay)
               (pre_later:=pre) (post_later:=post)
               (net_before_later:=net_before)
               (net_after_later:=net_after)
               (st_before:=st_before) s ev_open).
          {
            exact Hreceiver_honest.
          }
          {
            exact Hin_open.
          }
          {
            exact Hopened.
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
            rewrite <- Hreplayed_dst.
            exact Hstate_before.
          }
          {
            exact Hopen_before_replay.
          }
          {
            exact Hopenings_scheduled.
          }
          {
            exact Hnot_completed_replay.
          }
          {
            exact Hnot_skipped_replay.
          }
        }
        exists vote, ev_replay.
        repeat first [assumption | split].
        unfold mcp_reactive_vote_processing_event.
        exists replayed_packet, replay_outputs, replay_packets,
          (tp_src delivered_packet), sent,
          pre, post, net_before, net_after, st_before, st_after.
        repeat split; try assumption.
        {
          rewrite <- Hreplayed_dst.
          exact Hstate_before.
        }
        {
          rewrite <- Hreplayed_dst.
          exact Hstate_after.
        }
        {
          right.
          exact Hreplayed_body.
        }
        {
          rewrite Hslot.
          exact Hactive.
        }
        {
          rewrite Hreplayed_dst in Hhandler.
          exact Hhandler.
        }
      }
    }
    {
      exfalso.
      eapply
        (mcp_reactive_delivery_open_times_differ
           (tr:=tr) (net:=net) (p:=delivered_packet)
           (outputs:=outputs) (new_packets:=new_packets)
           ev_delivery ev_open receiver s);
        eauto.
    }
    {
      destruct
        (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
           (tr:=tr) (net:=net) (p:=delivered_packet)
           (outputs:=outputs) (new_packets:=new_packets) ev_delivery
           Hexec Hdelivered_dst_honest
           Hin_delivery Hdelivery_kind)
        as (pre & post & net_before & net_after
          & st_before & st_after & sent & next_id & next_id'
          & Htr & Hprefix & Hstep & Hsuffix
          & Hstate_before & Hstate_after & Hhandler & _Htag).
      assert
        (Hnot_completed_delivery :
          ~ mcp_slot_completed_by_time
              tr (te_time ev_delivery) receiver (slot_number s)).
      {
        eapply mcp_slot_not_completed_by_later_time; eauto.
      }
      assert
        (Hnot_skipped_delivery :
          ~ mcp_slot_skipped_by_time
              tr (te_time ev_delivery) receiver (slot_number s)).
      {
        eapply mcp_slot_not_skipped_by_later_time; eauto.
      }
      assert (Hactive : active_participating s st_before = true).
      {
        eapply
          (mcp_reactive_later_state_active_from_open
             (tr:=tr) (net:=net) (dst:=receiver)
             (ev_later:=ev_delivery)
             (pre_later:=pre) (post_later:=post)
             (net_before_later:=net_before)
             (net_after_later:=net_after)
             (st_before:=st_before) s ev_open).
        {
          exact Hreceiver_honest.
        }
        {
          exact Hin_open.
        }
        {
          exact Hopened.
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
          rewrite <- Hdelivery_dst.
          exact Hstate_before.
        }
        {
          exact Hopen_before.
        }
        {
          exact Hopenings_scheduled.
        }
        {
          exact Hnot_completed_delivery.
        }
        {
          exact Hnot_skipped_delivery.
        }
      }
      exists vote, ev_delivery.
      repeat first [assumption | split].
      unfold mcp_reactive_vote_processing_event.
      exists delivered_packet, outputs, new_packets,
        (tp_src delivered_packet), sent,
        pre, post, net_before, net_after, st_before, st_after.
      repeat split; try assumption.
      {
        rewrite <- Hdelivery_dst.
        exact Hstate_before.
      }
      {
        rewrite <- Hdelivery_dst.
        exact Hstate_after.
      }
      {
        left.
        exact Hdelivery_body.
      }
      {
        rewrite Hslot.
        exact Hactive.
      }
      {
        rewrite <- Hdelivery_dst.
        rewrite <- Hdelivery_body.
        exact Hhandler.
      }
    }
  Qed.

  (**
    Collect one delivered first-round vote from every honest validator.

    All timer, send, and delivery facts are derived from the executable open
    handler and the generic clock/network contracts.  In particular, the
    statement allows the slot's configured vote deadline to precede GST.
  *)
  Lemma mcp_reactive_open_vote_delivery_witnesses
      (GST timer_lag open_cutoff progress_cutoff delivery_cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (receiver : Validator) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun p =>
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest receiver ->
    In s watched_slots ->
    (forall v,
      In v validators ->
      @honest_node Validator node_is_honest v ->
      exists ev_open,
        In ev_open tr /\
        mcp_open_slot_input_event v s ev_open /\
        mcp_event_outputs v (MOutputOpened s) ev_open /\
        te_time ev_open <= open_cutoff) ->
    (forall v opened,
      @honest_node Validator node_is_honest v ->
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_completed_by_time
          tr progress_cutoff v (slot_number s)) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_skipped_by_time
          tr progress_cutoff v (slot_number s)) ->
    (forall v phase_slot slot_state,
      @honest_node Validator node_is_honest v ->
      valid_vote_message v
        (vote_message_for decrypt_share sign_entry
           v phase_slot slot_state) = true) ->
    Nat.max
        open_cutoff
        (mcp_timer_deadline
           network_delta phase_gap clock_epsilon (MTimerVote s) +
         clock_epsilon) +
      timer_lag <= progress_cutoff ->
    reliable_delivery_deadline
      GST network_delta
      (Nat.max
         open_cutoff
         (mcp_timer_deadline
            network_delta phase_gap clock_epsilon (MTimerVote s) +
          clock_epsilon) +
       timer_lag) <= delivery_cutoff ->
    progress_cutoff <= delivery_cutoff ->
    delivery_cutoff <= tn_time net ->
    exists events,
      (forall sender,
        In sender (List.filter node_is_honest validators) ->
        exists ev,
          In ev events /\
          mcp_reactive_vote_delivery tr s receiver sender ev) /\
      (forall ev,
        In ev events ->
        exists sender,
          In sender (List.filter node_is_honest validators) /\
          mcp_reactive_vote_delivery tr s receiver sender ev) /\
      forall ev,
        In ev events ->
        te_time ev <= delivery_cutoff.
  Proof using All.
    intros Himplementation.
    intros Hexec Hclock Hreliable Hreceiver_honest Hwatched
      Hopened Hopenings_scheduled Hnot_completed Hnot_skipped
      Hvalid_vote Hsend_cutoff Hdelivery_cutoff
      Hprogress_delivery Htrace_end.
    set (honest_validators := List.filter node_is_honest validators).
    assert
      (Hall_honest :
        forall sender,
          In sender honest_validators ->
          @honest_node Validator node_is_honest sender).
    {
      intros sender Hsender.
      subst honest_validators.
      apply List.filter_In in Hsender as [_ Hsender_honest].
      exact Hsender_honest.
    }
    induction honest_validators as [|sender rest IH].
    {
      exists [].
      repeat split; intros; contradiction.
    }
    assert
      (Hsender_honest :
        @honest_node Validator node_is_honest sender).
    {
      apply Hall_honest.
      simpl.
      auto.
    }
    destruct
      (Hopened sender (validators_all sender) Hsender_honest)
      as [ev_open
        [Hin_open [Hopen_input [Hopened_output Hopen_time]]]].
    assert
      (Hsender_send_bound :
        Nat.max
            (te_time ev_open)
            (mcp_timer_deadline
               network_delta phase_gap clock_epsilon (MTimerVote s) +
             clock_epsilon) +
          timer_lag <= progress_cutoff).
    {
      eapply Nat.le_trans.
      {
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_r.
        exact Hopen_time.
      }
      {
        exact Hsend_cutoff.
      }
    }
    assert
      (Hsender_delivery_horizon :
        reliable_delivery_deadline
            GST network_delta
            (Nat.max
               (te_time ev_open)
               (mcp_timer_deadline
                  network_delta phase_gap clock_epsilon (MTimerVote s) +
                clock_epsilon) +
             timer_lag) <=
          tn_time net).
    {
      eapply Nat.le_trans.
      {
        unfold reliable_delivery_deadline.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_l.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_r.
        exact Hopen_time.
      }
      {
        eapply Nat.le_trans.
        {
          exact Hdelivery_cutoff.
        }
        {
          exact Htrace_end.
        }
      }
    }
    destruct
      (mcp_reactive_open_honest_vote_delivery_witness
         (GST:=GST) (timer_lag:=timer_lag)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) s (v:=sender) (dst:=receiver)
         ev_open (progress_cutoff:=progress_cutoff)
         Himplementation Hexec Hclock Hreliable Hsender_honest Hreceiver_honest Hwatched
         Hin_open Hopen_input Hopened_output
         (fun opened Hopened_by_time =>
            Hopenings_scheduled
              sender opened Hsender_honest Hopened_by_time)
         (Hnot_completed sender Hsender_honest)
         (Hnot_skipped sender Hsender_honest)
         Hsender_send_bound
         (Nat.le_trans _ _ _ Hprogress_delivery Htrace_end)
         Hsender_delivery_horizon
         (fun phase_slot slot_state =>
            Hvalid_vote sender phase_slot slot_state Hsender_honest))
      as (vote & delivered_packet & deliver_ev & outputs & new_packets
        & Hslot & Hvoter & Hvalid & Hin_deliver & Hdeliver
        & Hdst & Hbody & _Hsent_local & Hdeliver_time).
    assert (Hdeliver_cutoff : te_time deliver_ev <= delivery_cutoff).
    {
      eapply Nat.le_trans.
      {
        exact Hdeliver_time.
      }
      eapply Nat.le_trans.
      {
        unfold reliable_delivery_deadline.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_l.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_r.
        exact Hopen_time.
      }
      {
        exact Hdelivery_cutoff.
      }
    }
    destruct IH as [rest_events [Hrest_witness [Hrest_source Hrest_time]]].
    {
      intros other Hother.
      apply Hall_honest.
      simpl.
      auto.
    }
    exists (deliver_ev :: rest_events).
    split.
    {
      intros other Hother.
      simpl in Hother.
      destruct Hother as [Heq | Hother].
      {
        subst other.
        exists deliver_ev.
        split.
        {
          simpl.
          auto.
        }
        {
          exists vote, delivered_packet, outputs, new_packets.
          repeat split; assumption.
        }
      }
      {
        destruct (Hrest_witness other Hother)
          as [ev [Hin_ev Hdelivery]].
        exists ev.
        split.
        {
          simpl.
          auto.
        }
        {
          exact Hdelivery.
        }
      }
    }
    split.
    {
      intros ev Hin_ev.
      simpl in Hin_ev.
      destruct Hin_ev as [Heq | Hin_ev].
      {
        subst ev.
        exists sender.
        split.
        {
          simpl.
          auto.
        }
        {
          exists vote, delivered_packet, outputs, new_packets.
          repeat split; assumption.
        }
      }
      {
        destruct (Hrest_source ev Hin_ev)
          as [other [Hother Hdelivery]].
        exists other.
        split.
        {
          simpl.
          auto.
        }
        {
          exact Hdelivery.
        }
      }
    }
    {
      intros ev Hin_ev.
      simpl in Hin_ev.
      destruct Hin_ev as [Heq | Hin_ev].
      {
        subst ev.
        exact Hdeliver_cutoff.
      }
      {
        exact (Hrest_time ev Hin_ev).
      }
    }
  Qed.

  (**
    Collect one effective vote-processing event from every honest validator.

    This refines [mcp_reactive_open_vote_delivery_witnesses]: an original
    delivery that preceded [receiver]'s open event is replaced by the concrete
    loopback-replay delivery that releases the buffered vote.  The cutoff is
    unchanged and no phase-timer ordering is introduced.
  *)
  Lemma mcp_reactive_open_vote_processing_witnesses
      (GST timer_lag open_cutoff cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (receiver : Validator) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun p =>
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest receiver ->
    In s watched_slots ->
    (forall v,
      In v validators ->
      @honest_node Validator node_is_honest v ->
      exists ev_open,
        In ev_open tr /\
        mcp_open_slot_input_event v s ev_open /\
        mcp_event_outputs v (MOutputOpened s) ev_open /\
        te_time ev_open <= open_cutoff) ->
    (forall v opened,
      @honest_node Validator node_is_honest v ->
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_completed_by_time tr cutoff v (slot_number s)) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_skipped_by_time tr cutoff v (slot_number s)) ->
    (forall v phase_slot slot_state,
      @honest_node Validator node_is_honest v ->
      valid_vote_message v
        (vote_message_for decrypt_share sign_entry
           v phase_slot slot_state) = true) ->
    Nat.max
        open_cutoff
        (mcp_timer_deadline
           network_delta phase_gap clock_epsilon (MTimerVote s) +
         clock_epsilon) +
      timer_lag <= cutoff ->
    reliable_delivery_deadline
      GST network_delta
      (Nat.max
         open_cutoff
         (mcp_timer_deadline
            network_delta phase_gap clock_epsilon (MTimerVote s) +
          clock_epsilon) +
       timer_lag) <= cutoff ->
    cutoff <= tn_time net ->
    exists events,
      (forall sender,
        In sender (List.filter node_is_honest validators) ->
        exists vote ev,
          In ev events /\
          vote_message_slot vote = s /\
          vote_message_voter vote = sender /\
          valid_vote_message sender vote = true /\
          mcp_reactive_vote_processing_event
            tr net receiver vote ev) /\
      (forall ev,
        In ev events ->
        exists sender vote,
          In sender (List.filter node_is_honest validators) /\
          vote_message_slot vote = s /\
          vote_message_voter vote = sender /\
          valid_vote_message sender vote = true /\
          mcp_reactive_vote_processing_event
            tr net receiver vote ev) /\
      forall ev,
        In ev events ->
        te_time ev <= cutoff.
  Proof using All.
    intros Himplementation.
    intros Hexec Hclock Hreliable Hreceiver_honest Hwatched
      Hopened Hopenings_scheduled Hnot_completed Hnot_skipped
      Hvalid_vote Hsend_cutoff Hdelivery_cutoff Hcutoff_end.
    destruct
      (mcp_reactive_open_vote_delivery_witnesses
         (GST:=GST) (timer_lag:=timer_lag)
         (open_cutoff:=open_cutoff) (progress_cutoff:=cutoff)
         (delivery_cutoff:=cutoff) (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (receiver:=receiver)
         s Himplementation Hexec Hclock Hreliable Hreceiver_honest Hwatched
         Hopened Hopenings_scheduled Hnot_completed Hnot_skipped
         Hvalid_vote Hsend_cutoff Hdelivery_cutoff
         (Nat.le_refl cutoff) Hcutoff_end)
      as [raw_events [Hraw_witness [Hraw_source Hraw_time]]].
    destruct
      (Hopened receiver (validators_all receiver) Hreceiver_honest)
      as [ev_open
        [Hin_open [Hopen_input [Hopened_output Hopen_time]]]].
    assert
      (Hreplay_cutoff :
        reliable_delivery_deadline
          GST network_delta (te_time ev_open) <= cutoff).
    {
      eapply Nat.le_trans.
      {
        unfold reliable_delivery_deadline.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_l.
        eapply Nat.le_trans.
        {
          exact Hopen_time.
        }
        {
          eapply Nat.le_trans.
          {
            apply Nat.le_max_l.
          }
          {
            apply Nat.le_add_r.
          }
        }
      }
      {
        exact Hdelivery_cutoff.
      }
    }
    remember
      (List.filter node_is_honest validators)
      as honest_validators eqn:Hhonest_validators.
    assert
      (Hall_honest :
        forall sender,
          In sender honest_validators ->
          @honest_node Validator node_is_honest sender).
    {
      intros sender Hsender.
      subst honest_validators.
      apply List.filter_In in Hsender as [_ Hsender_honest].
      exact Hsender_honest.
    }
    clear Hhonest_validators Hraw_source.
    induction honest_validators as [|sender rest IH].
    {
      exists [].
      repeat split; intros; contradiction.
    }
    assert
      (Hsender_honest :
        @honest_node Validator node_is_honest sender).
    {
      apply Hall_honest.
      simpl.
      auto.
    }
    destruct
      (Hraw_witness sender (or_introl eq_refl))
      as [ev_delivery [Hin_raw_events Hraw_delivery]].
    destruct
      (mcp_reactive_vote_delivery_has_processing_event
         (GST:=GST) (cutoff:=cutoff)
         (tr:=tr) (net:=net) (s:=s)
         (receiver:=receiver) (sender:=sender)
         (ev_delivery:=ev_delivery)
         watched_slots ev_open
         Himplementation Hexec Hreliable Hreceiver_honest Hwatched Hraw_delivery
         Hin_open Hopen_input Hopened_output
         (fun opened Hopened_by_time =>
            Hopenings_scheduled
              receiver opened Hreceiver_honest Hopened_by_time)
         (Hnot_completed receiver Hreceiver_honest)
         (Hnot_skipped receiver Hreceiver_honest)
         (Hraw_time ev_delivery Hin_raw_events)
         Hreplay_cutoff Hcutoff_end)
      as (vote & ev_process & Hslot & Hvoter & Hvalid
        & _Hdelivery_payload & Hprocessed & Hprocess_time).
    destruct IH as [rest_events [Hrest_witness [Hrest_source Hrest_time]]].
    {
      intros other Hother.
      apply Hraw_witness.
      simpl.
      auto.
    }
    {
      intros other Hother.
      apply Hall_honest.
      simpl.
      auto.
    }
    exists (ev_process :: rest_events).
    split.
    {
      intros other Hother.
      simpl in Hother.
      destruct Hother as [Heq | Hother].
      {
        subst other.
        exists vote, ev_process.
        repeat split; try assumption.
        simpl.
        auto.
      }
      {
        destruct (Hrest_witness other Hother)
          as (other_vote & other_ev & Hin_other & Hother_slot
            & Hother_voter & Hother_valid & Hother_processed).
        exists other_vote, other_ev.
        repeat split; try assumption.
        simpl.
        auto.
      }
    }
    split.
    {
      intros ev Hin_ev.
      simpl in Hin_ev.
      destruct Hin_ev as [Heq | Hin_ev].
      {
        subst ev.
        exists sender, vote.
        repeat split; try assumption.
        simpl.
        auto.
      }
      {
        destruct (Hrest_source ev Hin_ev)
          as (other & other_vote & Hother_in & Hother_slot
            & Hother_voter & Hother_valid & Hother_processed).
        exists other, other_vote.
        repeat split; try assumption.
        simpl.
        auto.
      }
    }
    {
      intros ev Hin_ev.
      simpl in Hin_ev.
      destruct Hin_ev as [Heq | Hin_ev].
      {
        subst ev.
        exact Hprocess_time.
      }
      {
        exact (Hrest_time ev Hin_ev).
      }
    }
  Qed.

  (**
    Effective vote processing has a causally earlier slot-open output.

    The processing predicate records an active handler pre-state.  Reachability
    of that state supplies the concrete open event that made the slot active;
    strict event-time growth then places that output before the processing
    event.  This fact lets later proofs reconstruct activity in any split of
    the same execution instead of comparing existential network states.
  *)
  Lemma mcp_reactive_vote_processing_has_prior_open
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator) (vote : VoteMessageT)
      (ev_process : McpEventT) :
    @honest_node Validator node_is_honest receiver ->
    mcp_reactive_vote_processing_event
      tr net receiver vote ev_process ->
    exists ev_open,
      In ev_open tr /\
      mcp_event_outputs
        receiver (MOutputOpened (vote_message_slot vote)) ev_open /\
      te_time ev_open < te_time ev_process.
  Proof.
    intros Hhonest Hprocess.
    destruct Hprocess as
      (transport_packet & outputs & new_packets & original_src & sent
       & pre & post & net_before & net_after & st_before & st_after
       & Htr & Hprefix & Hstep & Hsuffix
       & Hstate_before & Hstate_after & Hkind & Hdst & Hbody
       & Hactive & Hhandler).
    destruct
      (mcp_active_participating_opened_output_by_network_time
         (tr:=pre) (net:=net_before)
         receiver (vote_message_slot vote) (st:=st_before)
         Hprefix Hhonest Hstate_before Hactive)
      as [ev_open [Hin_open [Hopen_time Hopened]]].
    exists ev_open.
    split.
    {
      rewrite Htr.
      apply in_app_iff.
      left.
      exact Hin_open.
    }
    split.
    {
      exact Hopened.
    }
    {
      pose proof (timed_step_time Hstep) as [Hprocess_after_prefix _].
      exact (Nat.le_lt_trans _ _ _ Hopen_time Hprocess_after_prefix).
    }
  Qed.

  (**
    One timed delivery event cannot effectively process two different votes.

    Direct deliveries and buffered replays use disjoint message constructors;
    within either envelope, constructor injectivity identifies the embedded
    vote.  This is used only for the equality case when selecting the latest
    quorum-forming processing event.
  *)
  Lemma mcp_reactive_vote_processing_event_vote_unique
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator) (vote vote' : VoteMessageT)
      (ev_process : McpEventT) :
    mcp_reactive_vote_processing_event
      tr net receiver vote ev_process ->
    mcp_reactive_vote_processing_event
      tr net receiver vote' ev_process ->
    vote = vote'.
  Proof.
    intros Hprocess Hprocess'.
    destruct Hprocess as
      (transport_packet & outputs & new_packets & original_src & sent
       & pre & post & net_before & net_after & st_before & st_after
       & Htr & Hprefix & Hstep & Hsuffix
       & Hstate_before & Hstate_after & Hkind & Hdst & Hbody
       & Hactive & Hhandler).
    destruct Hprocess' as
      (transport_packet' & outputs' & new_packets' & original_src' & sent'
       & pre' & post' & net_before' & net_after' & st_before' & st_after'
       & Htr' & Hprefix' & Hstep' & Hsuffix'
       & Hstate_before' & Hstate_after' & Hkind' & Hdst' & Hbody'
       & Hactive' & Hhandler').
    rewrite Hkind in Hkind'.
    inversion Hkind'; subst transport_packet' outputs' new_packets'.
    destruct Hbody as [Hdirect | Hreplay];
      destruct Hbody' as [Hdirect' | Hreplay'];
      congruence.
  Qed.

  (**
    Step-local form of buffered-replay execution.

    Unlike the trace-level replay lemma above, this version consumes a chosen
    [timed_step] split.  It is useful when several processing events must be
    reflected into one common later pre-state.
  *)
  Lemma mcp_reactive_honest_replay_step_runs_original_handler
      (net_before net_after : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (st_before : McpLocalStateT)
      (original_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @honest_node Validator node_is_honest (tp_dst p) ->
    @timed_step McpTimedParamsT net_before net_after ev ->
    tn_state net_before (tp_dst p) = McpHonestState st_before ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    tp_body p = MMsgBufferedReplay original_src buffered ->
    exists st_after sent next_id',
      tn_state net_after (tp_dst p) = McpHonestState st_after /\
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_fallback_vote valid_mvba_input
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        (local_clock (tp_dst p) (te_time ev))
        (tp_dst p) original_src
        (buffered_mcp_message_payload buffered) st_before =
      (outputs, st_after, sent) /\
      @tag_packets_from McpTimedParamsT
        (te_time ev) (tn_next_id net_before) (tp_dst p) sent =
      (new_packets, next_id').
  Proof.
    intros Hhonest Hstep Hstate Hkind Hbody.
    destruct p as
      [packet_id packet_sender packet_src packet_dst packet_body packet_sent_at].
    cbn in *.
    subst packet_body.
    destruct
      (mcp_honest_deliver_step_runs_honest_handler_with_packet_tags
         (net_before:=net_before) (net_after:=net_after)
         (p:=
            (@mkTimedPacket McpTimedParamsT
               packet_id packet_sender packet_src packet_dst
               (MMsgBufferedReplay original_src buffered) packet_sent_at))
         (outputs:=outputs) (new_packets:=new_packets)
         (ev:=ev) (st_before:=st_before)
         Hhonest Hstep Hstate Hkind)
      as (st_after & sent & next_id'
        & Hstate_after & Hhandler & Htag).
    exists st_after, sent, next_id'.
    split.
    {
      exact Hstate_after.
    }
    split.
    {
      destruct buffered; exact Hhandler.
    }
    {
      exact Htag.
    }
  Qed.

  (**
    A processed vote strictly before a chosen later event is present in that
    event's exact pre-state.

    The proof re-splits the caller's fixed prefix at the processing event,
    reconstructs activity from the causally prior open output, executes either
    the direct or replay envelope, and then uses vote preservation through the
    remaining prefix.  Consequently all callers reason about one concrete
    receiver state rather than unrelated existential execution witnesses.
  *)
  Import decidable.

  Lemma mcp_reactive_record_vote_chunks_contains_valid_chunk
      (eligible : bool) (chunks : list ChunkMessageT) (chunk : ChunkMessageT)
      (st : @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    In chunk chunks ->
    valid_chunk_message chunk = true ->
    In chunk
      (mss_chunks (record_valid_vote_chunks valid_chunk_message eligible chunks st)).
  Proof.
    revert st.
    induction chunks as [|head rest IH]; intros st Hin Hvalid.
    { contradiction. }
    destruct Hin as [Heq | Hin].
    {
      subst head; cbn [record_valid_vote_chunks]; rewrite Hvalid.
      eapply mcp_liveness_record_valid_vote_chunks_preserves_chunks.
      apply mcp_liveness_record_chunk_contains.
    }
    cbn [record_valid_vote_chunks].
    destruct (valid_chunk_message head); apply IH; assumption.
  Qed.

  (** Vote deduplication does not discard valid chunks in an accepted message.
      This holds for direct delivery and for the original handler invoked by
      buffered replay. *)
  Lemma mcp_reactive_honest_vote_handler_records_valid_chunk
      (now : LocalTime) (me src : Validator) (vote : VoteMessageT)
      (chunk : ChunkMessageT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    honest_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src (MMsgVote vote) st = (outputs, st', sent) ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    active_participating (vote_message_slot vote) st = true ->
    In chunk (vote_message_chunks vote) ->
    valid_chunk_message chunk = true ->
    In chunk (mss_chunks (get_slot_state (vote_message_slot vote) st')).
  Proof using All.
    intros Hhandler Hmember Hvalid Hactive Hin Hchunk_valid.
    change
      (honest_protocol_message_handler
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
        fallback_decoded_root sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_fallback_vote valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src (MMsgVote vote) st = (outputs, st', sent)) in Hhandler.
    cbn [honest_protocol_message_handler] in Hhandler.
    rewrite bool_decide_eq_true_2 in Hhandler
      by (repeat split; assumption).
    set (s := vote_message_slot vote) in *.
    set (slot_state0 := get_slot_state s st) in *.
    set (slot_state :=
      if vote_seen vote (mss_votes slot_state0)
      then record_valid_vote_chunks valid_chunk_message
        (bool_decide (now <= slot_deadline s)) (vote_message_chunks vote) slot_state0
      else record_vote vote (record_valid_vote_chunks valid_chunk_message
        (bool_decide (now <= slot_deadline s)) (vote_message_chunks vote) slot_state0))
      in Hhandler.
    assert (Hstored : In chunk (mss_chunks slot_state)).
    {
      subst slot_state.
      destruct (vote_seen vote (mss_votes slot_state0)).
      { eapply mcp_reactive_record_vote_chunks_contains_valid_chunk; eauto. }
      rewrite mcp_liveness_record_vote_preserves_chunks.
      eapply mcp_reactive_record_vote_chunks_contains_valid_chunk; eauto.
    }
    assert (Hphase :
      forall (phase_outputs : list McpOutputT) (phase_state : McpLocalStateT)
        (phase_sent : list (Validator * McpMessageT)),
        slot_phase_step
          validators phase_gap fallback_reencoded_chunk
          fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
          sign_entry sign_fallback_entry sign_fallback_slot
          valid_fast_metablock valid_mvba_input try_fallback_metablock
          me now s (put_slot_state s slot_state st) =
          (phase_outputs, phase_state, phase_sent) ->
        In chunk (mss_chunks (get_slot_state s phase_state))).
    {
      intros phase_outputs phase_state phase_sent Hstep.
      eapply mcp_liveness_slot_phase_preserves_local_chunks.
      { exact Hstep. }
      rewrite mcp_liveness_get_put_slot_state_eq; exact Hstored.
    }
    destruct (try_fast_metablock s (mss_votes slot_state)) as [mb |] eqn:Hfast.
    {
      destruct (bool_decide
        (metablock_for_slot s mb = true /\ valid_fast_metablock mb = true)).
      {
        destruct (process_fast_metablock_and_due_mvba
          validators phase_gap decrypt_share recover_proposals sign_commit_entries
          valid_fast_metablock valid_commit_vote valid_mvba_input
          try_fallback_metablock me now s mb slot_state)
          as [[slot_after initial_outputs] initial_sent] eqn:Hprocess.
        eapply mcp_liveness_continue_preserves_local_chunks.
        { exact Hhandler. }
        rewrite mcp_liveness_get_put_slot_state_eq.
        assert (Hsame : mss_chunks slot_after = mss_chunks slot_state).
        { eapply mcp_liveness_process_fast_and_due_mvba_preserves_chunks;
            exact Hprocess. }
        rewrite Hsame.
        exact Hstored.
      }
      {
        destruct (slot_phase_step
          validators phase_gap fallback_reencoded_chunk
          fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
          sign_entry sign_fallback_entry sign_fallback_slot
          valid_fast_metablock valid_mvba_input try_fallback_metablock
          me now s (put_slot_state s slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hstep.
        eapply mcp_liveness_continue_preserves_local_chunks.
        { exact Hhandler. }
        eapply Hphase; reflexivity.
      }
    }
    {
      destruct (slot_phase_step
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input try_fallback_metablock
        me now s (put_slot_state s slot_state st))
        as [[phase_outputs phase_state] phase_sent] eqn:Hstep.
      eapply mcp_liveness_continue_preserves_local_chunks.
      { exact Hhandler. }
      eapply Hphase; reflexivity.
    }
  Qed.

  Lemma mcp_reactive_processing_vote_seen_in_later_prestate
      (tr : list McpEventT) (process_net net : McpNetworkT)
      (receiver : Validator) (vote : VoteMessageT)
      (ev_process ev_later : McpEventT)
      (pre_later post_later : list McpEventT)
      (net_before_later net_after_later : McpNetworkT)
      (st_later : McpLocalStateT) :
    @honest_node Validator node_is_honest receiver ->
    mcp_reactive_vote_processing_event
      tr process_net receiver vote ev_process ->
    tr = pre_later ++ ev_later :: post_later ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_later pre_later ->
    @timed_step McpTimedParamsT
      net_before_later net_after_later ev_later ->
    @timed_step_star McpTimedParamsT net_after_later net post_later ->
    tn_state net_before_later receiver = McpHonestState st_later ->
    te_time ev_process < te_time ev_later ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) receiver opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr (te_time ev_later) receiver
        (slot_number (vote_message_slot vote)) ->
    ~ mcp_slot_skipped_by_time
        tr (te_time ev_later) receiver
        (slot_number (vote_message_slot vote)) ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    vote_seen vote
      (mss_votes (get_slot_state (vote_message_slot vote) st_later)) = true /\
    forall chunk,
      In chunk (vote_message_chunks vote) ->
      valid_chunk_message chunk = true ->
      In chunk (mss_chunks (get_slot_state (vote_message_slot vote) st_later)).
  Proof using All.
    intros Hhonest Hprocess Htr_later Hprefix_later Hstep_later
      Hsuffix_later Hstate_later Hprocess_before Hopenings_scheduled
      Hnot_completed Hnot_skipped Hmember Hvalid.
    pose proof Hprocess as Hprocess_envelope.
    destruct Hprocess_envelope as
      (transport_packet & outputs & new_packets & original_src & sent
       & process_pre & process_post & process_net_before & process_net_after
       & process_st_before & process_st_after
       & Hprocess_tr & Hprocess_prefix & Hprocess_step & Hprocess_suffix
       & Hprocess_state_before & Hprocess_state_after
       & Hkind & Hdst & Hbody & Hprocess_active & Hprocess_handler).
    assert (Hin_process : In ev_process tr).
    {
      rewrite Hprocess_tr.
      apply in_app_iff.
      right.
      simpl.
      left.
      reflexivity.
    }
    assert (Hin_process_prefix : In ev_process pre_later).
    {
      eapply mcp_liveness_event_strictly_before_split_in_prefix.
      {
        exact Htr_later.
      }
      {
        exact Hstep_later.
      }
      {
        exact Hsuffix_later.
      }
      {
        exact Hin_process.
      }
      {
        exact Hprocess_before.
      }
    }
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT)
         net_before_later pre_later ev_process
         Hprefix_later Hin_process_prefix)
      as (pre_process & between & net_before_process & net_after_process
        & Hpre_later & Hprefix_process & Hstep_process & Hbetween).
    assert
      (Hinitial_state :
        tn_state (@timed_init_network McpTimedParamsT) receiver =
          McpHonestState initial_mcp_local_state).
    {
      replace
        (tn_state (@timed_init_network McpTimedParamsT) receiver)
      with
        (@initial_node_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert ByzantineData
           node_is_honest byzantine_init receiver)
      by reflexivity.
      unfold initial_node_state, honest_node in *.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before_process) (tr:=pre_process)
         receiver (st:=initial_mcp_local_state)
         Hprefix_process Hinitial_state)
      as [st_before_process Hstate_before_process].
    assert
      (Hfull_process_split :
        tr =
          pre_process ++
          ev_process :: (between ++ ev_later :: post_later)).
    {
      rewrite Htr_later.
      rewrite Hpre_later.
      rewrite <- app_assoc.
      reflexivity.
    }
    assert
      (Hafter_process :
        @timed_step_star McpTimedParamsT
          net_after_process net
          (between ++ ev_later :: post_later)).
    {
      eapply mcp_timed_step_star_app.
      {
        exact Hbetween.
      }
      {
        econstructor.
        {
          exact Hstep_later.
        }
        {
          exact Hsuffix_later.
        }
      }
    }
    destruct
      (mcp_reactive_vote_processing_has_prior_open
         (tr:=tr) (net:=process_net) (receiver:=receiver)
         (vote:=vote) (ev_process:=ev_process)
         Hhonest Hprocess)
      as [ev_open [Hin_open [Hopened Hopen_before_process]]].
    assert
      (Hnot_completed_process :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_process) receiver
            (slot_number (vote_message_slot vote))).
    {
      eapply mcp_slot_not_completed_by_later_time.
      {
        exact (Nat.lt_le_incl _ _ Hprocess_before).
      }
      {
        exact Hnot_completed.
      }
    }
    assert
      (Hnot_skipped_process :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_process) receiver
            (slot_number (vote_message_slot vote))).
    {
      eapply mcp_slot_not_skipped_by_later_time.
      {
        exact (Nat.lt_le_incl _ _ Hprocess_before).
      }
      {
        exact Hnot_skipped.
      }
    }
    assert
      (Hactive_process :
        active_participating
          (vote_message_slot vote) st_before_process = true).
    {
      eapply
        (mcp_reactive_later_state_active_from_open
           (tr:=tr) (net:=net) (dst:=receiver)
           (ev_later:=ev_process)
           (pre_later:=pre_process)
           (post_later:=between ++ ev_later :: post_later)
           (net_before_later:=net_before_process)
           (net_after_later:=net_after_process)
           (st_before:=st_before_process)
           (vote_message_slot vote) ev_open);
        eauto.
    }
    assert
      (Htransport_honest :
        @honest_node Validator node_is_honest (tp_dst transport_packet)).
    {
      rewrite Hdst.
      exact Hhonest.
    }
    assert
      (Htransport_state :
        tn_state net_before_process (tp_dst transport_packet) =
          McpHonestState st_before_process).
    {
      rewrite Hdst.
      exact Hstate_before_process.
    }
    destruct Hbody as [Hdirect | Hreplay].
    {
      destruct
        (mcp_honest_deliver_step_runs_honest_handler_with_packet_tags
           (net_before:=net_before_process)
           (net_after:=net_after_process)
           (p:=transport_packet) (outputs:=outputs)
           (new_packets:=new_packets) (ev:=ev_process)
           (st_before:=st_before_process)
           Htransport_honest Hstep_process Htransport_state Hkind)
        as (st_after_process & sent_process & next_id'
          & Hstate_after_process & Hhandler & Htag).
      assert
        (Hhandler_vote :
          @honest_net_handler
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _ _ _ _ _ _
            validators phase_gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
            sign_entry sign_fallback_entry sign_fallback_slot
            sign_commit_entries valid_chunk_message valid_vote_message
            valid_fast_metablock valid_commit_vote
            valid_fast_commit_certificate valid_fallback_vote
            valid_mvba_input try_fast_metablock
            try_fast_commit_certificate try_fallback_metablock
            (local_clock receiver (te_time ev_process))
            receiver (tp_src transport_packet) (MMsgVote vote)
            st_before_process =
          (outputs, st_after_process, sent_process)).
      {
        rewrite <- Hdst, <- Hdirect.
        exact Hhandler.
      }
      assert
        (Hseen_after_process :
          vote_seen vote
            (mss_votes
               (get_slot_state
                  (vote_message_slot vote) st_after_process)) = true).
      {
        eapply mcp_liveness_honest_net_handler_vote_seen.
        {
          exact Hhandler_vote.
        }
        {
          exact Hmember.
        }
        {
          exact Hvalid.
        }
        {
          exact Hactive_process.
        }
      }
      destruct
        (mcp_liveness_timed_step_star_preserves_vote_seen
           (net:=net_after_process) (net':=net_before_later)
           (tr:=between) (v:=receiver)
           (vote_message_slot vote) vote Hhonest Hbetween)
        as [st_before_later' [Hstate_before_later' Hseen_later]].
      {
        exists st_after_process.
        split.
        {
          rewrite <- Hdst.
          exact Hstate_after_process.
        }
        {
          exact Hseen_after_process.
        }
      }
      assert
        (Hstates :
          @McpHonestState
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert ByzantineData st_before_later' =
          @McpHonestState
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert ByzantineData st_later).
      {
        transitivity (tn_state net_before_later receiver).
        {
          symmetry.
          exact Hstate_before_later'.
        }
        {
          exact Hstate_later.
        }
      }
      inversion Hstates; subst st_before_later'.
      split; [exact Hseen_later |].
      intros chunk Hchunk_in Hchunk_valid.
      assert (Hchunk_after :
        In chunk
          (mss_chunks (get_slot_state (vote_message_slot vote) st_after_process))).
      {
        eapply mcp_reactive_honest_vote_handler_records_valid_chunk; eauto.
      }
      assert (Hchunk_transport :
        exists st_later',
          tn_state net_before_later receiver = McpHonestState st_later' /\
          mcp_local_chunks_incl st_after_process st_later').
      {
        eapply mcp_liveness_timed_step_star_local_chunks_incl.
        { exact Hbetween. }
        rewrite <- Hdst; exact Hstate_after_process.
      }
      destruct Hchunk_transport as [st_later' [Hstate_later' Hchunks]].
      rewrite Hstate_later in Hstate_later'.
      inversion Hstate_later'; subst st_later'.
      exact (Hchunks (vote_message_slot vote) chunk Hchunk_after).
    }
    {
      destruct
        (mcp_reactive_honest_replay_step_runs_original_handler
           (net_before:=net_before_process)
           (net_after:=net_after_process)
           (p:=transport_packet) (outputs:=outputs)
           (new_packets:=new_packets) (ev:=ev_process)
           (st_before:=st_before_process)
           (original_src:=original_src) (buffered:=BufferedVote vote)
           Htransport_honest Hstep_process Htransport_state Hkind Hreplay)
        as (st_after_process & sent_process & next_id'
          & Hstate_after_process & Hhandler & Htag).
      assert
        (Hhandler_vote :
          @honest_net_handler
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _ _ _ _ _ _
            validators phase_gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
            sign_entry sign_fallback_entry sign_fallback_slot
            sign_commit_entries valid_chunk_message valid_vote_message
            valid_fast_metablock valid_commit_vote
            valid_fast_commit_certificate valid_fallback_vote
            valid_mvba_input try_fast_metablock
            try_fast_commit_certificate try_fallback_metablock
            (local_clock receiver (te_time ev_process))
            receiver original_src (MMsgVote vote) st_before_process =
          (outputs, st_after_process, sent_process)).
      {
        rewrite <- Hdst.
        exact Hhandler.
      }
      assert
        (Hseen_after_process :
          vote_seen vote
            (mss_votes
               (get_slot_state
                  (vote_message_slot vote) st_after_process)) = true).
      {
        eapply mcp_liveness_honest_net_handler_vote_seen.
        {
          exact Hhandler_vote.
        }
        {
          exact Hmember.
        }
        {
          exact Hvalid.
        }
        {
          exact Hactive_process.
        }
      }
      destruct
        (mcp_liveness_timed_step_star_preserves_vote_seen
           (net:=net_after_process) (net':=net_before_later)
           (tr:=between) (v:=receiver)
           (vote_message_slot vote) vote Hhonest Hbetween)
        as [st_before_later' [Hstate_before_later' Hseen_later]].
      {
        exists st_after_process.
        split.
        {
          rewrite <- Hdst.
          exact Hstate_after_process.
        }
        {
          exact Hseen_after_process.
        }
      }
      assert
        (Hstates :
          @McpHonestState
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert ByzantineData st_before_later' =
          @McpHonestState
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert ByzantineData st_later).
      {
        transitivity (tn_state net_before_later receiver).
        {
          symmetry.
          exact Hstate_before_later'.
        }
        {
          exact Hstate_later.
        }
      }
      inversion Hstates; subst st_before_later'.
      split; [exact Hseen_later |].
      intros chunk Hchunk_in Hchunk_valid.
      assert (Hchunk_after :
        In chunk
          (mss_chunks (get_slot_state (vote_message_slot vote) st_after_process))).
      {
        eapply mcp_reactive_honest_vote_handler_records_valid_chunk; eauto.
      }
      assert (Hchunk_transport :
        exists st_later',
          tn_state net_before_later receiver = McpHonestState st_later' /\
          mcp_local_chunks_incl st_after_process st_later').
      {
        eapply mcp_liveness_timed_step_star_local_chunks_incl.
        { exact Hbetween. }
        rewrite <- Hdst; exact Hstate_after_process.
      }
      destruct Hchunk_transport as [st_later' [Hstate_later' Hchunks]].
      rewrite Hstate_later in Hstate_later'.
      inversion Hstate_later'; subst st_later'.
      exact (Hchunks (vote_message_slot vote) chunk Hchunk_after).
    }
  Qed.

  (**
    A vote delivery no later than a chosen trigger event is present in the
    receiver state immediately after that trigger.

    When the delivery is earlier, this is the ordinary state-preservation
    argument.  When it is the trigger itself, the conclusion follows directly
    from the executable vote receive rule.  This equality case is what permits
    the last quorum-forming delivery to replace a prematurely fired phase
    timer.
  *)
  Lemma mcp_reactive_vote_delivery_seen_after_trigger
      (tr : list McpEventT) (net : McpNetworkT)
      (ev_delivery ev_open ev_trigger : McpEventT)
      (delivered_packet : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (vote : VoteMessageT) (bound : nat)
      (pre post : list McpEventT)
      (net_before net_after : McpNetworkT)
      (st_before st_after : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @honest_node Validator node_is_honest (tp_dst delivered_packet) ->
    tr = pre ++ ev_trigger :: post ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before pre ->
    @timed_step McpTimedParamsT net_before net_after ev_trigger ->
    @timed_step_star McpTimedParamsT net_after net post ->
    tn_state net_before (tp_dst delivered_packet) =
      McpHonestState st_before ->
    tn_state net_after (tp_dst delivered_packet) =
      McpHonestState st_after ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver
        McpTimedParamsT delivered_packet outputs new_packets ->
    tp_body delivered_packet = MMsgVote vote ->
    validator_member validators (vote_message_voter vote) = true ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    In ev_open tr ->
    mcp_event_outputs
      (tp_dst delivered_packet)
      (MOutputOpened (vote_message_slot vote)) ev_open ->
    te_time ev_open < te_time ev_delivery ->
    te_time ev_delivery <= te_time ev_trigger ->
    (forall opened,
      mcp_slot_opened_by_time
        tr (tn_time net) (tp_dst delivered_packet) opened ->
      mcp_slot_in_schedule slot_at opened) ->
    te_time ev_trigger <= bound ->
    ~ mcp_slot_completed_by_time
        tr bound (tp_dst delivered_packet)
        (slot_number (vote_message_slot vote)) ->
    ~ mcp_slot_skipped_by_time
        tr bound (tp_dst delivered_packet)
        (slot_number (vote_message_slot vote)) ->
    vote_seen vote
      (mss_votes
         (get_slot_state (vote_message_slot vote) st_after)) = true.
  Proof.
    intros Hexec Hhonest_dst Htr Hprefix Hstep Hsuffix
      Hstate_before Hstate_after Hin_delivery Hdelivery Hbody
      Hmember Hvalid Hin_open Hopened Hopen_before_delivery
      Hdelivery_before_trigger Hopenings_scheduled Htrigger_bound
      Hnot_completed Hnot_skipped.
    destruct
      (mcp_liveness_event_before_or_at_split
         (tr:=tr) (pre:=pre) (post:=post)
         (ev_middle:=ev_trigger) ev_delivery
         (net_before_middle:=net_before)
         (net_after_middle:=net_after) (net_final:=net)
         Htr Hprefix Hstep Hsuffix Hin_delivery
         Hdelivery_before_trigger)
      as [Heq | Hstrict].
    {
      subst ev_delivery.
      destruct
        (mcp_honest_deliver_step_runs_honest_handler_with_packet_tags
           (net_before:=net_before) (net_after:=net_after)
           (p:=delivered_packet) (outputs:=outputs)
           (new_packets:=new_packets) (ev:=ev_trigger)
           (st_before:=st_before)
           Hhonest_dst Hstep Hstate_before Hdelivery)
        as (handler_after & sent & next_id'
          & Hhandler_state & Hhandler & _Htag).
      assert
        (Hactive :
          active_participating (vote_message_slot vote) st_before = true).
      {
        destruct
          (mcp_liveness_open_output_unresolved_state_components_by_time_bound
             (tr:=tr) (pre_later:=pre) (post_later:=post)
             (ev_later:=ev_trigger)
             (net_before_later:=net_before)
             (net_after_later:=net_after) (net_final:=net)
             (v:=tp_dst delivered_packet) (st_later:=st_before)
             (bound:=bound) ev_open (vote_message_slot vote)
             Hhonest_dst Hin_open Hopened Htr Hprefix Hstep Hsuffix
             Hstate_before Hopen_before_delivery Hopenings_scheduled
             Htrigger_bound Hnot_completed Hnot_skipped)
          as [_ [_ [_ Hactive]]].
        exact Hactive.
      }
      assert
        (Hseen :
          vote_seen vote
            (mss_votes
               (get_slot_state
                  (vote_message_slot vote) handler_after)) = true).
      {
        eapply mcp_liveness_honest_net_handler_vote_seen.
        {
          rewrite <- Hbody.
          exact Hhandler.
        }
        {
          exact Hmember.
        }
        {
          exact Hvalid.
        }
        {
          exact Hactive.
        }
      }
      assert
        (Heq_after :
          @McpHonestState
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert ByzantineData handler_after =
          McpHonestState st_after).
      {
        transitivity
          (tn_state net_after (tp_dst delivered_packet)).
        {
          symmetry.
          exact Hhandler_state.
        }
        {
          exact Hstate_after.
        }
      }
      inversion Heq_after; subst handler_after.
      exact Hseen.
    }
    {
      assert
        (Hseen_before :
          vote_seen vote
            (mss_votes
               (get_slot_state
                  (vote_message_slot vote) st_before)) = true).
      {
        eapply
          (mcp_liveness_delivered_vote_seen_in_later_state_from_open_unresolved
             (tr:=tr) (net:=net)
             (p:=delivered_packet) (outputs:=outputs)
             (new_packets:=new_packets)
             ev_delivery ev_open
             (ev_later:=ev_trigger) (vote:=vote) (bound:=bound)
             (pre_later:=pre) (post_later:=post)
             (net_before_later:=net_before)
             (net_after_later:=net_after)
             (st_later:=st_before));
          eauto.
        eapply Nat.le_trans.
        {
          exact Hdelivery_before_trigger.
        }
        {
          exact Htrigger_bound.
        }
      }
      destruct
        (mcp_liveness_timed_step_preserves_vote_seen
           (net:=net_before) (net':=net_after)
           (ev:=ev_trigger) (v:=tp_dst delivered_packet)
           (vote_message_slot vote) vote Hhonest_dst Hstep)
        as [st_after' [Hstate_after' Hseen_after]].
      {
        exists st_before.
        split; assumption.
      }
      assert
        (Heq_after :
          @McpHonestState
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert ByzantineData st_after' =
          McpHonestState st_after).
      {
        transitivity
          (tn_state net_after (tp_dst delivered_packet)).
        {
          symmetry.
          exact Hstate_after'.
        }
        {
          exact Hstate_after.
        }
      }
      inversion Heq_after; subst st_after'.
      exact Hseen_after.
    }
  Qed.

  (**
    Among a finite collection containing one effective vote-processing event
    for every honest validator, the latest event leaves an honest receiver
    with a first-round quorum.

    Earlier processing events are reflected into the latest event's exact
    pre-state and preserved by its step.  If two collected events have the same
    timestamp, strict trace-time growth makes them the same event, and the
    transport envelope uniquely determines the vote processed there.
  *)
  Lemma mcp_reactive_latest_vote_processing_reaches_quorum
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (receiver : Validator)
      (events : list McpEventT) (cutoff : nat) :
    @honest_node Validator node_is_honest receiver ->
    mcp_honest_quorum validators node_is_honest ->
    (forall sender,
      In sender (List.filter node_is_honest validators) ->
      exists vote ev,
        In ev events /\
        vote_message_slot vote = s /\
        vote_message_voter vote = sender /\
        valid_vote_message sender vote = true /\
        mcp_reactive_vote_processing_event
          tr net receiver vote ev) ->
    (forall ev,
      In ev events ->
      exists sender vote,
        In sender (List.filter node_is_honest validators) /\
        vote_message_slot vote = s /\
        vote_message_voter vote = sender /\
        valid_vote_message sender vote = true /\
        mcp_reactive_vote_processing_event
          tr net receiver vote ev) ->
    (forall ev,
      In ev events ->
      te_time ev <= cutoff) ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) receiver opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr cutoff receiver (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr cutoff receiver (slot_number s) ->
    exists latest latest_vote
      pre post net_before net_after
      (st_before st_after : McpLocalStateT),
      In latest events /\
      (forall ev,
        In ev events ->
        te_time ev <= te_time latest) /\
      vote_message_slot latest_vote = s /\
      valid_vote_message
        (vote_message_voter latest_vote) latest_vote = true /\
      mcp_reactive_vote_processing_event
        tr net receiver latest_vote latest /\
      tr = pre ++ latest :: post /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before pre /\
      @timed_step McpTimedParamsT net_before net_after latest /\
      @timed_step_star McpTimedParamsT net_after net post /\
      tn_state net_before receiver = McpHonestState st_before /\
      tn_state net_after receiver = McpHonestState st_after /\
      active_participating
        (vote_message_slot latest_vote) st_before = true /\
      (exists original_src outputs sent,
        @honest_net_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _ _ _ _ _ _
          validators phase_gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
          sign_entry sign_fallback_entry sign_fallback_slot
          sign_commit_entries valid_chunk_message valid_vote_message
          valid_fast_metablock valid_commit_vote
          valid_fast_commit_certificate valid_fallback_vote
          valid_mvba_input try_fast_metablock
          try_fast_commit_certificate try_fallback_metablock
          (local_clock receiver (te_time latest))
          receiver original_src (MMsgVote latest_vote) st_before =
        (outputs, st_after, sent)) /\
      (forall voter,
        In voter validators ->
        node_is_honest voter = true ->
        exists vote,
          vote_message_slot vote = s /\
          vote_message_voter vote = voter /\
          valid_vote_message voter vote = true /\
          vote_seen vote
            (mss_votes (get_slot_state s st_after)) = true) /\
      vote_quorum_reached
        validators (mss_votes (get_slot_state s st_after)) = true /\
      te_time latest <= cutoff.
  Proof using All.
    intros Hreceiver_honest Hhonest_quorum Hwitness Hsource Htime
      Hopenings_scheduled Hnot_completed Hnot_skipped.
    assert
      (Hreceiver_filter :
        In receiver (List.filter node_is_honest validators)).
    {
      apply List.filter_In.
      split.
      {
        exact (validators_all receiver).
      }
      {
        exact Hreceiver_honest.
      }
    }
    destruct (Hwitness receiver Hreceiver_filter)
      as (receiver_vote & receiver_event & Hreceiver_event_in & _).
    assert (Hevents_nonempty : events <> []).
    {
      intros Hevents.
      subst events.
      contradiction.
    }
    destruct (mcp_liveness_event_list_latest Hevents_nonempty)
      as [latest [Hlatest_in Hlatest_max]].
    destruct (Hsource latest Hlatest_in)
      as (latest_sender & latest_vote
        & Hlatest_sender_filter & Hlatest_slot & Hlatest_voter
        & Hlatest_valid_sender & Hlatest_process).
    assert
      (Hlatest_valid :
        valid_vote_message
          (vote_message_voter latest_vote) latest_vote = true).
    {
      rewrite Hlatest_voter.
      exact Hlatest_valid_sender.
    }
    pose proof Hlatest_process as Hlatest_process_split.
    destruct Hlatest_process_split as
      (transport_packet & outputs & new_packets & original_src & sent
       & pre & post & net_before & net_after & st_before & st_after
       & Htr & Hprefix & Hstep & Hsuffix
       & Hstate_before & Hstate_after & Hkind & Hdst & Hbody
       & Hactive & Hhandler).
    assert (Hlatest_time : te_time latest <= cutoff).
    {
      exact (Htime latest Hlatest_in).
    }
    assert
      (Hnot_completed_latest :
        ~ mcp_slot_completed_by_time
            tr (te_time latest) receiver (slot_number s)).
    {
      eapply mcp_slot_not_completed_by_later_time.
      {
        exact Hlatest_time.
      }
      {
        exact Hnot_completed.
      }
    }
    assert
      (Hnot_skipped_latest :
        ~ mcp_slot_skipped_by_time
            tr (te_time latest) receiver (slot_number s)).
    {
      eapply mcp_slot_not_skipped_by_later_time.
      {
        exact Hlatest_time.
      }
      {
        exact Hnot_skipped.
      }
    }
    assert
      (Hlatest_seen :
        vote_seen latest_vote
          (mss_votes
             (get_slot_state
                (vote_message_slot latest_vote) st_after)) = true).
    {
      eapply mcp_liveness_honest_net_handler_vote_seen.
      {
        exact Hhandler.
      }
      {
        apply validator_member_true_iff.
        exact (validators_all (vote_message_voter latest_vote)).
      }
      {
        exact Hlatest_valid.
      }
      {
        exact Hactive.
      }
    }
    assert
      (Hseen_all :
        forall voter,
          In voter validators ->
          node_is_honest voter = true ->
          exists vote,
            vote_message_slot vote = s /\
            vote_message_voter vote = voter /\
            valid_vote_message voter vote = true /\
            vote_seen vote
              (mss_votes (get_slot_state s st_after)) = true).
    {
      intros voter Hvoter_in Hvoter_honest.
        assert
          (Hvoter_filter :
            In voter (List.filter node_is_honest validators)).
        {
          apply List.filter_In.
          split; assumption.
        }
        destruct (Hwitness voter Hvoter_filter)
          as (vote & ev & Hev_in & Hvote_slot & Hvote_voter
            & Hvote_valid & Hvote_process).
        pose proof (Hlatest_max ev Hev_in) as Hev_time.
        destruct (PeanoNat.Nat.eq_dec (te_time ev) (te_time latest))
          as [Hsame_time | Hdifferent_time].
        {
          assert (Hev_eq : ev = latest).
          {
            eapply mcp_liveness_event_at_split_time_is_split_event.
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
              destruct Hvote_process as
                (p & outs & packets & src & sent0
                 & pre0 & post0 & net0 & net1 & st0 & st1
                 & Htr0 & _).
              rewrite Htr0.
              apply in_app_iff.
              right.
              simpl.
              auto.
            }
            {
              exact Hsame_time.
            }
          }
          subst ev.
          assert (Hvote_eq : vote = latest_vote).
          {
            eapply mcp_reactive_vote_processing_event_vote_unique.
            {
              exact Hvote_process.
            }
            {
              exact Hlatest_process.
            }
          }
          subst vote.
          rewrite Hlatest_slot in Hlatest_seen.
          exists latest_vote.
          repeat split; try assumption.
        }
        {
          assert (Hev_before : te_time ev < te_time latest).
          {
            apply Nat.lt_eq_cases in Hev_time.
            destruct Hev_time as [Hev_before | Hev_eq].
            {
              exact Hev_before.
            }
            {
              contradiction.
            }
          }
          assert
            (Hseen_before :
              vote_seen vote
                (mss_votes
                   (get_slot_state
                      (vote_message_slot vote) st_before)) = true).
          {
            eapply proj1.
            eapply mcp_reactive_processing_vote_seen_in_later_prestate.
            {
              exact Hreceiver_honest.
            }
            {
              exact Hvote_process.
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
              exact Hev_before.
            }
            {
              exact Hopenings_scheduled.
            }
            {
              rewrite Hvote_slot.
              exact Hnot_completed_latest.
            }
            {
              rewrite Hvote_slot.
              exact Hnot_skipped_latest.
            }
            {
              apply validator_member_true_iff.
              rewrite Hvote_voter.
              exact Hvoter_in.
            }
            {
              rewrite Hvote_voter.
              exact Hvote_valid.
            }
          }
          destruct
            (mcp_liveness_timed_step_preserves_vote_seen
               (net:=net_before) (net':=net_after)
               (ev:=latest) (v:=receiver)
               (vote_message_slot vote) vote
               Hreceiver_honest Hstep)
            as [st_after' [Hstate_after' Hseen_after']].
          {
            exists st_before.
            split; assumption.
          }
          assert (Hst_after_eq : st_after' = st_after).
          {
            assert
              (Hstates :
                @McpHonestState
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert ByzantineData st_after' =
                McpHonestState st_after).
            {
              transitivity (tn_state net_after receiver).
              {
                symmetry.
                exact Hstate_after'.
              }
              {
                exact Hstate_after.
              }
            }
            inversion Hstates.
            reflexivity.
          }
          subst st_after'.
          rewrite Hvote_slot in Hseen_after'.
          exists vote.
          repeat split; assumption.
      }
    }
    assert
      (Hquorum :
        vote_quorum_reached
          validators (mss_votes (get_slot_state s st_after)) = true).
    {
      eapply mcp_liveness_vote_quorum_reached_from_honest_voter_seen.
      {
        exact Hhonest_quorum.
      }
      {
        intros voter Hvoter_in Hvoter_honest.
        destruct (Hseen_all voter Hvoter_in Hvoter_honest)
          as [vote [_Hslot [Hvoter [_Hvalid Hseen]]]].
        rewrite <- Hvoter.
        apply mcp_liveness_vote_seen_implies_vote_from_voter_seen.
        exact Hseen.
      }
    }
    exists latest, latest_vote, pre, post, net_before, net_after,
      st_before, st_after.
    repeat split; try assumption.
    exists original_src, outputs, sent.
    exact Hhandler.
  Qed.

  (**
    The later of an honest validator's fallback timer and its last effective
    first-round-vote processing event selects a concrete fast or fallback
    source packet.

    If the timer is later, every collected vote is reflected into its exact
    pre-state.  If vote processing is later, monotonicity of the validator's
    local clock transfers the timer's due-phase fact to that handler.  Thus the
    lemma does not require the one-shot timer to wait for network delivery.
  *)
  Lemma mcp_reactive_latest_vote_or_fallback_timer_has_path_source
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (sender dst : Validator)
      (events : list McpEventT) (cutoff : nat)
      (ev_timer : McpEventT)
      (pre_timer post_timer : list McpEventT)
      (net_before_timer net_after_timer : McpNetworkT)
      (st_before_timer : McpLocalStateT) :
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @honest_node Validator node_is_honest sender ->
    In dst validators ->
    mcp_honest_quorum validators node_is_honest ->
    (forall voter,
      In voter (List.filter node_is_honest validators) ->
      exists vote ev,
        In ev events /\
        vote_message_slot vote = s /\
        vote_message_voter vote = voter /\
        valid_vote_message voter vote = true /\
        mcp_reactive_vote_processing_event
          tr net sender vote ev) ->
    (forall ev,
      In ev events ->
      exists voter vote,
        In voter (List.filter node_is_honest validators) /\
        vote_message_slot vote = s /\
        vote_message_voter vote = voter /\
        valid_vote_message voter vote = true /\
        mcp_reactive_vote_processing_event
          tr net sender vote ev) ->
    (forall ev,
      In ev events ->
      te_time ev <= cutoff) ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) sender opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr cutoff sender (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr cutoff sender (slot_number s) ->
    mcp_honest_fallback_packets_verify tr ->
    tr = pre_timer ++ ev_timer :: post_timer ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_timer pre_timer ->
    @timed_step
      McpTimedParamsT net_before_timer net_after_timer ev_timer ->
    @timed_step_star
      McpTimedParamsT net_after_timer net post_timer ->
    tn_state net_before_timer sender =
      McpHonestState st_before_timer ->
    @event_timer
      McpTimedParamsT sender (MTimerFallback s) ev_timer ->
    active_participating s st_before_timer = true ->
    slot_deadline s + phase_gap <=
      local_clock sender (te_time ev_timer) ->
    te_time ev_timer <= cutoff ->
    (exists ev_source vote p,
      In ev_source tr /\
      In p (@event_sent_packets McpTimedParamsT ev_source) /\
      tp_sender p = sender /\
      tp_src p = sender /\
      tp_dst p = dst /\
      tp_body p = MMsgFallbackVote vote /\
      valid_fallback_vote sender vote = true /\
      fallback_vote_slot vote = s /\
      fallback_vote_voter vote = sender /\
      tp_sent_at p = te_time ev_source /\
      te_time ev_source <= cutoff) \/
    (exists ev_source mb p,
      In ev_source tr /\
      In p (@event_sent_packets McpTimedParamsT ev_source) /\
      tp_sender p = sender /\
      tp_src p = sender /\
      tp_dst p = dst /\
      tp_body p = MMsgFastBlock s mb /\
      metablock_slot mb = s /\
      valid_fast_metablock mb = true /\
      tp_sent_at p = te_time ev_source /\
      te_time ev_source <= cutoff).
  Proof using All.
    intros Hclock Hsender_honest Hdst Hhonest_quorum
      Hwitness Hsource Htime Hopenings_scheduled
      Hnot_completed Hnot_skipped Htrace
      Htr_timer Hprefix_timer Hstep_timer Hsuffix_timer
      Hstate_timer Htimer Hactive_timer Hdeadline_timer Htimer_cutoff.
    destruct
      (mcp_reactive_latest_vote_processing_reaches_quorum
         (tr:=tr) (net:=net) (s:=s) (receiver:=sender)
         (cutoff:=cutoff)
         events Hsender_honest Hhonest_quorum Hwitness Hsource Htime
         Hopenings_scheduled Hnot_completed Hnot_skipped)
      as (latest & latest_vote & pre & post & net_before & net_after
        & st_before & st_after & Hlatest_in & Hlatest_max & Hlatest_slot
        & Hlatest_valid & Hlatest_process & Htr & Hprefix & Hstep
        & Hsuffix & Hstate_before & Hstate_after & Hactive_latest
        & Hhandler_latest & Hseen_all
        & Hquorum_after & Hlatest_cutoff).
    assert (Hin_latest_trace : In latest tr).
    {
      pose proof Hlatest_process as Hprocess_in.
      destruct Hprocess_in as
        (p & outputs & packets & src & sent
         & pre0 & post0 & net0 & net1 & st0 & st1
         & Htr0 & _).
      rewrite Htr0.
      apply in_app_iff.
      right.
      simpl.
      auto.
    }
    assert
      (Hinitial_state :
        tn_state (@timed_init_network McpTimedParamsT) sender =
          McpHonestState initial_mcp_local_state).
    {
      replace
        (tn_state (@timed_init_network McpTimedParamsT) sender)
      with
        (@initial_node_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert ByzantineData
           node_is_honest byzantine_init sender)
      by reflexivity.
      unfold initial_node_state, honest_node in *.
      rewrite Hsender_honest.
      reflexivity.
    }
    assert
      (Hinitial_not_fast :
        mss_path_vote
          (get_slot_state s
             (initial_mcp_local_state : McpLocalStateT)) <>
        PathVoteFast).
    {
      unfold initial_mcp_local_state, get_slot_state.
      simpl.
      discriminate.
    }
    assert
      (Hinitial_not_fallback :
        mss_path_vote
          (get_slot_state s
             (initial_mcp_local_state : McpLocalStateT)) <>
        PathVoteFallback).
    {
      unfold initial_mcp_local_state, get_slot_state.
      simpl.
      discriminate.
    }
    destruct
      (Nat.lt_trichotomy (te_time latest) (te_time ev_timer))
      as [Hlatest_before_timer | [Hsame_time | Htimer_before_latest]].
    {
      assert
        (Hnot_completed_timer :
          ~ mcp_slot_completed_by_time
              tr (te_time ev_timer) sender (slot_number s)).
      {
        eapply mcp_slot_not_completed_by_later_time.
        {
          exact Htimer_cutoff.
        }
        {
          exact Hnot_completed.
        }
      }
      assert
        (Hnot_skipped_timer :
          ~ mcp_slot_skipped_by_time
              tr (te_time ev_timer) sender (slot_number s)).
      {
        eapply mcp_slot_not_skipped_by_later_time.
        {
          exact Htimer_cutoff.
        }
        {
          exact Hnot_skipped.
        }
      }
      assert
        (Hquorum_timer :
          vote_quorum_reached validators
            (mss_votes (get_slot_state s st_before_timer)) = true).
      {
        eapply mcp_liveness_vote_quorum_reached_from_honest_voter_seen.
        {
          exact Hhonest_quorum.
        }
        {
          intros voter Hvoter_in Hvoter_honest.
          assert
            (Hvoter_filter :
              In voter (List.filter node_is_honest validators)).
          {
            apply List.filter_In.
            split; assumption.
          }
          destruct (Hwitness voter Hvoter_filter)
            as (vote & ev & Hev_in & Hvote_slot & Hvote_voter
              & Hvote_valid & Hvote_process).
          assert (Hev_before_timer : te_time ev < te_time ev_timer).
          {
            pose proof (Hlatest_max ev Hev_in) as Hev_before_latest.
            lia.
          }
          assert
            (Hseen_timer :
              vote_seen vote
                (mss_votes
                   (get_slot_state
                      (vote_message_slot vote) st_before_timer)) = true).
          {
            eapply proj1.
            eapply mcp_reactive_processing_vote_seen_in_later_prestate.
            {
              exact Hsender_honest.
            }
            {
              exact Hvote_process.
            }
            {
              exact Htr_timer.
            }
            {
              exact Hprefix_timer.
            }
            {
              exact Hstep_timer.
            }
            {
              exact Hsuffix_timer.
            }
            {
              exact Hstate_timer.
            }
            {
              exact Hev_before_timer.
            }
            {
              exact Hopenings_scheduled.
            }
            {
              rewrite Hvote_slot.
              exact Hnot_completed_timer.
            }
            {
              rewrite Hvote_slot.
              exact Hnot_skipped_timer.
            }
            {
              apply validator_member_true_iff.
              rewrite Hvote_voter.
              exact Hvoter_in.
            }
            {
              rewrite Hvote_voter.
              exact Hvote_valid.
            }
          }
          rewrite Hvote_slot in Hseen_timer.
          rewrite <- Hvote_voter.
          apply mcp_liveness_vote_seen_implies_vote_from_voter_seen.
          exact Hseen_timer.
        }
      }
      assert
        (Htimer_subtrace :
          forall ev_source,
            In ev_source (pre_timer ++ [ev_timer]) ->
            In ev_source tr).
      {
        intros ev_source Hin_source.
        rewrite Htr_timer.
        apply in_app_iff in Hin_source.
        apply in_app_iff.
        destruct Hin_source as [Hin_source | Hin_source].
        {
          left.
          exact Hin_source.
        }
        {
          right.
          simpl in Hin_source |- *.
          tauto.
        }
      }
      destruct
        (mcp_reactive_fallback_timer_vote_source_or_fast
           (full_tr:=tr)
           (net_before:=net_before_timer)
           (net_after:=net_after_timer) (pre:=pre_timer)
           s dst (ev:=ev_timer) (st_before:=st_before_timer)
           Hsender_honest Htimer_subtrace Htrace
           Hprefix_timer Hstep_timer Hstate_timer
           Htimer Hdst Hactive_timer Hdeadline_timer Hquorum_timer
           )
        as [Hfallback_source | Hfast_path].
      {
        left.
        destruct Hfallback_source as
          (ev_source & vote & p & Hin_source & Hp_in & Hpacket_sender
            & Hpacket_src & Hpacket_dst & Hpacket_body & Hvalid
            & Hslot & Hvoter & Hsent_at & _Hsource_deadline
            & Hsource_time).
        exists ev_source, vote, p.
        repeat split; try assumption.
        {
          rewrite Htr_timer.
          apply in_app_iff in Hin_source.
          destruct Hin_source as [Hin_source | Hin_source].
          {
            apply in_app_iff.
            left.
            exact Hin_source.
          }
          {
            apply in_app_iff.
            right.
            simpl in Hin_source |- *.
            tauto.
          }
        }
        {
          lia.
        }
      }
      {
        right.
        destruct
          (mcp_liveness_sender_fast_path_prefix_source_packet
             (pre:=pre_timer) (net_before:=net_before_timer)
             (sender:=sender)
             (sender_st_before:=st_before_timer)
             fast_metablock_merge_usable slot_at dst s
             Hsender_honest Hprefix_timer Hstate_timer Hdst Hfast_path)
          as (ev_source & mb & p & Hin_source & Hp_in
            & Hpacket_sender & Hpacket_src & Hpacket_dst & Hpacket_body
            & Hslot & Hvalid & Hsent_at).
        exists ev_source, mb, p.
        repeat split; try assumption.
        {
          rewrite Htr_timer.
          apply in_app_iff.
          left.
          exact Hin_source.
        }
        {
          pose proof
            (@event_time_in_timed_step_star_bounds
               McpTimedParamsT
               (@timed_init_network McpTimedParamsT)
               net_before_timer pre_timer ev_source
               Hprefix_timer Hin_source)
            as [_ Hsource_upper].
          pose proof (timed_step_time Hstep_timer)
            as [Htimer_after_prefix _].
          lia.
        }
      }
    }
    {
      assert (Hevents_eq : latest = ev_timer).
      {
        eapply mcp_liveness_event_at_split_time_is_split_event.
        {
          exact Htr_timer.
        }
        {
          exact Hprefix_timer.
        }
        {
          exact Hstep_timer.
        }
        {
          exact Hsuffix_timer.
        }
        {
          exact Hin_latest_trace.
        }
        {
          exact Hsame_time.
        }
      }
      subst latest.
      destruct Hlatest_process as
        (p & outputs & packets & src & sent
         & pre0 & post0 & net0 & net1 & st0 & st1
         & Htr0 & Hprefix0 & Hstep0 & Hsuffix0
         & Hstate0 & Hstate1 & Hkind & Hdst0 & Hbody
         & Hactive0 & Hhandler0).
      unfold event_timer in Htimer.
      rewrite Hkind in Htimer.
      contradiction.
    }
    {
      assert
        (Hdeadline_latest :
          slot_deadline s + phase_gap <=
            local_clock sender (te_time latest)).
      {
        eapply Nat.le_trans.
        {
          exact Hdeadline_timer.
        }
        {
          eapply mcp_timer_clock_monotone.
          {
            exact Hclock.
          }
          {
            exact Hsender_honest.
          }
          {
            lia.
          }
        }
      }
      destruct Hhandler_latest
        as (original_src & outputs & sent & Hhandler_latest).
      destruct (mss_path_vote (get_slot_state s st_before))
        eqn:Hpath_before.
      {
        assert
          (Hpath_after :
            mss_path_vote (get_slot_state s st_after) <> PathVoteNone).
        {
          rewrite <-
            Hlatest_slot in Hpath_before, Hdeadline_latest, Hquorum_after |- *.
          eapply
            (mcp_reactive_reachable_due_vote_quorum_selects_path
               (net:=net_before) (pre:=pre)
               (now:=local_clock sender (te_time latest))
               (me:=sender)
               (vote:=latest_vote) (st:=st_before) (st':=st_after)
               (outputs:=outputs) (sent:=sent) original_src).
          {
            exact Hsender_honest.
          }
          {
            exact Hprefix.
          }
          {
            exact Hstate_before.
          }
          {
            exact Hhandler_latest.
          }
          {
            apply validator_member_true_iff.
            exact (validators_all (vote_message_voter latest_vote)).
          }
          {
            exact Hlatest_valid.
          }
          {
            exact Hactive_latest.
          }
          {
            exact Hpath_before.
          }
          {
            exact Hdeadline_latest.
          }
          {
            exact Hquorum_after.
          }
        }
        assert
          (Hstar_after :
            @timed_step_star
              McpTimedParamsT (@timed_init_network McpTimedParamsT)
              net_after (pre ++ [latest])).
        {
          eapply mcp_timed_step_star_app.
          {
            exact Hprefix.
          }
          {
            econstructor.
            {
              exact Hstep.
            }
            {
              constructor.
            }
          }
        }
        destruct (mss_path_vote (get_slot_state s st_after))
          eqn:Hpath_after_eq.
        {
          contradiction.
        }
        {
          right.
          destruct
            (mcp_liveness_timed_step_star_fast_path_source_packet
               (net:=@timed_init_network McpTimedParamsT)
               (net':=net_after) (tr:=pre ++ [latest])
               (v:=sender)
               (st:=initial_mcp_local_state) (st':=st_after)
               fast_metablock_merge_usable slot_at dst s
               Hsender_honest Hstar_after Hinitial_state Hstate_after
               Hdst Hinitial_not_fast Hpath_after_eq)
            as (ev_source & mb & p & Hin_source & Hp_in
              & Hpacket_sender & Hpacket_src & Hpacket_dst & Hpacket_body
              & Hslot & Hvalid & Hsent_at).
          exists ev_source, mb, p.
          repeat split; try assumption.
          {
            rewrite Htr.
            apply in_app_iff in Hin_source.
            destruct Hin_source as [Hin_source | Hin_source].
            {
              apply in_app_iff.
              left.
              exact Hin_source.
            }
            {
              apply in_app_iff.
              right.
              simpl in Hin_source |- *.
              tauto.
            }
          }
          {
            pose proof
              (@event_time_in_timed_step_star_bounds
                 McpTimedParamsT
                 (@timed_init_network McpTimedParamsT)
                 net_after (pre ++ [latest]) ev_source
                 Hstar_after Hin_source)
              as [_ Hsource_upper].
            pose proof (timed_step_time Hstep) as [_ Hnet_after_time].
            lia.
          }
        }
        {
          left.
          destruct
            (mcp_liveness_timed_step_star_fallback_path_source_packet_guard
               (net:=@timed_init_network McpTimedParamsT)
               (net':=net_after) (tr:=pre ++ [latest])
               dst s
               (st:=initial_mcp_local_state) (st':=st_after)
               Hsender_honest Hstar_after Hinitial_state Hstate_after
               Hdst Hinitial_not_fallback Hpath_after_eq)
            as (ev_source & vote & p & Hin_source & Hp_in
              & Hpacket_sender & Hpacket_src & Hpacket_dst & Hpacket_body
              & Hslot & Hvoter & Hsent_at & _Hsource_deadline).
          assert (Hin_source_full : In ev_source tr).
          {
            rewrite Htr.
            apply in_app_iff in Hin_source.
            apply in_app_iff.
            destruct Hin_source as [Hin_source | Hin_source].
            {
              left.
              exact Hin_source.
            }
            {
              right.
              simpl in Hin_source |- *.
              tauto.
            }
          }
          destruct
            (Htrace ev_source p vote Hin_source_full Hp_in
               ltac:(rewrite Hpacket_sender; exact Hsender_honest)
               Hpacket_body)
            as [_Hvoter Hvalid].
          rewrite Hpacket_sender in Hvalid.
          exists ev_source, vote, p.
          repeat split; try assumption.
          {
            pose proof
              (@event_time_in_timed_step_star_bounds
                 McpTimedParamsT
                 (@timed_init_network McpTimedParamsT)
                 net_after (pre ++ [latest]) ev_source
                 Hstar_after Hin_source)
              as [_ Hsource_upper].
            pose proof (timed_step_time Hstep) as [_ Hnet_after_time].
            lia.
          }
        }
      }
      {
        right.
        destruct
          (mcp_liveness_sender_fast_path_prefix_source_packet
             (pre:=pre) (net_before:=net_before)
             (sender:=sender)
             (sender_st_before:=st_before)
             fast_metablock_merge_usable slot_at dst s
             Hsender_honest Hprefix Hstate_before Hdst Hpath_before)
          as (ev_source & mb & p & Hin_source & Hp_in
            & Hpacket_sender & Hpacket_src & Hpacket_dst & Hpacket_body
            & Hslot & Hvalid & Hsent_at).
        exists ev_source, mb, p.
        repeat split; try assumption.
        {
          rewrite Htr.
          apply in_app_iff.
          left.
          exact Hin_source.
        }
        {
          pose proof
            (@event_time_in_timed_step_star_bounds
               McpTimedParamsT
               (@timed_init_network McpTimedParamsT)
               net_before pre ev_source Hprefix Hin_source)
            as [_ Hsource_upper].
          pose proof (timed_step_time Hstep) as [Hlatest_after_prefix _].
          lia.
        }
      }
      {
        left.
        destruct
          (mcp_liveness_timed_step_star_fallback_path_source_packet_guard
             (net:=@timed_init_network McpTimedParamsT)
             (net':=net_before) (tr:=pre)
             dst s
             (st:=initial_mcp_local_state) (st':=st_before)
             Hsender_honest Hprefix Hinitial_state Hstate_before
             Hdst Hinitial_not_fallback Hpath_before)
          as (ev_source & vote & p & Hin_source & Hp_in
            & Hpacket_sender & Hpacket_src & Hpacket_dst & Hpacket_body
            & Hslot & Hvoter & Hsent_at & _Hsource_deadline).
        assert (Hin_source_full : In ev_source tr).
        {
          rewrite Htr.
          apply in_app_iff.
          left.
          exact Hin_source.
        }
        destruct
          (Htrace ev_source p vote Hin_source_full Hp_in
             ltac:(rewrite Hpacket_sender; exact Hsender_honest)
             Hpacket_body)
          as [_Hvoter Hvalid].
        rewrite Hpacket_sender in Hvalid.
        exists ev_source, vote, p.
        repeat split; try assumption.
        {
          pose proof
            (@event_time_in_timed_step_star_bounds
               McpTimedParamsT
               (@timed_init_network McpTimedParamsT)
               net_before pre ev_source Hprefix Hin_source)
            as [_ Hsource_upper].
          pose proof (timed_step_time Hstep) as [Hlatest_after_prefix _].
          lia.
        }
      }
    }
  Qed.

  (**
    An event at which an honest receiver actually processes a valid buffered
    payload.  The transport packet is either the original wire packet or the
    self-directed replay emitted by [MInputOpenSlot].
  *)
  Definition mcp_reactive_buffered_processing_event
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (ev : McpEventT) : Prop :=
    exists transport_packet outputs new_packets original_src sent
      pre post net_before net_after st_before st_after,
      tr = pre ++ ev :: post /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before pre /\
      @timed_step McpTimedParamsT net_before net_after ev /\
      @timed_step_star McpTimedParamsT net_after net post /\
      tn_state net_before receiver = McpHonestState st_before /\
      tn_state net_after receiver = McpHonestState st_after /\
      te_kind ev =
        @TimedEventDeliver
          McpTimedParamsT transport_packet outputs new_packets /\
      tp_dst transport_packet = receiver /\
      (tp_body transport_packet = buffered_mcp_message_payload buffered \/
       tp_body transport_packet =
         MMsgBufferedReplay original_src buffered) /\
      active_participating
        (buffered_mcp_message_slot buffered) st_before = true /\
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        (local_clock receiver (te_time ev))
        receiver original_src (buffered_mcp_message_payload buffered) st_before =
      (outputs, st_after, sent).

  (**
    Every valid delivered one-shot payload has an effective processing event.

    A delivery after opening runs the handler immediately.  A delivery before
    opening is retained and replayed by the open handler; reliability is applied
    once more to that self-packet.  Completion at the open event contradicts the
    unresolved-slot premise.
  *)
  Lemma mcp_reactive_buffered_delivery_has_processing_event
      (GST cutoff : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (delivered_packet : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev_delivery ev_open : McpEventT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun p =>
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest receiver ->
    In (buffered_mcp_message_slot buffered) watched_slots ->
    In ev_delivery tr ->
    te_kind ev_delivery =
      @TimedEventDeliver
        McpTimedParamsT delivered_packet outputs new_packets ->
    tp_dst delivered_packet = receiver ->
    tp_body delivered_packet = buffered_mcp_message_payload buffered ->
    mcp_reactive_valid_buffered_message buffered ->
    In ev_open tr ->
    mcp_open_slot_input_event
      receiver (buffered_mcp_message_slot buffered) ev_open ->
    mcp_event_outputs
      receiver
      (MOutputOpened (buffered_mcp_message_slot buffered)) ev_open ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) receiver opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr cutoff receiver
        (slot_number (buffered_mcp_message_slot buffered)) ->
    ~ mcp_slot_skipped_by_time
        tr cutoff receiver
        (slot_number (buffered_mcp_message_slot buffered)) ->
    te_time ev_delivery <= cutoff ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open) <= cutoff ->
    cutoff <= tn_time net ->
    exists ev_process,
      mcp_reactive_buffered_processing_event
        tr net receiver buffered ev_process /\
      te_time ev_process <= cutoff.
  Proof using All.
    intros Himplementation.
    intros Hexec Hreliable Hreceiver_honest Hwatched
      Hin_delivery Hdelivery_kind Hdelivery_dst Hdelivery_body Hvalid
      Hin_open Hopen_input Hopened Hopenings_scheduled
      Hnot_completed Hnot_skipped Hdelivery_cutoff
      Hreplay_cutoff Hcutoff_end.
    assert
      (Hdelivered_dst_honest :
        @honest_node
          Validator node_is_honest (tp_dst delivered_packet)).
    {
      rewrite Hdelivery_dst.
      exact Hreceiver_honest.
    }
    assert
      (Hopen_input_delivered :
        mcp_open_slot_input_event
          (tp_dst delivered_packet)
          (buffered_mcp_message_slot buffered) ev_open).
    {
      rewrite Hdelivery_dst.
      exact Hopen_input.
    }
    assert
      (Hopened_delivered :
        mcp_event_outputs
          (tp_dst delivered_packet)
          (MOutputOpened (buffered_mcp_message_slot buffered)) ev_open).
    {
      rewrite Hdelivery_dst.
      exact Hopened.
    }
    destruct
      (Nat.lt_trichotomy (te_time ev_delivery) (te_time ev_open))
      as [Hdelivery_before | [Hsame_time | Hopen_before]].
    {
      destruct
        (mcp_reactive_delivery_before_open_active_completed_or_replayed
           (tr:=tr) (net:=net) (p:=delivered_packet)
           (outputs:=outputs) (new_packets:=new_packets)
           ev_delivery ev_open buffered
           Hexec (Himplementation _) Hdelivered_dst_honest
           Hin_delivery Hdelivery_kind Hdelivery_body Hvalid
           Hin_open Hdelivery_before
           Hopen_input_delivered Hopened_delivered)
        as
          [(st_before & st_after & sent
            & pre & post & net_before & net_after
            & Htr & Hprefix & Hstep & Hstate_before & Hstate_after
            & Hsuffix & Hactive & Hhandler)
          | [Hcompleted_open
            | (replay_packet & Hreplay_sent & _Hreplay_in_open
               & Hreplay_sender & Hreplay_src & Hreplay_dst
               & Hreplay_body & Hreplay_sent_at)]].
      {
        exists ev_delivery.
        split.
        {
          unfold mcp_reactive_buffered_processing_event.
          exists delivered_packet, outputs, new_packets,
            (tp_src delivered_packet), sent,
            pre, post, net_before, net_after, st_before, st_after.
          repeat split; try assumption.
          {
            rewrite Hdelivery_dst in Hstate_before.
            exact Hstate_before.
          }
          {
            rewrite Hdelivery_dst in Hstate_after.
            exact Hstate_after.
          }
          {
            left.
            exact Hdelivery_body.
          }
          {
            rewrite Hdelivery_dst in Hhandler.
            exact Hhandler.
          }
        }
        {
          exact Hdelivery_cutoff.
        }
      }
      {
        exfalso.
        apply Hnot_completed.
        exists ev_open.
        split.
        {
          exact Hin_open.
        }
        split.
        {
          eapply Nat.le_trans.
          {
            eapply Nat.le_trans.
            {
              apply Nat.le_max_r.
            }
            {
              apply Nat.le_add_r.
            }
          }
          {
            exact Hreplay_cutoff.
          }
        }
        {
          rewrite <- Hdelivery_dst.
          exact Hcompleted_open.
        }
      }
      {
        assert
          (Hreplay_reliable :
            mcp_reliable_packet replay_packet /\
            In (mcp_message_slot (tp_body replay_packet)) watched_slots).
        {
          split.
          {
            unfold mcp_reliable_packet.
            split.
            {
              unfold honest_node in Hreceiver_honest |- *.
              exact
                (eq_trans
                   (f_equal node_is_honest Hreplay_sender)
                   (eq_trans
                      (f_equal node_is_honest Hdelivery_dst)
                      Hreceiver_honest)).
            }
            {
              unfold honest_node in Hreceiver_honest |- *.
              exact
                (eq_trans
                   (f_equal node_is_honest Hreplay_dst)
                   (eq_trans
                      (f_equal node_is_honest Hdelivery_dst)
                      Hreceiver_honest)).
            }
          }
          {
            rewrite Hreplay_body.
            simpl.
            exact Hwatched.
          }
        }
        assert
          (Hreplay_deadline :
            reliable_delivery_deadline
              GST network_delta (tp_sent_at replay_packet) <= tn_time net).
        {
          rewrite Hreplay_sent_at.
          eapply Nat.le_trans; eauto.
        }
        destruct
          (mcp_reactive_reliable_packet_delivery_event
             (GST:=GST)
             (reliable:=
                fun p =>
                  mcp_reliable_packet p /\
                  In (mcp_message_slot (tp_body p)) watched_slots)
             (tr:=tr) (net:=net) (p:=replay_packet)
             Hexec Hreliable Hreplay_sent Hreplay_reliable Hreplay_deadline)
          as (replayed_packet & ev_replay & replay_outputs & replay_packets
            & Hsame & Hin_replay & Hreplay_kind & Hreplay_time).
        unfold same_packet_contents in Hsame.
        destruct Hsame as
          [_Hsame_sender [_Hsame_src
            [Hsame_dst [Hsame_body Hsame_sent_at]]]].
        assert (Hreplayed_dst : tp_dst replayed_packet = receiver).
        {
          rewrite <- Hsame_dst.
          rewrite Hreplay_dst.
          exact Hdelivery_dst.
        }
        assert
          (Hreplayed_body :
            tp_body replayed_packet =
              MMsgBufferedReplay (tp_src delivered_packet) buffered).
        {
          rewrite <- Hsame_body.
          exact Hreplay_body.
        }
        assert (Hreplay_cutoff' : te_time ev_replay <= cutoff).
        {
          eapply Nat.le_trans.
          {
            exact Hreplay_time.
          }
          rewrite Hreplay_sent_at.
          exact Hreplay_cutoff.
        }
        destruct
          (mcp_reactive_honest_replay_delivery_runs_original_handler_with_tags
             (tr:=tr) (net:=net) (p:=replayed_packet)
             (outputs:=replay_outputs) (new_packets:=replay_packets)
             (original_src:=tp_src delivered_packet)
             (buffered:=buffered) ev_replay
             Hexec
             (eq_ind_r
                (fun v => @honest_node Validator node_is_honest v)
                Hreceiver_honest Hreplayed_dst)
             Hin_replay Hreplay_kind Hreplayed_body)
          as (pre & post & net_before & net_after
            & st_before & st_after & sent & next_id & next_id'
            & Htr & Hprefix & Hstep & Hsuffix
            & Hstate_before & Hstate_after & Hhandler & _Htag).
        assert (Hopen_before_replay : te_time ev_open < te_time ev_replay).
        {
          assert
            (Hsent_before :
              tp_sent_at replayed_packet < te_time ev_replay).
          {
            exact
              (mcp_liveness_delivery_event_after_packet_sent
                 (tr:=tr) (net:=net) (p:=replayed_packet)
                 (outputs:=replay_outputs) (new_packets:=replay_packets)
                 ev_replay Hexec Hin_replay Hreplay_kind).
          }
          rewrite <- Hsame_sent_at in Hsent_before.
          rewrite Hreplay_sent_at in Hsent_before.
          exact Hsent_before.
        }
        assert
          (Hnot_completed_replay :
            ~ mcp_slot_completed_by_time
                tr (te_time ev_replay) receiver
                (slot_number (buffered_mcp_message_slot buffered))).
        {
          eapply mcp_slot_not_completed_by_later_time; eauto.
        }
        assert
          (Hnot_skipped_replay :
            ~ mcp_slot_skipped_by_time
                tr (te_time ev_replay) receiver
                (slot_number (buffered_mcp_message_slot buffered))).
        {
          eapply mcp_slot_not_skipped_by_later_time; eauto.
        }
        assert
          (Hactive :
            active_participating
              (buffered_mcp_message_slot buffered) st_before = true).
        {
          eapply
            (mcp_reactive_later_state_active_from_open
               (tr:=tr) (net:=net) (dst:=receiver)
               (ev_later:=ev_replay)
               (pre_later:=pre) (post_later:=post)
               (net_before_later:=net_before)
               (net_after_later:=net_after)
               (st_before:=st_before)
               (buffered_mcp_message_slot buffered) ev_open).
          {
            exact Hreceiver_honest.
          }
          {
            exact Hin_open.
          }
          {
            exact Hopened.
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
            rewrite <- Hreplayed_dst.
            exact Hstate_before.
          }
          {
            exact Hopen_before_replay.
          }
          {
            exact Hopenings_scheduled.
          }
          {
            exact Hnot_completed_replay.
          }
          {
            exact Hnot_skipped_replay.
          }
        }
        exists ev_replay.
        split.
        {
          unfold mcp_reactive_buffered_processing_event.
          exists replayed_packet, replay_outputs, replay_packets,
            (tp_src delivered_packet), sent,
            pre, post, net_before, net_after, st_before, st_after.
          repeat split; try assumption.
          {
            rewrite <- Hreplayed_dst.
            exact Hstate_before.
          }
          {
            rewrite <- Hreplayed_dst.
            exact Hstate_after.
          }
          {
            right.
            exact Hreplayed_body.
          }
          {
            rewrite Hreplayed_dst in Hhandler.
            exact Hhandler.
          }
        }
        {
          exact Hreplay_cutoff'.
        }
      }
    }
    {
      exfalso.
      eapply
        (mcp_reactive_delivery_open_times_differ
           (tr:=tr) (net:=net) (p:=delivered_packet)
           (outputs:=outputs) (new_packets:=new_packets)
           ev_delivery ev_open receiver
           (buffered_mcp_message_slot buffered));
        eauto.
    }
    {
      destruct
        (mcp_honest_deliver_event_runs_honest_handler_with_packet_tags
           (tr:=tr) (net:=net) (p:=delivered_packet)
           (outputs:=outputs) (new_packets:=new_packets) ev_delivery
           Hexec Hdelivered_dst_honest
           Hin_delivery Hdelivery_kind)
        as (pre & post & net_before & net_after
          & st_before & st_after & sent & next_id & next_id'
          & Htr & Hprefix & Hstep & Hsuffix
          & Hstate_before & Hstate_after & Hhandler & _Htag).
      assert
        (Hnot_completed_delivery :
          ~ mcp_slot_completed_by_time
              tr (te_time ev_delivery) receiver
              (slot_number (buffered_mcp_message_slot buffered))).
      {
        eapply mcp_slot_not_completed_by_later_time; eauto.
      }
      assert
        (Hnot_skipped_delivery :
          ~ mcp_slot_skipped_by_time
              tr (te_time ev_delivery) receiver
              (slot_number (buffered_mcp_message_slot buffered))).
      {
        eapply mcp_slot_not_skipped_by_later_time; eauto.
      }
      assert
        (Hactive :
          active_participating
            (buffered_mcp_message_slot buffered) st_before = true).
      {
        eapply
          (mcp_reactive_later_state_active_from_open
             (tr:=tr) (net:=net) (dst:=receiver)
             (ev_later:=ev_delivery)
             (pre_later:=pre) (post_later:=post)
             (net_before_later:=net_before)
             (net_after_later:=net_after)
             (st_before:=st_before)
             (buffered_mcp_message_slot buffered) ev_open).
        {
          exact Hreceiver_honest.
        }
        {
          exact Hin_open.
        }
        {
          exact Hopened.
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
          rewrite <- Hdelivery_dst.
          exact Hstate_before.
        }
        {
          exact Hopen_before.
        }
        {
          exact Hopenings_scheduled.
        }
        {
          exact Hnot_completed_delivery.
        }
        {
          exact Hnot_skipped_delivery.
        }
      }
      exists ev_delivery.
      split.
      {
        unfold mcp_reactive_buffered_processing_event.
        exists delivered_packet, outputs, new_packets,
          (tp_src delivered_packet), sent,
          pre, post, net_before, net_after, st_before, st_after.
        repeat split; try assumption.
        {
          rewrite <- Hdelivery_dst.
          exact Hstate_before.
        }
        {
          rewrite <- Hdelivery_dst.
          exact Hstate_after.
        }
        {
          left.
          exact Hdelivery_body.
        }
        {
          rewrite <- Hdelivery_dst.
          rewrite <- Hdelivery_body.
          exact Hhandler.
        }
      }
      {
        exact Hdelivery_cutoff.
      }
    }
  Qed.

  (**
    A concrete one-shot source packet from an honest sender is eventually
    processed by an honest receiver, including the case where its first
    delivery precedes the receiver's open event.
  *)
  Lemma mcp_reactive_sent_buffered_payload_has_processing_event
      (GST source_cutoff processing_cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (sender receiver : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (ev_source ev_open : McpEventT)
      (p : @timed_packet McpTimedParamsT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest receiver ->
    In (buffered_mcp_message_slot buffered) watched_slots ->
    In ev_source tr ->
    In p (@event_sent_packets McpTimedParamsT ev_source) ->
    tp_sender p = sender ->
    tp_src p = sender ->
    tp_dst p = receiver ->
    tp_body p = buffered_mcp_message_payload buffered ->
    tp_sent_at p = te_time ev_source ->
    mcp_reactive_valid_buffered_message buffered ->
    te_time ev_source <= source_cutoff ->
    reliable_delivery_deadline
      GST network_delta source_cutoff <= processing_cutoff ->
    In ev_open tr ->
    mcp_open_slot_input_event
      receiver (buffered_mcp_message_slot buffered) ev_open ->
    mcp_event_outputs
      receiver
      (MOutputOpened (buffered_mcp_message_slot buffered)) ev_open ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open) <= processing_cutoff ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) receiver opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr processing_cutoff receiver
        (slot_number (buffered_mcp_message_slot buffered)) ->
    ~ mcp_slot_skipped_by_time
        tr processing_cutoff receiver
        (slot_number (buffered_mcp_message_slot buffered)) ->
    processing_cutoff <= tn_time net ->
    exists ev_process,
      mcp_reactive_buffered_processing_event
        tr net receiver buffered ev_process /\
      te_time ev_process <= processing_cutoff.
  Proof using All.
    intros Himplementation.
    intros Hexec Hreliable Hsender_honest Hreceiver_honest Hwatched
      Hin_source Hp_in Hpacket_sender Hpacket_src Hpacket_dst Hpacket_body
      Hsent_at Hvalid Hsource_cutoff Hsource_delivery
      Hin_open Hopen_input Hopened Hreplay_delivery
      Hopenings_scheduled Hnot_completed Hnot_skipped Htrace_end.
    assert (Hsent : @sent_in_trace McpTimedParamsT p tr).
    {
      unfold sent_in_trace.
      exists ev_source.
      split; assumption.
    }
    assert
      (Hpacket_reliable :
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) watched_slots).
    {
      split.
      {
        change
          (@honest_node Validator node_is_honest (tp_sender p) /\
           @honest_node Validator node_is_honest (tp_dst p)).
        split.
        {
          rewrite Hpacket_sender.
          exact Hsender_honest.
        }
        {
          rewrite Hpacket_dst.
          exact Hreceiver_honest.
        }
      }
      {
        rewrite Hpacket_body.
        destruct buffered;
          simpl in Hwatched |- *;
          exact Hwatched.
      }
    }
    assert
      (Hpacket_deadline :
        reliable_delivery_deadline
          GST network_delta (tp_sent_at p) <= tn_time net).
    {
      rewrite Hsent_at.
      eapply Nat.le_trans.
      {
        unfold reliable_delivery_deadline.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_l.
        exact Hsource_cutoff.
      }
      eapply Nat.le_trans; eauto.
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
      as (delivered_packet & ev_delivery & outputs & new_packets
        & Hsame & Hin_delivery & Hdelivery_kind & Hdelivery_time).
    unfold same_packet_contents in Hsame.
    destruct Hsame as
      [_Hsame_sender [_Hsame_src
        [Hsame_dst [Hsame_body _Hsame_sent_at]]]].
    assert (Hdelivery_dst : tp_dst delivered_packet = receiver).
    {
      rewrite <- Hsame_dst.
      exact Hpacket_dst.
    }
    assert
      (Hdelivery_body :
        tp_body delivered_packet = buffered_mcp_message_payload buffered).
    {
      rewrite <- Hsame_body.
      exact Hpacket_body.
    }
    assert (Hdelivery_cutoff : te_time ev_delivery <= processing_cutoff).
    {
      eapply Nat.le_trans.
      {
        exact Hdelivery_time.
      }
      rewrite Hsent_at.
      eapply Nat.le_trans.
      {
        unfold reliable_delivery_deadline.
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_l.
        exact Hsource_cutoff.
      }
      exact Hsource_delivery.
    }
    eapply
      (mcp_reactive_buffered_delivery_has_processing_event
         (GST:=GST) (cutoff:=processing_cutoff)
         watched_slots
         (tr:=tr) (net:=net) (receiver:=receiver)
         buffered
         (delivered_packet:=delivered_packet)
         (outputs:=outputs) (new_packets:=new_packets)
         ev_delivery ev_open);
      eauto.
  Qed.

  (**
    Deliver the concrete result of the latest timer/vote trigger to an honest
    receiver.  The result remains a disjunction because an honest sender may
    already have selected and broadcast the fast path.
  *)
  Lemma mcp_reactive_path_source_has_processing_event
      (GST source_cutoff processing_cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (sender receiver : Validator)
      (ev_open : McpEventT) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest sender ->
    @honest_node Validator node_is_honest receiver ->
    In s watched_slots ->
    ((exists ev_source vote p,
        In ev_source tr /\
        In p (@event_sent_packets McpTimedParamsT ev_source) /\
        tp_sender p = sender /\
        tp_src p = sender /\
        tp_dst p = receiver /\
        tp_body p = MMsgFallbackVote vote /\
        valid_fallback_vote sender vote = true /\
        fallback_vote_slot vote = s /\
        fallback_vote_voter vote = sender /\
        tp_sent_at p = te_time ev_source /\
        te_time ev_source <= source_cutoff) \/
     (exists ev_source mb p,
        In ev_source tr /\
        In p (@event_sent_packets McpTimedParamsT ev_source) /\
        tp_sender p = sender /\
        tp_src p = sender /\
        tp_dst p = receiver /\
        tp_body p = MMsgFastBlock s mb /\
        metablock_slot mb = s /\
        valid_fast_metablock mb = true /\
        tp_sent_at p = te_time ev_source /\
        te_time ev_source <= source_cutoff)) ->
    reliable_delivery_deadline
      GST network_delta source_cutoff <= processing_cutoff ->
    In ev_open tr ->
    mcp_open_slot_input_event receiver s ev_open ->
    mcp_event_outputs receiver (MOutputOpened s) ev_open ->
    reliable_delivery_deadline
      GST network_delta (te_time ev_open) <= processing_cutoff ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) receiver opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr processing_cutoff receiver (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr processing_cutoff receiver (slot_number s) ->
    processing_cutoff <= tn_time net ->
    (exists vote ev_process,
        fallback_vote_slot vote = s /\
        fallback_vote_voter vote = sender /\
        valid_fallback_vote sender vote = true /\
        mcp_reactive_buffered_processing_event
          tr net receiver (BufferedFallbackVote vote) ev_process /\
        te_time ev_process <= processing_cutoff) \/
    (exists mb ev_process,
        metablock_slot mb = s /\
        valid_fast_metablock mb = true /\
        mcp_reactive_buffered_processing_event
          tr net receiver (BufferedFastBlock s mb) ev_process /\
        te_time ev_process <= processing_cutoff).
  Proof using All.
    intros Himplementation.
    intros Hexec Hreliable Hsender_honest Hreceiver_honest Hwatched
      Hsource Hsource_delivery Hin_open Hopen_input Hopened Hreplay_delivery
      Hopenings_scheduled Hnot_completed Hnot_skipped Htrace_end.
    destruct Hsource as [Hfallback | Hfast].
    {
      destruct Hfallback as
        (ev_source & vote & p & Hin_source & Hp_in
          & Hpacket_sender & Hpacket_src & Hpacket_dst & Hpacket_body
          & Hvalid & Hslot & Hvoter & Hsent_at & Hsource_cutoff).
      assert
        (Hbuffered_valid :
          mcp_reactive_valid_buffered_message
            (BufferedFallbackVote vote)).
      {
        cbn [mcp_reactive_valid_buffered_message].
        split.
        {
          apply validator_member_true_iff.
          exact (validators_all (fallback_vote_voter vote)).
        }
        {
          rewrite Hvoter.
          exact Hvalid.
        }
      }
      destruct
        (mcp_reactive_sent_buffered_payload_has_processing_event
           (GST:=GST) (source_cutoff:=source_cutoff)
           (processing_cutoff:=processing_cutoff)
           watched_slots
           (tr:=tr) (net:=net) (sender:=sender) (receiver:=receiver)
           (BufferedFallbackVote vote) ev_source ev_open p
           Himplementation Hexec Hreliable Hsender_honest Hreceiver_honest
           ltac:(simpl; rewrite Hslot; exact Hwatched)
           Hin_source Hp_in Hpacket_sender Hpacket_src Hpacket_dst
           ltac:(simpl; exact Hpacket_body)
           Hsent_at Hbuffered_valid Hsource_cutoff Hsource_delivery
           Hin_open ltac:(simpl; rewrite Hslot; exact Hopen_input)
           ltac:(simpl; rewrite Hslot; exact Hopened)
           Hreplay_delivery Hopenings_scheduled
           ltac:(simpl; rewrite Hslot; exact Hnot_completed)
           ltac:(simpl; rewrite Hslot; exact Hnot_skipped)
           Htrace_end)
        as [ev_process [Hprocess Hprocess_cutoff]].
      left.
      exists vote, ev_process.
      repeat split; assumption.
    }
    {
      destruct Hfast as
        (ev_source & mb & p & Hin_source & Hp_in
          & Hpacket_sender & Hpacket_src & Hpacket_dst & Hpacket_body
          & Hslot & Hvalid & Hsent_at & Hsource_cutoff).
      assert
        (Hbuffered_valid :
          mcp_reactive_valid_buffered_message
            (BufferedFastBlock s mb)).
      {
        cbn [mcp_reactive_valid_buffered_message].
        split; assumption.
      }
      destruct
        (mcp_reactive_sent_buffered_payload_has_processing_event
           (GST:=GST) (source_cutoff:=source_cutoff)
           (processing_cutoff:=processing_cutoff)
           watched_slots
           (tr:=tr) (net:=net) (sender:=sender) (receiver:=receiver)
           (BufferedFastBlock s mb) ev_source ev_open p
           Himplementation Hexec Hreliable Hsender_honest Hreceiver_honest
           ltac:(simpl; exact Hwatched)
           Hin_source Hp_in Hpacket_sender Hpacket_src Hpacket_dst
           ltac:(simpl; exact Hpacket_body)
           Hsent_at Hbuffered_valid Hsource_cutoff Hsource_delivery
           Hin_open ltac:(simpl; exact Hopen_input)
           ltac:(simpl; exact Hopened)
           Hreplay_delivery Hopenings_scheduled
           ltac:(simpl; exact Hnot_completed)
           ltac:(simpl; exact Hnot_skipped)
           Htrace_end)
        as [ev_process [Hprocess Hprocess_cutoff]].
      right.
      exists mb, ev_process.
      repeat split; assumption.
    }
  Qed.

  (**
    Opening an unresolved slot eventually gives each honest sender a concrete
    fast-block or fallback-vote source packet for an arbitrary validator.

    The fallback timer need not occur after first-round vote delivery.  The
    proof collects the effective vote-processing events and applies
    [mcp_reactive_latest_vote_or_fallback_timer_has_path_source].
  *)
  Lemma mcp_reactive_open_sender_has_path_source_by_cutoff
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (GST timer_lag open_cutoff vote_cutoff source_cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (sender dst : Validator) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest sender ->
    In dst validators ->
    In s watched_slots ->
    mcp_honest_quorum validators node_is_honest ->
    (forall v,
      In v validators ->
      @honest_node Validator node_is_honest v ->
      exists ev_open,
        In ev_open tr /\
        mcp_open_slot_input_event v s ev_open /\
        mcp_event_outputs v (MOutputOpened s) ev_open /\
        te_time ev_open <= open_cutoff) ->
    (forall v opened,
      @honest_node Validator node_is_honest v ->
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_completed_by_time
          tr source_cutoff v (slot_number s)) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_skipped_by_time
          tr source_cutoff v (slot_number s)) ->
    (forall v phase_slot slot_state,
      @honest_node Validator node_is_honest v ->
      valid_vote_message v
        (vote_message_for decrypt_share sign_entry
           v phase_slot slot_state) = true) ->
    mcp_honest_fallback_packets_verify tr ->
    Nat.max
        open_cutoff
        (mcp_timer_deadline
           network_delta phase_gap clock_epsilon (MTimerVote s) +
         clock_epsilon) +
      timer_lag <= vote_cutoff ->
    reliable_delivery_deadline
      GST network_delta
      (Nat.max
         open_cutoff
         (mcp_timer_deadline
            network_delta phase_gap clock_epsilon (MTimerVote s) +
          clock_epsilon) +
       timer_lag) <= vote_cutoff ->
    vote_cutoff <= source_cutoff ->
    Nat.max
        open_cutoff
        (mcp_timer_deadline
           network_delta phase_gap clock_epsilon (MTimerFallback s) +
         clock_epsilon) +
      timer_lag <= source_cutoff ->
    source_cutoff <= tn_time net ->
    (exists ev_source vote p,
        In ev_source tr /\
        In p (@event_sent_packets McpTimedParamsT ev_source) /\
        tp_sender p = sender /\
        tp_src p = sender /\
        tp_dst p = dst /\
        tp_body p = MMsgFallbackVote vote /\
        valid_fallback_vote sender vote = true /\
        fallback_vote_slot vote = s /\
        fallback_vote_voter vote = sender /\
        tp_sent_at p = te_time ev_source /\
        te_time ev_source <= source_cutoff) \/
    (exists ev_source mb p,
        In ev_source tr /\
        In p (@event_sent_packets McpTimedParamsT ev_source) /\
        tp_sender p = sender /\
        tp_src p = sender /\
        tp_dst p = dst /\
        tp_body p = MMsgFastBlock s mb /\
        metablock_slot mb = s /\
        valid_fast_metablock mb = true /\
        tp_sent_at p = te_time ev_source /\
        te_time ev_source <= source_cutoff).
  Proof using All.
    intros Himplementation.
    intros Hexec Hclock Hreliable Hsender_honest Hdst Hwatched
      Hhonest_quorum Hopened_all Hopenings_scheduled
      Hnot_completed Hnot_skipped Hvalid_vote Htrace
      Hvote_send Hvote_delivery Hvote_source Hfallback_source Htrace_end.
    assert (Hvote_end : vote_cutoff <= tn_time net).
    {
      lia.
    }
    assert
      (Hnot_completed_vote :
        forall v,
          @honest_node Validator node_is_honest v ->
          ~ mcp_slot_completed_by_time
              tr vote_cutoff v (slot_number s)).
    {
      intros v Hhonest_v.
      eapply mcp_slot_not_completed_by_later_time.
      {
        exact Hvote_source.
      }
      {
        exact (Hnot_completed v Hhonest_v).
      }
    }
    assert
      (Hnot_skipped_vote :
        forall v,
          @honest_node Validator node_is_honest v ->
          ~ mcp_slot_skipped_by_time
              tr vote_cutoff v (slot_number s)).
    {
      intros v Hhonest_v.
      eapply mcp_slot_not_skipped_by_later_time.
      {
        exact Hvote_source.
      }
      {
        exact (Hnot_skipped v Hhonest_v).
      }
    }
    destruct
      (mcp_reactive_open_vote_processing_witnesses
         (GST:=GST) (timer_lag:=timer_lag)
         (open_cutoff:=open_cutoff) (cutoff:=vote_cutoff)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (receiver:=sender) s
         Himplementation Hexec Hclock Hreliable Hsender_honest Hwatched
         Hopened_all Hopenings_scheduled
         Hnot_completed_vote Hnot_skipped_vote
         Hvalid_vote Hvote_send Hvote_delivery Hvote_end)
      as [events [Hevents_witness [Hevents_source Hevents_time]]].
    destruct
      (Hopened_all sender (validators_all sender) Hsender_honest)
      as [ev_open
        [Hin_open [Hopen_input [Hopened Hopen_upper]]]].
    assert
      (Hfallback_horizon :
        Nat.max
            (te_time ev_open)
            (mcp_timer_deadline
               network_delta phase_gap clock_epsilon (MTimerFallback s) +
             clock_epsilon) +
          timer_lag <= tn_time net).
    {
      eapply Nat.le_trans.
      {
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_r.
        exact Hopen_upper.
      }
      eapply Nat.le_trans; eauto.
    }
    destruct
      (mcp_reactive_open_phase_timer_fires
         (timer_lag:=timer_lag) (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=sender)
         (tm:=MTimerFallback s) ev_open
         Hexec Hclock Hsender_honest Hwatched
         Hin_open Hopen_input Hopened
         ltac:(unfold mcp_slot_phase_timer_for; tauto)
         Hfallback_horizon)
      as [ev_fallback
        [Hin_fallback [Htimer_fallback [Hopen_le_fallback
          [Hfallback_local Hfallback_upper]]]]].
    destruct
      (mcp_liveness_honest_timer_event_split_with_state
         (tr:=tr) (net:=net) (v:=sender)
         (MTimerFallback s) ev_fallback
         Hexec Hsender_honest Hin_fallback Htimer_fallback)
      as (pre_fallback & post_fallback
        & net_before_fallback & net_after_fallback
        & st_before_fallback & outputs_fallback & st_after_fallback
        & sent_fallback & timer_commands_fallback & new_packets_fallback
        & Htr_fallback & Hprefix_fallback & Hstep_fallback
        & Hsuffix_fallback & Hstate_fallback
        & _Hkind_fallback & _Hhandler_fallback).
    assert (Hopen_before_fallback : te_time ev_open < te_time ev_fallback).
    {
      assert (Htimes_differ : te_time ev_fallback <> te_time ev_open).
      {
        eapply
          (mcp_reactive_timer_open_times_differ
             (tr:=tr) (net:=net)
             ev_fallback ev_open sender s (MTimerFallback s));
          eauto.
      }
      lia.
    }
    assert
      (Hfallback_cutoff : te_time ev_fallback <= source_cutoff).
    {
      eapply Nat.le_trans.
      {
        exact Hfallback_upper.
      }
      eapply Nat.le_trans.
      {
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_r.
        exact Hopen_upper.
      }
      exact Hfallback_source.
    }
    assert
      (Hnot_completed_fallback :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_fallback) sender (slot_number s)).
    {
      eapply mcp_slot_not_completed_by_later_time.
      {
        exact Hfallback_cutoff.
      }
      {
        exact (Hnot_completed sender Hsender_honest).
      }
    }
    assert
      (Hnot_skipped_fallback :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_fallback) sender (slot_number s)).
    {
      eapply mcp_slot_not_skipped_by_later_time.
      {
        exact Hfallback_cutoff.
      }
      {
        exact (Hnot_skipped sender Hsender_honest).
      }
    }
    assert
      (Hactive_fallback :
        active_participating s st_before_fallback = true).
    {
      eapply
        (mcp_reactive_later_state_active_from_open
           (tr:=tr) (net:=net) (dst:=sender)
           (ev_later:=ev_fallback)
           (pre_later:=pre_fallback) (post_later:=post_fallback)
           (net_before_later:=net_before_fallback)
           (net_after_later:=net_after_fallback)
           (st_before:=st_before_fallback) s ev_open);
        eauto.
    }
    assert
      (Hfallback_due :
        slot_deadline s + phase_gap <=
          local_clock sender (te_time ev_fallback)).
    {
      cbn [mcp_timer_deadline] in Hfallback_local.
      lia.
    }
    eapply
      (mcp_reactive_latest_vote_or_fallback_timer_has_path_source
         fast_metablock_merge_usable
         (timer_lag:=timer_lag) (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (sender:=sender)
         dst events (cutoff:=source_cutoff)
         (ev_timer:=ev_fallback)
         (pre_timer:=pre_fallback) (post_timer:=post_fallback)
         (net_before_timer:=net_before_fallback)
         (net_after_timer:=net_after_fallback)
         (st_before_timer:=st_before_fallback));
      eauto.
    {
      intros ev Hin_ev.
      eapply Nat.le_trans.
      {
        exact (Hevents_time ev Hin_ev).
      }
      {
        exact Hvote_source.
      }
    }
  Qed.

  (** A chosen fast/fallback path is witnessed in an actual execution prefix,
      not inferred from a packet's payload.  Later proofs use its immutability
      to bound the time of the unique fallback-vote emission. *)
  Definition mcp_reactive_path_chosen_by
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (cutoff : GlobalTime) : Prop :=
    exists prefix suffix at_net st,
      tr = prefix ++ suffix /\
      @initialized_timed_execution McpTimedParamsT prefix at_net /\
      @timed_step_star McpTimedParamsT at_net net suffix /\
      tn_time at_net <= cutoff /\
      tn_state at_net v = McpHonestState st /\
      mss_path_vote (get_slot_state s st) <> PathVoteNone.

  Lemma mcp_reactive_path_chosen_at_step
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (cutoff : GlobalTime)
      (pre post : list McpEventT) (ev : McpEventT)
      (nb na : McpNetworkT) :
    tr = pre ++ ev :: post ->
    @initialized_timed_execution McpTimedParamsT pre nb ->
    @timed_step McpTimedParamsT nb na ev ->
    @timed_step_star McpTimedParamsT na net post ->
    te_time ev <= cutoff ->
    ((exists st, tn_state nb v = McpHonestState st /\
        mss_path_vote (get_slot_state s st) <> PathVoteNone) \/
     (exists st, tn_state na v = McpHonestState st /\
        mss_path_vote (get_slot_state s st) <> PathVoteNone)) ->
    mcp_reactive_path_chosen_by tr net v s cutoff.
  Proof.
    intros Htr Hpre Hstep Hpost Htime Hchosen.
    pose proof (timed_step_time Hstep) as Hstep_time.
    destruct Hchosen as [[st [Hstate Hpath]] | [st [Hstate Hpath]]].
    {
      exists pre, (ev :: post), nb, st.
      repeat split; try assumption; try lia.
      econstructor; eauto.
    }
    {
      exists (pre ++ [ev]), post, na, st.
      repeat split; try assumption; try lia.
      { rewrite Htr, <- app_assoc; reflexivity. }
      eapply mcp_timed_step_star_app; [exact Hpre |].
      econstructor; [exact Hstep | constructor].
    }
  Qed.

  Lemma mcp_reactive_latest_vote_or_fallback_timer_has_chosen_path
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (sender dst : Validator)
      (events : list McpEventT) (cutoff : nat)
      (ev_timer : McpEventT)
      (pre_timer post_timer : list McpEventT)
      (net_before_timer net_after_timer : McpNetworkT)
      (st_before_timer : McpLocalStateT) :
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @honest_node Validator node_is_honest sender ->
    In dst validators ->
    mcp_honest_quorum validators node_is_honest ->
    (forall voter,
      In voter (List.filter node_is_honest validators) ->
      exists vote ev,
        In ev events /\
        vote_message_slot vote = s /\
        vote_message_voter vote = voter /\
        valid_vote_message voter vote = true /\
        mcp_reactive_vote_processing_event
          tr net sender vote ev) ->
    (forall ev,
      In ev events ->
      exists voter vote,
        In voter (List.filter node_is_honest validators) /\
        vote_message_slot vote = s /\
        vote_message_voter vote = voter /\
        valid_vote_message voter vote = true /\
        mcp_reactive_vote_processing_event
          tr net sender vote ev) ->
    (forall ev,
      In ev events ->
      te_time ev <= cutoff) ->
    (forall opened,
      mcp_slot_opened_by_time tr (tn_time net) sender opened ->
      mcp_slot_in_schedule slot_at opened) ->
    ~ mcp_slot_completed_by_time
        tr cutoff sender (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr cutoff sender (slot_number s) ->
    mcp_honest_fallback_packets_verify tr ->
    tr = pre_timer ++ ev_timer :: post_timer ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before_timer pre_timer ->
    @timed_step
      McpTimedParamsT net_before_timer net_after_timer ev_timer ->
    @timed_step_star
      McpTimedParamsT net_after_timer net post_timer ->
    tn_state net_before_timer sender =
      McpHonestState st_before_timer ->
    @event_timer
      McpTimedParamsT sender (MTimerFallback s) ev_timer ->
    active_participating s st_before_timer = true ->
    slot_deadline s + phase_gap <=
      local_clock sender (te_time ev_timer) ->
    te_time ev_timer <= cutoff ->
    mcp_reactive_path_chosen_by tr net sender s cutoff.
  Proof using All.
    intros Hclock Hsender_honest Hdst Hhonest_quorum
      Hwitness Hsource Htime Hopenings_scheduled
      Hnot_completed Hnot_skipped Htrace
      Htr_timer Hprefix_timer Hstep_timer Hsuffix_timer
      Hstate_timer Htimer Hactive_timer Hdeadline_timer Htimer_cutoff.
    destruct
      (mcp_reactive_latest_vote_processing_reaches_quorum
         (tr:=tr) (net:=net) (s:=s) (receiver:=sender)
         (cutoff:=cutoff)
         events Hsender_honest Hhonest_quorum Hwitness Hsource Htime
         Hopenings_scheduled Hnot_completed Hnot_skipped)
      as (latest & latest_vote & pre & post & net_before & net_after
        & st_before & st_after & Hlatest_in & Hlatest_max & Hlatest_slot
        & Hlatest_valid & Hlatest_process & Htr & Hprefix & Hstep
        & Hsuffix & Hstate_before & Hstate_after & Hactive_latest
        & Hhandler_latest & Hseen_all
        & Hquorum_after & Hlatest_cutoff).
    assert (Hin_latest_trace : In latest tr).
    {
      pose proof Hlatest_process as Hprocess_in.
      destruct Hprocess_in as
        (p & outputs & packets & src & sent
         & pre0 & post0 & net0 & net1 & st0 & st1
         & Htr0 & _).
      rewrite Htr0.
      apply in_app_iff.
      right.
      simpl.
      auto.
    }
    destruct
      (Nat.lt_trichotomy (te_time latest) (te_time ev_timer))
      as [Hlatest_before_timer | [Hsame_time | Htimer_before_latest]].
    {
      assert
        (Hnot_completed_timer :
          ~ mcp_slot_completed_by_time
              tr (te_time ev_timer) sender (slot_number s)).
      {
        eapply mcp_slot_not_completed_by_later_time.
        {
          exact Htimer_cutoff.
        }
        {
          exact Hnot_completed.
        }
      }
      assert
        (Hnot_skipped_timer :
          ~ mcp_slot_skipped_by_time
              tr (te_time ev_timer) sender (slot_number s)).
      {
        eapply mcp_slot_not_skipped_by_later_time.
        {
          exact Htimer_cutoff.
        }
        {
          exact Hnot_skipped.
        }
      }
      assert
        (Hquorum_timer :
          vote_quorum_reached validators
            (mss_votes (get_slot_state s st_before_timer)) = true).
      {
        eapply mcp_liveness_vote_quorum_reached_from_honest_voter_seen.
        {
          exact Hhonest_quorum.
        }
        {
          intros voter Hvoter_in Hvoter_honest.
          assert
            (Hvoter_filter :
              In voter (List.filter node_is_honest validators)).
          {
            apply List.filter_In.
            split; assumption.
          }
          destruct (Hwitness voter Hvoter_filter)
            as (vote & ev & Hev_in & Hvote_slot & Hvote_voter
              & Hvote_valid & Hvote_process).
          assert (Hev_before_timer : te_time ev < te_time ev_timer).
          {
            pose proof (Hlatest_max ev Hev_in) as Hev_before_latest.
            lia.
          }
          assert
            (Hseen_timer :
              vote_seen vote
                (mss_votes
                   (get_slot_state
                      (vote_message_slot vote) st_before_timer)) = true).
          {
            eapply proj1.
            eapply mcp_reactive_processing_vote_seen_in_later_prestate.
            {
              exact Hsender_honest.
            }
            {
              exact Hvote_process.
            }
            {
              exact Htr_timer.
            }
            {
              exact Hprefix_timer.
            }
            {
              exact Hstep_timer.
            }
            {
              exact Hsuffix_timer.
            }
            {
              exact Hstate_timer.
            }
            {
              exact Hev_before_timer.
            }
            {
              exact Hopenings_scheduled.
            }
            {
              rewrite Hvote_slot.
              exact Hnot_completed_timer.
            }
            {
              rewrite Hvote_slot.
              exact Hnot_skipped_timer.
            }
            {
              apply validator_member_true_iff.
              rewrite Hvote_voter.
              exact Hvoter_in.
            }
            {
              rewrite Hvote_voter.
              exact Hvote_valid.
            }
          }
          rewrite Hvote_slot in Hseen_timer.
          rewrite <- Hvote_voter.
          apply mcp_liveness_vote_seen_implies_vote_from_voter_seen.
          exact Hseen_timer.
        }
      }
      eapply mcp_reactive_path_chosen_at_step;
        [exact Htr_timer | exact Hprefix_timer | exact Hstep_timer |
         exact Hsuffix_timer | exact Htimer_cutoff |].
      destruct (mss_path_vote (get_slot_state s st_before_timer))
        eqn:Hpath.
      {
        right.
        destruct
          (mcp_honest_timer_step_event_runs_honest_handler_with_packet_tags
             (net_before:=net_before_timer) (net_after:=net_after_timer)
             (v:=sender) (ev:=ev_timer) (st_before:=st_before_timer)
             (MTimerFallback s)
             Hsender_honest Hstep_timer Hstate_timer Htimer)
          as [outputs [st_after_timer [sent [commands [packets [next_id
            [Hkind [Hhandler [Htag Hstate_after_timer]]]]]]]]].
        unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
        destruct
          (@slot_phase_step
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             sender (local_clock sender (te_time ev_timer)) s st_before_timer)
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        pose proof
          (f_equal
             (fun result =>
                let '(outs', st', sent') := result in
                (outs', st', sent',
                 [] : list (timer_command McpTimerT))) Hphase)
          as Hphase_handler.
        cbn in Hphase_handler.
        assert (Hresult :
          (phase_outputs, phase_state, phase_sent,
           [] : list (timer_command McpTimerT)) =
          (outputs, st_after_timer, sent, commands)).
        { etransitivity; [symmetry; exact Hphase_handler | exact Hhandler]. }
        inversion Hresult; subst phase_outputs phase_state phase_sent commands.
        exists st_after_timer.
        split; [exact Hstate_after_timer |].
        assert (Hchosen :
          mss_path_vote (get_slot_state s st_after_timer) = PathVoteFallback).
        { eapply mcp_reactive_slot_phase_step_fallback_guard_sets_path; eauto. }
        rewrite Hchosen.
        discriminate.
      }
      all: left; exists st_before_timer;
        split; [exact Hstate_timer | rewrite Hpath; discriminate].
    }
    {
      assert (Hevents_eq : latest = ev_timer).
      {
        eapply mcp_liveness_event_at_split_time_is_split_event.
        {
          exact Htr_timer.
        }
        {
          exact Hprefix_timer.
        }
        {
          exact Hstep_timer.
        }
        {
          exact Hsuffix_timer.
        }
        {
          exact Hin_latest_trace.
        }
        {
          exact Hsame_time.
        }
      }
      subst latest.
      destruct Hlatest_process as
        (p & outputs & packets & src & sent
         & pre0 & post0 & net0 & net1 & st0 & st1
         & Htr0 & Hprefix0 & Hstep0 & Hsuffix0
         & Hstate0 & Hstate1 & Hkind & Hdst0 & Hbody
         & Hactive0 & Hhandler0).
      unfold event_timer in Htimer.
      rewrite Hkind in Htimer.
      contradiction.
    }
    {
      assert
        (Hdeadline_latest :
          slot_deadline s + phase_gap <=
            local_clock sender (te_time latest)).
      {
        eapply Nat.le_trans.
        {
          exact Hdeadline_timer.
        }
        {
          eapply mcp_timer_clock_monotone.
          {
            exact Hclock.
          }
          {
            exact Hsender_honest.
          }
          {
            lia.
          }
        }
      }
      destruct Hhandler_latest
        as (original_src & outputs & sent & Hhandler_latest).
      eapply mcp_reactive_path_chosen_at_step;
        [exact Htr | exact Hprefix | exact Hstep | exact Hsuffix |
         exact Hlatest_cutoff |].
      destruct (mss_path_vote (get_slot_state s st_before))
        eqn:Hpath_before.
      {
        assert
          (Hpath_after :
            mss_path_vote (get_slot_state s st_after) <> PathVoteNone).
        {
          rewrite <-
            Hlatest_slot in Hpath_before, Hdeadline_latest, Hquorum_after |- *.
          eapply
            (mcp_reactive_reachable_due_vote_quorum_selects_path
               (net:=net_before) (pre:=pre)
               (now:=local_clock sender (te_time latest))
               (me:=sender)
               (vote:=latest_vote) (st:=st_before) (st':=st_after)
               (outputs:=outputs) (sent:=sent) original_src).
          {
            exact Hsender_honest.
          }
          {
            exact Hprefix.
          }
          {
            exact Hstate_before.
          }
          {
            exact Hhandler_latest.
          }
          {
            apply validator_member_true_iff.
            exact (validators_all (vote_message_voter latest_vote)).
          }
          {
            exact Hlatest_valid.
          }
          {
            exact Hactive_latest.
          }
          {
            exact Hpath_before.
          }
          {
            exact Hdeadline_latest.
          }
          {
            exact Hquorum_after.
          }
        }
        right; exists st_after; split; assumption.
      }
      all: left; exists st_before;
        split; [exact Hstate_before | rewrite Hpath_before; discriminate].
    }
  Qed.

  Lemma mcp_reactive_open_sender_has_chosen_path_by_cutoff
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (GST timer_lag open_cutoff vote_cutoff source_cutoff : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (sender dst : Validator) :
    (forall recovery_slot, mcp_recovery_implementation_for_slot net recovery_slot) ->
    @initialized_timed_execution McpTimedParamsT tr net ->
    McpLocalTimerClockEnvironment
      timer_lag watched_slots tr (tn_time net) ->
    @same_contents_reliable_delivery_across_gst McpTimedParamsT
      GST network_delta
      (fun packet =>
        mcp_reliable_packet packet /\
        In (mcp_message_slot (tp_body packet)) watched_slots)
      tr (tn_time net) ->
    @honest_node Validator node_is_honest sender ->
    In dst validators ->
    In s watched_slots ->
    mcp_honest_quorum validators node_is_honest ->
    (forall v,
      In v validators ->
      @honest_node Validator node_is_honest v ->
      exists ev_open,
        In ev_open tr /\
        mcp_open_slot_input_event v s ev_open /\
        mcp_event_outputs v (MOutputOpened s) ev_open /\
        te_time ev_open <= open_cutoff) ->
    (forall v opened,
      @honest_node Validator node_is_honest v ->
      mcp_slot_opened_by_time tr (tn_time net) v opened ->
      mcp_slot_in_schedule slot_at opened) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_completed_by_time
          tr source_cutoff v (slot_number s)) ->
    (forall v,
      @honest_node Validator node_is_honest v ->
      ~ mcp_slot_skipped_by_time
          tr source_cutoff v (slot_number s)) ->
    (forall v phase_slot slot_state,
      @honest_node Validator node_is_honest v ->
      valid_vote_message v
        (vote_message_for decrypt_share sign_entry
           v phase_slot slot_state) = true) ->
    mcp_honest_fallback_packets_verify tr ->
    Nat.max
        open_cutoff
        (mcp_timer_deadline
           network_delta phase_gap clock_epsilon (MTimerVote s) +
         clock_epsilon) +
      timer_lag <= vote_cutoff ->
    reliable_delivery_deadline
      GST network_delta
      (Nat.max
         open_cutoff
         (mcp_timer_deadline
            network_delta phase_gap clock_epsilon (MTimerVote s) +
          clock_epsilon) +
       timer_lag) <= vote_cutoff ->
    vote_cutoff <= source_cutoff ->
    Nat.max
        open_cutoff
        (mcp_timer_deadline
           network_delta phase_gap clock_epsilon (MTimerFallback s) +
         clock_epsilon) +
      timer_lag <= source_cutoff ->
    source_cutoff <= tn_time net ->
    mcp_reactive_path_chosen_by tr net sender s source_cutoff.
  Proof using All.
    intros Himplementation.
    intros Hexec Hclock Hreliable Hsender_honest Hdst Hwatched
      Hhonest_quorum Hopened_all Hopenings_scheduled
      Hnot_completed Hnot_skipped Hvalid_vote Htrace
      Hvote_send Hvote_delivery Hvote_source Hfallback_source Htrace_end.
    assert (Hvote_end : vote_cutoff <= tn_time net).
    {
      lia.
    }
    assert
      (Hnot_completed_vote :
        forall v,
          @honest_node Validator node_is_honest v ->
          ~ mcp_slot_completed_by_time
              tr vote_cutoff v (slot_number s)).
    {
      intros v Hhonest_v.
      eapply mcp_slot_not_completed_by_later_time.
      {
        exact Hvote_source.
      }
      {
        exact (Hnot_completed v Hhonest_v).
      }
    }
    assert
      (Hnot_skipped_vote :
        forall v,
          @honest_node Validator node_is_honest v ->
          ~ mcp_slot_skipped_by_time
              tr vote_cutoff v (slot_number s)).
    {
      intros v Hhonest_v.
      eapply mcp_slot_not_skipped_by_later_time.
      {
        exact Hvote_source.
      }
      {
        exact (Hnot_skipped v Hhonest_v).
      }
    }
    destruct
      (mcp_reactive_open_vote_processing_witnesses
         (GST:=GST) (timer_lag:=timer_lag)
         (open_cutoff:=open_cutoff) (cutoff:=vote_cutoff)
         (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (receiver:=sender) s
         Himplementation Hexec Hclock Hreliable Hsender_honest Hwatched
         Hopened_all Hopenings_scheduled
         Hnot_completed_vote Hnot_skipped_vote
         Hvalid_vote Hvote_send Hvote_delivery Hvote_end)
      as [events [Hevents_witness [Hevents_source Hevents_time]]].
    destruct
      (Hopened_all sender (validators_all sender) Hsender_honest)
      as [ev_open
        [Hin_open [Hopen_input [Hopened Hopen_upper]]]].
    assert
      (Hfallback_horizon :
        Nat.max
            (te_time ev_open)
            (mcp_timer_deadline
               network_delta phase_gap clock_epsilon (MTimerFallback s) +
             clock_epsilon) +
          timer_lag <= tn_time net).
    {
      eapply Nat.le_trans.
      {
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_r.
        exact Hopen_upper.
      }
      eapply Nat.le_trans; eauto.
    }
    destruct
      (mcp_reactive_open_phase_timer_fires
         (timer_lag:=timer_lag) (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (v:=sender)
         (tm:=MTimerFallback s) ev_open
         Hexec Hclock Hsender_honest Hwatched
         Hin_open Hopen_input Hopened
         ltac:(unfold mcp_slot_phase_timer_for; tauto)
         Hfallback_horizon)
      as [ev_fallback
        [Hin_fallback [Htimer_fallback [Hopen_le_fallback
          [Hfallback_local Hfallback_upper]]]]].
    destruct
      (mcp_liveness_honest_timer_event_split_with_state
         (tr:=tr) (net:=net) (v:=sender)
         (MTimerFallback s) ev_fallback
         Hexec Hsender_honest Hin_fallback Htimer_fallback)
      as (pre_fallback & post_fallback
        & net_before_fallback & net_after_fallback
        & st_before_fallback & outputs_fallback & st_after_fallback
        & sent_fallback & timer_commands_fallback & new_packets_fallback
        & Htr_fallback & Hprefix_fallback & Hstep_fallback
        & Hsuffix_fallback & Hstate_fallback
        & _Hkind_fallback & _Hhandler_fallback).
    assert (Hopen_before_fallback : te_time ev_open < te_time ev_fallback).
    {
      assert (Htimes_differ : te_time ev_fallback <> te_time ev_open).
      {
        eapply
          (mcp_reactive_timer_open_times_differ
             (tr:=tr) (net:=net)
             ev_fallback ev_open sender s (MTimerFallback s));
          eauto.
      }
      lia.
    }
    assert
      (Hfallback_cutoff : te_time ev_fallback <= source_cutoff).
    {
      eapply Nat.le_trans.
      {
        exact Hfallback_upper.
      }
      eapply Nat.le_trans.
      {
        apply Nat.add_le_mono_r.
        apply Nat.max_le_compat_r.
        exact Hopen_upper.
      }
      exact Hfallback_source.
    }
    assert
      (Hnot_completed_fallback :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_fallback) sender (slot_number s)).
    {
      eapply mcp_slot_not_completed_by_later_time.
      {
        exact Hfallback_cutoff.
      }
      {
        exact (Hnot_completed sender Hsender_honest).
      }
    }
    assert
      (Hnot_skipped_fallback :
        ~ mcp_slot_skipped_by_time
            tr (te_time ev_fallback) sender (slot_number s)).
    {
      eapply mcp_slot_not_skipped_by_later_time.
      {
        exact Hfallback_cutoff.
      }
      {
        exact (Hnot_skipped sender Hsender_honest).
      }
    }
    assert
      (Hactive_fallback :
        active_participating s st_before_fallback = true).
    {
      eapply
        (mcp_reactive_later_state_active_from_open
           (tr:=tr) (net:=net) (dst:=sender)
           (ev_later:=ev_fallback)
           (pre_later:=pre_fallback) (post_later:=post_fallback)
           (net_before_later:=net_before_fallback)
           (net_after_later:=net_after_fallback)
           (st_before:=st_before_fallback) s ev_open);
        eauto.
    }
    assert
      (Hfallback_due :
        slot_deadline s + phase_gap <=
          local_clock sender (te_time ev_fallback)).
    {
      cbn [mcp_timer_deadline] in Hfallback_local.
      lia.
    }
    eapply
      (mcp_reactive_latest_vote_or_fallback_timer_has_chosen_path
         fast_metablock_merge_usable
         (timer_lag:=timer_lag) (watched_slots:=watched_slots)
         (tr:=tr) (net:=net) (s:=s) (sender:=sender)
         dst events (cutoff:=source_cutoff)
         (ev_timer:=ev_fallback)
         (pre_timer:=pre_fallback) (post_timer:=post_fallback)
         (net_before_timer:=net_before_fallback)
         (net_after_timer:=net_after_fallback)
         (st_before_timer:=st_before_fallback));
      eauto.
    {
      intros ev Hin_ev.
      eapply Nat.le_trans.
      {
        exact (Hevents_time ev Hin_ev).
      }
      {
        exact Hvote_source.
      }
    }
  Qed.

  Import decidable.

  Lemma mcp_reactive_root_for_proposer_chunk
      (me proposer : Validator) (chunks : list ChunkMessageT) (root : Root) :
    root_for_proposer me proposer chunks = Some root ->
    exists chunk,
      In chunk chunks /\
      chunk_message_recipient chunk = me /\
      chunk_header_proposer (chunk_message_header chunk) = proposer /\
      chunk_header_root (chunk_message_header chunk) = root.
  Proof.
    induction chunks as [|chunk rest IH].
    { discriminate. }
    cbn [root_for_proposer].
    case_bool_decide as Hassigned.
    {
      intros Hroot; inversion Hroot; subst root.
      exists chunk; split; [left; reflexivity |].
      destruct Hassigned; repeat split; assumption.
    }
    intros Hroot.
    destruct (IH Hroot) as [found [Hin Hfacts]].
    exists found; split; [right; exact Hin | exact Hfacts].
  Qed.

  (** A positive entry generated by an honest vote is backed by the sender's
      assigned symbol for that same slot in the vote payload.  Validity of the
      stored symbol is a separate reachable-state invariant. *)
  Lemma mcp_reactive_positive_vote_entry_has_assigned_chunk
      (me : Validator) (s : SlotT)
      (st : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (signed : @SignedEntry Validator Root Sig) (root : Root) :
    In signed
      (vote_message_entries (vote_message_for decrypt_share sign_entry me s st)) ->
    entry_root (signed_entry_entry signed) = Some root ->
    exists chunk,
      In chunk
        (vote_message_chunks (vote_message_for decrypt_share sign_entry me s st)) /\
      chunk_matches_entry_for_recipient
        (signed_entry_entry signed) me chunk = true.
  Proof.
    cbn [vote_message_for].
    unfold signed_entries_for_vote.
    intros Hsigned Hroot.
    apply List.in_map_iff in Hsigned.
    destruct Hsigned as [proposer [Hsigned Hproposer]].
    subst signed.
    cbn [signed_entry_entry entry_for_proposer entry_root] in Hroot |- *.
    destruct (mcp_reactive_root_for_proposer_chunk
      me proposer (chunks_for_vote me s (mss_vote_chunks st)) Hroot)
      as [chunk [Hin [Hrecipient [Hchunk_proposer Hchunk_root]]]].
    exists chunk; split; [exact Hin |].
    pose proof Hin as Hfiltered.
    apply List.filter_In in Hfiltered.
    destruct Hfiltered as [_ Hassigned].
    apply decidable.bool_decide_eq_true_1 in Hassigned.
    destruct Hassigned as [_ Hslot].
    unfold chunk_matches_entry_for_recipient.
    cbn [entry_for_proposer entry_root entry_slot entry_proposer].
    rewrite Hroot.
    apply decidable.bool_decide_eq_true_2.
    repeat split; assumption.
  Qed.
  (** A valid chunk in a processed first-round vote is already available
      throughout the later recovery interval.  The proof reconstructs the
      processing step in the supplied prefix, so no equality of independently
      witnessed final networks is needed. *)
  Lemma mcp_reactive_processed_vote_chunk_present
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver recipient : Validator) (entry : EntryT)
      (vote : VoteMessageT) (chunk : ChunkMessageT)
      (ev_process : McpEventT) (not_before deadline : GlobalTime) :
    @honest_node Validator node_is_honest receiver ->
    mcp_reactive_vote_processing_event tr net receiver vote ev_process ->
    valid_vote_message (vote_message_voter vote) vote = true ->
    In chunk (vote_message_chunks vote) ->
    valid_chunk_message chunk = true ->
    chunk_matches_entry_for_recipient entry recipient chunk = true ->
    entry_slot entry = vote_message_slot vote ->
    te_time ev_process <= not_before ->
    (forall t opened,
      mcp_slot_opened_by_time tr t receiver opened ->
      mcp_slot_in_schedule slot_at opened) ->
    mcp_liveness_recovery_chunk_present
      tr not_before deadline receiver entry recipient.
  Proof using All.
    intros Hhonest Hprocess Hvalid_vote Hchunk Hvalid_chunk Hmatch Hslot
      Hprocess_time Hscheduled Hnot_completed Hnot_skipped
      later_net pre post ev before after st
      Htr Hprefix Hstep Hsuffix Hstate Hlower Hupper.
    assert (Hprocess_before : te_time ev_process < te_time ev) by lia.
    assert (Hnot_completed_later :
      ~ mcp_slot_completed_by_time tr (te_time ev) receiver
        (slot_number (vote_message_slot vote))).
    {
      rewrite <- Hslot.
      eapply mcp_slot_not_completed_by_later_time; eauto.
    }
    assert (Hnot_skipped_later :
      ~ mcp_slot_skipped_by_time tr (te_time ev) receiver
        (slot_number (vote_message_slot vote))).
    {
      rewrite <- Hslot.
      eapply mcp_slot_not_skipped_by_later_time; eauto.
    }
    assert (Hmember :
      validator_member validators (vote_message_voter vote) = true).
    { apply validator_member_true_iff, validators_all. }
    destruct
      (mcp_reactive_processing_vote_seen_in_later_prestate
        (process_net:=net) (net:=later_net)
        (tr:=tr) (receiver:=receiver) (vote:=vote)
        (ev_process:=ev_process) (ev_later:=ev)
        (pre_later:=pre) (post_later:=post)
        (net_before_later:=before) (net_after_later:=after) (st_later:=st)
        Hhonest Hprocess Htr Hprefix Hstep Hsuffix Hstate Hprocess_before
        (Hscheduled (tn_time later_net))
        Hnot_completed_later Hnot_skipped_later Hmember Hvalid_vote)
      as [_Hseen Hchunks].
    exists chunk.
    split; [|exact Hmatch].
    rewrite Hslot.
    exact (Hchunks chunk Hchunk Hvalid_chunk).
  Qed.
End McpReactiveLivenessProofs.
