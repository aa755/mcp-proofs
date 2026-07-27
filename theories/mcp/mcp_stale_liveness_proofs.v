(**
  Completion of stale one-shot Chorus slots.

  The ordinary Chorus liveness theorem schedules every phase before its public
  deadline.  Conductor recovery must also complete slots opened before GST
  whose timers may have fired while packets were delayed.  The executable
  receive handlers re-run [slot_phase_step], so the last delivered fast block
  or quorum-forming fallback vote can invoke MVBA after synchrony begins.

  This file derives that stale-slot progress from the reactive one-shot
  transport lemmas.  It adds no protocol behavior and assumes no vote,
  certificate, MVBA-proposal, or completion event.
*)

From Stdlib Require Import Arith Classical Lia List.
From stdpp Require Import base.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_reactive_liveness_proofs.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpStaleLivenessProofs.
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
  Variable slot_at : nat -> SlotT.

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
    One delivery event processes at most one fallback-vote payload.

    This is the equality case needed when selecting the latest event from a
    finite quorum: strict trace time makes equal timestamps identify the same
    event, and the direct/replay envelope then identifies its payload.
  *)
  Lemma mcp_stale_fallback_processing_vote_unique
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator) (vote vote' : FallbackVoteMessageT)
      (ev : McpEventT) :
    mcp_reactive_buffered_processing_event
      tr net receiver (BufferedFallbackVote vote) ev ->
    mcp_reactive_buffered_processing_event
      tr net receiver (BufferedFallbackVote vote') ev ->
    vote = vote'.
  Proof.
    intros Hprocess Hprocess'.
    destruct Hprocess as
      (p & outputs & packets & src & sent
       & pre & post & net0 & net1 & st0 & st1
       & Htr & Hprefix & Hstep & Hsuffix
       & Hstate0 & Hstate1 & Hkind & Hdst & Hbody
       & Hactive & Hhandler).
    destruct Hprocess' as
      (p' & outputs' & packets' & src' & sent'
       & pre' & post' & net0' & net1' & st0' & st1'
       & Htr' & Hprefix' & Hstep' & Hsuffix'
       & Hstate0' & Hstate1' & Hkind' & Hdst' & Hbody'
       & Hactive' & Hhandler').
    rewrite Hkind in Hkind'.
    inversion Hkind'; subst p' outputs' packets'.
    destruct Hbody as [Hdirect | Hreplay];
      destruct Hbody' as [Hdirect' | Hreplay'].
    all: cbn [buffered_mcp_message_payload] in *.
    all: congruence.
  Qed.

  (**
    Effective buffered-message processing is causally preceded by the slot
    opening that made its handler active.
  *)
  Lemma mcp_stale_processing_has_prior_open
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (ev_process : McpEventT) :
    @honest_node Validator node_is_honest receiver ->
    mcp_reactive_buffered_processing_event
      tr net receiver buffered ev_process ->
    exists ev_open,
      In ev_open tr /\
      mcp_event_outputs
        receiver
        (MOutputOpened (buffered_mcp_message_slot buffered)) ev_open /\
      te_time ev_open < te_time ev_process.
  Proof.
    intros Hhonest Hprocess.
    destruct Hprocess as
      (p & outputs & packets & src & sent
       & pre & post & net0 & net1 & st0 & st1
       & Htr & Hprefix & Hstep & Hsuffix
       & Hstate0 & Hstate1 & Hkind & Hdst & Hbody
       & Hactive & Hhandler).
    destruct
      (mcp_active_participating_opened_output_by_network_time
         (tr:=pre) (net:=net0) receiver
         (buffered_mcp_message_slot buffered) (st:=st0)
         Hprefix Hhonest Hstate0 Hactive)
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
      pose proof (timed_step_time Hstep) as [Hafter_prefix _].
      exact (Nat.le_lt_trans _ _ _ Hopen_time Hafter_prefix).
    }
  Qed.

  (**
    Execute either wire delivery or a self-directed replay as the same original
    Chorus message handler.  The returned [src] is the wire source for direct
    delivery and the saved original source for replay; no later argument
    depends on which envelope was used.
  *)
  Lemma mcp_stale_buffered_processing_step_runs_original_handler
      (net_before net_after : McpNetworkT)
      (p : @timed_packet McpTimedParamsT)
      (outputs : list McpOutputT)
      (new_packets : list (@timed_packet McpTimedParamsT))
      (ev : McpEventT) (st_before : McpLocalStateT)
      (saved_src : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig) :
    @honest_node Validator node_is_honest (tp_dst p) ->
    @timed_step McpTimedParamsT net_before net_after ev ->
    tn_state net_before (tp_dst p) = McpHonestState st_before ->
    te_kind ev =
      @TimedEventDeliver McpTimedParamsT p outputs new_packets ->
    (tp_body p = buffered_mcp_message_payload buffered \/
     tp_body p = MMsgBufferedReplay saved_src buffered) ->
    exists src st_after sent,
      tn_state net_after (tp_dst p) = McpHonestState st_after /\
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote valid_fast_commit_certificate
        valid_fallback_vote valid_mvba_input
        try_fast_metablock try_fast_commit_certificate try_fallback_metablock
        (local_clock (tp_dst p) (te_time ev))
        (tp_dst p) src (buffered_mcp_message_payload buffered) st_before =
      (outputs, st_after, sent).
  Proof.
    intros Hhonest Hstep Hstate Hkind [Hdirect | Hreplay].
    {
      destruct
        (mcp_honest_deliver_step_runs_honest_handler_with_packet_tags
           (net_before:=net_before) (net_after:=net_after)
           (p:=p) (outputs:=outputs) (new_packets:=new_packets)
           (ev:=ev) (st_before:=st_before)
           Hhonest Hstep Hstate Hkind)
        as (st_after & sent & next_id'
          & Hstate_after & Hhandler & Htag).
      exists (tp_src p), st_after, sent.
      split.
      {
        exact Hstate_after.
      }
      {
        rewrite <- Hdirect.
        exact Hhandler.
      }
    }
    {
      destruct
        (mcp_reactive_honest_replay_step_runs_original_handler
           (net_before:=net_before) (net_after:=net_after)
           (p:=p) (outputs:=outputs) (new_packets:=new_packets)
           (ev:=ev) (st_before:=st_before)
           (original_src:=saved_src) (buffered:=buffered)
           Hhonest Hstep Hstate Hkind Hreplay)
        as (st_after & sent & next_id'
          & Hstate_after & Hhandler & Htag).
      exists saved_src, st_after, sent.
      split; assumption.
    }
  Qed.

  (**
    A fallback vote processed strictly before a chosen later event is present
    in that event's exact pre-state.  This is the replay-aware counterpart of
    [mcp_reactive_processing_vote_seen_in_later_prestate].
  *)
  Lemma mcp_stale_processing_fallback_seen_in_later_prestate
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator) (vote : FallbackVoteMessageT)
      (ev_process ev_later : McpEventT)
      (pre_later post_later : list McpEventT)
      (net_before_later net_after_later : McpNetworkT)
      (st_later : McpLocalStateT) :
    @honest_node Validator node_is_honest receiver ->
    mcp_reactive_buffered_processing_event
      tr net receiver (BufferedFallbackVote vote) ev_process ->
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
        (slot_number (fallback_vote_slot vote)) ->
    ~ mcp_slot_skipped_by_time
        tr (te_time ev_later) receiver
        (slot_number (fallback_vote_slot vote)) ->
    validator_member validators (fallback_vote_voter vote) = true ->
    valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    fallback_vote_seen vote
      (mss_fallback_votes
         (get_slot_state (fallback_vote_slot vote) st_later)) = true.
  Proof using All.
    intros Hhonest Hprocess Htr_later Hprefix_later Hstep_later
      Hsuffix_later Hstate_later Hprocess_before Hopenings_scheduled
      Hnot_completed Hnot_skipped Hmember Hvalid.
    pose proof Hprocess as Hprocess_envelope.
    destruct Hprocess_envelope as
      (p & outputs & packets & saved_src & sent
       & process_pre & process_post & process_net_before
       & process_net_after & process_st_before & process_st_after
       & Hprocess_tr & Hprocess_prefix & Hprocess_step & Hprocess_suffix
       & Hprocess_state_before & Hprocess_state_after
       & Hkind & Hdst & Hbody & Hprocess_active & Hprocess_handler).
    assert (Hin_process : In ev_process tr).
    {
      rewrite Hprocess_tr.
      apply in_app_iff.
      right.
      simpl.
      auto.
    }
    assert (Hin_process_prefix : In ev_process pre_later).
    {
      eapply mcp_liveness_event_strictly_before_split_in_prefix;
        eauto.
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
        econstructor; eauto.
      }
    }
    destruct
      (mcp_stale_processing_has_prior_open
         (tr:=tr) (net:=net) (receiver:=receiver)
         (buffered:=BufferedFallbackVote vote)
         (ev_process:=ev_process) Hhonest Hprocess)
      as [ev_open [Hin_open [Hopened Hopen_before_process]]].
    assert
      (Hnot_completed_process :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_process) receiver
            (slot_number (fallback_vote_slot vote))).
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
            (slot_number (fallback_vote_slot vote))).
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
          (fallback_vote_slot vote) st_before_process = true).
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
           (fallback_vote_slot vote) ev_open);
        eauto.
    }
    assert
      (Hpacket_honest :
        @honest_node Validator node_is_honest (tp_dst p)).
    {
      rewrite Hdst.
      exact Hhonest.
    }
    assert
      (Hpacket_state :
        tn_state net_before_process (tp_dst p) =
          McpHonestState st_before_process).
    {
      rewrite Hdst.
      exact Hstate_before_process.
    }
    destruct
      (mcp_stale_buffered_processing_step_runs_original_handler
         (net_before:=net_before_process)
         (net_after:=net_after_process)
         (p:=p) (outputs:=outputs) (new_packets:=packets)
         (ev:=ev_process) (st_before:=st_before_process)
         (saved_src:=saved_src)
         (buffered:=BufferedFallbackVote vote)
         Hpacket_honest Hstep_process Hpacket_state Hkind Hbody)
      as (src & st_after_process & sent_process
        & Hstate_after_process & Hhandler).
    assert
      (Hseen_after_process :
        fallback_vote_seen vote
          (mss_fallback_votes
             (get_slot_state
                (fallback_vote_slot vote) st_after_process)) = true).
    {
      eapply mcp_liveness_honest_net_handler_fallback_vote_seen.
      {
        exact Hhandler.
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
      (mcp_liveness_timed_step_star_preserves_fallback_vote_seen
         (net:=net_after_process) (net':=net_before_later)
         (tr:=between) (v:=receiver)
         (fallback_vote_slot vote) vote Hhonest Hbetween)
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
    exact Hseen_later.
  Qed.

  Lemma mcp_stale_slot_mvba_phase_step_preserves_fallback_votes
      (now : LocalTime) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list McpOutputT) :
    slot_mvba_phase_step
      phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s slot_state =
    (slot_state', outputs) ->
    mss_fallback_votes slot_state' = mss_fallback_votes slot_state.
  Proof.
    intros Hstep.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (decidable.bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)).
    {
      destruct
        (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [fast_mb |].
      {
        destruct
          (decidable.bool_decide
             (valid_fast_metablock fast_mb = true /\
              valid_mvba_input fast_mb = true)).
        {
          inversion Hstep.
          reflexivity.
        }
        {
          destruct
            (try_fallback_metablock
               s (mss_fallback_votes slot_state))
            as [fallback_mb |].
          {
            destruct
              (decidable.bool_decide
                 (metablock_for_slot s fallback_mb = true /\
                  valid_mvba_input fallback_mb = true));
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
        destruct
          (try_fallback_metablock
             s (mss_fallback_votes slot_state)).
        {
          destruct
            (decidable.bool_decide
               (metablock_for_slot s m = true /\
                valid_mvba_input m = true));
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

  (**
    Once the fallback-vote set contains a quorum, any overdue phase recheck
    leaves the slot marked as having invoked MVBA.  Usable fast evidence may
    win the executable branch; either branch produces a valid MVBA proposal.
  *)
  Lemma mcp_stale_slot_phase_step_due_fallback_quorum_invokes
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
    active_participating s st = true ->
    slot_deadline s + 2 * phase_gap <= now ->
    @mcp_contains_fallback_quorum_for_slot
      Validator Root Sig validators valid_fallback_vote s
      (mss_fallback_votes (get_slot_state s st')) ->
    mss_mvba_invoked (get_slot_state s st') = true.
  Proof.
    intros Hstep Hactive Hdue Hquorum_after.
    unfold slot_phase_step in Hstep.
    rewrite Hactive in Hstep.
    destruct
      (slot_vote_phase_step validators decrypt_share sign_entry
         me now s (get_slot_state s st))
      as [slot_state1 sent_vote] eqn:Hvote.
    destruct
      (slot_fallback_phase_step
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry sign_fallback_slot
         me now s slot_state1)
      as [slot_state2 sent_fallback] eqn:Hfallback.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state2)
      as [slot_state3 outs_mvba] eqn:Hmvba.
    inversion Hstep; subst; clear Hstep.
    rewrite mcp_liveness_get_put_slot_state_eq in Hquorum_after |- *.
    assert
      (Hquorum :
        @mcp_contains_fallback_quorum_for_slot
          Validator Root Sig validators valid_fallback_vote s
          (mss_fallback_votes slot_state2)).
    {
      rewrite <-
        (mcp_stale_slot_mvba_phase_step_preserves_fallback_votes
           now s slot_state2 Hmvba).
      exact Hquorum_after.
    }
    destruct (mss_mvba_invoked slot_state2) eqn:Hinvoked.
    {
      eapply mcp_liveness_slot_mvba_phase_step_preserves_existing_mvba_invoked;
        eauto.
    }
    destruct
      (mcp_liveness_fast_metablock_or_no_usable
         valid_fast_metablock valid_mvba_input
         s (mss_evidence slot_state2))
      as [[mb [Hfast Hvalid_fast]] | Hno_fast].
    {
      destruct
        (@mcp_liveness_slot_mvba_phase_step_outputs_fast_mvba
           Validator Payload Root Chunk MerkleProof Share Sig _
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock fast_metablock_mvba_valid
           now s slot_state2 slot_state3 outputs mb
           Hmvba Hdue Hinvoked Hfast Hvalid_fast)
        as [_ [_ Hinvoked_after]].
      exact Hinvoked_after.
    }
    {
      destruct
        (@mcp_liveness_slot_mvba_phase_step_outputs_fallback_mvba
           Validator Payload Root Chunk MerkleProof Share Sig _
           validators phase_gap valid_fast_metablock valid_fallback_vote
           valid_mvba_input try_fallback_metablock
           fallback_aggregation_complete now s
           slot_state2 slot_state3 outputs
           Hmvba Hdue Hinvoked Hno_fast Hquorum)
        as [mb [_ [_ [_ [_ Hinvoked_after]]]]].
      exact Hinvoked_after.
    }
  Qed.

  (**
    The executable fallback-vote receive branch records its payload before
    rechecking all due phases.  Therefore a quorum visible in the handler's
    post-state is enough to show that this receive invoked MVBA.
  *)
  Lemma mcp_stale_honest_fallback_handler_due_quorum_invokes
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
      (now : LocalTime) (me src : Validator)
      (vote : FallbackVoteMessageT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src (MMsgFallbackVote vote) st =
    (outputs, st', sent) ->
    validator_member validators (fallback_vote_voter vote) = true ->
    valid_fallback_vote (fallback_vote_voter vote) vote = true ->
    active_participating (fallback_vote_slot vote) st = true ->
    slot_deadline (fallback_vote_slot vote) + 2 * phase_gap <= now ->
    @mcp_contains_fallback_quorum_for_slot
      Validator Root Sig validators valid_fallback_vote
      (fallback_vote_slot vote)
      (mss_fallback_votes
         (get_slot_state (fallback_vote_slot vote) st')) ->
    mss_mvba_invoked
      (get_slot_state (fallback_vote_slot vote) st') = true.
  Proof.
    intros Hhandler Hmember Hvalid Hactive Hdue Hquorum.
    unfold honest_net_handler in Hhandler.
    cbn in Hhandler.
    rewrite decidable.bool_decide_eq_true_2 in Hhandler
      by (repeat split; assumption).
    set (s := fallback_vote_slot vote) in *.
    set (slot_state0 := get_slot_state s st) in *.
    set (slot_state := record_fallback_vote vote slot_state0) in *.
    set (st0 := put_slot_state s slot_state st) in Hhandler.
    destruct
      (slot_phase_step
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot valid_fast_metablock valid_mvba_input
         try_fallback_metablock me now s st0)
      as [[outs st_after] sent_phase] eqn:Hphase.
    inversion Hhandler; subst; clear Hhandler.
    assert
      (Hslot_state_finalized :
        mss_finalized slot_state = mss_finalized slot_state0).
    {
      subst slot_state.
      unfold record_fallback_vote.
      destruct
        (fallback_vote_seen vote (mss_fallback_votes slot_state0));
        reflexivity.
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
    eapply
      (mcp_stale_slot_phase_step_due_fallback_quorum_invokes
         fast_metablock_mvba_valid fallback_aggregation_complete
         me st0 Hphase).
    {
      subst st0.
      exact Hactive_recorded.
    }
    {
      exact Hdue.
    }
    {
      exact Hquorum.
    }
  Qed.

  (** Processing a valid FastBlock after the MVBA deadline invokes MVBA. *)
  Lemma mcp_stale_process_fast_metablock_due_invokes
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (fast_metablock_mvba_valid :
        forall mb,
          valid_fast_metablock mb = true ->
          valid_mvba_input mb = true)
      (me : Validator) (now : LocalTime) (s : SlotT)
      (mb : MetaBlockT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap recover_proposals sign_commit_entries
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outputs, sent) ->
    valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    slot_deadline s + 2 * phase_gap <= now ->
    mss_mvba_invoked slot_state' = true.
  Proof.
    intros Hprocess Hvalid Hslot Hdue.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock
         validators recover_proposals sign_commit_entries
         me s mb slot_state)
      as [[slot_state1 outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outputs_mvba] eqn:Hmvba.
    inversion Hprocess; subst slot_state2 outputs; clear Hprocess.
    destruct (mss_mvba_invoked slot_state1) eqn:Hinvoked.
    {
      eapply mcp_liveness_slot_mvba_phase_step_preserves_existing_mvba_invoked;
        eauto.
    }
    destruct
      (mcp_liveness_process_fast_metablock_merge_usable
         validators recover_proposals sign_commit_entries
         valid_fast_metablock
         fast_metablock_merge_usable
         me (s:=s) mb slot_state
         (slot_state':=slot_state1)
         (outs:=outputs_fast) (sent:=sent_fast)
         Hfast Hvalid Hslot)
      as [reconstructed [Hreconstructed Hvalid_reconstructed]].
    destruct
      (@mcp_liveness_slot_mvba_phase_step_outputs_fast_mvba
         Validator Payload Root Chunk MerkleProof Share Sig _
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock fast_metablock_mvba_valid
         now s slot_state1 slot_state' outputs_mvba reconstructed
         Hmvba Hdue Hinvoked Hreconstructed Hvalid_reconstructed)
      as [_ [_ Hinvoked_after]].
    exact Hinvoked_after.
  Qed.

  (** The corresponding fact for the executable honest receive handler. *)
  Lemma mcp_stale_honest_fast_handler_due_invokes
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (fast_metablock_mvba_valid :
        forall mb,
          valid_fast_metablock mb = true ->
          valid_mvba_input mb = true)
      (now : LocalTime) (me src : Validator) (s : SlotT)
      (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src (MMsgFastBlock s mb) st =
    (outputs, st', sent) ->
    valid_fast_metablock mb = true ->
    metablock_slot mb = s ->
    active_participating s st = true ->
    slot_deadline s + 2 * phase_gap <= now ->
    mss_mvba_invoked (get_slot_state s st') = true.
  Proof.
    intros Hhandler Hvalid Hslot Hactive Hdue.
    unfold honest_net_handler in Hhandler.
    cbn in Hhandler.
    rewrite decidable.bool_decide_eq_true_2 in Hhandler
      by (repeat split; assumption).
    destruct
      (process_fast_metablock_and_due_mvba
         validators phase_gap recover_proposals sign_commit_entries
         valid_fast_metablock valid_mvba_input try_fallback_metablock
         me now s mb (get_slot_state s st))
      as [[slot_state_after outputs_after] sent_after] eqn:Hprocess.
    inversion Hhandler; subst; clear Hhandler.
    rewrite mcp_liveness_get_put_slot_state_eq.
    eapply
      (mcp_stale_process_fast_metablock_due_invokes
         fast_metablock_merge_usable fast_metablock_mvba_valid
         me (get_slot_state (metablock_slot mb) st) Hprocess);
      eauto.
  Qed.

  (** Recover the concrete MVBA proposal that first set an invocation bit. *)
  Lemma mcp_stale_invoked_after_event_proposed_by_time
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT)
      (pre post : list McpEventT)
      (net_before net_after : McpNetworkT)
      (st_after : McpLocalStateT) (cutoff : nat) :
    @honest_node Validator node_is_honest v ->
    tr = pre ++ ev :: post ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before pre ->
    @timed_step McpTimedParamsT net_before net_after ev ->
    @timed_step_star McpTimedParamsT net_after net post ->
    tn_state net_after v = McpHonestState st_after ->
    mss_mvba_invoked (get_slot_state s st_after) = true ->
    te_time ev <= cutoff ->
    mcp_mvba_valid_proposal_by_time tr cutoff v s.
  Proof.
    intros Hhonest Htr Hprefix Hstep Hsuffix Hstate_after
      Hinvoked Hcutoff.
    assert
      (Hthrough :
        @timed_step_star
          McpTimedParamsT (@timed_init_network McpTimedParamsT)
          net_after (pre ++ [ev])).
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
    assert
      (Hinitial_state :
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
      unfold initial_node_state, honest_node in *.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_liveness_timed_step_star_mvba_invoked_source
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_after) (tr:=pre ++ [ev]) (v:=v)
         s (st:=initial_mcp_local_state) (st':=st_after)
         Hhonest Hthrough Hinitial_state Hstate_after Hinvoked)
      as [Hinitial_invoked |
          [ev_source [mb [Hin_source [Hslot [Hvalid Houtput]]]]]].
    {
      cbn in Hinitial_invoked.
      discriminate.
    }
    exists mb.
    split.
    {
      exists ev_source.
      split.
      {
        rewrite Htr.
        apply in_app_or in Hin_source.
        destruct Hin_source as [Hin_pre | Hin_event].
        {
          apply in_or_app.
          left.
          exact Hin_pre.
        }
        {
          simpl in Hin_event.
          destruct Hin_event as [Heq | []].
          subst ev_source.
          apply in_or_app.
          right.
          simpl.
          auto.
        }
      }
      split.
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             McpTimedParamsT
             (@timed_init_network McpTimedParamsT)
             net_after (pre ++ [ev]) ev_source
             Hthrough Hin_source)
          as [_ Hsource_time].
        pose proof (timed_step_time Hstep) as [_ Hevent_time].
        eapply Nat.le_trans.
        {
          exact Hsource_time.
        }
        {
          rewrite <- Hevent_time.
          exact Hcutoff.
        }
      }
      {
        exact Houtput.
      }
    }
    split; assumption.
  Qed.

  (** An overdue effective FastBlock processing event yields a valid proposal. *)
  Lemma mcp_stale_fast_processing_due_proposes_by_time
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (fast_metablock_mvba_valid :
        forall mb,
          valid_fast_metablock mb = true ->
          valid_mvba_input mb = true)
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator) (s : SlotT) (mb : MetaBlockT)
      (ev_process : McpEventT) (cutoff : nat) :
    @honest_node Validator node_is_honest receiver ->
    metablock_slot mb = s ->
    valid_fast_metablock mb = true ->
    mcp_reactive_buffered_processing_event
      tr net receiver (BufferedFastBlock s mb) ev_process ->
    slot_deadline s + 2 * phase_gap <=
      local_clock receiver (te_time ev_process) ->
    te_time ev_process <= cutoff ->
    mcp_mvba_valid_proposal_by_time tr cutoff receiver s.
  Proof.
    intros Hhonest Hslot Hvalid Hprocess Hdue Hcutoff.
    destruct Hprocess as
      (p & outputs & packets & saved_src & sent
       & pre & post & net_before & net_after & st_before & st_after
       & Htr & Hprefix & Hstep & Hsuffix
       & Hstate_before & Hstate_after & Hkind & Hdst & Hbody
       & Hactive & Hhandler).
    assert
      (Hinvoked :
        mss_mvba_invoked (get_slot_state s st_after) = true).
    {
      eapply
        (mcp_stale_honest_fast_handler_due_invokes
           fast_metablock_merge_usable fast_metablock_mvba_valid);
        eauto.
    }
    eapply
      (mcp_stale_invoked_after_event_proposed_by_time
         (tr:=tr) (net:=net) (v:=receiver) s
         (ev:=ev_process) (pre:=pre) (post:=post)
         (net_before:=net_before) (net_after:=net_after)
         (st_after:=st_after) (cutoff:=cutoff));
      eauto.
  Qed.

  (** FastBlock processing before a later event is visible in its pre-state. *)
  Lemma mcp_stale_processing_fast_usable_in_later_prestate
      (fast_metablock_merge_usable :
        forall phase_slot mb evidence,
          valid_fast_metablock mb = true ->
          metablock_slot mb = phase_slot ->
          exists reconstructed,
            fast_metablock_from_evidence
              phase_slot (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
            valid_fast_metablock reconstructed = true)
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator) (s : SlotT) (mb : MetaBlockT)
      (ev_process ev_later : McpEventT)
      (pre_later post_later : list McpEventT)
      (net_before_later net_after_later : McpNetworkT)
      (st_later : McpLocalStateT) :
    @honest_node Validator node_is_honest receiver ->
    metablock_slot mb = s ->
    valid_fast_metablock mb = true ->
    mcp_reactive_buffered_processing_event
      tr net receiver (BufferedFastBlock s mb) ev_process ->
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
        tr (te_time ev_later) receiver (slot_number s) ->
    ~ mcp_slot_skipped_by_time
        tr (te_time ev_later) receiver (slot_number s) ->
    usable_fast_metablock_state
      valid_fast_metablock s (get_slot_state s st_later).
  Proof using All.
    intros Hhonest Hslot Hvalid Hprocess Htr_later Hprefix_later
      Hstep_later Hsuffix_later Hstate_later Hprocess_before
      Hopenings_scheduled Hnot_completed Hnot_skipped.
    pose proof Hprocess as Hprocess_envelope.
    destruct Hprocess_envelope as
      (p & outputs & packets & saved_src & sent
       & process_pre & process_post & process_net_before
       & process_net_after & process_st_before & process_st_after
       & Hprocess_tr & Hprocess_prefix & Hprocess_step & Hprocess_suffix
       & Hprocess_state_before & Hprocess_state_after
       & Hkind & Hdst & Hbody & Hprocess_active & Hprocess_handler).
    assert (Hin_process : In ev_process tr).
    {
      rewrite Hprocess_tr.
      apply in_app_iff.
      right.
      simpl.
      auto.
    }
    assert (Hin_process_prefix : In ev_process pre_later).
    {
      eapply mcp_liveness_event_strictly_before_split_in_prefix;
        eauto.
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
        econstructor; eauto.
      }
    }
    destruct
      (mcp_stale_processing_has_prior_open
         (tr:=tr) (net:=net) (receiver:=receiver)
         (buffered:=BufferedFastBlock s mb)
         (ev_process:=ev_process) Hhonest Hprocess)
      as [ev_open [Hin_open [Hopened Hopen_before_process]]].
    assert
      (Hnot_completed_process :
        ~ mcp_slot_completed_by_time
            tr (te_time ev_process) receiver (slot_number s)).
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
            tr (te_time ev_process) receiver (slot_number s)).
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
        active_participating s st_before_process = true).
    {
      eapply
        (mcp_reactive_later_state_active_from_open
           (tr:=tr) (net:=net) (dst:=receiver)
           (ev_later:=ev_process)
           (pre_later:=pre_process)
           (post_later:=between ++ ev_later :: post_later)
           (net_before_later:=net_before_process)
           (net_after_later:=net_after_process)
           (st_before:=st_before_process) s ev_open);
        eauto.
    }
    assert
      (Hpacket_honest :
        @honest_node Validator node_is_honest (tp_dst p)).
    {
      rewrite Hdst.
      exact Hhonest.
    }
    assert
      (Hpacket_state :
        tn_state net_before_process (tp_dst p) =
          McpHonestState st_before_process).
    {
      rewrite Hdst.
      exact Hstate_before_process.
    }
    destruct
      (mcp_stale_buffered_processing_step_runs_original_handler
         (net_before:=net_before_process)
         (net_after:=net_after_process)
         (p:=p) (outputs:=outputs) (new_packets:=packets)
         (ev:=ev_process) (st_before:=st_before_process)
         (saved_src:=saved_src)
         (buffered:=BufferedFastBlock s mb)
         Hpacket_honest Hstep_process Hpacket_state Hkind Hbody)
      as (src & st_after_process & sent_process
        & Hstate_after_process & Hhandler).
    assert
      (Husable_after_process :
        usable_fast_metablock_state
          valid_fast_metablock s (get_slot_state s st_after_process)).
    {
      eapply mcp_liveness_honest_net_handler_fast_block_merge_usable;
        eauto.
    }
    destruct
      (mcp_liveness_timed_step_star_preserves_usable_fast_state
         fast_metablock_merge_usable
         (net:=net_after_process) (net':=net_before_later)
         (tr:=between) (v:=receiver) (target_slot:=s)
         Hhonest Hbetween)
      as [st_before_later' [Hstate_before_later' Husable_later]].
    {
      exists st_after_process.
      split.
      {
        rewrite <- Hdst.
        exact Hstate_after_process.
      }
      {
        exact Husable_after_process.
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
    exact Husable_later.
  Qed.

  Definition mcp_stale_fallback_processing_witness
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator) (s : SlotT)
      (sender : Validator) (ev : McpEventT) : Prop :=
    exists vote,
      fallback_vote_slot vote = s /\
      fallback_vote_voter vote = sender /\
      valid_fallback_vote sender vote = true /\
      mcp_reactive_buffered_processing_event
        tr net receiver (BufferedFallbackVote vote) ev.

  (**
    Collect one effective fallback-vote processing event per sender into a
    finite event list.  The reverse direction excludes unrelated events, which
    lets the subsequent latest-event argument recover the processed vote.
  *)
  Lemma mcp_stale_collect_fallback_processing_events
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator) (s : SlotT)
      (senders : list Validator) :
    (forall sender,
      In sender senders ->
      exists ev,
        mcp_stale_fallback_processing_witness
          tr net receiver s sender ev) ->
    exists events,
      (forall sender,
        In sender senders ->
        exists ev,
          In ev events /\
          mcp_stale_fallback_processing_witness
            tr net receiver s sender ev) /\
      (forall ev,
        In ev events ->
        exists sender,
          In sender senders /\
          mcp_stale_fallback_processing_witness
            tr net receiver s sender ev).
  Proof.
    induction senders as [|sender rest IH].
    {
      intros _.
      exists [].
      split.
      {
        intros sender Hin.
        contradiction.
      }
      {
        intros ev Hin.
        contradiction.
      }
    }
    intros Hsource.
    destruct
      (Hsource sender (or_introl eq_refl))
      as [ev Hev].
    destruct IH as [events [Hwitness Hcontents]].
    {
      intros sender' Hin.
      apply Hsource.
      right.
      exact Hin.
    }
    exists (ev :: events).
    split.
    {
      intros sender' Hin.
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst sender'.
        exists ev.
        split.
        {
          left.
          reflexivity.
        }
        {
          exact Hev.
        }
      }
      {
        destruct (Hwitness sender' Hin) as [ev' [Hin_ev' Hev']].
        exists ev'.
        split.
        {
          right.
          exact Hin_ev'.
        }
        {
          exact Hev'.
        }
      }
    }
    {
      intros ev' Hin.
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst ev'.
        exists sender.
        split.
        {
          left.
          reflexivity.
        }
        {
          exact Hev.
        }
      }
      {
        destruct (Hcontents ev' Hin) as [sender' [Hin_sender' Hev']].
        exists sender'.
        split.
        {
          right.
          exact Hin_sender'.
        }
        {
          exact Hev'.
        }
      }
    }
  Qed.

  (**
    The latest event among one fallback-vote processing witness per honest
    sender leaves the receiver with a concrete fallback quorum.

    Earlier votes are reflected into the latest event's pre-state; the latest
    handler records its own vote.  Signature validity is obtained from the
    initialized trace invariant rather than assumed for the resulting local
    list.
  *)
  Lemma mcp_stale_latest_fallback_processing_reaches_quorum
      (tr : list McpEventT) (net : McpNetworkT)
      (s : SlotT) (receiver : Validator)
      (events : list McpEventT) (cutoff : nat) :
    @honest_node Validator node_is_honest receiver ->
    mcp_honest_quorum validators node_is_honest ->
    (forall sender,
      In sender (List.filter node_is_honest validators) ->
      exists ev,
        In ev events /\
        mcp_stale_fallback_processing_witness
          tr net receiver s sender ev) ->
    (forall ev,
      In ev events ->
      exists sender,
        In sender (List.filter node_is_honest validators) /\
        mcp_stale_fallback_processing_witness
          tr net receiver s sender ev) ->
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
    mcp_honest_fallback_packets_verify tr ->
    exists latest latest_vote
      pre post net_before net_after
      (st_before st_after : McpLocalStateT),
      In latest events /\
      (forall ev,
        In ev events ->
        te_time ev <= te_time latest) /\
      fallback_vote_slot latest_vote = s /\
      valid_fallback_vote
        (fallback_vote_voter latest_vote) latest_vote = true /\
      mcp_reactive_buffered_processing_event
        tr net receiver (BufferedFallbackVote latest_vote) latest /\
      tr = pre ++ latest :: post /\
      @timed_step_star
        McpTimedParamsT (@timed_init_network McpTimedParamsT)
        net_before pre /\
      @timed_step McpTimedParamsT net_before net_after latest /\
      @timed_step_star McpTimedParamsT net_after net post /\
      tn_state net_before receiver = McpHonestState st_before /\
      tn_state net_after receiver = McpHonestState st_after /\
      active_participating
        (fallback_vote_slot latest_vote) st_before = true /\
      (exists original_src outputs sent,
        @honest_net_handler
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCert MvbaCert _ _ _ _ _
          validators phase_gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
          sign_entry sign_fallback_entry sign_fallback_slot
          sign_commit_entries valid_chunk_message valid_vote_message
          valid_fast_metablock valid_commit_vote
          valid_fast_commit_certificate valid_fallback_vote
          valid_mvba_input try_fast_metablock
          try_fast_commit_certificate try_fallback_metablock
          (local_clock receiver (te_time latest))
          receiver original_src (MMsgFallbackVote latest_vote) st_before =
        (outputs, st_after, sent)) /\
      (forall voter,
        In voter validators ->
        node_is_honest voter = true ->
        exists vote,
          fallback_vote_slot vote = s /\
          fallback_vote_voter vote = voter /\
          valid_fallback_vote voter vote = true /\
          fallback_vote_seen vote
            (mss_fallback_votes (get_slot_state s st_after)) = true) /\
      @mcp_contains_fallback_quorum_for_slot
        Validator Root Sig validators valid_fallback_vote s
        (mss_fallback_votes (get_slot_state s st_after)) /\
      te_time latest <= cutoff.
  Proof using All.
    intros Hreceiver_honest Hhonest_quorum Hwitness Hsource Htime
      Hopenings_scheduled Hnot_completed Hnot_skipped Htrace.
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
      as [receiver_event [Hreceiver_event_in _]].
    assert (Hevents_nonempty : events <> []).
    {
      intros Hevents.
      subst events.
      contradiction.
    }
    destruct (mcp_liveness_event_list_latest Hevents_nonempty)
      as [latest [Hlatest_in Hlatest_max]].
    destruct (Hsource latest Hlatest_in)
      as [latest_sender [Hlatest_sender_filter Hlatest_witness]].
    destruct Hlatest_witness
      as [latest_vote
        [Hlatest_slot [Hlatest_voter
          [Hlatest_valid_sender Hlatest_process]]]].
    assert
      (Hlatest_valid :
        valid_fallback_vote
          (fallback_vote_voter latest_vote) latest_vote = true).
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
        fallback_vote_seen latest_vote
          (mss_fallback_votes
             (get_slot_state
                (fallback_vote_slot latest_vote) st_after)) = true).
    {
      eapply mcp_liveness_honest_net_handler_fallback_vote_seen.
      {
        exact Hhandler.
      }
      {
        apply validator_member_true_iff.
        exact (validators_all (fallback_vote_voter latest_vote)).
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
            fallback_vote_slot vote = s /\
            fallback_vote_voter vote = voter /\
            valid_fallback_vote voter vote = true /\
            fallback_vote_seen vote
              (mss_fallback_votes (get_slot_state s st_after)) = true).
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
        as [ev [Hev_in Hev_witness]].
      destruct Hev_witness
        as [vote [Hvote_slot [Hvote_voter [Hvote_valid Hvote_process]]]].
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
          eapply mcp_stale_fallback_processing_vote_unique.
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
            fallback_vote_seen vote
              (mss_fallback_votes
                 (get_slot_state
                    (fallback_vote_slot vote) st_before)) = true).
        {
          eapply mcp_stale_processing_fallback_seen_in_later_prestate.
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
          (mcp_liveness_timed_step_preserves_fallback_vote_seen
             (net:=net_before) (net':=net_after)
             (ev:=latest) (v:=receiver)
             (fallback_vote_slot vote) vote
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
      (Hthrough :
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
    assert
      (Hvalid_after :
        fallback_votes_valid valid_fallback_vote
          (mss_fallback_votes (get_slot_state s st_after))).
    {
      destruct
        (mcp_liveness_initialized_fallback_votes_valid_state
           (full_tr:=tr) (tr:=pre ++ [latest])
           (net:=net_after) (v:=receiver)
           Hreceiver_honest Hthrough)
        as [st_valid [Hstate_valid Hvalid_state]].
      {
        intros ev Hin.
        rewrite Htr.
        apply in_app_iff in Hin.
        apply in_app_iff.
        destruct Hin as [Hin | Hin].
        {
          left.
          exact Hin.
        }
        {
          right.
          simpl in Hin.
          destruct Hin as [Heq | []].
          subst ev.
          simpl.
          auto.
        }
      }
      {
        exact Htrace.
      }
      assert (Hst_valid_eq : st_valid = st_after).
      {
        assert
          (Hstates :
            @McpHonestState
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert ByzantineData st_valid =
            McpHonestState st_after).
        {
          transitivity (tn_state net_after receiver).
          {
            symmetry.
            exact Hstate_valid.
          }
          {
            exact Hstate_after.
          }
        }
        inversion Hstates.
        reflexivity.
      }
      subst st_valid.
      exact (Hvalid_state s).
    }
    assert
      (Hquorum :
        @mcp_contains_fallback_quorum_for_slot
          Validator Root Sig validators valid_fallback_vote s
          (mss_fallback_votes (get_slot_state s st_after))).
    {
      eapply
        (mcp_liveness_contains_fallback_quorum_from_honest_seen_valid
           validators_nodup valid_fallback_vote
           (mss_fallback_votes (get_slot_state s st_after))).
      {
        exact Hhonest_quorum.
      }
      {
        intros v Hv Hhonest_v.
        destruct (Hseen_all v Hv Hhonest_v)
          as [vote [Hslot_vote [Hvoter_vote [_Hvalid_vote Hseen_vote]]]].
        exists vote.
        repeat split; assumption.
      }
      {
        intros v vote Hv Hhonest_v Hin_vote Hslot_vote Hvoter_vote.
        rewrite <- Hvoter_vote.
        exact (Hvalid_after vote Hin_vote).
      }
    }
    exists latest, latest_vote, pre, post, net_before, net_after,
      st_before, st_after.
    repeat split; try assumption.
    exists original_src, outputs, sent.
    exact Hhandler.
  Qed.

  (**
    An MVBA timer whose pre-state already contains either usable fast evidence
    or all honest fallback votes emits a valid proposal.  This lemma isolates
    the one-shot timer event from the transport argument used to establish
    that pre-state.
  *)
  Lemma mcp_stale_mvba_timer_prestate_proposes_by_time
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
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (ev : McpEventT)
      (pre post : list McpEventT)
      (net_before net_after : McpNetworkT)
      (st_before : McpLocalStateT) (cutoff : nat) :
    mcp_honest_quorum validators node_is_honest ->
    @honest_node Validator node_is_honest v ->
    tr = pre ++ ev :: post ->
    @timed_step_star
      McpTimedParamsT (@timed_init_network McpTimedParamsT)
      net_before pre ->
    @timed_step McpTimedParamsT net_before net_after ev ->
    @timed_step_star McpTimedParamsT net_after net post ->
    tn_state net_before v = McpHonestState st_before ->
    @event_timer McpTimedParamsT v (MTimerMvba s) ev ->
    active_participating s st_before = true ->
    slot_deadline s + 2 * phase_gap <= local_clock v (te_time ev) ->
    (usable_fast_metablock_state
       valid_fast_metablock s (get_slot_state s st_before) \/
     ((forall u,
        In u validators ->
        node_is_honest u = true ->
        exists expected,
          fallback_vote_slot expected = s /\
          fallback_vote_voter expected = u /\
          fallback_vote_seen expected
            (mss_fallback_votes (get_slot_state s st_before)) = true) /\
      fallback_votes_valid valid_fallback_vote
        (mss_fallback_votes (get_slot_state s st_before)))) ->
    mcp_honest_fallback_packets_verify tr ->
    te_time ev <= cutoff ->
    mcp_mvba_valid_proposal_by_time tr cutoff v s.
  Proof using All.
    intros Hhonest_quorum Hhonest Htr Hprefix Hstep Hsuffix Hstate Htimer
      Hactive Hdue Hprestate Htrace Hcutoff.
    destruct
      (mcp_reactive_mvba_timer_step_proposes_from_fast_or_visible_fallback
         (validators:=validators)
         Hhonest_quorum
         fast_metablock_mvba_valid
         fallback_aggregation_complete
         tr (v:=v) s (ev:=ev)
         (net_before_timer:=net_before)
         (net_after_timer:=net_after)
         (st_before:=st_before)
         Hhonest ltac:(rewrite Htr; apply in_app_iff; right; simpl; auto)
         Htimer Hstep Hstate)
      as (slot_state_after_vote & sent_vote
        & slot_state_after_fallback & sent_fallback
        & Hvote_step & Hfallback_step & Hpropose).
    assert
      (Hpackage :
        forall mb,
          mcp_mvba_proposed_by_time tr (te_time ev) v s mb ->
          valid_mvba_input mb = true ->
          metablock_slot mb = s ->
          mcp_mvba_valid_proposal_by_time tr cutoff v s).
    {
      intros mb Hproposed Hvalid Hslot.
      exists mb.
      split.
      {
        destruct Hproposed as [ev_source [Hin_source [Htime Houtput]]].
        exists ev_source.
        repeat split; try assumption.
        lia.
      }
      split; assumption.
    }
    destruct (mss_mvba_invoked slot_state_after_fallback)
      eqn:Hinvoked.
    {
      destruct
        (mcp_liveness_mvba_timer_intermediate_invoked_proposed_by_time
           (tr:=tr) net (v:=v) s (ev_mvba_timer:=ev)
           (pre_timer:=pre) post
           (net_before_timer:=net_before)
           (net_after_timer:=net_after)
           (st_before:=st_before)
           (slot_state_after_vote:=slot_state_after_vote)
           (slot_state_after_fallback:=slot_state_after_fallback)
           (sent_vote:=sent_vote) (sent_fallback:=sent_fallback)
           Hhonest Htr Hprefix Hstep Hstate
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
        (Hpropose Hactive Hdue eq_refl (or_introl Hfast))
        as [mb [Hproposed [Hvalid Hslot]]].
      eapply Hpackage; eauto.
    }
    destruct Hprestate as [Husable | [Hseen_before Hvalid_before]].
    {
      exfalso.
      eapply
        (mcp_liveness_slot_vote_fallback_steps_no_usable_contradicts_pre_usable
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           fast_metablock_mvba_valid
           v (local_clock v (te_time ev)));
        eauto.
    }
    assert
      (Hseen_after :
        forall u,
          In u validators ->
          node_is_honest u = true ->
          exists expected,
            fallback_vote_slot expected = s /\
            fallback_vote_voter expected = u /\
            fallback_vote_seen expected
              (mss_fallback_votes slot_state_after_fallback) = true).
    {
      intros u Hu Hhonest_u.
      destruct (Hseen_before u Hu Hhonest_u)
        as [expected [Hslot_expected [Hvoter_expected Hseen_expected]]].
      exists expected.
      split; [ exact Hslot_expected | ].
      split; [ exact Hvoter_expected | ].
      eapply
        mcp_liveness_slot_fallback_phase_step_preserves_fallback_vote_seen.
      {
        exact Hfallback_step.
      }
      eapply
        mcp_liveness_slot_vote_phase_step_preserves_fallback_vote_seen.
      {
        exact Hvote_step.
      }
      exact Hseen_expected.
    }
    destruct
      (mcp_honest_timer_step_event_runs_honest_handler_with_packet_tags
         (net_before:=net_before) (net_after:=net_after)
         (v:=v) (ev:=ev) (st_before:=st_before)
         (MTimerMvba s) Hhonest Hstep Hstate Htimer)
      as (tagged_outputs & tagged_st_after & tagged_sent
        & tagged_timer_commands & tagged_packets & tagged_next
        & Htagged_kind & Htagged_handler & Htag & _Htagged_state).
    assert
      (Hvalid_after_vote :
        fallback_votes_valid valid_fallback_vote
          (mss_fallback_votes slot_state_after_vote)).
    {
      eapply mcp_liveness_slot_vote_phase_step_preserves_fallback_votes_valid.
      {
        exact Hvote_step.
      }
      {
        exact Hvalid_before.
      }
    }
    assert
      (Hvalid_after_fallback :
        fallback_votes_valid valid_fallback_vote
          (mss_fallback_votes slot_state_after_fallback)).
    {
      assert (Hsent : tagged_sent = sent_vote ++ sent_fallback).
      {
        assert (Hsent_event : tagged_sent = sent_vote ++ sent_fallback).
        {
          unfold honest_timer_handler, slot_phase_timer_step
            in Htagged_handler.
          unfold slot_phase_step in Htagged_handler.
          rewrite Hactive in Htagged_handler.
          replace
            (slot_vote_phase_step
               validators decrypt_share sign_entry
               v (local_clock v (te_time ev)) s
               (get_slot_state s st_before))
          with (slot_state_after_vote, sent_vote)
          in Htagged_handler by (symmetry; exact Hvote_step).
          replace
            (slot_fallback_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               fallback_decoded_root sign_fallback_entry sign_fallback_slot
               v (local_clock v (te_time ev)) s
               slot_state_after_vote)
          with (slot_state_after_fallback, sent_fallback)
          in Htagged_handler by (symmetry; exact Hfallback_step).
          destruct
            (@slot_mvba_phase_step
               Validator Payload Root Chunk MerkleProof Share Sig _
               phase_gap valid_fast_metablock valid_mvba_input
               try_fallback_metablock
               (local_clock v (te_time ev)) s
               slot_state_after_fallback)
            as [slot_state_after_mvba outs_mvba] eqn:Hmvba_step.
          replace
            (@slot_mvba_phase_step
               Validator Payload Root Chunk MerkleProof Share Sig _
               phase_gap valid_fast_metablock valid_mvba_input
               try_fallback_metablock
               (local_clock v (te_time ev)) s
               slot_state_after_fallback)
          with (slot_state_after_mvba, outs_mvba)
          in Htagged_handler by (symmetry; exact Hmvba_step).
          inversion Htagged_handler.
          reflexivity.
        }
        exact Hsent_event.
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
             ev (te_time ev) (tn_next_id net_before)
             (src:=v) tagged_sent
             (tagged:=tagged_packets) (next':=tagged_next)).
        {
          rewrite Htr.
          apply in_app_iff.
          right.
          simpl.
          auto.
        }
        {
          unfold event_sent_packets.
          rewrite Htagged_kind.
          reflexivity.
        }
        {
          exact Hhonest.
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
      (Hpropose Hactive Hdue eq_refl
         (or_intror
            (conj Hno_fast (conj Hseen_after Hvalid_after_fallback))))
      as [mb [Hproposed [Hvalid Hslot]]].
    eapply Hpackage; eauto.
  Qed.

End McpStaleLivenessProofs.
