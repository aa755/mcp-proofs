(**
  Timer-deadline invariants derived from the executable Chorus handlers.

  The generic timed semantics fires a timer only after the local deadline
  stored in its queue entry.  This file proves the protocol-specific remaining
  fact: every timer queued by an honest Chorus node stores at least the
  canonical deadline from [mcp_timer_deadline].  Initial phase timers use that
  deadline exactly; an unresolved MVBA retry is scheduled after the timer that
  caused it.  Consequently, honest timer callbacks are never early relative to
  the protocol schedule, without an additional environment assumption.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpTimerInvariantProofs.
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
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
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
    @McpLocalState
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
    SlotT -> list EntryT -> ProposalVectorT.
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

  Let run_honest_input_timer_commands
      (me : Validator) (inp : McpInputT) (st : McpLocalStateT) :=
    honest_input_timer_commands
      network_delta phase_gap clock_epsilon me inp st.

  Let run_honest_timer
      (now : LocalTime) (me : Validator)
      (tm : McpTimerT) (st : McpLocalStateT) :=
    honest_timer_handler
      (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_mvba_input
      try_fast_commit_certificate try_fallback_metablock
      now me tm st.

  Let canonical_timer_deadline : McpTimerT -> LocalTime :=
    mcp_timer_deadline network_delta phase_gap clock_epsilon.

  Ltac reduce_mcp_timed_handlers :=
    cbn
      [net_handlers input_handlers input_timer_commands startup_handler
       handle_timer local_time environment_local_time
       timed_protocol_params timed_environment_params
       McpTimedParamsT McpTimedProtocolParams McpTimedEnvironmentParams]
      in *.

  Lemma mcp_honest_input_timer_command_deadline
      (me : Validator) (inp : McpInputT) (st : McpLocalStateT)
      (deadline : LocalTime) (tm : McpTimerT) :
    In (ScheduleTimerAt deadline tm)
      (run_honest_input_timer_commands me inp st) ->
    deadline = canonical_timer_deadline tm.
  Proof.
    destruct inp as [proposal | s | s mb cert];
      cbn [run_honest_input_timer_commands
        honest_input_timer_commands].
    {
      contradiction.
    }
    {
      destruct (slot_opened s st || slot_resolved s st);
        cbn [slot_phase_timer_commands].
      {
        contradiction.
      }
      {
        intros [Hcommand | [Hcommand | [Hcommand | [Hcommand | []]]]];
          inversion Hcommand;
          reflexivity.
      }
    }
    {
      contradiction.
    }
  Qed.

  Lemma mcp_honest_timer_command_deadline
      (now : LocalTime) (me : Validator) (fired : McpTimerT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT))
      (deadline : LocalTime) (tm : McpTimerT) :
    run_honest_timer now me fired st =
      (outputs, st', sent, commands) ->
    canonical_timer_deadline fired <= now ->
    In (ScheduleTimerAt deadline tm) commands ->
    canonical_timer_deadline tm <= deadline.
  Proof.
    destruct fired as [s | s | s | s].
    {
      cbn [run_honest_timer honest_timer_handler
        slot_phase_timer_step slot_start_timer_step].
      intros Hhandler _ Hin.
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_slot_start_proposals
           (MvbaCert:=MvbaCert)
           validators network_delta
           proposal_root proposal_chunk proposal_merkle_proof
           sign_proposal_root me now s st
           (mls_pending_proposals st))
        as [remaining sent_proposals] eqn:Hpartition
        in Hhandler.
      inversion Hhandler; subst.
      contradiction.
    }
    {
      cbn [run_honest_timer honest_timer_handler
        slot_phase_timer_step].
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s st)
        as [[outputs0 st0] sent0].
      intros Hhandler _ Hin.
      inversion Hhandler; subst.
      contradiction.
    }
    {
      cbn [run_honest_timer honest_timer_handler
        slot_phase_timer_step].
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s st)
        as [[outputs0 st0] sent0].
      intros Hhandler _ Hin.
      inversion Hhandler; subst.
      contradiction.
    }
    {
      cbn [run_honest_timer honest_timer_handler
        slot_phase_timer_step].
      destruct
        (slot_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           me now s st)
        as [[outputs0 st0] sent0].
      destruct (slot_resolved s st0) eqn:Hresolved.
      {
        intros Hhandler _ Hin.
        inversion Hhandler; subst.
        contradiction.
      }
      {
        intros Hhandler Hbase Hin.
        inversion Hhandler; subst.
        destruct Hin as [Hcommand | []].
        inversion Hcommand; subst.
        unfold retry_interval.
        lia.
      }
    }
  Qed.

  Definition mcp_honest_state_shapes
      (net : McpNetworkT) : Prop :=
    forall v,
      node_is_honest v = true ->
      exists st,
        tn_state net v = McpHonestState st.

  Definition mcp_honest_timer_deadlines
      (net : McpNetworkT) : Prop :=
    forall scheduled,
      In scheduled (tn_timers net) ->
      node_is_honest (st_owner scheduled) = true ->
      canonical_timer_deadline (st_timer scheduled) <=
        st_deadline scheduled.

  Lemma mcp_initial_honest_state_shapes :
    mcp_honest_state_shapes
      (@timed_init_network McpTimedParamsT).
  Proof.
    intros v Hhonest.
    exists initial_mcp_local_state.
    replace
      (tn_state (@timed_init_network McpTimedParamsT) v)
      with
        (@initial_node_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert ByzantineData
           node_is_honest byzantine_init v)
      by reflexivity.
    unfold initial_node_state.
    rewrite Hhonest.
    reflexivity.
  Qed.

  Lemma mcp_initial_honest_timer_deadlines :
    mcp_honest_timer_deadlines
      (@timed_init_network McpTimedParamsT).
  Proof.
    intros scheduled Hin.
    cbn [timed_init_network] in Hin.
    contradiction.
  Qed.

  Lemma mcp_timed_step_preserves_honest_timer_invariants
      (net net' : McpNetworkT) (ev : McpEventT) :
    mcp_honest_state_shapes net ->
    mcp_honest_timer_deadlines net ->
    @timed_step McpTimedParamsT net net' ev ->
    mcp_honest_state_shapes net' /\
    mcp_honest_timer_deadlines net'.
  Proof.
    intros Hstates Hdeadlines Hstep.
    split.
    {
      intros v Hhonest.
      destruct (Hstates v Hhonest) as [st Hstate].
      eapply mcp_timed_step_honest_state_shape_for_node.
      {
        exact Hstep.
      }
      {
        exact Hstate.
      }
    }
    {
      intros scheduled Hin Hhonest.
      destruct
        (@timed_step_timers_post_source
           McpTimedParamsT net net' ev scheduled Hstep Hin)
        as [Hin_old | Hscheduled].
      {
        eapply Hdeadlines; eauto.
      }
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hstarted Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hstarted Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hstarted Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post fired outputs d sent timer_commands
          new_packets next_id'
          Htime Htimers Hstarted Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_mcp_timed_handlers;
        cbn [McpTimedParamsT McpTimedParams McpTimedProtocolParams
          event_schedules_timer event_timer_commands] in Hscheduled.
      {
        assert (Hcommands : timer_commands = []) by reflexivity.
        rewrite Hcommands in Hin.
        autorewrite with timed_network_state in Hin.
        eapply Hdeadlines; eauto.
      }
      {
        autorewrite with timed_network_state in Hin.
        eapply Hdeadlines; eauto.
      }
      {
        destruct Hscheduled as [commands [Hkind Hin_command]].
        destruct Hkind as [Howner Hcommands].
        subst h.
        rewrite <- Hcommands in Hin_command.
        destruct (Hstates (st_owner scheduled) Hhonest)
          as [st Hstate].
        rewrite <- Htimer_commands in Hin_command.
        rewrite Hstate in Hin_command.
        cbn [McpTimedParamsT McpTimedParams McpTimedProtocolParams
          mcp_input_timer_commands] in Hin_command.
        pose proof
          (mcp_honest_input_timer_command_deadline
             (st_owner scheduled) inp st
             (st_deadline scheduled) (st_timer scheduled)
             Hin_command)
          as Heq.
        rewrite Heq.
        apply Nat.le_refl.
      }
      {
        destruct Hscheduled as [commands [Hkind Hin_command]].
        destruct Hkind as [Howner Hcommands].
        subst h.
        rewrite <- Hcommands in Hin_command.
        destruct (Hstates (st_owner scheduled) Hhonest)
          as [st Hstate].
        rewrite Hstate in Hhandler.
        cbn [McpTimedParamsT McpTimedParams McpTimedProtocolParams
          mcp_startup_handler honest_startup_handler] in Hhandler.
        inversion Hhandler; subst.
        contradiction.
      }
      {
        destruct Hscheduled as [commands [Hkind Hin_command]].
        destruct Hkind as [Howner Hcommands].
        rewrite <- Hcommands in Hin_command.
        rewrite <- Howner in Hhonest.
        destruct (Hstates (st_owner fired) Hhonest)
          as [st Hstate].
        change
          (@mcp_timer_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             _ _ _ validators network_delta phase_gap
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries
             valid_fast_metablock valid_mvba_input
             try_fast_commit_certificate try_fallback_metablock
             byzantine_timer_handler
             (local_clock (st_owner fired) event_time)
             (st_owner fired) (st_timer fired)
             (tn_state net0 (st_owner fired)) =
           (outputs, d, sent, timer_commands)) in Hhandler.
        rewrite Hstate in Hhandler.
        cbn [mcp_timer_handler] in Hhandler.
        destruct
          (run_honest_timer
             (local_clock (st_owner fired) event_time)
             (st_owner fired) (st_timer fired) st)
          as [[[outputs' st'] sent'] commands'] eqn:Hhonest_handler.
        unfold run_honest_timer in Hhonest_handler.
        rewrite Hhonest_handler in Hhandler.
        cbn in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        assert
          (Hbase_now :
            canonical_timer_deadline (st_timer fired) <=
              local_clock (st_owner fired) event_time).
        {
          eapply Nat.le_trans.
          {
            eapply Hdeadlines.
            {
              rewrite Htimers.
              apply in_app_iff.
              right.
              simpl.
              left.
              reflexivity.
            }
            {
              exact Hhonest.
            }
          }
          {
            exact Hdeadline.
          }
        }
        eapply
          (mcp_honest_timer_command_deadline
             (st_owner fired) (st_timer fired) st
             (st_deadline scheduled) (st_timer scheduled)).
        {
          exact Hhonest_handler.
        }
        {
          exact Hbase_now.
        }
        {
          exact Hin_command.
        }
      }
      {
        autorewrite with timed_network_state in Hin.
        eapply Hdeadlines; eauto.
      }
      {
        autorewrite with timed_network_state in Hin.
        eapply Hdeadlines; eauto.
      }
    }
  Qed.

  Lemma mcp_timed_step_star_honest_timer_invariants
      (net net' : McpNetworkT) (tr : list McpEventT) :
    @timed_step_star McpTimedParamsT net net' tr ->
    mcp_honest_state_shapes net ->
    mcp_honest_timer_deadlines net ->
    mcp_honest_state_shapes net' /\
    mcp_honest_timer_deadlines net'.
  Proof.
    intros Hexec.
    induction Hexec as
      [net0
      | net0 net1 net2 ev rest Hstep Hrest IH ];
      intros Hstates Hdeadlines.
    {
      split; assumption.
    }
    {
      destruct
        (mcp_timed_step_preserves_honest_timer_invariants
           Hstates Hdeadlines Hstep)
        as [Hstates1 Hdeadlines1].
      exact (IH Hstates1 Hdeadlines1).
    }
  Qed.

  Theorem mcp_initialized_timer_not_early
      (tr : list McpEventT) (net : McpNetworkT)
      (h : Validator) (tm : McpTimerT) (ev : McpEventT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest h = true ->
    In ev tr ->
    @event_timer McpTimedParamsT h tm ev ->
    canonical_timer_deadline tm <= local_clock h (te_time ev).
  Proof.
    intros Hexec Hhonest Hin Htimer.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT)
         net tr ev Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep _Hsuffix]]]]]]].
    destruct
      (mcp_timed_step_star_honest_timer_invariants
         Hprefix mcp_initial_honest_state_shapes
         mcp_initial_honest_timer_deadlines)
      as [_Hstates Hdeadlines].
    destruct Hstep as
      [ net0 event_time pre_packets post_packets p outputs d sent
        new_packets next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h' inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time h' inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time h' outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre_timers post_timers fired outputs d sent
        timer_commands new_packets next_id'
        Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre_packets post_packets p Htime Hpackets
      | net0 event_time Htime ];
      cbn [event_timer] in Htimer;
      try contradiction.
    destruct Htimer as [Howner' Htm'].
    subst h tm.
    eapply Nat.le_trans.
    {
      eapply Hdeadlines.
      {
        rewrite Htimers.
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      {
        exact Hhonest.
      }
    }
    {
      exact Hdeadline.
    }
  Qed.

End McpTimerInvariantProofs.
