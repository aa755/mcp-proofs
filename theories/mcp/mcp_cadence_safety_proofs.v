(**
  Safety facts for the executable Cadence product protocol.

  The public Cadence safety statement is about visible Chorus/MCP log outputs
  surfaced through the composed Cadence node.  This file starts the direct
  composed proof path by proving that each honest Cadence handler preserves
  append-only growth of the embedded Chorus log.  Later trace-level safety
  proofs can use these facts instead of replaying a standalone MCP execution.
*)

From Stdlib Require Import Lia List.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.core_proofs.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_acs_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_trace_observations.
Require Import monad.proofs.consensus.mcp.mcp_cadence_theorem_statements.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpCadenceSafetyProofs.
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
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.
  Let AcsConductorConfigT : Type := @AcsConductorConfig Validator.
  Let CadenceLocalStateT : Type :=
    @CadenceLocalState
      Validator Payload Root Chunk MerkleProof Share Sig.
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let CadenceOutputT : Type :=
    @CadenceOutput Validator Payload Root Sig.
  Let CadenceTimerT : Type := @CadenceTimer Validator.

  Variable validators : list Validator.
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
  Variable conductor_config : AcsConductorConfigT.
  Variable acs_decision_delay : LocalTime.

  Definition cadence_chorus_log_extends
      (st st' : CadenceLocalStateT) : Prop :=
    log_extends (mls_log (cls_chorus st)) (mls_log (cls_chorus st')).

  Definition cadence_chorus_local_state_wf
      (st : CadenceLocalStateT) : Prop :=
    mcp_local_state_wf (cls_chorus st).

  Definition cadence_chorus_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (st : CadenceLocalStateT) : Prop :=
    mcp_local_state_uses_slots slot_ok (cls_chorus st).

  Definition cadence_chorus_local_state_vectors_satisfy
      (P : ProposalVector Validator Payload -> Prop)
      (st : CadenceLocalStateT) : Prop :=
    mcp_local_state_vectors_satisfy P (cls_chorus st).

  Definition cadence_chorus_local_state_log_resolution_wf
      (st : CadenceLocalStateT) : Prop :=
    mcp_local_state_log_resolution_wf (cls_chorus st).

  Definition cadence_completed_slots_source
      (st : CadenceLocalStateT) (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      slot_number_completed
        slot_no (mls_completed_slots (cls_chorus st')) = true ->
      slot_number_completed
        slot_no (mls_completed_slots (cls_chorus st)) = true \/
      In (COutputChorus (MOutputCompleted slot_no)) outputs.

  Definition cadence_completed_slots_preserved
      (st st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      slot_number_completed
        slot_no (mls_completed_slots (cls_chorus st)) = true ->
      slot_number_completed
        slot_no (mls_completed_slots (cls_chorus st')) = true.

  Definition cadence_opened_slots_source
      (st : CadenceLocalStateT) (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      slot_number_opened
        slot_no (mls_open_slots (cls_chorus st')) = true ->
      slot_number_opened
        slot_no (mls_open_slots (cls_chorus st)) = true \/
      exists opened,
        slot_number opened = slot_no /\
        In (COutputChorus (MOutputOpened opened)) outputs.

  Definition cadence_opened_slots_preserved
      (st st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      slot_number_opened
        slot_no (mls_open_slots (cls_chorus st)) = true ->
      slot_number_opened
        slot_no (mls_open_slots (cls_chorus st')) = true.

  Definition cadence_skipped_slots_source
      (st : CadenceLocalStateT) (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      slot_number_skipped
        slot_no (mls_skipped_slots (cls_chorus st')) = true ->
      slot_number_skipped
        slot_no (mls_skipped_slots (cls_chorus st)) = true \/
      exists opened,
        slot_no < slot_number opened /\
        slot_number_opened
          slot_no (mls_open_slots (cls_chorus st)) = false /\
        slot_number_completed
          slot_no (mls_completed_slots (cls_chorus st)) = false /\
        In (COutputChorus (MOutputOpened opened)) outputs.

  Definition cadence_skipped_slots_preserved
      (st st' : CadenceLocalStateT) : Prop :=
    forall slot_no,
      slot_number_skipped
        slot_no (mls_skipped_slots (cls_chorus st)) = true ->
      slot_number_skipped
        slot_no (mls_skipped_slots (cls_chorus st')) = true.

  Definition no_cadence_chorus_outputs
      (outputs : list CadenceOutputT) : Prop :=
    forall out, ~ In (COutputChorus out) outputs.

  Lemma no_cadence_chorus_outputs_app
      (xs ys : list CadenceOutputT) :
    no_cadence_chorus_outputs xs ->
    no_cadence_chorus_outputs ys ->
    no_cadence_chorus_outputs (xs ++ ys).
  Proof.
    intros Hxs Hys out Hin.
    apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    {
      exact (Hxs out Hin).
    }
    {
      exact (Hys out Hin).
    }
  Qed.

  Lemma cadence_route_schedule_open_no_chorus
      (out : @AcsConductorOutput Validator) :
    no_cadence_chorus_outputs
      (fst
         (@cadence_route_schedule_open
            Validator Payload Root Sig out)).
  Proof.
    destruct out; simpl; intros chorus Hin;
      destruct Hin as [Hin | []]; inversion Hin.
  Qed.

  Lemma cadence_route_conductor_schedule_outputs_no_chorus
      (outputs : list (@AcsConductorOutput Validator)) :
    no_cadence_chorus_outputs
      (fst
         (@cadence_route_conductor_schedule_outputs
            Validator Payload Root Sig outputs)).
  Proof.
    induction outputs as [| out rest IH].
    {
      simpl; intros chorus Hin; exact Hin.
    }
    {
      simpl.
      destruct
        (@cadence_route_schedule_open
           Validator Payload Root Sig out)
        as [outs1 timers1] eqn:Hroute.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig rest)
        as [outs2 timers2] eqn:Hrest.
      apply no_cadence_chorus_outputs_app.
      {
        pose proof (cadence_route_schedule_open_no_chorus out) as Hno.
        rewrite Hroute in Hno.
        exact Hno.
      }
      {
        inversion Hrest; subst.
        exact IH.
      }
    }
  Qed.

  Lemma cadence_feed_acs_decisions_no_chorus
      (now : LocalTime)
      (outputs : list (@CadenceAcsOutput Validator))
      (conductor : @AcsConductorState Validator) :
    no_cadence_chorus_outputs
      (fst
         (fst
            (@cadence_feed_acs_decisions
               Validator Payload Root Sig conductor_config
               now outputs conductor))).
  Proof.
    revert conductor.
    induction outputs as [| acs_output rest IH]; intros conductor.
    {
      simpl; intros chorus Hin; exact Hin.
    }
    {
      destruct acs_output as [window pairs].
      simpl.
      destruct
        (@acs_conductor_after_decision
           Validator conductor_config window pairs now conductor)
        as [conductor_outputs conductor'] eqn:Hconductor.
      destruct
        (@cadence_route_conductor_schedule_outputs
           Validator Payload Root Sig conductor_outputs)
        as [scheduled_outputs timer_commands] eqn:Hschedule.
      destruct
        (@cadence_feed_acs_decisions
           Validator Payload Root Sig conductor_config now rest conductor')
        as [[rest_outputs conductor''] rest_timer_commands] eqn:Hrest.
      intros chorus Hin.
      cbn in Hin.
      apply List.in_inv in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin.
      }
      {
        apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        {
          pose proof
            (cadence_route_conductor_schedule_outputs_no_chorus
               conductor_outputs) as Hno_schedule.
          rewrite Hschedule in Hno_schedule.
          exact (Hno_schedule chorus Hin).
        }
        {
          specialize (IH conductor').
          rewrite Hrest in IH.
          exact (IH chorus Hin).
        }
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_no_chorus
      (me : Validator) (now : LocalTime)
      (outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    no_cadence_chorus_outputs
      (@cr_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay
            me now outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH]; intros conductor acs.
    {
      simpl; intros chorus Hin; exact Hin.
    }
    {
      destruct out as [s not_before | window first_slot].
      {
        simpl.
        intros chorus Hin.
        apply List.in_inv in Hin.
        destruct Hin as [Hin | Hin].
        {
          inversion Hin.
        }
        {
          exact (IH conductor acs chorus Hin).
        }
      }
      {
        cbn [cadence_route_conductor_outputs cr_outputs].
        destruct
          (@cadence_acs_handle_input
             Validator _ validators me
             (CAcsInputPropose window first_slot) acs)
          as [[acs_outputs acs'] acs_sent].
      destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig conductor_config
             now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
        intros chorus Hin.
        apply List.in_inv in Hin.
        destruct Hin as [Hin | Hin].
        {
          inversion Hin.
        }
        {
          apply in_app_or in Hin.
          destruct Hin as [Hin | Hin].
          {
            pose proof
              (cadence_feed_acs_decisions_no_chorus
                 now acs_outputs conductor) as Hno_decisions.
            rewrite Hdecisions in Hno_decisions.
            exact (Hno_decisions chorus Hin).
          }
          {
            exact (IH conductor' acs' chorus Hin).
          }
        }
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_no_chorus
      (me : Validator) (now : LocalTime)
      (outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    no_cadence_chorus_outputs
      (@cr_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_feed_chorus_completions
            validators conductor_config acs_decision_delay
            me now outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH]; intros conductor acs.
    {
      simpl; intros chorus Hin; exact Hin.
    }
    {
      destruct out as
        [pv
        | log
        | pv
        | s
        | slot_no
        | s mb];
        simpl;
        try exact (IH conductor acs).
      destruct
        (@acs_conductor_after_completion
           Validator conductor_config slot_no now conductor)
        as [conductor_outputs conductor'] eqn:Hconductor.
      remember
        (@cadence_route_conductor_outputs
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ validators conductor_config
           acs_decision_delay me now conductor_outputs conductor' acs)
        as routed_conductor eqn:Hrouted.
      simpl.
      apply no_cadence_chorus_outputs_app.
      {
        subst routed_conductor.
        apply cadence_route_conductor_outputs_no_chorus.
      }
      {
        exact (IH
          (@cr_conductor
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert routed_conductor)
          (@cr_acs
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert routed_conductor)).
      }
    }
  Qed.

  Lemma cadence_mapped_chorus_output_inv
      (out : McpOutputT) (outputs : list McpOutputT) :
    In (COutputChorus out) (List.map COutputChorus outputs) ->
    In out outputs.
  Proof.
    induction outputs as [| output rest IH].
    {
      simpl; intros Hin; exact Hin.
    }
    {
      simpl.
      intros Hin.
      apply List.in_inv in Hin.
      destruct Hin as [Hin | Hin].
      {
        inversion Hin; subst.
        left; reflexivity.
      }
      {
        right.
        exact (IH Hin).
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_chorus_output_inv
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (out : McpOutputT)
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now mcp_outputs
      chorus conductor acs =
      (cadence_outputs, st', sent, timers) ->
    In (COutputChorus out) cadence_outputs ->
    In out mcp_outputs.
  Proof.
    intros Hfinish Hin.
    unfold cadence_finish_chorus_step in Hfinish.
    destruct
      (cadence_feed_chorus_completions
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timers] eqn:Hrouted.
    inversion Hfinish; subst; clear Hfinish.
    apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    {
      exact (cadence_mapped_chorus_output_inv out mcp_outputs Hin).
    }
    {
      pose proof
        (cadence_feed_chorus_completions_no_chorus
           me now mcp_outputs conductor acs) as Hno.
      rewrite Hrouted in Hno.
      exfalso.
      exact (Hno out Hin).
    }
  Qed.

  Lemma cadence_finish_acs_step_no_chorus
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (out : McpOutputT)
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (cadence_outputs, st', timers) ->
    ~ In (COutputChorus out) cadence_outputs.
  Proof.
    intros Hfinish Hin.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (cadence_feed_acs_decisions conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_timers] eqn:Hdecisions.
    inversion Hfinish; subst; clear Hfinish.
    pose proof
      (cadence_feed_acs_decisions_no_chorus
         now acs_outputs conductor) as Hno.
    rewrite Hdecisions in Hno.
    exact (Hno out Hin).
  Qed.

  Lemma cadence_honest_net_handler_chorus_log_extends
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_chorus_log_extends st st'.
  Proof.
    intros Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      cbn [cadence_honest_net_handler] in Hhandler.
    {
      destruct
      (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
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
      unfold cadence_chorus_log_extends; simpl.
      pose proof
        (@honest_net_handler_log_extends
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st)) as Hextends.
      rewrite Hchorus in Hextends.
      simpl in Hextends.
      exact Hextends.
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
      unfold cadence_chorus_log_extends; simpl.
      apply log_extends_refl.
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_log_extends
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_chorus_log_extends st st'.
  Proof.
    intros Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_log_extends; simpl.
      pose proof
        (@honest_input_handler_log_extends
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st)) as Hextends.
      rewrite Hchorus in Hextends.
      simpl in Hextends.
      exact Hextends.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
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
      unfold cadence_chorus_log_extends; simpl.
      pose proof
        (@honest_input_handler_log_extends
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st)) as Hextends.
      rewrite Hchorus in Hextends.
      simpl in Hextends.
      exact Hextends.
    }
  Qed.

  Lemma cadence_honest_startup_handler_chorus_log_extends
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_chorus_log_extends st st'.
  Proof.
    intros Hhandler.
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
    unfold cadence_chorus_log_extends; simpl.
    apply log_extends_refl.
  Qed.

  Lemma cadence_honest_timer_handler_chorus_log_extends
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
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input valid_mvba_certificate
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_chorus_log_extends st st'.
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
      unfold cadence_chorus_log_extends; simpl.
      pose proof
        (@honest_timer_handler_preserves_log
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st)) as Hpreserves.
      rewrite Hchorus in Hpreserves.
      simpl in Hpreserves.
      rewrite Hpreserves.
      apply log_extends_refl.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputOpenSlot s) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      remember
        (@honest_input_timer_commands
           Validator Payload Root Chunk MerkleProof Share Sig MvbaCert _
           network_delta phase_gap clock_epsilon
           me (MInputOpenSlot s) (cls_chorus st))
        as mcp_timer_commands.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_log_extends; simpl.
      pose proof
        (@honest_input_handler_log_extends
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate
           me (MInputOpenSlot s) (cls_chorus st)) as Hextends.
      rewrite Hchorus in Hextends.
      simpl in Hextends.
      exact Hextends.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_log_extends; simpl.
      apply log_extends_refl.
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_local_state_wf
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries,
      proposal_vector_wf (recover_proposals s entries)) ->
    cadence_chorus_local_state_wf st ->
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_chorus_local_state_wf st'.
  Proof.
    intros Hrecover Hwf Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      cbn [cadence_honest_net_handler] in Hhandler.
    {
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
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
      unfold cadence_chorus_local_state_wf in *; simpl.
      pose proof
        (@honest_net_handler_local_state_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st) Hrecover Hwf) as Hwf'.
      rewrite Hchorus in Hwf'.
      simpl in Hwf'.
      exact Hwf'.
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
      exact Hwf.
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_local_state_wf
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries,
      proposal_vector_wf (recover_proposals s entries)) ->
    cadence_chorus_local_state_wf st ->
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_chorus_local_state_wf st'.
  Proof.
    intros Hrecover Hwf Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_wf in *; simpl.
      pose proof
        (@honest_input_handler_local_state_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st) Hrecover Hwf) as Hwf'.
      rewrite Hchorus in Hwf'.
      simpl in Hwf'.
      exact Hwf'.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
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
      unfold cadence_chorus_local_state_wf in *; simpl.
      pose proof
        (@honest_input_handler_local_state_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st) Hrecover Hwf) as Hwf'.
      rewrite Hchorus in Hwf'.
      simpl in Hwf'.
      exact Hwf'.
    }
  Qed.

  Lemma cadence_honest_startup_handler_chorus_local_state_wf
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_chorus_local_state_wf st ->
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_chorus_local_state_wf st'.
  Proof.
    intros Hwf Hhandler.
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
    exact Hwf.
  Qed.

  Lemma cadence_honest_timer_handler_chorus_local_state_wf
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    (forall s entries,
      proposal_vector_wf (recover_proposals s entries)) ->
    cadence_chorus_local_state_wf st ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input valid_mvba_certificate
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_chorus_local_state_wf st'.
  Proof.
    intros Hrecover Hwf Hhandler.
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
      unfold cadence_chorus_local_state_wf in *; simpl.
      pose proof
        (@honest_timer_handler_local_state_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st) Hwf) as Hwf'.
      rewrite Hchorus in Hwf'.
      simpl in Hwf'.
      exact Hwf'.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputOpenSlot s) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      remember
        (@honest_input_timer_commands
           Validator Payload Root Chunk MerkleProof Share Sig MvbaCert _
           network_delta phase_gap clock_epsilon
           me (MInputOpenSlot s) (cls_chorus st))
        as mcp_timer_commands.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_wf in *; simpl.
      pose proof
        (@honest_input_handler_local_state_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputOpenSlot s)
           (cls_chorus st) Hrecover Hwf) as Hwf'.
      rewrite Hchorus in Hwf'.
      simpl in Hwf'.
      exact Hwf'.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hwf.
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    (forall s entries cert,
      valid_fast_commit_certificate s entries cert = true ->
      slot_ok s) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      slot_ok (metablock_slot mb)) ->
    cadence_chorus_local_state_uses_slots slot_ok st ->
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_chorus_local_state_uses_slots slot_ok st'.
  Proof.
    intros Hrecover_slot Hfast_slot Hmvba_slot Huses Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      cbn [cadence_honest_net_handler] in Hhandler.
    {
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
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
      unfold cadence_chorus_local_state_uses_slots in *; simpl.
      pose proof
        (@honest_net_handler_local_state_uses_slots
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           slot_ok now me src chorus_msg (cls_chorus st)
           Hrecover_slot Hfast_slot Hmvba_slot Huses) as Huses'.
      rewrite Hchorus in Huses'.
      simpl in Huses'.
      exact Huses'.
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
      exact Huses.
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      slot_ok (metablock_slot mb)) ->
    cadence_chorus_local_state_uses_slots slot_ok st ->
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_chorus_local_state_uses_slots slot_ok st'.
  Proof.
    intros Hrecover_slot Hmvba_slot Huses Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_uses_slots in *; simpl.
      pose proof
        (@honest_input_handler_local_state_uses_slots
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate slot_ok me (MInputProposal proposal)
           (cls_chorus st) Hrecover_slot Hmvba_slot Huses)
        as Huses'.
      rewrite Hchorus in Huses'.
      simpl in Huses'.
      exact Huses'.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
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
      unfold cadence_chorus_local_state_uses_slots in *; simpl.
      pose proof
        (@honest_input_handler_local_state_uses_slots
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate slot_ok me (MInputMvbaDecision s mb cert)
           (cls_chorus st) Hrecover_slot Hmvba_slot Huses)
        as Huses'.
      rewrite Hchorus in Huses'.
      simpl in Huses'.
      exact Huses'.
    }
  Qed.

  Lemma cadence_honest_startup_handler_chorus_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_chorus_local_state_uses_slots slot_ok st ->
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_chorus_local_state_uses_slots slot_ok st'.
  Proof.
    intros Huses Hhandler.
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
    exact Huses.
  Qed.

  Lemma cadence_honest_timer_handler_chorus_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      slot_ok (metablock_slot mb)) ->
    cadence_chorus_local_state_uses_slots slot_ok st ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input valid_mvba_certificate
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_chorus_local_state_uses_slots slot_ok st'.
  Proof.
    intros Hrecover_slot Hmvba_slot Huses Hhandler.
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
      unfold cadence_chorus_local_state_uses_slots in *; simpl.
      pose proof
        (@honest_timer_handler_local_state_uses_slots
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           slot_ok me now chorus_timer (cls_chorus st) Huses)
        as Huses'.
      rewrite Hchorus in Huses'.
      simpl in Huses'.
      exact Huses'.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputOpenSlot s) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      remember
        (@honest_input_timer_commands
           Validator Payload Root Chunk MerkleProof Share Sig MvbaCert _
           network_delta phase_gap clock_epsilon
           me (MInputOpenSlot s) (cls_chorus st))
        as mcp_timer_commands.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_uses_slots in *; simpl.
      pose proof
        (@honest_input_handler_local_state_uses_slots
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate slot_ok me (MInputOpenSlot s)
           (cls_chorus st) Hrecover_slot Hmvba_slot Huses)
        as Huses'.
      rewrite Hchorus in Huses'.
      simpl in Huses'.
      exact Huses'.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Huses.
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_local_state_vectors_satisfy
      (P : ProposalVector Validator Payload -> Prop)
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries cert,
      valid_fast_commit_certificate s entries cert = true ->
      P (recover_proposals s entries)) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      P (recover_proposals (metablock_slot mb) (metablock_entries mb))) ->
    cadence_chorus_local_state_vectors_satisfy P st ->
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_chorus_local_state_vectors_satisfy P st'.
  Proof.
    intros Hfast_vector Hmvba_vector Hsatisfy Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      cbn [cadence_honest_net_handler] in Hhandler.
    {
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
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
      unfold cadence_chorus_local_state_vectors_satisfy in *; simpl.
      pose proof
        (@honest_net_handler_vectors_satisfy
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           P now me src chorus_msg (cls_chorus st)
           Hfast_vector Hmvba_vector Hsatisfy) as Hsatisfy'.
      rewrite Hchorus in Hsatisfy'.
      simpl in Hsatisfy'.
      exact Hsatisfy'.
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
      exact Hsatisfy.
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_local_state_vectors_satisfy
      (P : ProposalVector Validator Payload -> Prop)
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      P (recover_proposals (metablock_slot mb) (metablock_entries mb))) ->
    cadence_chorus_local_state_vectors_satisfy P st ->
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_chorus_local_state_vectors_satisfy P st'.
  Proof.
    intros Hmvba_vector Hsatisfy Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_vectors_satisfy in *; simpl.
      pose proof
        (@honest_input_handler_vectors_satisfy
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate P me (MInputProposal proposal)
           (cls_chorus st) Hmvba_vector Hsatisfy) as Hsatisfy'.
      rewrite Hchorus in Hsatisfy'.
      simpl in Hsatisfy'.
      exact Hsatisfy'.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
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
      unfold cadence_chorus_local_state_vectors_satisfy in *; simpl.
      pose proof
        (@honest_input_handler_vectors_satisfy
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate P me (MInputMvbaDecision s mb cert)
           (cls_chorus st) Hmvba_vector Hsatisfy) as Hsatisfy'.
      rewrite Hchorus in Hsatisfy'.
      simpl in Hsatisfy'.
      exact Hsatisfy'.
    }
  Qed.

  Lemma cadence_honest_startup_handler_chorus_local_state_vectors_satisfy
      (P : ProposalVector Validator Payload -> Prop)
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_chorus_local_state_vectors_satisfy P st ->
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_chorus_local_state_vectors_satisfy P st'.
  Proof.
    intros Hsatisfy Hhandler.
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
    exact Hsatisfy.
  Qed.

  Lemma cadence_honest_timer_handler_chorus_local_state_vectors_satisfy
      (P : ProposalVector Validator Payload -> Prop)
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      P (recover_proposals (metablock_slot mb) (metablock_entries mb))) ->
    cadence_chorus_local_state_vectors_satisfy P st ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input valid_mvba_certificate
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_chorus_local_state_vectors_satisfy P st'.
  Proof.
    intros Hmvba_vector Hsatisfy Hhandler.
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
      unfold cadence_chorus_local_state_vectors_satisfy in *; simpl.
      pose proof
        (@honest_timer_handler_vectors_satisfy
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           P me now chorus_timer (cls_chorus st) Hsatisfy) as Hsatisfy'.
      rewrite Hchorus in Hsatisfy'.
      simpl in Hsatisfy'.
      exact Hsatisfy'.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputOpenSlot s) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      remember
        (@honest_input_timer_commands
           Validator Payload Root Chunk MerkleProof Share Sig MvbaCert _
           network_delta phase_gap clock_epsilon
           me (MInputOpenSlot s) (cls_chorus st))
        as mcp_timer_commands.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_vectors_satisfy in *; simpl.
      pose proof
        (@honest_input_handler_vectors_satisfy
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate P me (MInputOpenSlot s)
           (cls_chorus st) Hmvba_vector Hsatisfy) as Hsatisfy'.
      rewrite Hchorus in Hsatisfy'.
      simpl in Hsatisfy'.
      exact Hsatisfy'.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hsatisfy.
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_log_resolution_wf
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    cadence_chorus_local_state_log_resolution_wf st ->
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_chorus_local_state_log_resolution_wf st'.
  Proof.
    intros Hrecover_slot Hresolution Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      cbn [cadence_honest_net_handler] in Hhandler.
    {
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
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
      unfold cadence_chorus_local_state_log_resolution_wf in *; simpl.
      pose proof
        (@honest_net_handler_log_resolution_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st)
           Hrecover_slot Hresolution) as Hresolution'.
      rewrite Hchorus in Hresolution'.
      simpl in Hresolution'.
      exact Hresolution'.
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
      exact Hresolution.
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_log_resolution_wf
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    cadence_chorus_local_state_log_resolution_wf st ->
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_chorus_local_state_log_resolution_wf st'.
  Proof.
    intros Hrecover_slot Hresolution Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_log_resolution_wf in *; simpl.
      pose proof
        (@honest_input_handler_log_resolution_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st) Hrecover_slot Hresolution)
        as Hresolution'.
      rewrite Hchorus in Hresolution'.
      simpl in Hresolution'.
      exact Hresolution'.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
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
      unfold cadence_chorus_local_state_log_resolution_wf in *; simpl.
      pose proof
        (@honest_input_handler_log_resolution_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st) Hrecover_slot Hresolution)
        as Hresolution'.
      rewrite Hchorus in Hresolution'.
      simpl in Hresolution'.
      exact Hresolution'.
    }
  Qed.

  Lemma cadence_honest_startup_handler_chorus_log_resolution_wf
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_chorus_local_state_log_resolution_wf st ->
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_chorus_local_state_log_resolution_wf st'.
  Proof.
    intros Hresolution Hhandler.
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
    exact Hresolution.
  Qed.

  Lemma cadence_honest_timer_handler_chorus_log_resolution_wf
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    cadence_chorus_local_state_log_resolution_wf st ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input valid_mvba_certificate
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_chorus_local_state_log_resolution_wf st'.
  Proof.
    intros Hrecover_slot Hresolution Hhandler.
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
      unfold cadence_chorus_local_state_log_resolution_wf in *; simpl.
      pose proof
        (@honest_timer_handler_log_resolution_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st) Hresolution)
        as Hresolution'.
      rewrite Hchorus in Hresolution'.
      simpl in Hresolution'.
      exact Hresolution'.
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputOpenSlot s) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      remember
        (@honest_input_timer_commands
           Validator Payload Root Chunk MerkleProof Share Sig MvbaCert _
           network_delta phase_gap clock_epsilon
           me (MInputOpenSlot s) (cls_chorus st))
        as mcp_timer_commands.
      unfold cadence_finish_chorus_step in Hhandler.
      destruct
        (cadence_feed_chorus_completions
           validators conductor_config acs_decision_delay me now
           mcp_outputs (cls_conductor st) (cls_acs st))
        as [routed_outputs routed_conductor routed_acs
            routed_sent routed_timers].
      inversion Hhandler; subst; clear Hhandler.
      unfold cadence_chorus_local_state_log_resolution_wf in *; simpl.
      pose proof
        (@honest_input_handler_log_resolution_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputOpenSlot s)
           (cls_chorus st) Hrecover_slot Hresolution)
        as Hresolution'.
      rewrite Hchorus in Hresolution'.
      simpl in Hresolution'.
      exact Hresolution'.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hresolution.
    }
  Qed.

  Lemma cadence_honest_net_handler_completed_slots_source
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_completed_slots_source st outputs st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
    destruct msg as [chorus_msg | acs_msg];
      cbn [cadence_honest_net_handler] in Hhandler.
    {
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof Hfinish as Hfinish_copy.
      inversion Hfinish; subst; clear Hfinish.
      simpl in Hcompleted.
      pose proof
        (@honest_net_handler_completed_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as Hsource.
      rewrite Hchorus in Hsource.
      simpl in Hsource.
      unfold completed_slots_source in Hsource.
      destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        eapply cadence_finish_chorus_step_preserves_mcp_output.
        {
          exact Hout.
        }
        {
          exact Hfinish_copy.
        }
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
      left.
      exact Hcompleted.
    }
  Qed.

  Lemma cadence_honest_net_handler_completed_slots_preserved
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_completed_slots_preserved st st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
    destruct msg as [chorus_msg | acs_msg];
      cbn [cadence_honest_net_handler] in Hhandler.
    {
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      pose proof
        (@honest_net_handler_completed_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries valid_chunk_message valid_vote_message
           valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      exact (Hpreserved slot_no Hcompleted).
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
      exact Hcompleted.
    }
  Qed.

  Lemma cadence_honest_input_handler_completed_slots_source
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_completed_slots_source st outputs st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hcompleted.
      pose proof
        (@honest_input_handler_completed_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st) chorus' mcp_outputs mcp_sent
           Hchorus) as Hsource.
      unfold completed_slots_source in Hsource.
      destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        apply in_map.
        exact Hout.
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof Hfinish as Hfinish_copy.
      inversion Hfinish; subst; clear Hfinish.
      simpl in Hcompleted.
      pose proof
        (@honest_input_handler_completed_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st) chorus' mcp_outputs mcp_sent
           Hchorus) as Hsource.
      unfold completed_slots_source in Hsource.
      destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        eapply cadence_finish_chorus_step_preserves_mcp_output.
        {
          exact Hout.
        }
        {
          exact Hfinish_copy.
        }
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_completed_slots_preserved
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_completed_slots_preserved st st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      pose proof
        (@honest_input_handler_completed_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st)) as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      exact (Hpreserved slot_no Hcompleted).
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      pose proof
        (@honest_input_handler_completed_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st)) as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      exact (Hpreserved slot_no Hcompleted).
    }
  Qed.

  Lemma cadence_honest_startup_handler_completed_slots_source
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_completed_slots_source st outputs st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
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
    left.
    exact Hcompleted.
  Qed.

  Lemma cadence_honest_startup_handler_completed_slots_preserved
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_completed_slots_preserved st st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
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
    exact Hcompleted.
  Qed.

  Lemma cadence_honest_timer_handler_completed_slots_source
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
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input valid_mvba_certificate
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_completed_slots_source st outputs st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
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
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof Hfinish as Hfinish_copy.
      inversion Hfinish; subst; clear Hfinish.
      simpl in Hcompleted.
      pose proof
        (@honest_timer_handler_completed_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st)) as Hsource.
      rewrite Hchorus in Hsource.
      simpl in Hsource.
      unfold completed_slots_source in Hsource.
      destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        eapply cadence_finish_chorus_step_preserves_mcp_output.
        {
          exact Hout.
        }
        {
          exact Hfinish_copy.
        }
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputOpenSlot s) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      remember
        (@honest_input_timer_commands
           Validator Payload Root Chunk MerkleProof Share Sig MvbaCert _
           network_delta phase_gap clock_epsilon
           me (MInputOpenSlot s) (cls_chorus st))
        as mcp_timer_commands.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof Hfinish as Hfinish_copy.
      inversion Hfinish; subst; clear Hfinish.
      simpl in Hcompleted.
      pose proof
        (@honest_input_handler_completed_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputOpenSlot s)
           (cls_chorus st) chorus' mcp_outputs mcp_sent
           Hchorus) as Hsource.
      unfold completed_slots_source in Hsource.
      destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        eapply cadence_finish_chorus_step_preserves_mcp_output.
        {
          exact Hout.
        }
        {
          exact Hfinish_copy.
        }
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      left.
      exact Hcompleted.
    }
  Qed.

  Lemma cadence_honest_timer_handler_completed_slots_preserved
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
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input valid_mvba_certificate
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_completed_slots_preserved st st'.
  Proof.
    intros Hhandler slot_no Hcompleted.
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
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      pose proof
        (@honest_timer_handler_completed_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now chorus_timer (cls_chorus st)) as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      exact (Hpreserved slot_no Hcompleted).
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputOpenSlot s) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      remember
        (@honest_input_timer_commands
           Validator Payload Root Chunk MerkleProof Share Sig MvbaCert _
           network_delta phase_gap clock_epsilon
           me (MInputOpenSlot s) (cls_chorus st))
        as mcp_timer_commands.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      pose proof
        (@honest_input_handler_completed_slots_preserved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate me (MInputOpenSlot s)
           (cls_chorus st)) as Hpreserved.
      rewrite Hchorus in Hpreserved.
      simpl in Hpreserved.
      exact (Hpreserved slot_no Hcompleted).
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      exact Hcompleted.
    }
  Qed.

  Lemma cadence_honest_net_handler_chorus_log_output_matches_state
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (log : @McpLog Validator Payload) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (COutputChorus (MOutputLog log)) outputs ->
    log = mls_log (cls_chorus st').
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg];
      cbn [cadence_honest_net_handler] in Hhandler.
    {
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputLog log) Hfinish Hin) as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply honest_net_handler_log_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hmcp_out.
      }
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
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_chorus_log_output_matches_state
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (log : @McpLog Validator Payload) :
    cadence_honest_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    In (COutputChorus (MOutputLog log)) outputs ->
    log = mls_log (cls_chorus st').
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      simpl.
      apply cadence_mapped_chorus_output_inv in Hin.
      eapply honest_input_handler_log_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputLog log) Hfinish Hin) as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply honest_input_handler_log_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hmcp_out.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_chorus_log_output_matches_state
      (now : LocalTime) (me : Validator)
      (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (log : @McpLog Validator Payload) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input valid_mvba_certificate
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputLog log)) outputs ->
    log = mls_log (cls_chorus st').
  Proof.
    intros Hhandler Hin.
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
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputLog log) Hfinish Hin) as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      assert
        (Hmcp_handler :
          mcp_timer_handler
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock
            valid_mvba_input try_fallback_metablock
            (fun (_ : Validator) (_ : McpTimerT)
                 (d : CadenceByzantineData) =>
               ([], d, [], []))
            now me chorus_timer (McpHonestState (cls_chorus st)) =
          (mcp_outputs, McpHonestState chorus', mcp_sent,
           mcp_timer_commands)).
      {
        unfold mcp_timer_handler.
        rewrite Hchorus.
        reflexivity.
      }
      pose proof
        (@mcp_timer_handler_honest_no_log_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           (fun (_ : Validator) (_ : McpTimerT)
                (d : CadenceByzantineData) =>
             ([], d, [], []))
           now me chorus_timer (cls_chorus st) chorus'
           mcp_outputs mcp_sent mcp_timer_commands log Hmcp_handler)
        as Hno_log.
      exfalso.
      exact (Hno_log Hmcp_out).
    }
    {
      destruct
        (@honest_input_handler
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals
           valid_mvba_input valid_mvba_certificate
           me (MInputOpenSlot s) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      remember
        (@honest_input_timer_commands
           Validator Payload Root Chunk MerkleProof Share Sig MvbaCert _
           network_delta phase_gap clock_epsilon
           me (MInputOpenSlot s) (cls_chorus st))
        as mcp_timer_commands.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputLog log) Hfinish Hin) as Hmcp_out.
      inversion Hfinish; subst; clear Hfinish.
      simpl.
      eapply honest_input_handler_log_output_matches_state.
      {
        exact Hchorus.
      }
      {
        exact Hmcp_out.
      }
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
      inversion Hhandler; subst; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      {
        exact Hfinish.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_startup_handler_no_chorus_output
      (me : Validator)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (out : McpOutputT) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    ~ In (COutputChorus out) outputs.
  Proof.
    intros Hhandler Hin.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct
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
         (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands] eqn:Hrouted.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (cadence_route_conductor_outputs_no_chorus
         me 0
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
         (cls_acs st)) as Hno.
    rewrite Hrouted in Hno.
    rewrite Hrouted in Hin.
    exact (Hno out Hin).
  Qed.

  Section TimedCadenceSafetyProofs.
    Hypothesis validators_all : forall v : Validator, In v validators.
    Hypothesis validators_nodup : List.NoDup validators.

    Variable node_is_honest : Validator -> bool.
    Variable cadence_byzantine_init :
      Validator -> CadenceByzantineData.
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

    Ltac reduce_cadence_timed_handlers :=
      cbn
        [net_handlers input_handlers input_timer_commands startup_handler
         handle_timer local_time environment_local_time
         timed_protocol_params timed_environment_params
         CadenceTimedParamsT CadenceTimedProtocolParams
         CadenceTimedEnvironmentParams]
        in *.

    Lemma cadence_timed_step_honest_chorus_property_for_node
        (P : CadenceLocalStateT -> Prop)
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall (now : LocalTime) (me src : Validator)
          (msg : CadenceMessageT)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT)),
        P st0 ->
        cadence_honest_net_handler
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
          sign_entry sign_fallback_entry sign_fallback_slot
          sign_commit_entries
          valid_chunk_message valid_vote_message valid_fast_metablock
          valid_commit_vote valid_fast_commit_certificate
          valid_fallback_vote valid_mvba_input valid_mvba_certificate
          try_fast_metablock try_fast_commit_certificate
          try_fallback_metablock
          conductor_config acs_decision_delay
          now me src msg st0 = (outputs, st1, sent) ->
        P st1) ->
      (forall (me : Validator)
          (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT)),
        P st0 ->
        cadence_honest_input_handler
          validators recover_proposals valid_mvba_input
          valid_mvba_certificate conductor_config acs_decision_delay
          me inp st0 = (outputs, st1, sent) ->
        P st1) ->
      (forall (me : Validator)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT))
          (timer_commands : list (timer_command CadenceTimerT)),
        P st0 ->
        cadence_honest_startup_handler
          validators conductor_config acs_decision_delay me st0 =
          (outputs, st1, sent, timer_commands) ->
        P st1) ->
      (forall (now : LocalTime) (me : Validator)
          (tm : CadenceTimerT)
          (st0 st1 : CadenceLocalStateT)
          (outputs : list CadenceOutputT)
          (sent : list (Validator * CadenceMessageT))
          (timer_commands : list (timer_command CadenceTimerT)),
        P st0 ->
        cadence_honest_timer_handler
          validators network_delta phase_gap clock_epsilon
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
          sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
          valid_fast_metablock
          valid_mvba_input valid_mvba_certificate
          try_fallback_metablock
          conductor_config acs_decision_delay
          now me tm st0 = (outputs, st1, sent, timer_commands) ->
        P st1) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      P st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        P st'.
    Proof.
      intros Hnet Hinput Hstartup Htimer Hstep Hstate HP.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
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
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input valid_mvba_certificate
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
            eapply Hnet.
            {
              exact HP.
            }
            {
              exact Hhonest.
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
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply Hinput.
            {
              exact HP.
            }
            {
              exact Hhonest.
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
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            reflexivity.
          }
          {
            eapply Hinput.
            {
              exact HP.
            }
            {
              exact Hhonest.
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
            (@cadence_honest_startup_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay h st)
            as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
          pose proof
            (Hstartup
               h st st_h outs_h sent_h timer_commands_h HP Hhonest)
            as HP'.
          inversion Hhandler; subst; clear Hhandler.
          exists st_h.
          split.
          {
            cbn in Hhonest.
            inversion Hhonest; subst; clear Hhonest.
            reflexivity.
          }
          {
            exact HP'.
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
               sign_fallback_slot
               valid_fast_metablock valid_mvba_input valid_mvba_certificate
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
            eapply Htimer.
            {
              exact HP.
            }
            {
              exact Hhonest.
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

    Lemma cadence_timed_step_honest_chorus_local_state_wf_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries,
        proposal_vector_wf (recover_proposals s entries)) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_wf st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_wf st'.
    Proof.
      intros Hrecover Hstep Hstate Hwf.
      eapply cadence_timed_step_honest_chorus_property_for_node;
        eauto.
      {
        intros now me src msg st0 st1 outputs sent Hwf0 Hhandler.
        eapply cadence_honest_net_handler_chorus_local_state_wf;
          eauto.
      }
      {
        intros me inp st0 st1 outputs sent Hwf0 Hhandler.
        eapply cadence_honest_input_handler_chorus_local_state_wf;
          eauto.
      }
      {
        intros me st0 st1 outputs sent timer_commands Hwf0 Hhandler.
        eapply cadence_honest_startup_handler_chorus_local_state_wf;
          eauto.
      }
      {
        intros now me tm st0 st1 outputs sent timer_commands Hwf0 Hhandler.
        eapply cadence_honest_timer_handler_chorus_local_state_wf;
          eauto.
      }
    Qed.

    Lemma cadence_timed_step_star_honest_chorus_local_state_wf_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries,
        proposal_vector_wf (recover_proposals s entries)) ->
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_wf st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_wf st'.
    Proof.
      intros Hrecover Hstar.
      revert st.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 Hstate Hwf.
      {
        exists st0.
        split; assumption.
      }
      {
        destruct
          (cadence_timed_step_honest_chorus_local_state_wf_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) v Hrecover Hstep Hstate Hwf)
          as [st2 [Hstate2 Hwf2]].
        eapply IH; eauto.
      }
    Qed.

    Lemma cadence_timed_step_honest_chorus_local_state_uses_slots_for_node
        (slot_ok : SlotT -> Prop)
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        slot_ok s) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        slot_ok (metablock_slot mb)) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_uses_slots slot_ok st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_uses_slots slot_ok st'.
    Proof.
      intros Hrecover_slot Hfast_slot Hmvba_slot Hstep Hstate Huses.
      eapply cadence_timed_step_honest_chorus_property_for_node;
        eauto.
      {
        intros now me src msg st0 st1 outputs sent Huses0 Hhandler.
        eapply cadence_honest_net_handler_chorus_local_state_uses_slots;
          eauto.
      }
      {
        intros me inp st0 st1 outputs sent Huses0 Hhandler.
        eapply cadence_honest_input_handler_chorus_local_state_uses_slots;
          eauto.
      }
      {
        intros me st0 st1 outputs sent timer_commands Huses0 Hhandler.
        eapply cadence_honest_startup_handler_chorus_local_state_uses_slots;
          eauto.
      }
      {
        intros now me tm st0 st1 outputs sent timer_commands Huses0 Hhandler.
        eapply cadence_honest_timer_handler_chorus_local_state_uses_slots;
          eauto.
      }
    Qed.

    Lemma cadence_timed_step_star_honest_chorus_local_state_uses_slots_for_node
        (slot_ok : SlotT -> Prop)
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        slot_ok s) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        slot_ok (metablock_slot mb)) ->
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_uses_slots slot_ok st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_uses_slots slot_ok st'.
    Proof.
      intros Hrecover_slot Hfast_slot Hmvba_slot Hstar.
      revert st.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 Hstate Huses.
      {
        exists st0.
        split; assumption.
      }
      {
        destruct
          (cadence_timed_step_honest_chorus_local_state_uses_slots_for_node
             (slot_ok:=slot_ok)
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) v Hrecover_slot Hfast_slot Hmvba_slot
             Hstep Hstate Huses)
          as [st2 [Hstate2 Huses2]].
        eapply IH; eauto.
      }
    Qed.

    Lemma cadence_timed_step_honest_chorus_local_state_vectors_satisfy_for_node
        (P : ProposalVector Validator Payload -> Prop)
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        P (recover_proposals s entries)) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        P (recover_proposals (metablock_slot mb) (metablock_entries mb))) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_vectors_satisfy P st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_vectors_satisfy P st'.
    Proof.
      intros Hfast_vector Hmvba_vector Hstep Hstate Hsatisfy.
      eapply cadence_timed_step_honest_chorus_property_for_node;
        eauto.
      {
        intros now me src msg st0 st1 outputs sent Hsatisfy0 Hhandler.
        eapply cadence_honest_net_handler_chorus_local_state_vectors_satisfy;
          eauto.
      }
      {
        intros me inp st0 st1 outputs sent Hsatisfy0 Hhandler.
        eapply cadence_honest_input_handler_chorus_local_state_vectors_satisfy;
          eauto.
      }
      {
        intros me st0 st1 outputs sent timer_commands Hsatisfy0 Hhandler.
        eapply cadence_honest_startup_handler_chorus_local_state_vectors_satisfy;
          eauto.
      }
      {
        intros now me tm st0 st1 outputs sent timer_commands
          Hsatisfy0 Hhandler.
        eapply cadence_honest_timer_handler_chorus_local_state_vectors_satisfy;
          eauto.
      }
    Qed.

    Lemma cadence_timed_step_star_honest_chorus_local_state_vectors_satisfy_for_node
        (P : ProposalVector Validator Payload -> Prop)
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        P (recover_proposals s entries)) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        P (recover_proposals (metablock_slot mb) (metablock_entries mb))) ->
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_vectors_satisfy P st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_vectors_satisfy P st'.
    Proof.
      intros Hfast_vector Hmvba_vector Hstar.
      revert st.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 Hstate Hsatisfy.
      {
        exists st0.
        split; assumption.
      }
      {
        destruct
          (cadence_timed_step_honest_chorus_local_state_vectors_satisfy_for_node
             (P:=P)
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) v Hfast_vector Hmvba_vector
             Hstep Hstate Hsatisfy)
          as [st2 [Hstate2 Hsatisfy2]].
        eapply IH; eauto.
    }
    Qed.

    Lemma cadence_timed_step_honest_chorus_log_resolution_wf_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_log_resolution_wf st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_log_resolution_wf st'.
    Proof.
      intros Hrecover_slot Hstep Hstate Hresolution.
      eapply cadence_timed_step_honest_chorus_property_for_node;
        eauto.
      {
        intros now me src msg st0 st1 outputs sent
          Hresolution0 Hhandler.
        eapply cadence_honest_net_handler_chorus_log_resolution_wf;
          eauto.
      }
      {
        intros me inp st0 st1 outputs sent Hresolution0 Hhandler.
        eapply cadence_honest_input_handler_chorus_log_resolution_wf;
          eauto.
      }
      {
        intros me st0 st1 outputs sent timer_commands
          Hresolution0 Hhandler.
        eapply cadence_honest_startup_handler_chorus_log_resolution_wf;
          eauto.
      }
      {
        intros now me tm st0 st1 outputs sent timer_commands
          Hresolution0 Hhandler.
        eapply cadence_honest_timer_handler_chorus_log_resolution_wf;
          eauto.
      }
    Qed.

    Lemma cadence_timed_step_star_honest_chorus_log_resolution_wf_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT) :
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      cadence_chorus_local_state_log_resolution_wf st ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        cadence_chorus_local_state_log_resolution_wf st'.
    Proof.
      intros Hrecover_slot Hstar.
      revert st.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 Hstate Hresolution.
      {
        exists st0.
        split; assumption.
      }
      {
        destruct
          (cadence_timed_step_honest_chorus_log_resolution_wf_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) v Hrecover_slot Hstep Hstate Hresolution)
          as [st2 [Hstate2 Hresolution2]].
        eapply IH; eauto.
      }
    Qed.

    Lemma cadence_timed_step_completed_slots_source_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      forall slot_no,
        slot_number_completed
          slot_no (mls_completed_slots (cls_chorus st')) = true ->
        slot_number_completed
          slot_no (mls_completed_slots (cls_chorus st)) = true \/
        @event_outputs
          CadenceTimedParamsT v
          (COutputChorus (MOutputCompleted slot_no)) ev.
    Proof.
      intros Hstep Hstate Hstate_after slot_no Hcompleted.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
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
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input valid_mvba_certificate
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          pose proof
            (@cadence_honest_net_handler_completed_slots_source
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p)
               st st_h outs_h sent_h
               Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          unfold cadence_completed_slots_source in Hsource.
          destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
          {
            left.
            exact Hold.
          }
          {
            right.
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
          exact Hcompleted.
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
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          pose proof
            (@cadence_honest_input_handler_completed_slots_source
               h inp st st_h outs_h sent_h
               Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          unfold cadence_completed_slots_source in Hsource.
          destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
          {
            left.
            exact Hold.
          }
          {
            right.
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
          exact Hcompleted.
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
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          pose proof
            (@cadence_honest_input_handler_completed_slots_source
               h inp st st_h outs_h sent_h
               Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          unfold cadence_completed_slots_source in Hsource.
          destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
          {
            left.
            exact Hold.
          }
          {
            right.
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
          exact Hcompleted.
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
            (@cadence_honest_startup_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators conductor_config acs_decision_delay h st)
            as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
          pose proof
            (@cadence_honest_startup_handler_completed_slots_source
               h st st_h outs_h sent_h timer_commands_h
               Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          inversion Hhonest; subst; clear Hhonest.
          unfold cadence_completed_slots_source in Hsource.
          destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
          {
            left.
            exact Hold.
          }
          {
            right.
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
          exact Hcompleted.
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
               decrypt_share recover_proposals fallback_decoded_root
               sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot
               valid_fast_metablock valid_mvba_input valid_mvba_certificate
               try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) st)
            as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
          pose proof
            (@cadence_honest_timer_handler_completed_slots_source
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled)
               st st_h outs_h sent_h timer_commands_h
               Hhonest) as Hsource.
          inversion Hhandler; subst; clear Hhandler.
          match goal with
          | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
              inversion H; subst; clear H
          end.
          unfold cadence_completed_slots_source in Hsource.
          destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
          {
            left.
            exact Hold.
          }
          {
            right.
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
        {
          rewrite update_node_state_neq in Hstate_after by exact Hneq.
          rewrite Hstate in Hstate_after.
          inversion Hstate_after; subst st'.
          left.
          exact Hcompleted.
        }
      }
      all:
        rewrite Hstate in Hstate_after;
        inversion Hstate_after; subst st';
        left;
        exact Hcompleted.
    Qed.

    Lemma cadence_timed_step_completed_slots_preserved_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_completed_slots_preserved st st'.
    Proof.
      intros Hstep Hstate Hstate_after slot_no Hcompleted.
      destruct Hstep as
          [ net0 event_time pre post p outputs d sent new_packets next_id'
            Htime Hpackets Hhandler Htag
          | net0 event_time h inp outputs d sent new_packets next_id'
            Htime Hhandler Htimer_commands_empty Htag
          | net0 event_time h inp outputs d sent timer_commands
            new_packets next_id' Htime Hhandler Htimer_commands Htag
          | net0 event_time h outputs d sent timer_commands
            new_packets next_id' Htime Hnot_started Hhandler Htag
          | net0 event_time pre post scheduled outputs d sent timer_commands
            new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
          | net0 event_time pre post p Htime Hpackets
          | net0 event_time Htime ];
          reduce_cadence_timed_handlers;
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
                 validators network_delta
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share recover_proposals fallback_decoded_root
                 sign_entry sign_fallback_entry sign_fallback_slot
                 sign_commit_entries
                 valid_chunk_message valid_vote_message valid_fast_metablock
                 valid_commit_vote valid_fast_commit_certificate
                 valid_fallback_vote valid_mvba_input valid_mvba_certificate
                 try_fast_metablock try_fast_commit_certificate
                 try_fallback_metablock
                 conductor_config acs_decision_delay
                 (local_clock (tp_dst p) event_time)
                 (tp_dst p) (tp_src p) (tp_body p) st)
              as [[outs_h st_h] sent_h] eqn:Hhonest.
            pose proof
              (@cadence_honest_net_handler_completed_slots_preserved
                 (local_clock (tp_dst p) event_time)
                 (tp_dst p) (tp_src p) (tp_body p)
                 st st_h outs_h sent_h
                 Hhonest) as Hpreserved.
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hcompleted).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hcompleted.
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
                 validators recover_proposals valid_mvba_input
                 valid_mvba_certificate conductor_config acs_decision_delay
                 h inp st)
              as [[outs_h st_h] sent_h] eqn:Hhonest.
            pose proof
              (@cadence_honest_input_handler_completed_slots_preserved
                 h inp st st_h outs_h sent_h
                 Hhonest) as Hpreserved.
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hcompleted).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hcompleted.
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
                 validators recover_proposals valid_mvba_input
                 valid_mvba_certificate conductor_config acs_decision_delay
                 h inp st)
              as [[outs_h st_h] sent_h] eqn:Hhonest.
            pose proof
              (@cadence_honest_input_handler_completed_slots_preserved
                 h inp st st_h outs_h sent_h
                 Hhonest) as Hpreserved.
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hcompleted).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hcompleted.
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
              (@cadence_honest_startup_handler
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _
                 validators conductor_config acs_decision_delay h st)
              as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
            pose proof
              (@cadence_honest_startup_handler_completed_slots_preserved
                 h st st_h outs_h sent_h timer_commands_h
                 Hhonest) as Hpreserved.
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            inversion Hhonest; subst; clear Hhonest.
            exact (Hpreserved slot_no Hcompleted).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hcompleted.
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
                 decrypt_share recover_proposals fallback_decoded_root
                 sign_proposal_root sign_entry sign_fallback_entry
                 sign_fallback_slot
                 valid_fast_metablock valid_mvba_input valid_mvba_certificate
                 try_fallback_metablock
                 conductor_config acs_decision_delay
                 (local_clock (st_owner scheduled) event_time)
                 (st_owner scheduled) (st_timer scheduled) st)
              as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
            pose proof
              (@cadence_honest_timer_handler_completed_slots_preserved
                 (local_clock (st_owner scheduled) event_time)
                 (st_owner scheduled) (st_timer scheduled)
                 st st_h outs_h sent_h timer_commands_h
                 Hhonest) as Hpreserved.
            inversion Hhandler; subst; clear Hhandler.
            match goal with
            | H : CadenceHonestNodeState _ = CadenceHonestNodeState _ |- _ =>
                inversion H; subst; clear H
            end.
            exact (Hpreserved slot_no Hcompleted).
          }
          {
            rewrite update_node_state_neq in Hstate_after by exact Hneq.
            rewrite Hstate in Hstate_after.
            inversion Hstate_after; subst st'.
            exact Hcompleted.
          }
        }
        all:
          rewrite Hstate in Hstate_after;
          inversion Hstate_after; subst st';
          exact Hcompleted.
    Qed.

    Lemma cadence_timed_step_star_completed_slots_source_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      forall slot_no,
        slot_number_completed
          slot_no (mls_completed_slots (cls_chorus st')) = true ->
        slot_number_completed
          slot_no (mls_completed_slots (cls_chorus st)) = true \/
        exists ev,
          In ev tr /\
          @event_outputs
            CadenceTimedParamsT v
            (COutputChorus (MOutputCompleted slot_no)) ev.
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstate0 Hstate3 slot_no Hcompleted.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst st3.
        left.
        exact Hcompleted.
      }
      {
        destruct
          (cadence_timed_step_preserves_honest_state_shape_for_node
             (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
             v Hstep Hstate0)
          as [st2 Hstate2].
        destruct (IH st2 st3 Hstate2 Hstate3 slot_no Hcompleted)
          as [Hcompleted_mid | [ev_done [Hin_done Hout_done]]].
        {
          destruct
            (cadence_timed_step_completed_slots_source_for_node
               (net:=net1) (net':=net2) (ev:=ev)
               (st:=st0) (st':=st2)
               v Hstep Hstate0 Hstate2 slot_no Hcompleted_mid)
            as [Hcompleted_initial | Hout_step].
          {
            left.
            exact Hcompleted_initial.
          }
          {
            right.
            exists ev.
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
        {
          right.
          exists ev_done.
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
    Qed.

    Lemma cadence_timed_step_star_snoc
        (net1 net2 net3 : CadenceNetworkT)
        (tr : list CadenceEventT) (ev : CadenceEventT) :
      @timed_step_star CadenceTimedParamsT net1 net2 tr ->
      @timed_step CadenceTimedParamsT net2 net3 ev ->
      @timed_step_star CadenceTimedParamsT net1 net3 (tr ++ [ev]).
    Proof.
      intros Hstar Hstep.
      induction Hstar as
        [net0
        | net_a net_b net_c ev_head tr_tail Hstep_head Htail IH ].
      {
        simpl.
        econstructor.
        {
          exact Hstep.
        }
        {
          constructor.
        }
      }
      {
        simpl.
        econstructor.
        {
          exact Hstep_head.
        }
        {
          exact (IH Hstep).
        }
      }
    Qed.

    Lemma cadence_timed_step_log_output_matches_post_state
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st : CadenceLocalStateT)
        (log : @McpLog Validator Payload) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log)) ev ->
      exists st',
        tn_state net' v = CadenceHonestNodeState st' /\
        log = mls_log (cls_chorus st') /\
        cadence_chorus_log_extends st st'.
    Proof.
      intros Hstep Hstate Hout.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        destruct net0 as
          [net_time net_state net_packets net_timers net_started net_next_id];
        simpl in *;
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *;
        simpl in Hout.
      {
        destruct Hout as [Hdst Hin].
        subst v.
        assert
          (Hhandler_honest :
            cadence_net_handler
              validators network_delta
              fallback_reencoded_chunk fallback_reencoded_merkle_proof
              decrypt_share recover_proposals fallback_decoded_root
              sign_entry sign_fallback_entry sign_fallback_slot
              sign_commit_entries
              valid_chunk_message valid_vote_message valid_fast_metablock
              valid_commit_vote valid_fast_commit_certificate
              valid_fallback_vote valid_mvba_input valid_mvba_certificate
              try_fast_metablock try_fast_commit_certificate
              try_fallback_metablock
              conductor_config acs_decision_delay
              cadence_byzantine_net_handler
              (local_time (tp_dst p) event_time)
              (tp_dst p) (tp_src p) (tp_body p)
              (CadenceHonestNodeState st) =
            (outputs, d, sent)).
        {
          rewrite <- Hstate.
          exact Hhandler.
        }
        cbn [cadence_net_handler] in Hhandler_honest.
        cbn in Hhandler_honest.
        destruct
          (cadence_honest_net_handler
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
             sign_entry sign_fallback_entry sign_fallback_slot
             sign_commit_entries
             valid_chunk_message valid_vote_message valid_fast_metablock
             valid_commit_vote valid_fast_commit_certificate
             valid_fallback_vote valid_mvba_input valid_mvba_certificate
             try_fast_metablock try_fast_commit_certificate
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler_honest; subst; clear Hhandler_honest.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        split.
        {
          eapply cadence_honest_net_handler_chorus_log_output_matches_state.
          {
            exact Hhonest.
          }
          {
            exact Hin.
          }
        }
        {
          eapply cadence_honest_net_handler_chorus_log_extends.
          exact Hhonest.
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_input_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        split.
        {
          eapply cadence_honest_input_handler_chorus_log_output_matches_state.
          {
            exact Hhonest.
          }
          {
            exact Hin.
          }
        }
        {
          eapply cadence_honest_input_handler_chorus_log_extends.
          exact Hhonest.
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_input_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate conductor_config acs_decision_delay
             h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        split.
        {
          eapply cadence_honest_input_handler_chorus_log_output_matches_state.
          {
            exact Hhonest.
          }
          {
            exact Hin.
          }
        }
        {
          eapply cadence_honest_input_handler_chorus_log_extends.
          exact Hhonest.
        }
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_startup_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        pose proof
          (cadence_route_conductor_outputs_no_chorus
             h 0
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
             (cls_acs st)) as Hno.
        exact (Hno (MOutputLog log) Hin).
      }
      {
        destruct Hout as [Heq Hin].
        subst v.
        cbn [cadence_timer_handler] in Hhandler.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (cadence_honest_timer_handler
             validators network_delta phase_gap clock_epsilon
             proposal_root proposal_chunk proposal_merkle_proof
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
             sign_proposal_root sign_entry sign_fallback_entry
             sign_fallback_slot
             valid_fast_metablock valid_mvba_input valid_mvba_certificate
             try_fallback_metablock
             conductor_config acs_decision_delay
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        split.
        {
          rewrite update_node_state_eq.
          reflexivity.
        }
        split.
        {
          eapply cadence_honest_timer_handler_chorus_log_output_matches_state.
          {
            exact Hhonest.
          }
          {
            exact Hin.
          }
        }
        {
          eapply cadence_honest_timer_handler_chorus_log_extends.
          exact Hhonest.
        }
      }
      all:
        contradiction.
    Qed.

    Lemma cadence_timed_step_honest_chorus_log_extends_for_node
        (net net' : CadenceNetworkT) (ev : CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step CadenceTimedParamsT net net' ev ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_chorus_log_extends st st'.
    Proof.
      intros Hstep Hstate Hpost.
      destruct Hstep as
        [ net0 event_time pre post p outputs d sent new_packets next_id'
          Htime Hpackets Hhandler Htag
        | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hhandler Htimer_commands_empty Htag
        | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hhandler Htimer_commands Htag
        | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
        | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
        | net0 event_time pre post p Htime Hpackets
        | net0 event_time Htime ];
        reduce_cadence_timed_handlers;
        autorewrite with timed_network_state in *.
      {
        destruct (decide (v = tp_dst p)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hpost.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_net_handler
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries
               valid_chunk_message valid_vote_message valid_fast_metablock
               valid_commit_vote valid_fast_commit_certificate
               valid_fallback_vote valid_mvba_input valid_mvba_certificate
               try_fast_metablock try_fast_commit_certificate
               try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p) st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          inversion H1; subst; clear H1.
          eapply cadence_honest_net_handler_chorus_log_extends.
          exact Hhonest.
        }
        {
          rewrite update_node_state_neq in Hpost by exact Hneq.
          rewrite Hstate in Hpost.
          inversion Hpost; subst.
          apply log_extends_refl.
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hpost.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          inversion H1; subst; clear H1.
          eapply cadence_honest_input_handler_chorus_log_extends.
          exact Hhonest.
        }
        {
          rewrite update_node_state_neq in Hpost by exact Hneq.
          rewrite Hstate in Hpost.
          inversion Hpost; subst.
          apply log_extends_refl.
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hpost.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_input_handler
               validators recover_proposals valid_mvba_input
               valid_mvba_certificate conductor_config acs_decision_delay
               h inp st)
            as [[outs_h st_h] sent_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          inversion H1; subst; clear H1.
          eapply cadence_honest_input_handler_chorus_log_extends.
          exact Hhonest.
        }
        {
          rewrite update_node_state_neq in Hpost by exact Hneq.
          rewrite Hstate in Hpost.
          inversion Hpost; subst.
          apply log_extends_refl.
        }
      }
      {
        destruct (decide (v = h)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hpost.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          inversion Hhandler; subst; clear Hhandler.
          inversion H1; subst; clear H1.
          unfold cadence_chorus_log_extends; simpl.
          apply log_extends_refl.
        }
        {
          rewrite update_node_state_neq in Hpost by exact Hneq.
          rewrite Hstate in Hpost.
          inversion Hpost; subst.
          apply log_extends_refl.
        }
      }
      {
        destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
        {
          subst v.
          rewrite update_node_state_eq in Hpost.
          rewrite Hstate in Hhandler.
          cbn in Hhandler.
          destruct
            (cadence_honest_timer_handler
               validators network_delta phase_gap clock_epsilon
               proposal_root proposal_chunk proposal_merkle_proof
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fallback_decoded_root
               sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot
               valid_fast_metablock valid_mvba_input valid_mvba_certificate
               try_fallback_metablock
               conductor_config acs_decision_delay
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled) st)
            as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
          inversion Hhandler; subst; clear Hhandler.
          inversion H1; subst; clear H1.
          eapply cadence_honest_timer_handler_chorus_log_extends.
          exact Hhonest.
        }
        {
          rewrite update_node_state_neq in Hpost by exact Hneq.
          rewrite Hstate in Hpost.
          inversion Hpost; subst.
          apply log_extends_refl.
        }
      }
      all:
        rewrite Hstate in Hpost;
        inversion Hpost; subst;
        apply log_extends_refl.
    Qed.

    Lemma cadence_timed_step_star_honest_chorus_log_extends_for_node
        (net net' : CadenceNetworkT) (tr : list CadenceEventT)
        (v : Validator) (st st' : CadenceLocalStateT) :
      @timed_step_star CadenceTimedParamsT net net' tr ->
      tn_state net v = CadenceHonestNodeState st ->
      tn_state net' v = CadenceHonestNodeState st' ->
      cadence_chorus_log_extends st st'.
    Proof.
      intros Hstar.
      revert st st'.
      induction Hstar as
        [net0
        | net1 net2 net3 ev tr' Hstep Hstar IH ];
        intros st0 st3 Hstate0 Hstate3.
      {
        rewrite Hstate0 in Hstate3.
        inversion Hstate3; subst; clear Hstate3.
        apply log_extends_refl.
      }
      {
        destruct
          (cadence_timed_step_preserves_honest_state_shape_for_node
             (validators:=validators)
             (validators_all:=validators_all)
             (validators_nodup:=validators_nodup)
             (network_delta:=network_delta)
             (phase_gap:=phase_gap)
             (clock_epsilon:=clock_epsilon)
             (proposal_root:=proposal_root)
             (proposal_chunk:=proposal_chunk)
             (proposal_merkle_proof:=proposal_merkle_proof)
             (fallback_reencoded_chunk:=fallback_reencoded_chunk)
             (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
             (decrypt_share:=decrypt_share)
             (recover_proposals:=recover_proposals)
             (fallback_decoded_root:=fallback_decoded_root)
             (sign_proposal_root:=sign_proposal_root)
             (sign_entry:=sign_entry)
             (sign_fallback_entry:=sign_fallback_entry)
             (sign_fallback_slot:=sign_fallback_slot)
             (sign_commit_entries:=sign_commit_entries)
             (valid_chunk_message:=valid_chunk_message)
             (valid_vote_message:=valid_vote_message)
             (valid_fast_metablock:=valid_fast_metablock)
             (valid_commit_vote:=valid_commit_vote)
             (valid_fast_commit_certificate:=valid_fast_commit_certificate)
             (valid_fallback_vote:=valid_fallback_vote)
             (valid_mvba_input:=valid_mvba_input)
             (valid_mvba_certificate:=valid_mvba_certificate)
             (try_fast_metablock:=try_fast_metablock)
             (try_fast_commit_certificate:=try_fast_commit_certificate)
             (try_fallback_metablock:=try_fallback_metablock)
             (conductor_config:=conductor_config)
             (acs_decision_delay:=acs_decision_delay)
             (node_is_honest:=node_is_honest)
             (cadence_byzantine_init:=cadence_byzantine_init)
             (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
             (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
             (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
             (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
             (local_clock:=local_clock)
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) v Hstep Hstate0)
          as [st2 Hstate2].
        pose proof
          (cadence_timed_step_honest_chorus_log_extends_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) (st':=st2) v Hstep Hstate0 Hstate2)
          as Hstep_extends.
        pose proof (IH st2 st3 Hstate2 Hstate3) as Hsuffix_extends.
        unfold cadence_chorus_log_extends in *.
        eapply log_extends_trans; eauto.
      }
    Qed.

    Theorem cadence_timed_trace_chorus_log_outputs_wf
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (ev : CadenceEventT)
        (log : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      (forall s entries,
        proposal_vector_wf (recover_proposals s entries)) ->
      In ev tr ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log)) ev ->
      log_wf log.
    Proof.
      intros Hexec Hhonest Hrecover Hin Hout.
      unfold initialized_timed_execution in Hexec.
      pose proof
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
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinit_wf :
          cadence_chorus_local_state_wf cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_wf,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_wf.
      }
      destruct
        (cadence_timed_step_star_honest_chorus_local_state_wf_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v Hrecover Hprefix
           Hinit_state Hinit_wf)
        as [st_before [Hstate_before Hwf_before]].
      destruct
        (cadence_timed_step_honest_chorus_local_state_wf_for_node
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v Hrecover Hstep Hstate_before Hwf_before)
        as [st_after [Hstate_after Hwf_after]].
      destruct
        (cadence_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v log Hstep Hstate_before Hout)
        as [st_after_log [Hstate_after_log [Hlog _]]].
      rewrite Hstate_after in Hstate_after_log.
      injection Hstate_after_log as Hstate_after_log_eq.
      subst st_after_log.
      rewrite Hlog.
      unfold cadence_chorus_local_state_wf in Hwf_after.
      exact (proj1 Hwf_after).
    Qed.

    Theorem cadence_timed_trace_chorus_log_outputs_use_slots
        (slot_ok : SlotT -> Prop)
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (ev : CadenceEventT)
        (log : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        slot_ok s) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        slot_ok (metablock_slot mb)) ->
      In ev tr ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log)) ev ->
      log_uses_slots slot_ok log.
    Proof.
      intros Hexec Hhonest Hrecover_slot Hfast_slot Hmvba_slot Hin Hout.
      unfold initialized_timed_execution in Hexec.
      pose proof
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
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinit_uses :
          cadence_chorus_local_state_uses_slots
            slot_ok cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_uses_slots,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_uses_slots.
      }
      destruct
        (cadence_timed_step_star_honest_chorus_local_state_uses_slots_for_node
           (slot_ok:=slot_ok)
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hrecover_slot Hfast_slot Hmvba_slot Hprefix
           Hinit_state Hinit_uses)
        as [st_before [Hstate_before Huses_before]].
      destruct
        (cadence_timed_step_honest_chorus_local_state_uses_slots_for_node
           (slot_ok:=slot_ok)
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v
           Hrecover_slot Hfast_slot Hmvba_slot Hstep
           Hstate_before Huses_before)
        as [st_after [Hstate_after Huses_after]].
      destruct
        (cadence_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v log Hstep Hstate_before Hout)
        as [st_after_log [Hstate_after_log [Hlog _]]].
      rewrite Hstate_after in Hstate_after_log.
      injection Hstate_after_log as Hstate_after_log_eq.
      subst st_after_log.
      rewrite Hlog.
      unfold cadence_chorus_local_state_uses_slots in Huses_after.
      exact (proj1 Huses_after).
    Qed.

    Theorem cadence_timed_trace_chorus_log_outputs_vectors_satisfy
        (P : ProposalVector Validator Payload -> Prop)
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (ev : CadenceEventT)
        (log : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      (forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        P (recover_proposals s entries)) ->
      (forall mb cert,
        valid_mvba_certificate mb cert = true ->
        P (recover_proposals (metablock_slot mb) (metablock_entries mb))) ->
      In ev tr ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log)) ev ->
      log_vectors_satisfy P log.
    Proof.
      intros Hexec Hhonest Hfast_vector Hmvba_vector Hin Hout.
      unfold initialized_timed_execution in Hexec.
      pose proof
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
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinit_satisfy :
          cadence_chorus_local_state_vectors_satisfy
            P cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_vectors_satisfy,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_vectors_satisfy.
      }
      destruct
        (cadence_timed_step_star_honest_chorus_local_state_vectors_satisfy_for_node
           (P:=P)
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hfast_vector Hmvba_vector Hprefix
           Hinit_state Hinit_satisfy)
        as [st_before [Hstate_before Hsatisfy_before]].
      destruct
        (cadence_timed_step_honest_chorus_local_state_vectors_satisfy_for_node
           (P:=P)
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v Hfast_vector Hmvba_vector
           Hstep Hstate_before Hsatisfy_before)
        as [st_after [Hstate_after Hsatisfy_after]].
      destruct
        (cadence_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v log Hstep Hstate_before Hout)
        as [st_after_log [Hstate_after_log [Hlog _]]].
      rewrite Hstate_after in Hstate_after_log.
      injection Hstate_after_log as Hstate_after_log_eq.
      subst st_after_log.
      rewrite Hlog.
      unfold cadence_chorus_local_state_vectors_satisfy in Hsatisfy_after.
      exact (proj1 Hsatisfy_after).
    Qed.

    Theorem cadence_timed_trace_chorus_log_outputs_resolution_wf
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (ev : CadenceEventT)
        (log : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      In ev tr ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log)) ev ->
      exists (completed skipped : list nat)
        (finalized : list (ProposalVector Validator Payload)),
        log_slots_resolved log completed skipped /\
        completed_slots_have_finalized_vectors completed skipped finalized.
    Proof.
      intros Hexec Hhonest Hrecover_slot Hin Hout.
      unfold initialized_timed_execution in Hexec.
      pose proof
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
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinit_resolution :
          cadence_chorus_local_state_log_resolution_wf
            cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_log_resolution_wf,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_log_resolution_wf.
      }
      destruct
        (cadence_timed_step_star_honest_chorus_log_resolution_wf_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hrecover_slot Hprefix Hinit_state Hinit_resolution)
        as [st_before [Hstate_before Hresolution_before]].
      destruct
        (cadence_timed_step_honest_chorus_log_resolution_wf_for_node
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v Hrecover_slot Hstep Hstate_before
           Hresolution_before)
        as [st_after [Hstate_after Hresolution_after]].
      destruct
        (cadence_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v log Hstep Hstate_before Hout)
        as [st_after_log [Hstate_after_log [Hlog _]]].
      rewrite Hstate_after in Hstate_after_log.
      injection Hstate_after_log as Hstate_after_log_eq.
      subst st_after_log.
      rewrite Hlog.
      exists (mls_completed_slots (cls_chorus st_after)).
      exists (mls_skipped_slots (cls_chorus st_after)).
      exists (mls_finalized_vectors (cls_chorus st_after)).
      exact Hresolution_after.
    Qed.

    Theorem cadence_timed_trace_chorus_log_outputs_resolution_completed_observed
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator) (ev : CadenceEventT)
        (log : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      (forall s entries,
        pv_slot (recover_proposals s entries) = s) ->
      In ev tr ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log)) ev ->
      exists (completed skipped : list nat)
        (finalized : list (ProposalVector Validator Payload)),
        log_slots_resolved log completed skipped /\
        completed_slots_have_finalized_vectors completed skipped finalized /\
        forall slot_no,
          slot_number_completed slot_no completed = true ->
          exists ev_completed,
            In ev_completed tr /\
            te_time ev_completed <= te_time ev /\
            @event_outputs
              CadenceTimedParamsT v
              (COutputChorus (MOutputCompleted slot_no)) ev_completed.
    Proof.
      intros Hexec Hhonest Hrecover_slot Hin Hout.
      unfold initialized_timed_execution in Hexec.
      pose proof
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
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      assert
        (Hinit_resolution :
          cadence_chorus_local_state_log_resolution_wf
            cadence_initial_local_state).
      {
        unfold cadence_chorus_local_state_log_resolution_wf,
          cadence_initial_local_state.
        simpl.
        apply initial_mcp_local_state_log_resolution_wf.
      }
      destruct
        (cadence_timed_step_star_honest_chorus_log_resolution_wf_for_node
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v
           Hrecover_slot Hprefix Hinit_state Hinit_resolution)
        as [st_before [Hstate_before Hresolution_before]].
      destruct
        (cadence_timed_step_honest_chorus_log_resolution_wf_for_node
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v Hrecover_slot Hstep Hstate_before
           Hresolution_before)
        as [st_after [Hstate_after Hresolution_after]].
      destruct
        (cadence_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev)
           (st:=st_before) v log Hstep Hstate_before Hout)
        as [st_after_log [Hstate_after_log [Hlog _]]].
      rewrite Hstate_after in Hstate_after_log.
      injection Hstate_after_log as Hstate_after_log_eq.
      subst st_after_log.
      rewrite Hlog.
      exists (mls_completed_slots (cls_chorus st_after)).
      exists (mls_skipped_slots (cls_chorus st_after)).
      exists (mls_finalized_vectors (cls_chorus st_after)).
      split.
      {
        exact (proj1 Hresolution_after).
      }
      split.
      {
        exact (proj2 Hresolution_after).
      }
      {
        intros slot_no Hcompleted.
        pose proof (cadence_timed_step_star_snoc Hprefix Hstep)
          as Hprefix_step.
        destruct
          (cadence_timed_step_star_completed_slots_source_for_node
             (net:=@timed_init_network CadenceTimedParamsT)
             (net':=net_after) (tr:=pre ++ [ev])
             (st:=cadence_initial_local_state) (st':=st_after)
             v Hprefix_step Hinit_state Hstate_after slot_no Hcompleted)
          as [Hinitial_completed
             | [ev_completed [Hin_completed Hout_completed]]].
        {
          cbn in Hinitial_completed.
          discriminate.
        }
        {
          exists ev_completed.
          split.
          {
            apply in_or_app.
            apply List.in_app_or in Hin_completed.
            destruct Hin_completed as [Hin_pre | Hin_here].
            {
              left.
              exact Hin_pre.
            }
            {
              simpl in Hin_here.
              destruct Hin_here as [Heq | Hin_nil].
              {
                subst ev_completed.
                right.
                simpl.
                left.
                reflexivity.
              }
              {
                contradiction.
              }
            }
          }
          split.
          {
            apply List.in_app_or in Hin_completed.
            destruct Hin_completed as [Hin_pre | Hin_here].
            {
              pose proof
                (@event_time_in_timed_step_star_bounds
                   CadenceTimedParamsT
                   (@timed_init_network CadenceTimedParamsT)
                   net_before pre ev_completed Hprefix Hin_pre)
                as [_ Htime_completed].
              destruct (timed_step_time Hstep) as [Hstep_after _].
              lia.
            }
            {
              simpl in Hin_here.
              destruct Hin_here as [Heq | Hin_nil].
              {
                subst ev_completed.
                lia.
              }
              {
                contradiction.
              }
            }
          }
          {
            exact Hout_completed.
          }
        }
      }
    Qed.

    Theorem cadence_timed_trace_chorus_log_outputs_append_only
        (tr : list CadenceEventT) (net : CadenceNetworkT)
        (v : Validator)
        (ev_earlier ev_later : CadenceEventT)
        (log_earlier log_later : @McpLog Validator Payload) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      node_is_honest v = true ->
      In ev_earlier tr ->
      In ev_later tr ->
      te_time ev_earlier <= te_time ev_later ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log_earlier))
        ev_earlier ->
      @event_outputs
        CadenceTimedParamsT v (COutputChorus (MOutputLog log_later))
        ev_later ->
      log_extends log_earlier log_later.
    Proof.
      intros Hexec Hhonest Hin_earlier Hin_later Htime
        Hout_earlier Hout_later.
      unfold initialized_timed_execution in Hexec.
      pose proof
        (@timed_step_star_event_step
           CadenceTimedParamsT
           (@timed_init_network CadenceTimedParamsT) net tr ev_earlier
           Hexec Hin_earlier)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hstep_earlier Hsuffix]]]]]]].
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
               CadenceByzantineData
               node_is_honest cadence_byzantine_init v)
          by reflexivity.
        unfold cadence_initial_node_state.
        rewrite Hhonest.
        reflexivity.
      }
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
           (validators:=validators)
           (validators_all:=validators_all)
           (validators_nodup:=validators_nodup)
           (network_delta:=network_delta)
           (phase_gap:=phase_gap)
           (clock_epsilon:=clock_epsilon)
           (proposal_root:=proposal_root)
           (proposal_chunk:=proposal_chunk)
           (proposal_merkle_proof:=proposal_merkle_proof)
           (fallback_reencoded_chunk:=fallback_reencoded_chunk)
           (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
           (decrypt_share:=decrypt_share)
           (recover_proposals:=recover_proposals)
           (fallback_decoded_root:=fallback_decoded_root)
           (sign_proposal_root:=sign_proposal_root)
           (sign_entry:=sign_entry)
           (sign_fallback_entry:=sign_fallback_entry)
           (sign_fallback_slot:=sign_fallback_slot)
           (sign_commit_entries:=sign_commit_entries)
           (valid_chunk_message:=valid_chunk_message)
           (valid_vote_message:=valid_vote_message)
           (valid_fast_metablock:=valid_fast_metablock)
           (valid_commit_vote:=valid_commit_vote)
           (valid_fast_commit_certificate:=valid_fast_commit_certificate)
           (valid_fallback_vote:=valid_fallback_vote)
           (valid_mvba_input:=valid_mvba_input)
           (valid_mvba_certificate:=valid_mvba_certificate)
           (try_fast_metablock:=try_fast_metablock)
           (try_fast_commit_certificate:=try_fast_commit_certificate)
           (try_fallback_metablock:=try_fallback_metablock)
           (conductor_config:=conductor_config)
           (acs_decision_delay:=acs_decision_delay)
           (node_is_honest:=node_is_honest)
           (cadence_byzantine_init:=cadence_byzantine_init)
           (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
           (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
           (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
           (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
           (local_clock:=local_clock)
           (net:=@timed_init_network CadenceTimedParamsT)
           (net':=net_before) (tr:=pre)
           (st:=cadence_initial_local_state) v Hprefix Hinit_state)
        as [st_before_earlier Hstate_before_earlier].
      destruct
        (cadence_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev_earlier)
           (st:=st_before_earlier)
           v log_earlier Hstep_earlier Hstate_before_earlier
           Hout_earlier)
        as [st_after_earlier
          [Hstate_after_earlier [Hlog_earlier Hstep_log_extends]]].
      apply List.in_app_or in Hin_later.
      destruct Hin_later as [Hin_later_pre | Hin_later_here_or_post].
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             CadenceTimedParamsT
             (@timed_init_network CadenceTimedParamsT) net_before
             pre ev_later Hprefix Hin_later_pre)
          as [_ Hlater_before].
        destruct (timed_step_time Hstep_earlier)
          as [Hearlier_after _].
        lia.
      }
      simpl in Hin_later_here_or_post.
      destruct Hin_later_here_or_post as [Heq_later | Hin_later_post].
      {
        subst ev_later.
        destruct
          (cadence_timed_step_log_output_matches_post_state
             (net:=net_before) (net':=net_after) (ev:=ev_earlier)
             (st:=st_before_earlier)
             v log_later Hstep_earlier Hstate_before_earlier Hout_later)
          as [st_after_later
            [Hstate_after_later [Hlog_later _]]].
        rewrite Hlog_earlier, Hlog_later.
        rewrite Hstate_after_earlier in Hstate_after_later.
        inversion Hstate_after_later; subst; clear Hstate_after_later.
        apply log_extends_refl.
      }
      {
        pose proof
          (@timed_step_star_event_step
             CadenceTimedParamsT net_after net post ev_later
             Hsuffix Hin_later_post)
          as [mid [post' [net_before_later [net_after_later
            [Hpost [Hmiddle [Hstep_later Hsuffix_later]]]]]]].
        destruct
          (cadence_timed_step_star_preserves_honest_state_shape_for_node
             (validators:=validators)
             (validators_all:=validators_all)
             (validators_nodup:=validators_nodup)
             (network_delta:=network_delta)
             (phase_gap:=phase_gap)
             (clock_epsilon:=clock_epsilon)
             (proposal_root:=proposal_root)
             (proposal_chunk:=proposal_chunk)
             (proposal_merkle_proof:=proposal_merkle_proof)
             (fallback_reencoded_chunk:=fallback_reencoded_chunk)
             (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
             (decrypt_share:=decrypt_share)
             (recover_proposals:=recover_proposals)
             (fallback_decoded_root:=fallback_decoded_root)
             (sign_proposal_root:=sign_proposal_root)
             (sign_entry:=sign_entry)
             (sign_fallback_entry:=sign_fallback_entry)
             (sign_fallback_slot:=sign_fallback_slot)
             (sign_commit_entries:=sign_commit_entries)
             (valid_chunk_message:=valid_chunk_message)
             (valid_vote_message:=valid_vote_message)
             (valid_fast_metablock:=valid_fast_metablock)
             (valid_commit_vote:=valid_commit_vote)
             (valid_fast_commit_certificate:=valid_fast_commit_certificate)
             (valid_fallback_vote:=valid_fallback_vote)
             (valid_mvba_input:=valid_mvba_input)
             (valid_mvba_certificate:=valid_mvba_certificate)
             (try_fast_metablock:=try_fast_metablock)
             (try_fast_commit_certificate:=try_fast_commit_certificate)
             (try_fallback_metablock:=try_fallback_metablock)
             (conductor_config:=conductor_config)
             (acs_decision_delay:=acs_decision_delay)
             (node_is_honest:=node_is_honest)
             (cadence_byzantine_init:=cadence_byzantine_init)
             (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
             (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
             (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
             (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
             (local_clock:=local_clock)
             (net:=net_after) (net':=net_before_later) (tr:=mid)
             (st:=st_after_earlier)
             v Hmiddle Hstate_after_earlier)
          as [st_before_later Hstate_before_later].
        pose proof
          (cadence_timed_step_star_honest_chorus_log_extends_for_node
             (net:=net_after) (net':=net_before_later) (tr:=mid)
             (st:=st_after_earlier) (st':=st_before_later)
             v
             Hmiddle Hstate_after_earlier Hstate_before_later)
          as Hmiddle_extends.
        destruct
          (cadence_timed_step_log_output_matches_post_state
             (net:=net_before_later) (net':=net_after_later) (ev:=ev_later)
             (st:=st_before_later)
             v log_later
             Hstep_later Hstate_before_later Hout_later)
          as [st_after_later
            [Hstate_after_later [Hlog_later Hlater_extends]]].
        rewrite Hlog_earlier, Hlog_later.
        unfold cadence_chorus_log_extends in Hmiddle_extends, Hlater_extends.
        eapply log_extends_trans.
        {
          exact Hmiddle_extends.
        }
        {
          exact Hlater_extends.
        }
      }
    Qed.

    Theorem cadence_log_append_only_property_holds
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      cadence_log_append_only_property
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        (proposal_root:=proposal_root)
        (proposal_chunk:=proposal_chunk)
        (proposal_merkle_proof:=proposal_merkle_proof)
        (fallback_reencoded_chunk:=fallback_reencoded_chunk)
        (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
        (decrypt_share:=decrypt_share)
        (recover_proposals:=recover_proposals)
        (fallback_decoded_root:=fallback_decoded_root)
        (sign_proposal_root:=sign_proposal_root)
        (sign_entry:=sign_entry)
        (sign_fallback_entry:=sign_fallback_entry)
        (sign_fallback_slot:=sign_fallback_slot)
        (sign_commit_entries:=sign_commit_entries)
        (valid_chunk_message:=valid_chunk_message)
        (valid_vote_message:=valid_vote_message)
        (valid_fast_metablock:=valid_fast_metablock)
        (valid_commit_vote:=valid_commit_vote)
        (valid_fast_commit_certificate:=valid_fast_commit_certificate)
        (valid_fallback_vote:=valid_fallback_vote)
        (valid_mvba_input:=valid_mvba_input)
        (valid_mvba_certificate:=valid_mvba_certificate)
        (try_fast_metablock:=try_fast_metablock)
        (try_fast_commit_certificate:=try_fast_commit_certificate)
        (try_fallback_metablock:=try_fallback_metablock)
        (conductor_config:=conductor_config)
        (acs_decision_delay:=acs_decision_delay)
        (cadence_byzantine_init:=cadence_byzantine_init)
        (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
        (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
        (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
        (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
        (local_clock:=local_clock)
        tr.
    Proof.
      intros Hexec v ev_earlier ev_later log_earlier log_later
        Hhonest Hin_earlier Hin_later Htime Hout_earlier Hout_later.
      unfold cadence_honest_node in Hhonest.
      unfold cadence_chorus_event_outputs, cadence_event_outputs in *.
      eapply
        (cadence_timed_trace_chorus_log_outputs_append_only
           (tr:=tr) (net:=net) (v:=v)
           ev_earlier ev_later log_earlier log_later);
        eauto.
    Qed.

    Theorem cadence_log_vectors_certified_property_holds
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      forall (v : Validator) (t : GlobalTime)
        (log : @McpLog Validator Payload),
        @cadence_honest_node Validator node_is_honest v ->
        cadence_log_output_by_time tr t v log ->
        log_vectors_satisfy
          (recovered_vector_certified
             recover_proposals valid_fast_commit_certificate
             valid_mvba_certificate)
          log.
    Proof.
      intros Hexec v t log Hhonest Hlog_by_time.
      destruct Hlog_by_time as [ev [Hin [_ Hout]]].
      unfold cadence_honest_node in Hhonest.
      unfold cadence_chorus_event_outputs, cadence_event_outputs in Hout.
      eapply
        (@cadence_timed_trace_chorus_log_outputs_vectors_satisfy
           (recovered_vector_certified
              recover_proposals valid_fast_commit_certificate
              valid_mvba_certificate)
           tr net v ev log Hexec Hhonest).
      {
        intros s entries cert Hcert.
        econstructor 1.
        exact Hcert.
      }
      {
        intros mb cert Hcert.
        econstructor 2.
        exact Hcert.
      }
      {
        exact Hin.
      }
      {
        exact Hout.
      }
    Qed.

    Theorem cadence_log_wf_property_holds
        (tr : list CadenceEventT) (net : CadenceNetworkT) :
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceSafetyEnvironment
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        (proposal_root:=proposal_root)
        (proposal_chunk:=proposal_chunk)
        (proposal_merkle_proof:=proposal_merkle_proof)
        (fallback_reencoded_chunk:=fallback_reencoded_chunk)
        (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
        (decrypt_share:=decrypt_share)
        (recover_proposals:=recover_proposals)
        (fallback_decoded_root:=fallback_decoded_root)
        (sign_proposal_root:=sign_proposal_root)
        (sign_entry:=sign_entry)
        (sign_fallback_entry:=sign_fallback_entry)
        (sign_fallback_slot:=sign_fallback_slot)
        (sign_commit_entries:=sign_commit_entries)
        (valid_chunk_message:=valid_chunk_message)
        (valid_vote_message:=valid_vote_message)
        (valid_fast_metablock:=valid_fast_metablock)
        (valid_commit_vote:=valid_commit_vote)
        (valid_fast_commit_certificate:=valid_fast_commit_certificate)
        (valid_fallback_vote:=valid_fallback_vote)
        (valid_mvba_input:=valid_mvba_input)
        (valid_mvba_certificate:=valid_mvba_certificate)
        (try_fast_metablock:=try_fast_metablock)
        (try_fast_commit_certificate:=try_fast_commit_certificate)
        (try_fallback_metablock:=try_fallback_metablock)
        (conductor_config:=conductor_config)
        (acs_decision_delay:=acs_decision_delay)
        (cadence_byzantine_init:=cadence_byzantine_init)
        (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
        (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
        (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
        (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
        (local_clock:=local_clock)
        tr ->
      cadence_log_wf_property
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        (proposal_root:=proposal_root)
        (proposal_chunk:=proposal_chunk)
        (proposal_merkle_proof:=proposal_merkle_proof)
        (fallback_reencoded_chunk:=fallback_reencoded_chunk)
        (fallback_reencoded_merkle_proof:=fallback_reencoded_merkle_proof)
        (decrypt_share:=decrypt_share)
        (recover_proposals:=recover_proposals)
        (fallback_decoded_root:=fallback_decoded_root)
        (sign_proposal_root:=sign_proposal_root)
        (sign_entry:=sign_entry)
        (sign_fallback_entry:=sign_fallback_entry)
        (sign_fallback_slot:=sign_fallback_slot)
        (sign_commit_entries:=sign_commit_entries)
        (valid_chunk_message:=valid_chunk_message)
        (valid_vote_message:=valid_vote_message)
        (valid_fast_metablock:=valid_fast_metablock)
        (valid_commit_vote:=valid_commit_vote)
        (valid_fast_commit_certificate:=valid_fast_commit_certificate)
        (valid_fallback_vote:=valid_fallback_vote)
        (valid_mvba_input:=valid_mvba_input)
        (valid_mvba_certificate:=valid_mvba_certificate)
        (try_fast_metablock:=try_fast_metablock)
        (try_fast_commit_certificate:=try_fast_commit_certificate)
        (try_fallback_metablock:=try_fallback_metablock)
        (conductor_config:=conductor_config)
        (acs_decision_delay:=acs_decision_delay)
        (cadence_byzantine_init:=cadence_byzantine_init)
        (cadence_byzantine_net_handler:=cadence_byzantine_net_handler)
        (cadence_byzantine_input_handler:=cadence_byzantine_input_handler)
        (cadence_byzantine_startup_handler:=cadence_byzantine_startup_handler)
        (cadence_byzantine_timer_handler:=cadence_byzantine_timer_handler)
        (local_clock:=local_clock)
        tr.
    Proof.
      intros Hexec Henv v t log Hhonest Hlog_output.
      destruct Hlog_output as [ev [Hin [_ Hout]]].
      unfold cadence_honest_node in Hhonest.
      unfold cadence_chorus_event_outputs, cadence_event_outputs in Hout.
      split.
      {
        eapply cadence_timed_trace_chorus_log_outputs_wf;
          eauto.
        exact (cadence_recover_proposals_wf Henv).
      }
      {
        unfold cadence_log_uses_scheduled_slots.
        eapply cadence_timed_trace_chorus_log_outputs_use_slots;
          eauto.
        {
          exact (cadence_recover_proposals_slot Henv).
        }
        {
          exact (cadence_fast_commit_certificate_scheduled Henv).
        }
        {
          exact (cadence_mvba_certificate_scheduled Henv).
        }
      }
    Qed.
  End TimedCadenceSafetyProofs.
End McpCadenceSafetyProofs.
