(**
  Local proofs for the executable Cadence composition layer.

  The protocol file [mcp_cadence_protocol.v] defines one timed node containing
  Chorus/MCP, the ACS/median Conductor, and an executable ACS component.  This
  file proves the first composition facts used by later top-level safety and
  liveness proofs:

  - Conductor schedule-open outputs are routed to local open-slot timers.
  - Conductor ACS-propose outputs are routed to ACS decision timers.
  - Chorus outputs produced inside a Cadence step remain visible as Cadence
    outputs.
  - An open-slot timer invokes the Chorus open-slot handler and therefore emits
    the corresponding Chorus open output when the slot was not already open or
    resolved.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpCadenceProtocolProofs.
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
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.
  Let AcsConductorConfigT : Type := @AcsConductorConfig Validator.
  Let AcsConductorStateT : Type := @AcsConductorState Validator.
  Let AcsConductorOutputT : Type := @AcsConductorOutput Validator.
  Let CadenceAcsStateT : Type :=
    @CadenceAcsState Validator.
  Let CadenceOutputT : Type :=
    @CadenceOutput Validator Payload Root Sig.
  Let CadenceTimerT : Type := @CadenceTimer Validator.
  Let CadenceLocalStateT : Type :=
    @CadenceLocalState
      Validator Payload Root Chunk MerkleProof Share Sig.
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.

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
    SlotT -> list EntryT -> ProposalVector Validator Payload.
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

  Variable conductor_config : AcsConductorConfigT.
  Variable acs_decision_delay : LocalTime.

  Local Opaque cadence_acs_handle_input cadence_feed_acs_decisions.

  Lemma cadence_route_conductor_outputs_schedule_open_timer
      (me : Validator) (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (s : SlotT) (not_before : LocalTime) :
    In (AcsCOutputScheduleOpen s not_before) outputs ->
    In (ScheduleTimerAt not_before (CTimerOpenSlot s))
      (@cr_timer_commands
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH]; simpl.
    {
      contradiction.
    }
    intros conductor acs.
    intros Hin.
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_slot].
    {
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead; subst; simpl.
        left; reflexivity.
      }
      {
        cbn [cadence_route_conductor_outputs cr_timer_commands].
        right.
        exact (IH conductor acs Htail).
      }
    }
    {
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead.
      }
      {
        cbn [cadence_route_conductor_outputs cr_timer_commands].
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_slot) acs)
          as [[acs_outputs acs'] acs_sent].
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers].
        remember
          (@cadence_route_conductor_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay me now
             rest conductor' acs') as routed_rest eqn:Hrouted.
        destruct routed_rest as
          [rest_outputs rest_conductor rest_acs rest_sent rest_timers].
        specialize (IH conductor' acs' Htail).
        rewrite <- Hrouted in IH.
        simpl in IH.
        simpl.
        apply in_cons.
        apply in_or_app.
        right.
        exact IH.
      }
    }
  Qed.

  Lemma cadence_route_conductor_outputs_acs_propose_timer
      (me : Validator) (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (window first_slot : nat) :
    In (AcsCOutputAcsPropose window first_slot) outputs ->
    In (ScheduleTimerAt (now + acs_decision_delay)
          (CTimerAcsDecide window))
      (@cr_timer_commands
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay me now
            outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [| out rest IH]; simpl.
    {
      contradiction.
    }
    intros conductor acs.
    intros Hin.
    destruct out as [scheduled_slot scheduled_not_before
                    | proposed_window proposed_slot].
    {
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead.
      }
      {
        cbn [cadence_route_conductor_outputs cr_timer_commands].
        right.
        exact (IH conductor acs Htail).
      }
    }
    {
      simpl in Hin.
      destruct Hin as [Hhead | Htail].
      {
        inversion Hhead; subst.
        cbn [cadence_route_conductor_outputs cr_timer_commands].
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose window first_slot) acs)
          as [[acs_outputs acs'] acs_sent].
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers].
        simpl.
        left; reflexivity.
      }
      {
        cbn [cadence_route_conductor_outputs cr_timer_commands].
        destruct
          (cadence_acs_handle_input
             validators me
             (CAcsInputPropose proposed_window proposed_slot) acs)
          as [[acs_outputs acs'] acs_sent].
        destruct
          (@cadence_feed_acs_decisions
             Validator Payload Root Sig
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_timers].
        remember
          (@cadence_route_conductor_outputs
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators conductor_config acs_decision_delay me now
             rest conductor' acs') as routed_rest eqn:Hrouted.
        destruct routed_rest as
          [rest_outputs rest_conductor rest_acs rest_sent rest_timers].
        specialize (IH conductor' acs' Htail).
        rewrite <- Hrouted in IH.
        simpl in IH.
        simpl.
        apply in_cons.
        apply in_or_app.
        right.
        exact IH.
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_preserves_mcp_output
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsStateT)
      (out : McpOutputT)
      (cadence_outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    In out mcp_outputs ->
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now mcp_outputs
      chorus conductor acs =
      (cadence_outputs, st', sent, timers) ->
    In (COutputChorus out) cadence_outputs.
  Proof.
    intros Hin Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    destruct
      (cadence_feed_chorus_completions
         validators conductor_config acs_decision_delay me now
         mcp_outputs conductor acs)
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timers].
    inversion Hfinish; subst; clear Hfinish.
    apply in_or_app.
    left.
    apply in_map.
    exact Hin.
  Qed.

  Lemma cadence_honest_open_slot_timer_emits_chorus_open
      (now : LocalTime) (me : Validator)
      (s : SlotT) (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    slot_opened s (cls_chorus st) = false ->
    slot_resolved s (cls_chorus st) = false ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input valid_mvba_certificate
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerOpenSlot s) st =
      (outputs, st', sent, timers) ->
    In (COutputChorus (MOutputOpened s)) outputs.
  Proof.
    intros Hopened Hresolved Hhandler.
    simpl in Hhandler.
    rewrite Hopened, Hresolved in Hhandler.
    simpl in Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    simpl.
    left; reflexivity.
  Qed.

  Lemma cadence_honest_open_slot_timer_schedules_chorus_timers
      (now : LocalTime) (me : Validator)
      (s : SlotT) (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (timer_command0 : timer_command McpTimerT) :
    slot_opened s (cls_chorus st) = false ->
    slot_resolved s (cls_chorus st) = false ->
    In timer_command0
      (slot_phase_timer_commands network_delta phase_gap clock_epsilon s) ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot
      valid_fast_metablock
      valid_mvba_input valid_mvba_certificate
      try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerOpenSlot s) st =
      (outputs, st', sent, timers) ->
    In (wrap_mcp_timer_command timer_command0) timers.
  Proof.
    intros Hopened Hresolved Hin Hhandler.
    simpl in Hhandler.
    rewrite Hopened, Hresolved in Hhandler.
    simpl in Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    change
      (In (wrap_mcp_timer_command timer_command0)
         (wrap_mcp_timer_commands
            (slot_phase_timer_commands
               network_delta phase_gap clock_epsilon s))).
    apply in_map.
    exact Hin.
  Qed.
End McpCadenceProtocolProofs.
