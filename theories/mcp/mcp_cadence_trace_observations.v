(**
  Trace observations for the executable Cadence product protocol.

  The older replay bridge observes a standalone MCP trace where Conductor opens
  are represented as external [MInputOpenSlot] events.  In the executable
  Cadence product model, a Conductor open request schedules a local
  [CTimerOpenSlot] timer, and the timer handler invokes the Chorus open-slot
  handler internally.  This file introduces the corresponding observation
  vocabulary over real [CadenceEvent] traces.

  The central difference from the MCP trace vocabulary is that slot opening is
  identified by the visible Cadence output [COutputChorus (MOutputOpened s)],
  not by an external MCP input.  This is the vocabulary that the final composed
  safety and liveness statements should use.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpCadenceTraceObservations.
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
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.
  Let AcsConductorConfigT : Type := @AcsConductorConfig Validator.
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

  (**
    Visible Cadence output emitted by validator [v] during one timed event.
    This is the Cadence analogue of [mcp_event_outputs], but the output type is
    the product output type with Chorus, Conductor, and ACS tags.
  *)
  Definition cadence_event_outputs
      (v : Validator) (out : CadenceOutputT) (ev : CadenceEventT) : Prop :=
    match te_kind ev with
    | TimedEventDeliver p outputs _ =>
        tp_dst p = v /\ In out outputs
    | TimedEventDeliverTimers p outputs _ _ =>
        tp_dst p = v /\ In out outputs
    | TimedEventInput v' _ outputs _ _ =>
        v' = v /\ In out outputs
    | TimedEventStartup v' outputs _ _ =>
        v' = v /\ In out outputs
    | TimedEventTimer v' _ outputs _ _ =>
        v' = v /\ In out outputs
    | TimedEventDrop _ => False
    | TimedEventIdle => False
    end.

  (**
    A Chorus/MCP output surfaced through the Cadence product wrapper.
  *)
  Definition cadence_chorus_event_outputs
      (v : Validator) (out : McpOutputT) (ev : CadenceEventT) : Prop :=
    cadence_event_outputs v (COutputChorus out) ev.

  (**
    The actual Cadence event that opens a slot is a local timer firing, not an
    external MCP input.  Later composed liveness proofs should use this
    predicate when they need to identify the cause of a slot-open output.
  *)
  Definition cadence_open_slot_timer_event
      (v : Validator) (s : SlotT) (ev : CadenceEventT) : Prop :=
    match te_kind ev with
    | TimedEventTimer v' tm _ _ _ =>
        v' = v /\ tm = CTimerOpenSlot s
    | _ => False
    end.

  Lemma cadence_open_slot_timer_scheduled_before
      (tr : list CadenceEventT) (net : @timed_network CadenceTimedParamsT)
      (ev_fire : CadenceEventT) (v : Validator) (s : SlotT) :
    initialized_timed_execution tr net ->
    In ev_fire tr ->
    cadence_open_slot_timer_event v s ev_fire ->
    exists deadline ev_sched,
      In ev_sched tr /\
      @event_schedules_timer
        CadenceTimedParamsT v deadline (CTimerOpenSlot s) ev_sched /\
      te_time ev_sched < te_time ev_fire.
  Proof.
    intros Hexec Hin Htimer.
    unfold cadence_open_slot_timer_event in Htimer.
    destruct (te_kind ev_fire) eqn:Hkind; try contradiction.
    destruct Htimer as [Hv Htm].
    subst.
    assert
      (Htimer_event :
        @event_timer CadenceTimedParamsT v (CTimerOpenSlot s) ev_fire).
    {
      unfold event_timer.
      rewrite Hkind.
      simpl.
      split; reflexivity.
    }
    exact
      (@initialized_timer_event_scheduled_before
         CadenceTimedParamsT tr net ev_fire v (CTimerOpenSlot s)
         Hexec Hin Htimer_event).
  Qed.

  (**
    A validator has visibly opened [s] by physical time [t] in a real Cadence
    execution prefix.
  *)
  Definition cadence_slot_opened_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (s : SlotT) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= t /\
      cadence_chorus_event_outputs v (MOutputOpened s) ev.

  Definition cadence_slot_number_opened_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (slot_no : nat) : Prop :=
    exists s,
      slot_number s = slot_no /\
      cadence_slot_opened_by_time tr t v s.

  Definition cadence_slot_completed_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (slot_no : nat) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= t /\
      cadence_chorus_event_outputs v (MOutputCompleted slot_no) ev.

  Definition cadence_log_output_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (log : @McpLog Validator Payload) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= t /\
      cadence_chorus_event_outputs v (MOutputLog log) ev.

  Definition cadence_finalized_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (pv : ProposalVector Validator Payload) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= t /\
      cadence_chorus_event_outputs v (MOutputFinalized pv) ev.

  Lemma cadence_chorus_output_by_time_intro
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (out : McpOutputT) (ev : CadenceEventT) :
    In ev tr ->
    te_time ev <= t ->
    cadence_chorus_event_outputs v out ev ->
    exists ev',
      In ev' tr /\
      te_time ev' <= t /\
      cadence_chorus_event_outputs v out ev'.
  Proof.
    intros Hin Htime Hout.
    exists ev.
    repeat split; assumption.
  Qed.

  Lemma cadence_open_slot_timer_output_implies_opened_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (s : SlotT) (ev : CadenceEventT) :
    In ev tr ->
    te_time ev <= t ->
    cadence_open_slot_timer_event v s ev ->
    cadence_chorus_event_outputs v (MOutputOpened s) ev ->
    cadence_slot_opened_by_time tr t v s.
  Proof.
    intros Hin Htime _ Hout.
    exists ev.
    repeat split; assumption.
  Qed.

  Lemma cadence_honest_open_slot_timer_kind_outputs_open
      (now : LocalTime) (me : Validator)
      (s : SlotT) (st : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT))
      (ev : CadenceEventT) :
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
    (exists new_packets timer_commands,
      te_kind ev =
        @TimedEventTimer CadenceTimedParamsT
          me (CTimerOpenSlot s) outputs new_packets timer_commands) ->
    cadence_chorus_event_outputs
      me (MOutputOpened s) ev.
  Proof.
    intros Hopened Hresolved Hhandler Hkind.
    destruct Hkind as [new_packets [timer_commands Hkind]].
    unfold cadence_chorus_event_outputs, cadence_event_outputs.
    rewrite Hkind.
    simpl.
    split.
    {
      reflexivity.
    }
    {
      eapply cadence_honest_open_slot_timer_emits_chorus_open; eauto.
    }
  Qed.
End McpCadenceTraceObservations.
