(**
  Per-slot projection from executable Cadence to standalone Chorus.

  Cadence interleaves one Chorus instance per slot with Conductor and ACS in a
  single timed node.  The standalone Chorus liveness theorem should not be
  reproved for that product.  This file instead constructs the protocol
  instance used by a per-slot simulation:

  - honest target nodes run the existing MCP/Chorus handlers;
  - only Chorus messages and timers for one watched slot are retained; and
  - Byzantine target nodes replay the watched-slot packets actually emitted by
    the corresponding Byzantine Cadence events.

  The replay state is just a cursor into the finite source trace.  It does not
  grant the proof any new signatures: every replayed message is copied from a
  real Cadence event, so the closed Cadence parametricity argument remains the
  source of signature provenance.

  Most names in these HTML files are hyperlinks to their definitions.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpCadenceChorusProjection.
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
  Let FallbackCommitVoteRecordT : Type :=
    @FallbackCommitVoteRecord Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpInputT : Type := @McpInput Validator Payload Root Sig MvbaCert.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpTimerT : Type := @McpTimer Validator.
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let CadenceOutputT : Type := @CadenceOutput Validator Payload Root Sig.
  Let CadenceTimerT : Type := @CadenceTimer Validator.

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

  Variable conductor_config : @AcsConductorConfig Validator.
  Variable acs_decision_delay : LocalTime.
  Variable cadence_byzantine_init : Validator -> CadenceByzantineData.
  Variable cadence_byzantine_net_handler :
    LocalTime -> Validator -> Validator -> CadenceMessageT ->
    CadenceByzantineData ->
    list CadenceOutputT * CadenceByzantineData *
      list (Validator * CadenceMessageT).
  Variable cadence_byzantine_input_handler :
    Validator ->
    @CadenceInput Validator Payload Root Sig MvbaCert ->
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

  Definition CadenceProjectionSourceTimedParams : TimedParams :=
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

  Definition CadenceProjectionSourceEvent : Type :=
    @timed_event CadenceProjectionSourceTimedParams.
  Definition CadenceProjectionSourcePacket : Type :=
    @timed_packet CadenceProjectionSourceTimedParams.

  (** The slot named by each Chorus network message. *)
  Definition mcp_message_slot (msg : McpMessageT) : SlotT :=
    match msg with
    | MMsgChunk chunk => chunk_header_slot (chunk_message_header chunk)
    | MMsgVote vote => vote_message_slot vote
    | MMsgFastBlock s _ => s
    | MMsgCommitVote vote => commit_vote_slot vote
    | MMsgFastCommitQC s _ _ => s
    | MMsgFallbackVote vote => fallback_vote_slot vote
    | MMsgFallbackCommitVote vote => fallback_commit_vote_slot vote
    | MMsgFallbackCommitQC s _ _ => s
    | MMsgCommit s _ _ => s
    end.

  Definition mcp_message_for_slot
      (watched : SlotT) (msg : McpMessageT) : bool :=
    bool_decide (mcp_message_slot msg = watched).

  Definition mcp_timer_slot (tm : McpTimerT) : SlotT :=
    match tm with
    | MTimerSlotStart s => s
    | MTimerVote s => s
    | MTimerFallback s => s
    | MTimerMvba s => s
    end.

  Definition mcp_timer_for_slot
      (watched : SlotT) (tm : McpTimerT) : bool :=
    bool_decide (mcp_timer_slot tm = watched).

  (** Keep the destination and body of a watched-slot Chorus packet. *)
  Definition project_cadence_packet_body
      (watched : SlotT) (packet : CadenceProjectionSourcePacket)
      : option (Validator * McpMessageT) :=
    match tp_body packet with
    | CMsgChorus msg =>
        if mcp_message_for_slot watched msg
        then Some (tp_dst packet, msg)
        else None
    | CMsgAcs _ => None
    end.

  Definition project_cadence_sent_item
      (watched : SlotT) (item : Validator * CadenceMessageT)
      : option (Validator * McpMessageT) :=
    match snd item with
    | CMsgChorus msg =>
        if mcp_message_for_slot watched msg
        then Some (fst item, msg)
        else None
    | CMsgAcs _ => None
    end.

  (** Remove ACS and other-slot traffic from one handler send list. *)
  Fixpoint project_cadence_sent
      (watched : SlotT)
      (sent : list (Validator * CadenceMessageT))
      : list (Validator * McpMessageT) :=
    match sent with
    | [] => []
    | item :: rest =>
        match project_cadence_sent_item watched item with
        | Some projected => projected :: project_cadence_sent watched rest
        | None => project_cadence_sent watched rest
        end
    end.

  Definition mcp_sent_item_for_slot
      (watched : SlotT) (item : Validator * McpMessageT) : bool :=
    mcp_message_for_slot watched (snd item).

  Definition mcp_sent_for_slot
      (watched : SlotT) (sent : list (Validator * McpMessageT))
      : list (Validator * McpMessageT) :=
    List.filter (mcp_sent_item_for_slot watched) sent.

  Fixpoint project_cadence_packets
      (watched : SlotT) (packets : list CadenceProjectionSourcePacket)
      : list (Validator * McpMessageT) :=
    match packets with
    | [] => []
    | packet :: rest =>
        match project_cadence_packet_body watched packet with
        | Some sent => sent :: project_cadence_packets watched rest
        | None => project_cadence_packets watched rest
        end
    end.

  Definition project_cadence_timer_command
      (watched : SlotT) (command : timer_command CadenceTimerT)
      : option (timer_command McpTimerT) :=
    match command with
    | ScheduleTimerAt deadline (CTimerChorus tm) =>
        if mcp_timer_for_slot watched tm
        then Some (ScheduleTimerAt deadline tm)
        else None
    | ScheduleTimerAt _ (CTimerOpenSlot _) => None
    | ScheduleTimerAt _ (CTimerAcsDecide _) => None
    end.

  Fixpoint project_cadence_timer_commands
      (watched : SlotT)
      (commands : list (timer_command CadenceTimerT))
      : list (timer_command McpTimerT) :=
    match commands with
    | [] => []
    | command :: rest =>
        match project_cadence_timer_command watched command with
        | Some projected =>
            projected :: project_cadence_timer_commands watched rest
        | None => project_cadence_timer_commands watched rest
        end
    end.

  Definition cadence_event_handler_node
      (ev : CadenceProjectionSourceEvent) : option Validator :=
    match te_kind ev with
    | TimedEventDeliver packet _ _ => Some (tp_dst packet)
    | TimedEventDeliverTimers packet _ _ _ => Some (tp_dst packet)
    | TimedEventInput dst _ _ _ _ => Some dst
    | TimedEventStartup node _ _ _ => Some node
    | TimedEventTimer node _ _ _ _ => Some node
    | TimedEventDrop _ => None
    | TimedEventIdle => None
    end.

  Definition cadence_event_replay_action
      (watched : SlotT) (ev : CadenceProjectionSourceEvent)
      : list (Validator * McpMessageT) :=
    project_cadence_packets watched (event_sent_packets ev).

  Fixpoint cadence_byzantine_replay_actions
      (watched : SlotT) (v : Validator)
      (tr : list CadenceProjectionSourceEvent)
      : list (list (Validator * McpMessageT)) :=
    match tr with
    | [] => []
    | ev :: rest =>
        match cadence_event_handler_node ev with
        | Some receiver =>
            if bool_decide
                 (receiver = v /\ node_is_honest receiver = false)
            then
              cadence_event_replay_action watched ev ::
              cadence_byzantine_replay_actions watched v rest
            else cadence_byzantine_replay_actions watched v rest
        | None => cadence_byzantine_replay_actions watched v rest
        end
    end.

  Fixpoint cadence_byzantine_timer_event_count
      (v : Validator) (tr : list CadenceProjectionSourceEvent) : nat :=
    match tr with
    | [] => 0
    | ev :: rest =>
        let rest_count := cadence_byzantine_timer_event_count v rest in
        match te_kind ev with
        | TimedEventTimer receiver _ _ _ _ =>
            if bool_decide
                 (receiver = v /\ node_is_honest receiver = false)
            then S rest_count
            else rest_count
        | _ => rest_count
        end
    end.

  Variable source_trace : list CadenceProjectionSourceEvent.
  Variable watched_slot : SlotT.

  Definition CadenceByzantineReplayState : Type :=
    list (list (Validator * McpMessageT)).

  Definition cadence_replay_byzantine_init
      (v : Validator) : CadenceByzantineReplayState :=
    cadence_byzantine_replay_actions watched_slot v source_trace.

  Definition cadence_replay_byzantine_step
      (actions : CadenceByzantineReplayState)
      : list McpOutputT * CadenceByzantineReplayState *
        list (Validator * McpMessageT) :=
    match actions with
    | [] => ([], [], [])
    | sent :: rest => ([], rest, sent)
    end.

  Definition cadence_replay_byzantine_net_handler
      (_me _src : Validator) (_msg : McpMessageT)
      (actions : CadenceByzantineReplayState)
      : list McpOutputT * CadenceByzantineReplayState *
        list (Validator * McpMessageT) :=
    cadence_replay_byzantine_step actions.

  Definition cadence_replay_byzantine_input_handler
      (_me : Validator) (_inp : McpInputT)
      (actions : CadenceByzantineReplayState)
      : list McpOutputT * CadenceByzantineReplayState *
        list (Validator * McpMessageT) :=
    cadence_replay_byzantine_step actions.

  Definition cadence_replay_byzantine_startup_handler
      (me : Validator) (actions : CadenceByzantineReplayState)
      : list McpOutputT * CadenceByzantineReplayState *
        list (Validator * McpMessageT) *
        list (timer_command McpTimerT) :=
    match actions with
    | [] => ([], [], [], [])
    | sent :: rest =>
        ([], rest, sent,
         repeat
           (ScheduleTimerAt 0 (MTimerVote watched_slot))
           (cadence_byzantine_timer_event_count me source_trace))
    end.

  Definition cadence_replay_byzantine_timer_handler
      (_me : Validator) (_tm : McpTimerT)
      (actions : CadenceByzantineReplayState)
      : list McpOutputT * CadenceByzantineReplayState *
        list (Validator * McpMessageT) *
        list (timer_command McpTimerT) :=
    match actions with
    | [] => ([], [], [], [])
    | sent :: rest => ([], rest, sent, [])
    end.

  Definition CadenceProjectedMcpTimedParams : TimedParams :=
    McpTimedParams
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
      cadence_replay_byzantine_init
      cadence_replay_byzantine_net_handler
      cadence_replay_byzantine_input_handler
      cadence_replay_byzantine_startup_handler
      cadence_replay_byzantine_timer_handler
      local_clock.

  Definition CadenceProjectedMcpEvent : Type :=
    @timed_event CadenceProjectedMcpTimedParams.
  Definition CadenceProjectedMcpNetwork : Type :=
    @timed_network CadenceProjectedMcpTimedParams.
  Definition CadenceProjectedMcpPacket : Type :=
    @timed_packet CadenceProjectedMcpTimedParams.

  (** A target packet is the watched-slot Chorus body of a source packet. *)
  Definition cadence_packet_projects
      (source : CadenceProjectionSourcePacket)
      (target : CadenceProjectedMcpPacket) : Prop :=
    tp_sender target = tp_sender source /\
    tp_src target = tp_src source /\
    tp_dst target = tp_dst source /\
    tp_sent_at target = tp_sent_at source /\
    tp_body source = CMsgChorus (tp_body target) /\
    mcp_message_for_slot watched_slot (tp_body target) = true.

  (**
    Filtered correspondence between the two in-flight queues.  ACS packets and
    Chorus packets for other slots are absent from the target queue.  Packet
    identifiers are deliberately not related: each semantics allocates ids
    for the packets retained in its own queue.
  *)
  Inductive cadence_packet_queue_projects :
      list CadenceProjectionSourcePacket ->
      list CadenceProjectedMcpPacket -> Prop :=
  | CadencePacketQueueProjectsNil :
      cadence_packet_queue_projects [] []
  | CadencePacketQueueProjectsSkip source source_rest target_rest :
      project_cadence_packet_body watched_slot source = None ->
      cadence_packet_queue_projects source_rest target_rest ->
      cadence_packet_queue_projects
        (source :: source_rest) target_rest
  | CadencePacketQueueProjectsSkipTarget
      (target : CadenceProjectedMcpPacket) source_rest target_rest :
      mcp_message_for_slot watched_slot (tp_body target) = false ->
      cadence_packet_queue_projects source_rest target_rest ->
      cadence_packet_queue_projects
        source_rest (target :: target_rest)
  | CadencePacketQueueProjectsKeep
      source target source_rest target_rest :
      cadence_packet_projects source target ->
      cadence_packet_queue_projects source_rest target_rest ->
      cadence_packet_queue_projects
        (source :: source_rest) (target :: target_rest).

  Definition cadence_timer_projects
      (source : @scheduled_timer CadenceProjectionSourceTimedParams)
      (target : @scheduled_timer CadenceProjectedMcpTimedParams) : Prop :=
    st_owner target = st_owner source /\
    st_deadline target = st_deadline source /\
    exists tm,
      st_timer source = CTimerChorus tm /\
      st_timer target = tm /\
      mcp_timer_for_slot watched_slot tm = true.

  (**
    Filtered correspondence between scheduled timers.  An MCP timer for the
    watched slot is retained.  The watched slot-start timer may also be absent
    from the target: [slot_start_timer_step] drains every due proposal, so a
    delayed earlier slot-start callback can legitimately consume the target's
    watched timer while producing the same watched-slot action.
  *)
  Inductive cadence_timer_queue_projects :
      list (@scheduled_timer CadenceProjectionSourceTimedParams) ->
      list (@scheduled_timer CadenceProjectedMcpTimedParams) -> Prop :=
  | CadenceTimerQueueProjectsNil :
      cadence_timer_queue_projects [] []
  | CadenceTimerQueueProjectsSkip
      (source : @scheduled_timer CadenceProjectionSourceTimedParams)
      source_rest target_rest :
      (forall target, ~ cadence_timer_projects source target) ->
      cadence_timer_queue_projects source_rest target_rest ->
      cadence_timer_queue_projects
        (source :: source_rest) target_rest
  | CadenceTimerQueueProjectsSkipWatchedStart
      (source : @scheduled_timer CadenceProjectionSourceTimedParams)
      source_rest target_rest :
      st_timer source = CTimerChorus (MTimerSlotStart watched_slot) ->
      cadence_timer_queue_projects source_rest target_rest ->
      cadence_timer_queue_projects
        (source :: source_rest) target_rest
  | CadenceTimerQueueProjectsSkipByzantineSource
      (source : @scheduled_timer CadenceProjectionSourceTimedParams)
      source_rest target_rest :
      node_is_honest (st_owner source) = false ->
      cadence_timer_queue_projects source_rest target_rest ->
      cadence_timer_queue_projects
        (source :: source_rest) target_rest
  | CadenceTimerQueueProjectsSkipTarget
      (target : @scheduled_timer CadenceProjectedMcpTimedParams)
      source_rest target_rest :
      mcp_timer_for_slot watched_slot (st_timer target) = false ->
      cadence_timer_queue_projects source_rest target_rest ->
      cadence_timer_queue_projects
        source_rest (target :: target_rest)
  | CadenceTimerQueueProjectsSkipByzantineTarget
      (target : @scheduled_timer CadenceProjectedMcpTimedParams)
      source_rest target_rest :
      node_is_honest (st_owner target) = false ->
      cadence_timer_queue_projects source_rest target_rest ->
      cadence_timer_queue_projects
        source_rest (target :: target_rest)
  | CadenceTimerQueueProjectsKeep
      (source : @scheduled_timer CadenceProjectionSourceTimedParams)
      (target : @scheduled_timer CadenceProjectedMcpTimedParams)
      source_rest target_rest :
      cadence_timer_projects source target ->
      cadence_timer_queue_projects source_rest target_rest ->
      cadence_timer_queue_projects
        (source :: source_rest) (target :: target_rest).

  Definition proposal_is_for_watched_slot (proposal : ProposalT) : bool :=
    bool_decide (proposal_slot proposal = watched_slot).

  Definition watched_pending_proposals (st : McpLocalState) : list ProposalT :=
    List.filter proposal_is_for_watched_slot
      (@mls_pending_proposals
         Validator Payload Root Chunk MerkleProof Share Sig st).

  (**
    The part of an honest Chorus state that can affect the watched instance.
    Logs and other slots are excluded: opening a scheduled prefix deliberately
    gives the composed node different lower-slot bookkeeping from a standalone
    one-slot execution.
  *)
  Record cadence_honest_chorus_state_projects
      (source target : McpLocalState) : Prop := {
    cadence_projected_slot_state :
      get_slot_state watched_slot source =
      get_slot_state watched_slot target;
    cadence_projected_pending_proposals :
      watched_pending_proposals source = watched_pending_proposals target;
    cadence_projected_opened :
      slot_opened watched_slot source = slot_opened watched_slot target;
    cadence_projected_completed :
      slot_number_completed
        (slot_number watched_slot) (mls_completed_slots source) =
      slot_number_completed
        (slot_number watched_slot) (mls_completed_slots target);
    cadence_projected_skipped :
      slot_number_skipped
        (slot_number watched_slot) (mls_skipped_slots source) =
      slot_number_skipped
        (slot_number watched_slot) (mls_skipped_slots target);
    cadence_projected_target_pending_only :
      List.Forall
        (fun proposal => proposal_slot proposal = watched_slot)
        (mls_pending_proposals target);
  }.

  (** Source and target node states agree on the watched honest instance. *)
  Inductive cadence_node_state_projects
      (remaining_trace : list CadenceProjectionSourceEvent)
      (v : Validator) :
      @NodeState CadenceProjectionSourceTimedParams ->
      @NodeState CadenceProjectedMcpTimedParams -> Prop :=
  | CadenceHonestNodeStateProjects source target :
      node_is_honest v = true ->
      cadence_honest_chorus_state_projects (cls_chorus source) target ->
      cadence_node_state_projects
        (CadenceHonestNodeState source) (McpHonestState target)
  | CadenceByzantineNodeStateProjects source :
      node_is_honest v = false ->
      cadence_node_state_projects
        (CadenceByzantineNodeState source)
        (McpByzantineState
           (cadence_byzantine_replay_actions
              watched_slot v remaining_trace)).

  (** Full simulation invariant at a source/target network boundary. *)
  Record cadence_network_projects
      (remaining_trace : list CadenceProjectionSourceEvent)
      (source : @timed_network CadenceProjectionSourceTimedParams)
      (target : CadenceProjectedMcpNetwork) : Prop := {
    cadence_projected_time : tn_time source = tn_time target;
    cadence_projected_started : tn_started source = tn_started target;
    cadence_projected_states :
      forall v,
        cadence_node_state_projects remaining_trace v
          (tn_state source v) (tn_state target v);
    cadence_projected_packets :
      cadence_packet_queue_projects
        (tn_packets source) (tn_packets target);
    cadence_projected_timers :
      cadence_timer_queue_projects
        (tn_timers source) (tn_timers target);
  }.

End McpCadenceChorusProjection.
