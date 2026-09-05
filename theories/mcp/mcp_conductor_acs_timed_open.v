(**
  Timed replay of ACS Conductor open requests.

  The active ACS/median Conductor model is local: it emits
  [AcsCOutputScheduleOpen s not_before] requests.  The Chorus model consumes
  actual timed [MInputOpenSlot s] events.  This file defines a small executable
  replay layer for that boundary and proves that replayed open events satisfy
  [AcsConductorTimedOpenAdapter].

  This is not yet the full distributed Conductor wrapper.  It is the concrete
  timed-open handoff: every replayed open is sourced from a local ACS schedule
  output, fires after the local [not_before] deadline, and covers the watched
  schedule requests required by finite liveness.
*)

From Stdlib Require Import List.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_interface.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_public_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_liveness_proofs.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpConductorAcsTimedOpen.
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

  Variable validators : list Validator.
  Hypothesis validators_all : forall v : Validator, In v validators.
  Hypothesis validators_nodup : List.NoDup validators.

  Variable node_is_honest : Validator -> bool.

  Variable network_delta phase_gap clock_epsilon : nat.
  Variable slot_at : nat -> Slot Validator.

  Variable proposal_root : Proposal Validator Payload -> Root.
  Variable proposal_chunk : Proposal Validator Payload -> Validator -> Chunk.
  Variable proposal_merkle_proof :
    Proposal Validator Payload -> Validator -> MerkleProof.
  Variable fallback_reencoded_chunk :
    Slot Validator -> Validator -> Root -> Validator -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    Slot Validator -> Validator -> Root -> Validator -> MerkleProof.
  Variable decrypt_share : Validator -> Slot Validator -> Share.
  Variable recover_proposals :
    Slot Validator -> list (@Entry Validator Root) ->
    ProposalVector Validator Payload.
  Variable fallback_decoded_root :
    Validator -> Slot Validator -> Validator ->
    list (@VoteMessage Validator Root Chunk MerkleProof Sig) ->
    list (@ChunkMessage Validator Root Chunk MerkleProof Sig) ->
    option (Root * Sig).

  Variable sign_proposal_root : Validator -> Slot Validator -> Root -> Sig.
  Variable sign_entry : Validator -> @Entry Validator Root -> Sig.
  Variable sign_fallback_entry : Validator -> @Entry Validator Root -> Sig.
  Variable sign_fallback_slot : Validator -> Slot Validator -> Sig.
  Variable sign_commit_entries :
    Validator -> Slot Validator -> list (@Entry Validator Root) -> Sig.

  Variable valid_chunk_message :
    @ChunkMessage Validator Root Chunk MerkleProof Sig -> bool.
  Variable valid_vote_message :
    Validator -> @VoteMessage Validator Root Chunk MerkleProof Sig ->
    bool.
  Variable valid_fast_metablock :
    @MetaBlock Validator Root Sig -> bool.
  Variable valid_commit_vote :
    Validator -> @CommitVoteRecord Validator Root Share Sig -> bool.
  Variable valid_fast_commit_certificate :
    Slot Validator -> list (@Entry Validator Root) ->
    FastCommitCert -> bool.
  Variable valid_fallback_vote :
    Validator -> @FallbackVoteMessage Validator Root Sig -> bool.
  Variable valid_mvba_input : @MetaBlock Validator Root Sig -> bool.
  Variable valid_mvba_certificate :
    @MetaBlock Validator Root Sig -> MvbaCert -> bool.

  Variable try_fast_metablock :
    Slot Validator ->
    list (@VoteMessage Validator Root Chunk MerkleProof Sig) ->
    option (@MetaBlock Validator Root Sig).
  Variable try_fast_commit_certificate :
    Slot Validator ->
    list (@Entry Validator Root) ->
    list (@CommitVoteRecord Validator Root Share Sig) ->
    option FastCommitCert.
  Variable try_fallback_metablock :
    Slot Validator ->
    list (@FallbackVoteMessage Validator Root Sig) ->
    option (@MetaBlock Validator Root Sig).
  Variable fast_metablock_assignment_usable :
    forall s mb evidence,
      valid_fast_metablock mb = true ->
      metablock_slot mb = s ->
      exists reconstructed,
        fast_metablock_from_evidence
          s (metablock_evidence mb ++ evidence) = Some reconstructed /\
        valid_fast_metablock reconstructed = true.

  Variable byzantine_init : Validator -> ByzantineData.
  Variable byzantine_net_handler :
    Validator -> Validator ->
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ->
    ByzantineData ->
    list (@McpOutput Validator Payload Root Sig) * ByzantineData *
    list (Validator *
      @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert).
  Variable byzantine_input_handler :
    Validator ->
    @McpInput Validator Payload Root Sig MvbaCert ->
    ByzantineData ->
    list (@McpOutput Validator Payload Root Sig) * ByzantineData *
    list (Validator *
      @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert).
  Variable byzantine_startup_handler :
    Validator -> ByzantineData ->
    list (@McpOutput Validator Payload Root Sig) * ByzantineData *
    list (Validator *
      @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert) *
    list (timer_command (@McpTimer Validator)).
  Variable byzantine_timer_handler :
    Validator -> @McpTimer Validator -> ByzantineData ->
    list (@McpOutput Validator Payload Root Sig) * ByzantineData *
    list (Validator *
      @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert) *
    list (timer_command (@McpTimer Validator)).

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

  Let SlotT : Type := Slot Validator.
  Let LogT : Type := @McpLog Validator Payload.
  Let McpEventT : Type := @timed_event McpTimedParamsT.
  Let McpNetworkT : Type := @timed_network McpTimedParamsT.
  Let AcsEventT : Type := @AcsConductorEvent Validator.
  Let ScheduleKeyT : Type := SlotT * LocalTime.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let McpInitialLocalStateT : McpLocalStateT :=
    @initial_mcp_local_state
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let McpSafetyModuleEnvironmentT : Prop :=
    @McpSafetyModuleEnvironment
      Validator Payload Root Share Sig FastCommitCert MvbaCert
      _ _ _ validators network_delta slot_at recover_proposals
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_certificate.

  (**
    One concrete replay of a local ACS schedule request as a timed MCP open
    input.  [replay_log_after_open] is the log snapshot emitted by the honest
    [MInputOpenSlot] handler after it opens the slot and skips lower unresolved
    slots.
  *)
  Record AcsTimedOpenReplayEntry : Type := mkAcsTimedOpenReplayEntry {
    (* Honest validator whose local Conductor scheduled and replays the open. *)
    replay_validator : Validator;
    (* Slot opened by this replay event. *)
    replay_slot : SlotT;
    (* Local-clock deadline requested by [AcsCOutputScheduleOpen]. *)
    replay_not_before : LocalTime;
    (* Global physical timestamp of the replayed MCP input event. *)
    replay_time : GlobalTime;
    (* Log snapshot emitted together with [MOutputOpened]. *)
    replay_log_after_open : LogT;
  }.

  Definition acs_timed_open_replay_event
      (entry : AcsTimedOpenReplayEntry) : McpEventT :=
    {|
      te_time := replay_time entry;
      te_kind :=
        @TimedEventInput McpTimedParamsT
          (replay_validator entry)
          (MInputOpenSlot (replay_slot entry))
          [ MOutputOpened (replay_slot entry);
            MOutputLog (replay_log_after_open entry) ]
          []
          (slot_phase_timer_commands
             network_delta phase_gap clock_epsilon (replay_slot entry));
    |}.

  (**
    Local realizability condition for the replayed open event.

    A replay entry records the log snapshot that the timed MCP input event
    emits together with [MOutputOpened].  This legacy replay event contains no
    packets, so realizability additionally requires that the paper-faithful
    pre-participation receive buffer has no work to release.  The executable
    Cadence product does not impose this restriction: its real open input emits
    the replay packets returned by the Chorus handler.
  *)
  Definition acs_timed_open_entry_realizable_from_state
      (st : McpLocalStateT) (entry : AcsTimedOpenReplayEntry) : Prop :=
    slot_opened (replay_slot entry) st = false /\
    slot_resolved (replay_slot entry) st = false /\
    finalization_certificate_for
      (replay_slot entry)
      (mls_finalization_certificates
         (add_open_slot (replay_slot entry) st)) = None /\
    replay_log_after_open entry =
      mls_log (open_slot_and_skip_lower (replay_slot entry) st) /\
    buffered_messages_for_replay
      (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      (replay_validator entry) (replay_slot entry)
      (get_slot_state
         (replay_slot entry)
         (open_slot_and_skip_lower (replay_slot entry) st)) = [].

  Lemma acs_timed_open_entry_realizable_initial_state
      (entry : AcsTimedOpenReplayEntry) :
    replay_log_after_open entry =
      mls_log
        (open_slot_and_skip_lower
           (replay_slot entry) McpInitialLocalStateT) ->
    acs_timed_open_entry_realizable_from_state
      McpInitialLocalStateT entry.
  Proof.
    intros Hlog.
    unfold acs_timed_open_entry_realizable_from_state.
    split.
    {
      reflexivity.
    }
    split.
    {
      reflexivity.
    }
    split.
    {
      reflexivity.
    }
    split.
    {
      exact Hlog.
    }
    {
      assert
        (Hget :
          get_slot_state
            (replay_slot entry)
            (open_slot_and_skip_lower
               (replay_slot entry) McpInitialLocalStateT) =
          initial_slot_state (replay_slot entry)).
      {
        unfold McpInitialLocalStateT, initial_mcp_local_state.
        unfold open_slot_and_skip_lower, mark_skipped_many, add_open_slot,
          slot_opened, get_slot_state, put_slot_state,
          lookup_slot_state, upsert_slot_state.
        cbn.
        case_bool_decide; [ reflexivity | congruence ].
      }
      rewrite Hget.
      reflexivity.
    }
  Qed.

  Lemma acs_timed_open_entry_realizable_honest_handler
      (st : McpLocalStateT) (entry : AcsTimedOpenReplayEntry) :
    acs_timed_open_entry_realizable_from_state st entry ->
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals
      sign_fallback_entry sign_commit_entries
      valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate
      (replay_validator entry)
      (MInputOpenSlot (replay_slot entry))
      st =
      ([ MOutputOpened (replay_slot entry);
         MOutputLog (replay_log_after_open entry) ],
       open_slot_and_skip_lower (replay_slot entry) st,
       []) /\
    honest_input_timer_commands (MvbaCert:=MvbaCert)
      network_delta phase_gap clock_epsilon
      (replay_validator entry)
      (MInputOpenSlot (replay_slot entry))
      st =
      slot_phase_timer_commands
        network_delta phase_gap clock_epsilon (replay_slot entry).
  Proof.
    intros [Hopened [Hresolved [Hcertificate [Hlog Hreplay]]]].
    assert (Hnone :
      forall certificates (state : McpLocalStateT),
        finalization_certificate_for (replay_slot entry) certificates = None ->
        ready_finalization_certificate_for
          validators sign_fallback_entry sign_commit_entries
          valid_commit_vote valid_fast_commit_certificate
          (replay_slot entry) state certificates = None).
    {
      induction certificates as [|cert rest IH]; intros state Hmissing;
        simpl in *; [reflexivity |].
      destruct (bool_decide (retained_finalization_slot cert = replay_slot entry));
        simpl in *; [discriminate |].
      exact (IH state Hmissing).
    }
    simpl.
    unfold honest_open_slot_handler.
    rewrite Hopened, Hresolved.
    simpl.
    rewrite Hnone by exact Hcertificate.
    split.
    {
      rewrite Hlog, Hreplay.
      reflexivity.
    }
    {
      reflexivity.
    }
  Qed.

  (**
    Network state produced by the timed input constructor when a replayed open
    runs from a matching honest local state.  The open sends no packets, leaves
    the packet queue and next packet id unchanged, updates only the validator's
    local state, and installs the phase timers scheduled by [MInputOpenSlot].
  *)
  Definition acs_timed_open_entry_post_network
      (net : McpNetworkT) (st : McpLocalStateT)
      (entry : AcsTimedOpenReplayEntry) : McpNetworkT :=
    Lens.set _tn_next_id (tn_next_id net)
      (Lens.set _tn_timers
         (@apply_timer_commands McpTimedParamsT
            (replay_validator entry)
            (slot_phase_timer_commands
               network_delta phase_gap clock_epsilon
               (replay_slot entry))
            (tn_timers net))
         (Lens.set _tn_packets (tn_packets net)
            (Lens.set _tn_state
               (@update_node_state McpTimedParamsT
                  (tn_state net) (replay_validator entry)
                  (McpHonestState
                     (open_slot_and_skip_lower
                        (replay_slot entry) st)))
               (Lens.set _tn_time (replay_time entry) net)))).

  (**
    A locally realizable replay entry is an actual timed MCP input step from a
    matching honest pre-state.  The step sends no packets and schedules exactly
    the four slot-phase timers from the honest open-slot handler.

    This is the executable half of the replay boundary.  A full Conductor
    wrapper proof still has to show that the network state before each replayed
    open satisfies [acs_timed_open_entry_realizable_from_state].
  *)
  Lemma acs_timed_open_entry_realizable_timed_step
      (net : McpNetworkT) (st : McpLocalStateT)
      (entry : AcsTimedOpenReplayEntry) :
    In (replay_validator entry) (tn_started net) ->
    tn_state net (replay_validator entry) =
      McpHonestState st ->
    tn_time net < replay_time entry ->
    acs_timed_open_entry_realizable_from_state st entry ->
    @timed_step McpTimedParamsT net
      (acs_timed_open_entry_post_network net st entry)
      (acs_timed_open_replay_event entry).
  Proof.
    intros Hstarted Hstate Htime Hrealizable.
    destruct
      (acs_timed_open_entry_realizable_honest_handler
         (st:=st) (entry:=entry) Hrealizable)
      as [Hhandler Htimers].
    unfold acs_timed_open_entry_post_network, acs_timed_open_replay_event.
    eapply TimedStepInputTimers
      with
        (outputs :=
           [ MOutputOpened (replay_slot entry);
             MOutputLog (replay_log_after_open entry) ])
        (d :=
           McpHonestState
             (open_slot_and_skip_lower (replay_slot entry) st))
        (sent := [])
        (timer_commands :=
           slot_phase_timer_commands
             network_delta phase_gap clock_epsilon (replay_slot entry))
        (new_packets := [])
        (next_id' := tn_next_id net).
    {
      exact Htime.
    }
    {
      exact Hstarted.
    }
    {
      change
        (mcp_input_handler
           validators decrypt_share recover_proposals
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate byzantine_input_handler
           (replay_validator entry)
           (MInputOpenSlot (replay_slot entry))
           (tn_state net (replay_validator entry)) =
         ([MOutputOpened (replay_slot entry);
           MOutputLog (replay_log_after_open entry)],
          McpHonestState
            (open_slot_and_skip_lower (replay_slot entry) st),
          [])).
      rewrite Hstate.
      cbn [mcp_input_handler].
      rewrite Hhandler.
      reflexivity.
    }
    {
      change
        (mcp_input_timer_commands
           (MvbaCert:=MvbaCert) (ByzantineData:=ByzantineData)
           network_delta phase_gap clock_epsilon
           (replay_validator entry)
           (MInputOpenSlot (replay_slot entry))
           (tn_state net (replay_validator entry)) =
         slot_phase_timer_commands
           network_delta phase_gap clock_epsilon (replay_slot entry)).
      rewrite Hstate.
      cbn [mcp_input_timer_commands].
      exact Htimers.
    }
    {
      reflexivity.
    }
  Qed.

  (**
    A finite replay plan is executable from [net] to [net'] when every entry is
    realizable from the network produced by the previous entry.  This predicate
    keeps the remaining distributed-wrapper obligation explicit: the wrapper
    must provide prior node startup, the honest pre-state, strict timestamp
    increase, and local open-slot realizability for each replayed open.
  *)
  Fixpoint acs_timed_open_replay_realizable_execution
      (net net' : McpNetworkT)
      (entries : list AcsTimedOpenReplayEntry) : Prop :=
    match entries with
    | [] => net' = net
    | entry :: rest =>
        exists st,
          In (replay_validator entry) (tn_started net) /\
          tn_state net (replay_validator entry) = McpHonestState st /\
          tn_time net < replay_time entry /\
          acs_timed_open_entry_realizable_from_state st entry /\
          acs_timed_open_replay_realizable_execution
            (acs_timed_open_entry_post_network net st entry) net' rest
    end.

  Definition acs_timed_open_replay_trace
      (entries : list AcsTimedOpenReplayEntry) : list McpEventT :=
    List.map acs_timed_open_replay_event entries.

  Lemma acs_timed_open_replay_realizable_execution_step_star
      (net net' : McpNetworkT)
      (entries : list AcsTimedOpenReplayEntry) :
    acs_timed_open_replay_realizable_execution net net' entries ->
    @timed_step_star McpTimedParamsT
      net net' (acs_timed_open_replay_trace entries).
  Proof.
    revert net.
    induction entries as [| entry rest IH]; intros net Hexec.
    {
      simpl in Hexec.
      subst net'.
      constructor.
    }
    {
      simpl in Hexec.
      destruct Hexec as
        [st [Hstarted [Hstate [Htime [Hrealizable Hrest]]]]].
      simpl.
      eapply TimedStepStarStep.
      {
        eapply acs_timed_open_entry_realizable_timed_step; eauto.
      }
      {
        apply IH.
        exact Hrest.
      }
    }
  Qed.

  Definition acs_timed_open_replay_key
      (entry : AcsTimedOpenReplayEntry) : ScheduleKeyT :=
    (replay_slot entry, replay_not_before entry).

  Definition acs_timed_open_schedule_output_keys
      (ev : AcsEventT) : list ScheduleKeyT :=
    List.flat_map
      (fun out =>
         match out with
         | AcsCOutputScheduleOpen s not_before => [(s, not_before)]
         | AcsCOutputAcsPropose _ _ => []
         end)
      (acs_event_outputs ev).

  (**
    All local ACS schedule-open requests in a local Conductor trace, represented
    by the key that the timed replay uses to match a replay entry back to its
    source request.
  *)
  Definition acs_timed_open_schedule_keys
      (tr : list AcsEventT) : list ScheduleKeyT :=
    List.flat_map acs_timed_open_schedule_output_keys tr.

  Definition acs_timed_open_entry_sourced
      (local_tr : Validator -> list AcsEventT)
      (entry : AcsTimedOpenReplayEntry) : Prop :=
    exists acs_ev,
      In acs_ev (local_tr (replay_validator entry)) /\
      acs_conductor_event_output
        (AcsCOutputScheduleOpen
           (replay_slot entry) (replay_not_before entry))
        acs_ev.

  Definition acs_timed_open_entry_wf
      (local_tr : Validator -> list AcsEventT)
      (entry : AcsTimedOpenReplayEntry) : Prop :=
    honest_node node_is_honest (replay_validator entry) /\
    acs_timed_open_entry_sourced local_tr entry /\
    replay_not_before entry <=
      local_clock (replay_validator entry) (replay_time entry).

  Definition acs_timed_open_replay_wf
      (local_tr : Validator -> list AcsEventT)
      (entries : list AcsTimedOpenReplayEntry) : Prop :=
    forall entry,
      In entry entries ->
      acs_timed_open_entry_wf local_tr entry.

  (**
    Per-validator cardinality bound on the concrete replay plan.  This is the
    list-level counterpart of the paper's bounded active-slot Conductor
    property: any duplicate-free set of slots replayed for one validator has
    size at most [bound].  The lemma below turns this concrete replay fact into
    [mcp_honest_active_slot_bound] for the replay-generated MCP trace.
  *)
  Definition acs_timed_open_replay_slot_bound
      (entries : list AcsTimedOpenReplayEntry) (bound : nat) : Prop :=
    forall v slots,
      List.NoDup slots ->
      (forall s,
        In s slots ->
        exists entry,
          In entry entries /\
          replay_validator entry = v /\
          replay_slot entry = s) ->
      length slots <= bound.

  (**
    A more concrete sufficient condition for
    [acs_timed_open_replay_slot_bound]: simply count how many replay entries
    the scheduler planned for each validator.  Duplicate entries only make this
    count larger, so this is conservative and does not require a separate
    duplicate-free invariant over the replay plan.
  *)
  Definition acs_timed_open_replay_count_bound
      (entries : list AcsTimedOpenReplayEntry) (bound : nat) : Prop :=
    forall v,
      length
        (List.filter
           (fun entry => bool_decide (replay_validator entry = v))
           entries) <= bound.

  (**
    The replay layer should not turn one ACS schedule-open request into several
    MCP open inputs.  This condition is local to the replay wrapper: for each
    validator, the source key [(slot, not_before)] occurs at most once among
    its replay entries.
  *)
  Definition acs_timed_open_replay_keys_unique
      (entries : list AcsTimedOpenReplayEntry) : Prop :=
    forall v,
      List.NoDup
        (List.map acs_timed_open_replay_key
          (List.filter
             (fun entry => bool_decide (replay_validator entry = v))
             entries)).

  (**
    Replay entries should also be unique by slot for each validator when the
    replay is used as a finite liveness witness.  The executable MCP handler
    itself deduplicates repeated opens, so a replay trace that emits
    [MOutputOpened s] twice for the same validator and slot would not be an
    honest handler trace.
  *)
  Definition acs_timed_open_replay_slots_unique
      (entries : list AcsTimedOpenReplayEntry) : Prop :=
    forall v,
      List.NoDup
        (List.map replay_slot
          (List.filter
             (fun entry => bool_decide (replay_validator entry = v))
             entries)).

  (**
    The finite replay used by a watched liveness window contains only watched
    slots.  This is intentionally a finite-window predicate: total Conductor
    schedule requests grow over a long execution even when active concurrency
    remains bounded.
  *)
  Definition acs_timed_open_replay_entries_in_watched
      (watched_slots : list SlotT)
      (entries : list AcsTimedOpenReplayEntry) : Prop :=
    forall entry,
      In entry entries ->
      In (replay_slot entry) watched_slots.

  (**
    Replay-local prefix discipline for pure open traces.

    If a replay entry opens a watched slot [s], no earlier replay entry for the
    same validator may have opened a lower positive slot number.  In a pure
    open replay, later higher-slot openings can only resolve lower slots by
    implicit skipping; they cannot complete a lower slot.  Therefore this
    condition is the replay-side fact needed to derive the paper's finite
    prefix-resolution obligation without assuming it directly.
  *)
  Definition acs_timed_open_replay_no_lower_open_before_watched
      (watched_slots : list SlotT)
      (entries : list AcsTimedOpenReplayEntry) : Prop :=
    forall s v slot_no entry entry_lower,
      In s watched_slots ->
      0 < slot_no ->
      slot_no < slot_number s ->
      In entry entries ->
      replay_validator entry = v ->
      replay_slot entry = s ->
      In entry_lower entries ->
      replay_validator entry_lower = v ->
      slot_number (replay_slot entry_lower) = slot_no ->
      replay_time entry_lower < replay_time entry ->
      False.

  (**
    Operational replay-order condition that implies
    [acs_timed_open_replay_no_lower_open_before_watched].

    For each validator, if this pure open replay opens a watched slot [s], then
    every replay entry for a smaller positive slot number must occur no earlier
    than the watched-slot open.  This is intentionally a skip-only replay
    shortcut: the replay trace has no slot-completion outputs, so a smaller
    slot opened earlier would remain unresolved in this trace.  A full timed
    Conductor wrapper with completion events should instead prove prefix
    resolution directly from "completed or skipped" evidence.
  *)
  Definition acs_timed_open_replay_watched_prefix_ordered
      (watched_slots : list SlotT)
      (entries : list AcsTimedOpenReplayEntry) : Prop :=
    forall s v slot_no entry entry_lower,
      In s watched_slots ->
      0 < slot_no ->
      slot_no < slot_number s ->
      In entry entries ->
      replay_validator entry = v ->
      replay_slot entry = s ->
      In entry_lower entries ->
      replay_validator entry_lower = v ->
      slot_number (replay_slot entry_lower) = slot_no ->
      replay_time entry <= replay_time entry_lower.

  Lemma acs_timed_open_replay_no_lower_from_watched_prefix_ordered
      watched_slots entries :
    acs_timed_open_replay_watched_prefix_ordered watched_slots entries ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries.
  Proof.
    intros Hordered s v slot_no entry entry_lower
      Hwatched Hpositive Hlower HinEntry Hv Hs HinLower HvLower
      HslotLower Hbefore.
    pose proof
      (Hordered s v slot_no entry entry_lower
         Hwatched Hpositive Hlower HinEntry Hv Hs HinLower HvLower
         HslotLower)
      as Hnot_before.
    lia.
  Qed.

  (**
    ACS-side schedule-output count bound.  This is closer to the Conductor
    invariant than [acs_timed_open_replay_count_bound]: it counts the local
    schedule requests emitted by ACS/median Conductor before the timed replay
    turns them into MCP open inputs.
  *)
  Definition acs_timed_open_schedule_count_bound
      (local_tr : Validator -> list AcsEventT) (bound : nat) : Prop :=
    forall v,
      length (acs_timed_open_schedule_keys (local_tr v)) <= bound.

  (**
    Coverage condition for the finite watched set used by MCP liveness.  It is
    deliberately only about the timed-open scheduler: for every watched local
    schedule request, there is a concrete replay entry by the Conductor-open
    lag deadline.
  *)
  Definition acs_timed_open_replay_covers_watched
      (GST ell conductor_open_lag : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list AcsEventT)
      (entries : list AcsTimedOpenReplayEntry) : Prop :=
    forall s v not_before,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_conductor_scheduled_in_trace (local_tr v) s not_before ->
      exists entry,
        In entry entries /\
        replay_validator entry = v /\
        replay_slot entry = s /\
        replay_not_before entry = not_before /\
        replay_time entry <= slot_start network_delta s + conductor_open_lag.

  Lemma acs_timed_open_replay_event_input entry :
    mcp_open_slot_input_event
      (replay_validator entry) (replay_slot entry)
      (acs_timed_open_replay_event entry).
  Proof.
    unfold mcp_open_slot_input_event, event_input,
      acs_timed_open_replay_event.
    simpl.
    split; reflexivity.
  Qed.

  Lemma acs_timed_open_replay_event_output_opened entry :
    mcp_event_outputs
      (replay_validator entry) (MOutputOpened (replay_slot entry))
      (acs_timed_open_replay_event entry).
  Proof.
    unfold mcp_event_outputs, acs_timed_open_replay_event.
    simpl.
    split.
    {
      reflexivity.
    }
    {
      left.
      reflexivity.
    }
  Qed.

  Lemma acs_timed_open_replay_opened_by_time_entry
      entries t v s :
    mcp_slot_opened_by_time
      (acs_timed_open_replay_trace entries) t v s ->
    exists entry,
      In entry entries /\
      replay_validator entry = v /\
      replay_slot entry = s /\
      replay_time entry <= t.
  Proof.
    intros Hopened.
    destruct Hopened as [ev [Hin [Htime Hout]]].
    unfold acs_timed_open_replay_trace in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [entry [Hev HinEntry]].
    subst ev.
    unfold mcp_event_outputs, acs_timed_open_replay_event in Hout.
    simpl in Hout.
    destruct Hout as [Hv Hout].
    destruct Hout as [Hopened | [Hlog | Hnil]].
    {
      inversion Hopened.
      subst v s.
      exists entry.
      repeat split; assumption.
    }
    {
      discriminate Hlog.
    }
    {
      contradiction.
    }
  Qed.

  Lemma acs_timed_open_singleton_replay_opened_by_time_eq
      entry t v s :
    mcp_slot_opened_by_time
      (acs_timed_open_replay_trace [entry]) t v s ->
    v = replay_validator entry /\ s = replay_slot entry.
  Proof.
    intros Hopened.
    destruct
      (acs_timed_open_replay_opened_by_time_entry
         [entry] (t:=t) (v:=v) (s:=s) Hopened)
      as [entry' [Hin [Hv [Hs _Htime]]]].
    simpl in Hin.
    destruct Hin as [Hentry | []].
    subst entry'.
    split.
    {
      symmetry.
      exact Hv.
    }
    {
      symmetry.
      exact Hs.
    }
  Qed.

  Lemma acs_timed_open_replay_no_completed_by_time
      entries t v slot_no :
    ~ mcp_slot_completed_by_time
        (acs_timed_open_replay_trace entries) t v slot_no.
  Proof.
    intros Hcompleted.
    destruct Hcompleted as [ev [Hin [_Htime Hout]]].
    unfold acs_timed_open_replay_trace in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [entry [Hev _HinEntry]].
    subst ev.
    unfold mcp_event_outputs, acs_timed_open_replay_event in Hout.
    simpl in Hout.
    destruct Hout as [_Hv Hout].
    destruct Hout as [Hopened | [Hlog | Hnil]].
    {
      discriminate Hopened.
    }
    {
      discriminate Hlog.
    }
    {
      contradiction.
    }
  Qed.

  Lemma acs_timed_open_replay_prefix_resolution_from_no_lower_open_before
      GST ell conductor_open_lag mvba_latency watched_slots local_tr entries :
    @acs_watched_slots_scheduled
      Validator node_is_honest network_delta
      GST ell watched_slots local_tr ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots local_tr entries ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    mcp_paper_orchestrator_prefix_resolution
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_timed_open_replay_trace entries).
  Proof.
    intros Hscheduled Hcovers Hno_lower
      s v slot_no Hwatched Heligible Hhonest Hpositive Hlower.
    destruct (Hscheduled s v Hwatched Heligible Hhonest)
      as [not_before Hscheduled_in_trace].
    destruct
      (Hcovers s v not_before
         Hwatched Heligible Hhonest Hscheduled_in_trace)
      as [entry [HinEntry [Hv [Hs [_Hnot_before Htime]]]]].
    right.
    exists s, (acs_timed_open_replay_event entry).
    subst v s.
    split.
    {
      exact Hlower.
    }
    split.
    {
      unfold acs_timed_open_replay_trace.
      apply in_map.
      exact HinEntry.
    }
    split.
    {
      unfold mcp_liveness_observation_deadline.
      simpl.
      lia.
    }
    split.
    {
      apply acs_timed_open_replay_event_output_opened.
    }
    {
      assert
        (HnotLower :
          ~ exists lower ev_lower,
            slot_number lower = slot_no /\
            In ev_lower (acs_timed_open_replay_trace entries) /\
            te_time ev_lower < te_time (acs_timed_open_replay_event entry) /\
            mcp_event_outputs
              (replay_validator entry) (MOutputOpened lower) ev_lower).
      {
        intros Hbad.
        destruct Hbad as [lower [ev_lower [Hslot [HinLowerEvent
          [Hbefore HoutLower]]]]].
        assert
          (HopenedLower :
            mcp_slot_opened_by_time
              (acs_timed_open_replay_trace entries)
              (te_time ev_lower) (replay_validator entry) lower).
        {
          exists ev_lower.
          split.
          {
            exact HinLowerEvent.
          }
          split.
          {
            apply Nat.le_refl.
          }
          {
            exact HoutLower.
          }
        }
        destruct
          (acs_timed_open_replay_opened_by_time_entry
             entries HopenedLower)
          as [entry_lower [HinEntryLower
            [HvLower [HsLower HtimeLower]]]].
        eapply Hno_lower.
        {
          exact Hwatched.
        }
        {
          exact Hpositive.
        }
        {
          exact Hlower.
        }
        {
          exact HinEntry.
        }
        {
          reflexivity.
        }
        {
          reflexivity.
        }
        {
          exact HinEntryLower.
        }
        {
          exact HvLower.
        }
        {
          rewrite HsLower.
          exact Hslot.
        }
        {
          simpl in Hbefore.
          lia.
        }
      }
      assert
        (HnotCompleted :
          ~ exists ev_completed,
            In ev_completed (acs_timed_open_replay_trace entries) /\
            te_time ev_completed < te_time (acs_timed_open_replay_event entry) /\
            mcp_event_outputs
              (replay_validator entry)
              (MOutputCompleted slot_no) ev_completed).
      {
        intros Hbad.
        destruct Hbad as [ev_completed [HinCompleted
          [Hbefore HoutCompleted]]].
        eapply
          (acs_timed_open_replay_no_completed_by_time
             entries
             (t:=replay_time entry)
             (v:=replay_validator entry)
             (slot_no:=slot_no)).
        exists ev_completed.
        split.
        {
          exact HinCompleted.
        }
        split.
        {
          unfold acs_timed_open_replay_event in Hbefore.
          simpl in Hbefore.
          apply Nat.lt_le_incl.
          exact Hbefore.
        }
        {
          exact HoutCompleted.
        }
      }
      split.
      {
        exact HnotLower.
      }
      {
        exact HnotCompleted.
      }
    }
  Qed.

  Lemma acs_timed_open_singleton_replay_prefix_agreement
      entry :
    mcp_paper_orchestrator_prefix_agreement
      (acs_timed_open_replay_trace [entry]).
  Proof.
    intros v_resolved v_skip t_resolved t_skip slot_no
      _HresolvedHonest _HskipHonest Hresolved Hskipped.
    destruct Hresolved as [Hopened | Hcompleted].
    {
      destruct Hopened as [s [Hslot Hopened]].
      destruct
        (acs_timed_open_singleton_replay_opened_by_time_eq Hopened)
        as [_Hv_resolved Hs].
      subst s.
      destruct Hskipped as [higher [ev [Hlt [_Hin [Htime
        [Hout _Hrest]]]]]].
      assert
        (mcp_slot_opened_by_time
           (acs_timed_open_replay_trace [entry]) t_skip v_skip higher)
        as Hhigher_opened.
      {
        exists ev.
        repeat split; assumption.
      }
      destruct
        (acs_timed_open_singleton_replay_opened_by_time_eq Hhigher_opened)
        as [_Hv_skip Hhigher].
      subst higher.
      lia.
    }
    {
      exact
        (acs_timed_open_replay_no_completed_by_time
           [entry] (t:=t_resolved) (v:=v_resolved) (slot_no:=slot_no)
           Hcompleted).
    }
  Qed.

  Lemma acs_timed_open_singleton_first_slot_prefix_resolution
      entry GST ell conductor_open_lag mvba_latency :
    slot_number (replay_slot entry) = 1 ->
    mcp_paper_orchestrator_prefix_resolution
      GST ell conductor_open_lag mvba_latency
      [replay_slot entry] (acs_timed_open_replay_trace [entry]).
  Proof.
    intros Hfirst s v slot_no Hin _Heligible _Hhonest Hpositive Hlower.
    simpl in Hin.
    destruct Hin as [Hs | []].
    subst s.
    rewrite Hfirst in Hlower.
    lia.
  Qed.

  Lemma acs_timed_open_replay_active_slot_bound
      entries bound :
    acs_timed_open_replay_slot_bound entries bound ->
    mcp_honest_active_slot_bound
      (acs_timed_open_replay_trace entries) bound.
  Proof.
    intros Hbound v t active_slots _Hhonest Hnodup Hactive.
    apply (Hbound v active_slots Hnodup).
    intros s Hin.
    destruct (Hactive s Hin) as [Hopened _Hnot_completed].
    destruct
      (@acs_timed_open_replay_opened_by_time_entry
         entries t v s Hopened)
      as [entry [HinEntry [Hv [Hs _Htime]]]].
    exists entry.
    repeat split; assumption.
  Qed.

  Lemma acs_timed_open_replay_slot_bound_from_count
      entries bound :
    acs_timed_open_replay_count_bound entries bound ->
    acs_timed_open_replay_slot_bound entries bound.
  Proof.
    intros Hcount v slots Hnodup Hslots.
    eapply Nat.le_trans.
    {
      eapply NoDup_incl_length.
      {
        exact Hnodup.
      }
      {
        unfold incl.
        intros s Hin.
        destruct (Hslots s Hin) as [entry [HinEntry [Hv Hs]]].
        subst s.
        apply
          (in_map replay_slot
             (List.filter
                (fun entry0 =>
                   bool_decide (replay_validator entry0 = v))
                entries)
             entry).
        apply List.filter_In.
        split.
        {
          exact HinEntry.
        }
        {
          change (bool_decide (replay_validator entry = v) = true).
          apply bool_decide_eq_true_2.
          exact Hv.
        }
      }
    }
    {
      rewrite List.length_map.
      apply Hcount.
    }
  Qed.

  Lemma acs_timed_open_replay_count_bound_from_watched_slots
      watched_slots entries :
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    acs_timed_open_replay_count_bound entries (length watched_slots).
  Proof.
    intros Hnodup Hwatched Hunique v.
    set
      (entries_for_v :=
         List.filter
           (fun entry => bool_decide (replay_validator entry = v))
           entries).
    rewrite <- (List.length_map replay_slot entries_for_v).
    eapply NoDup_incl_length.
    {
      change
        (List.NoDup (List.map replay_slot entries_for_v)).
      apply Hunique.
    }
    {
      unfold incl.
      intros s Hin.
      apply in_map_iff in Hin.
      destruct Hin as [entry [Hs HinEntryForV]].
      subst s.
      unfold entries_for_v in HinEntryForV.
      apply List.filter_In in HinEntryForV.
      destruct HinEntryForV as [HinEntry _Hvalidator].
      exact (Hwatched entry HinEntry).
    }
  Qed.

  Lemma acs_timed_open_schedule_key_in_trace
      local_tr ev s not_before :
    In ev local_tr ->
    acs_conductor_event_output (AcsCOutputScheduleOpen s not_before) ev ->
    In (s, not_before) (acs_timed_open_schedule_keys local_tr).
  Proof.
    intros Hin Hout.
    unfold acs_timed_open_schedule_keys.
    apply in_flat_map.
    exists ev.
    split.
    {
      exact Hin.
    }
    {
      unfold acs_timed_open_schedule_output_keys.
      apply in_flat_map.
      exists (AcsCOutputScheduleOpen s not_before).
      split.
      {
        exact Hout.
      }
      {
        simpl.
        left.
        reflexivity.
      }
    }
  Qed.

  Lemma acs_timed_open_replay_count_bound_from_schedule_count
      local_tr entries bound :
    acs_timed_open_replay_wf local_tr entries ->
    acs_timed_open_replay_keys_unique entries ->
    acs_timed_open_schedule_count_bound local_tr bound ->
    acs_timed_open_replay_count_bound entries bound.
  Proof.
    intros Hwf Hunique Hschedule_count v.
    set
      (entries_for_v :=
         List.filter
           (fun entry => bool_decide (replay_validator entry = v))
           entries).
    rewrite <-
      (List.length_map acs_timed_open_replay_key entries_for_v).
    eapply Nat.le_trans.
    {
      eapply
        (NoDup_incl_length
           (l:=List.map acs_timed_open_replay_key entries_for_v)
           (l':=acs_timed_open_schedule_keys (local_tr v))).
      {
        change
          (List.NoDup
             (List.map acs_timed_open_replay_key entries_for_v)).
        apply Hunique.
      }
      {
        unfold incl.
        intros key HinKey.
        apply in_map_iff in HinKey.
        destruct HinKey as [entry [Hkey HinEntryForV]].
        subst key.
        unfold entries_for_v in HinEntryForV.
        apply List.filter_In in HinEntryForV.
        destruct HinEntryForV as [HinEntry Hvalidator].
        change (bool_decide (replay_validator entry = v) = true)
          in Hvalidator.
        apply bool_decide_eq_true_1 in Hvalidator.
        destruct (Hwf entry HinEntry) as [_Hhonest [Hsourced _Hdue]].
        unfold acs_timed_open_entry_sourced in Hsourced.
        destruct Hsourced as [acs_ev [HinAcs Hout]].
        subst v.
        unfold acs_timed_open_replay_key.
        exact
          (acs_timed_open_schedule_key_in_trace
             (local_tr (replay_validator entry))
             acs_ev (replay_slot entry) (replay_not_before entry)
             HinAcs Hout).
      }
    }
    {
      apply Hschedule_count.
    }
  Qed.

  Lemma acs_timed_open_replay_open_output_source
      local_tr entries v s ev :
    acs_timed_open_replay_wf local_tr entries ->
    In ev (acs_timed_open_replay_trace entries) ->
    mcp_event_outputs v (MOutputOpened s) ev ->
    exists acs_ev not_before,
      In acs_ev (local_tr v) /\
      acs_conductor_event_output
        (AcsCOutputScheduleOpen s not_before) acs_ev /\
      not_before <= local_clock v (te_time ev).
  Proof.
    intros Hwf Hin Hout.
    unfold acs_timed_open_replay_trace in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [entry [Hev HinEntry]].
    subst ev.
    unfold mcp_event_outputs, acs_timed_open_replay_event in Hout.
    simpl in Hout.
    destruct Hout as [Hv Hout].
    destruct Hout as [Hopened | [Hlog | Hnil]].
    {
      inversion Hopened.
      subst v s.
      destruct (Hwf entry HinEntry) as [_Hhonest [Hsourced Hdue]].
      destruct Hsourced as [acs_ev [HacsIn HacsOut]].
      exists acs_ev, (replay_not_before entry).
      split.
      {
        exact HacsIn.
      }
      split.
      {
        exact HacsOut.
      }
      {
        exact Hdue.
      }
    }
    {
      discriminate Hlog.
    }
    {
      contradiction.
    }
  Qed.

  (**
    Safety-side replay bridge.  Unlike [AcsConductorTimedOpenAdapter], this
    theorem does not require finite watched-slot coverage: to prove scheduled
    openings for safety, it is enough that every replayed open came from a
    local ACS schedule output and local ACS safety says schedule outputs are
    canonical.
  *)
  Theorem mcp_paper_orchestrator_safety_from_replay
      (cfg : @AcsConductorConfig Validator)
      (local_tr : Validator -> list AcsEventT)
      (entries : list AcsTimedOpenReplayEntry) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @acs_honest_local_safety
      Validator node_is_honest cfg local_tr ->
    acs_timed_open_replay_wf local_tr entries ->
    mcp_paper_orchestrator_prefix_agreement
      (acs_timed_open_replay_trace entries) ->
    McpPaperOrchestratorSafety
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hlocal Hwf Hprefix.
    constructor.
    {
      intros v t s Hhonest Hopened.
      destruct Hopened as [ev [Hin [_Htime Hout]]].
      assert
        (exists acs_ev not_before,
          In acs_ev (local_tr v) /\
          acs_conductor_event_output
            (AcsCOutputScheduleOpen s not_before) acs_ev /\
          not_before <= local_clock v (te_time ev))
        as Hsource.
      {
        unfold acs_timed_open_replay_trace in Hin.
        apply in_map_iff in Hin.
        destruct Hin as [entry [Hev HinEntry]].
        subst ev.
        unfold mcp_event_outputs, acs_timed_open_replay_event in Hout.
        simpl in Hout.
        destruct Hout as [Hv Hout].
        destruct Hout as [HopenedOutput | [Hlog | Hnil]].
        {
          inversion HopenedOutput.
          subst v s.
          destruct (Hwf entry HinEntry) as [_Hhonest [Hsourced Hdue]].
          destruct Hsourced as [acs_ev [HacsIn HacsOut]].
          exists acs_ev, (replay_not_before entry).
          repeat split; assumption.
        }
        {
          discriminate Hlog.
        }
        {
          contradiction.
        }
      }
      destruct Hsource as [acs_ev [not_before [HacsIn [HacsOut _Hdue]]]].
      unfold acs_mcp_config_matches in Hcfg.
      destruct Hcfg as [Hslot_at [_Hdelta _Hepsilon]].
      destruct (Hlocal v Hhonest) as [Hcanonical _Hrest].
      pose proof
        (Hcanonical acs_ev s not_before HacsIn HacsOut)
        as Hscheduled.
      unfold mcp_slot_in_schedule.
      unfold slot_in_schedule in *.
      rewrite Hslot_at in Hscheduled.
      exact Hscheduled.
    }
    {
      exact Hprefix.
    }
  Qed.

  Lemma acs_timed_open_replay_fires_scheduled
      GST ell conductor_open_lag watched_slots local_tr entries
      s v not_before :
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots local_tr entries ->
    In s watched_slots ->
    mcp_liveness_slot_eligible network_delta GST ell s ->
    honest_node node_is_honest v ->
    acs_conductor_scheduled_in_trace (local_tr v) s not_before ->
    exists ev,
      In ev (acs_timed_open_replay_trace entries) /\
      mcp_open_slot_input_event v s ev /\
      mcp_event_outputs v (MOutputOpened s) ev /\
      te_time ev <= slot_start network_delta s + conductor_open_lag.
  Proof.
    intros Hcovers Hwatched Heligible Hhonest Hscheduled.
    destruct
      (Hcovers s v not_before Hwatched Heligible Hhonest Hscheduled)
      as [entry [HinEntry [Hv [Hs [Hnot_before Htime]]]]].
    exists (acs_timed_open_replay_event entry).
    split.
    {
      unfold acs_timed_open_replay_trace.
      apply in_map.
      exact HinEntry.
    }
    subst v s not_before.
    split.
    {
      apply acs_timed_open_replay_event_input.
    }
    split.
    {
      apply acs_timed_open_replay_event_output_opened.
    }
    {
      exact Htime.
    }
  Qed.

  Theorem acs_timed_open_replay_adapter
      (GST ell conductor_open_lag : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list AcsEventT)
      (entries : list AcsTimedOpenReplayEntry) :
    acs_timed_open_replay_wf local_tr entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots local_tr entries ->
    AcsConductorTimedOpenAdapter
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
      (byzantine_init:=byzantine_init)
      (byzantine_net_handler:=byzantine_net_handler)
      (byzantine_input_handler:=byzantine_input_handler)
      (byzantine_startup_handler:=byzantine_startup_handler)
      (byzantine_timer_handler:=byzantine_timer_handler)
      (local_clock:=local_clock)
      GST ell conductor_open_lag watched_slots local_tr
      (acs_timed_open_replay_trace entries).
  Proof.
    intros Hwf Hcovers.
    constructor.
    {
      intros v s ev Hhonest Hin Hout.
      eapply acs_timed_open_replay_open_output_source; eauto.
    }
    {
      intros s v not_before Hwatched Heligible Hhonest Hscheduled.
      eapply acs_timed_open_replay_fires_scheduled; eauto.
    }
  Qed.

  (**
    Combined replay bridge for the two Chorus-facing facts that the replay
    layer can prove by itself: the timed-open adapter and the active-slot
    bound.  The active-slot bound is discharged from the concrete count of
    replay entries per validator, rather than from a separate abstract set
    bound.  Prefix agreement and lower-prefix resolution are deliberately not
    included here; they are properties of the Conductor/slot-completion
    composition, not of the replay list alone.
  *)
  Theorem acs_timed_open_replay_adapter_with_active_slot_bound
      (GST ell conductor_open_lag active_slot_bound : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list AcsEventT)
      (entries : list AcsTimedOpenReplayEntry) :
    acs_timed_open_replay_wf local_tr entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots local_tr entries ->
    acs_timed_open_replay_count_bound entries active_slot_bound ->
    AcsConductorTimedOpenAdapter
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
      (byzantine_init:=byzantine_init)
      (byzantine_net_handler:=byzantine_net_handler)
      (byzantine_input_handler:=byzantine_input_handler)
      (byzantine_startup_handler:=byzantine_startup_handler)
      (byzantine_timer_handler:=byzantine_timer_handler)
      (local_clock:=local_clock)
      GST ell conductor_open_lag watched_slots local_tr
      (acs_timed_open_replay_trace entries) /\
    mcp_honest_active_slot_bound
      (acs_timed_open_replay_trace entries) active_slot_bound.
  Proof.
    intros Hwf Hcovers Hbound.
    split.
    {
      apply acs_timed_open_replay_adapter; assumption.
    }
    {
      apply acs_timed_open_replay_active_slot_bound.
      apply acs_timed_open_replay_slot_bound_from_count.
      exact Hbound.
    }
  Qed.

  (**
    Finite-window replay bridge for liveness.  In a liveness window the caller
    usually knows a finite watched set of slots, not an abstract per-validator
    replay count.  If each replay entry is for a watched slot and each
    validator replays a watched slot at most once, this packages the timed-open
    adapter together with the active-slot bound [length watched_slots].
  *)
  Theorem acs_timed_open_replay_adapter_with_watched_active_slot_bound
      (GST ell conductor_open_lag : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list AcsEventT)
      (entries : list AcsTimedOpenReplayEntry) :
    acs_timed_open_replay_wf local_tr entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots local_tr entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    AcsConductorTimedOpenAdapter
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
      (byzantine_init:=byzantine_init)
      (byzantine_net_handler:=byzantine_net_handler)
      (byzantine_input_handler:=byzantine_input_handler)
      (byzantine_startup_handler:=byzantine_startup_handler)
      (byzantine_timer_handler:=byzantine_timer_handler)
      (local_clock:=local_clock)
      GST ell conductor_open_lag watched_slots local_tr
      (acs_timed_open_replay_trace entries) /\
    mcp_honest_active_slot_bound
      (acs_timed_open_replay_trace entries) (length watched_slots).
  Proof.
    intros Hwf Hcovers Hnodup Hwatched Hunique.
    eapply acs_timed_open_replay_adapter_with_active_slot_bound.
    {
      exact Hwf.
    }
    {
      exact Hcovers.
    }
    {
      apply acs_timed_open_replay_count_bound_from_watched_slots;
        assumption.
    }
  Qed.

  (**
    Replay-to-paper liveness bridge for a finite watched set.  This composes
    the concrete timed-open replay with the ACS/Chorus interface adapter, so
    callers that have local ACS safety, watched-slot scheduling, and the
    remaining prefix-discipline facts can obtain the paper-named orchestrator
    liveness record directly for the replay-generated MCP trace.
  *)
  Theorem mcp_paper_orchestrator_liveness_from_watched_replay
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list AcsEventT)
      (entries : list AcsTimedOpenReplayEntry) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    @acs_honest_local_safety
      Validator node_is_honest cfg local_tr ->
    @acs_watched_slots_scheduled
      Validator node_is_honest network_delta
      GST ell watched_slots local_tr ->
    acs_timed_open_replay_wf local_tr entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots local_tr entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_open_skip_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_timed_open_replay_trace entries) ->
    McpPaperOrchestratorLiveness
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew Hlocal Hscheduled Hwf Hcovers Hnodup
      Hwatched Hunique Hopen_skip Hprefix_resolution.
    destruct
      (acs_timed_open_replay_adapter_with_watched_active_slot_bound
         Hwf Hcovers Hnodup Hwatched Hunique)
      as [Hadapter Hactive_bound].
    eapply mcp_paper_orchestrator_liveness_from_acs_adapter.
    {
      exact Hcfg.
    }
    {
      exact Hskew.
    }
    {
      exact Hlocal.
    }
    {
      exact Hscheduled.
    }
    {
      exact Hadapter.
    }
    {
      exact Hactive_bound.
    }
    {
      exact Hopen_skip.
    }
    {
      exact Hprefix_resolution.
    }
  Qed.

  (**
    Variant of the watched replay liveness bridge that derives prefix
    resolution from a replay-local no-lower-open condition.  This is weaker
    than asking callers to provide [mcp_paper_orchestrator_prefix_resolution]
    directly: the caller only has to show that, in the pure open replay, a
    watched-slot opening was not preceded by an opening of an unresolved lower
    slot for the same validator.
  *)
  Theorem mcp_paper_orchestrator_liveness_from_watched_replay_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list AcsEventT)
      (entries : list AcsTimedOpenReplayEntry) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    @acs_honest_local_safety
      Validator node_is_honest cfg local_tr ->
    @acs_watched_slots_scheduled
      Validator node_is_honest network_delta
      GST ell watched_slots local_tr ->
    acs_timed_open_replay_wf local_tr entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots local_tr entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_open_skip_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    McpPaperOrchestratorLiveness
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew Hlocal Hscheduled Hwf Hcovers Hnodup
      Hwatched Hunique Hopen_skip Hno_lower.
    eapply mcp_paper_orchestrator_liveness_from_watched_replay.
    {
      exact Hcfg.
    }
    {
      exact Hskew.
    }
    {
      exact Hlocal.
    }
    {
      exact Hscheduled.
    }
    {
      exact Hwf.
    }
    {
      exact Hcovers.
    }
    {
      exact Hnodup.
    }
    {
      exact Hwatched.
    }
    {
      exact Hunique.
    }
    {
      exact Hopen_skip.
    }
    {
      eapply acs_timed_open_replay_prefix_resolution_from_no_lower_open_before.
      {
        exact Hscheduled.
      }
      {
        exact Hcovers.
      }
      {
        exact Hno_lower.
      }
    }
  Qed.

  (**
    Liveness bridge with local ACS trigger evidence.  This strengthens the
    previous theorem's interface by deriving [acs_watched_slots_scheduled]
    from the local ACS liveness theorem surface: callers provide, for each
    watched honest slot, the concrete startup/ACS-decision/completion trigger
    present in the local trace.
  *)
  Theorem mcp_paper_orchestrator_liveness_from_watched_replay_triggers
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list AcsEventT)
      (entries : list AcsTimedOpenReplayEntry) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    @acs_honest_local_safety
      Validator node_is_honest cfg local_tr ->
    (forall v,
      honest_node node_is_honest v ->
      acs_conductor_liveness_property cfg (local_tr v)) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger cfg (local_tr v) s) ->
    acs_timed_open_replay_wf local_tr entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots local_tr entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_open_skip_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_timed_open_replay_trace entries) ->
    McpPaperOrchestratorLiveness
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HlocalSafety HlocalLiveness
      HslotsScheduled Htriggers Hwf Hcovers Hnodup Hwatched Hunique
      Hopen_skip Hprefix_resolution.
    eapply mcp_paper_orchestrator_liveness_from_watched_replay.
    {
      exact Hcfg.
    }
    {
      exact Hskew.
    }
    {
      exact HlocalSafety.
    }
    {
      eapply acs_watched_slots_scheduled_from_local_liveness.
      {
        exact Hcfg.
      }
      {
        exact HlocalLiveness.
      }
      {
        exact HslotsScheduled.
      }
      {
        exact Htriggers.
      }
    }
    {
      exact Hwf.
    }
    {
      exact Hcovers.
    }
    {
      exact Hnodup.
    }
    {
      exact Hwatched.
    }
    {
      exact Hunique.
    }
    {
      exact Hopen_skip.
    }
    {
      exact Hprefix_resolution.
    }
  Qed.

  (**
    Combined replay bridge for the paper-style Conductor slice.  This is the
    form callers normally want when the same timed-open replay is used for both
    safety and a finite liveness window: full prefix agreement proves the
    safety-side conflict exclusion and also supplies the open/skip fragment
    needed by the liveness proof.
  *)
  Theorem mcp_paper_orchestrator_safety_and_liveness_from_watched_replay_triggers
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list AcsEventT)
      (entries : list AcsTimedOpenReplayEntry) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    @acs_honest_local_safety
      Validator node_is_honest cfg local_tr ->
    (forall v,
      honest_node node_is_honest v ->
      acs_conductor_liveness_property cfg (local_tr v)) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger cfg (local_tr v) s) ->
    acs_timed_open_replay_wf local_tr entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots local_tr entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_timed_open_replay_trace entries) ->
    McpPaperOrchestratorSafety
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      (acs_timed_open_replay_trace entries) /\
    McpPaperOrchestratorLiveness
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HlocalSafety HlocalLiveness
      HslotsScheduled Htriggers Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hprefix_resolution.
    split.
    {
      eapply mcp_paper_orchestrator_safety_from_replay.
      {
        exact Hcfg.
      }
      {
        exact HlocalSafety.
      }
      {
        exact Hwf.
      }
      {
        exact Hprefix_agreement.
      }
    }
    {
      eapply mcp_paper_orchestrator_liveness_from_watched_replay_triggers.
      {
        exact Hcfg.
      }
      {
        exact Hskew.
      }
      {
        exact HlocalSafety.
      }
      {
        exact HlocalLiveness.
      }
      {
        exact HslotsScheduled.
      }
      {
        exact Htriggers.
      }
      {
        exact Hwf.
      }
      {
        exact Hcovers.
      }
      {
        exact Hnodup.
      }
      {
        exact Hwatched.
      }
      {
        exact Hunique.
      }
      {
        eapply mcp_paper_orchestrator_open_skip_from_prefix_agreement.
        exact Hprefix_agreement.
      }
      {
        exact Hprefix_resolution.
      }
    }
  Qed.

  (**
    Trigger-evidence variant that derives prefix resolution from the replay
    shape.  Local ACS liveness still supplies watched scheduling; the
    remaining prefix-resolution evidence is the replay-local statement that the
    watched open was not preceded by a lower open for the same validator.
  *)
  Theorem mcp_paper_orchestrator_liveness_from_watched_replay_triggers_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list AcsEventT)
      (entries : list AcsTimedOpenReplayEntry) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    @acs_honest_local_safety
      Validator node_is_honest cfg local_tr ->
    (forall v,
      honest_node node_is_honest v ->
      acs_conductor_liveness_property cfg (local_tr v)) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger cfg (local_tr v) s) ->
    acs_timed_open_replay_wf local_tr entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots local_tr entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_open_skip_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    McpPaperOrchestratorLiveness
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HlocalSafety HlocalLiveness
      HslotsScheduled Htriggers Hwf Hcovers Hnodup Hwatched Hunique
      Hopen_skip Hno_lower.
    eapply mcp_paper_orchestrator_liveness_from_watched_replay_no_lower_open_before.
    {
      exact Hcfg.
    }
    {
      exact Hskew.
    }
    {
      exact HlocalSafety.
    }
    {
      eapply acs_watched_slots_scheduled_from_local_liveness.
      {
        exact Hcfg.
      }
      {
        exact HlocalLiveness.
      }
      {
        exact HslotsScheduled.
      }
      {
        exact Htriggers.
      }
    }
    {
      exact Hwf.
    }
    {
      exact Hcovers.
    }
    {
      exact Hnodup.
    }
    {
      exact Hwatched.
    }
    {
      exact Hunique.
    }
    {
      exact Hopen_skip.
    }
    {
      exact Hno_lower.
    }
  Qed.

  (**
    Combined replay bridge whose liveness side uses the replay-local
    no-lower-open condition instead of a raw prefix-resolution premise.
    Full prefix agreement is still required for the safety side and to derive
    the open/skip fragment consumed by liveness.
  *)
  Theorem mcp_paper_orchestrator_safety_and_liveness_from_watched_replay_triggers_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list AcsEventT)
      (entries : list AcsTimedOpenReplayEntry) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    @acs_honest_local_safety
      Validator node_is_honest cfg local_tr ->
    (forall v,
      honest_node node_is_honest v ->
      acs_conductor_liveness_property cfg (local_tr v)) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger cfg (local_tr v) s) ->
    acs_timed_open_replay_wf local_tr entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots local_tr entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    McpPaperOrchestratorSafety
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      (acs_timed_open_replay_trace entries) /\
    McpPaperOrchestratorLiveness
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HlocalSafety HlocalLiveness
      HslotsScheduled Htriggers Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hno_lower.
    split.
    {
      eapply mcp_paper_orchestrator_safety_from_replay.
      {
        exact Hcfg.
      }
      {
        exact HlocalSafety.
      }
      {
        exact Hwf.
      }
      {
        exact Hprefix_agreement.
      }
    }
    {
      eapply
        mcp_paper_orchestrator_liveness_from_watched_replay_triggers_no_lower_open_before.
      {
        exact Hcfg.
      }
      {
        exact Hskew.
      }
      {
        exact HlocalSafety.
      }
      {
        exact HlocalLiveness.
      }
      {
        exact HslotsScheduled.
      }
      {
        exact Htriggers.
      }
      {
        exact Hwf.
      }
      {
        exact Hcovers.
      }
      {
        exact Hnodup.
      }
      {
        exact Hwatched.
      }
      {
        exact Hunique.
      }
      {
        eapply mcp_paper_orchestrator_open_skip_from_prefix_agreement.
        exact Hprefix_agreement.
      }
      {
        exact Hno_lower.
      }
    }
  Qed.

  (**
    Singleton first-slot replay bridge.  This is the smallest nontrivial replay
    case where the paper prefix-discipline premises can be discharged from the
    replay shape itself: the trace contains exactly one open event, so prefix
    agreement holds, and slot number [1] has no positive lower slots to
    resolve.
  *)
  Theorem mcp_paper_orchestrator_safety_and_liveness_from_singleton_first_slot_replay_triggers
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (local_tr : Validator -> list AcsEventT)
      (entry : AcsTimedOpenReplayEntry) :
    slot_number (replay_slot entry) = 1 ->
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    @acs_honest_local_safety
      Validator node_is_honest cfg local_tr ->
    (forall v,
      honest_node node_is_honest v ->
      acs_conductor_liveness_property cfg (local_tr v)) ->
    (forall s,
      In s [replay_slot entry] ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s [replay_slot entry] ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger cfg (local_tr v) s) ->
    acs_timed_open_replay_wf local_tr [entry] ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag [replay_slot entry] local_tr [entry] ->
    McpPaperOrchestratorSafety
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      (acs_timed_open_replay_trace [entry]) /\
    McpPaperOrchestratorLiveness
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency 1
      [replay_slot entry] (acs_timed_open_replay_trace [entry]).
  Proof.
    intros Hfirst Hcfg Hskew HlocalSafety HlocalLiveness
      HslotsScheduled Htriggers Hwf Hcovers.
    change 1 with (length [replay_slot entry]).
    eapply mcp_paper_orchestrator_safety_and_liveness_from_watched_replay_triggers.
    {
      exact Hcfg.
    }
    {
      exact Hskew.
    }
    {
      exact HlocalSafety.
    }
    {
      exact HlocalLiveness.
    }
    {
      exact HslotsScheduled.
    }
    {
      exact Htriggers.
    }
    {
      exact Hwf.
    }
    {
      exact Hcovers.
    }
    {
      constructor.
      {
        intros [].
      }
      {
        constructor.
      }
    }
    {
      intros entry' Hin.
      simpl in Hin.
      destruct Hin as [Hentry | []].
      subst entry'.
      simpl.
      left.
      reflexivity.
    }
    {
      intros v.
      simpl.
      case_bool_decide.
      {
        constructor.
        {
          intros [].
        }
        {
          constructor.
        }
      }
      {
        constructor.
      }
    }
    {
      apply acs_timed_open_singleton_replay_prefix_agreement.
    }
    {
      apply acs_timed_open_singleton_first_slot_prefix_resolution.
      exact Hfirst.
    }
  Qed.

  (**
    Executable-local-trace version of the combined replay bridge.  The generic
    bridge above is useful for arbitrary local ACS traces.  This theorem is
    closer to the active paper algorithm: each honest validator's local trace
    is produced by [acs_conductor_execution], so the local ACS safety and
    liveness properties are discharged by
    [acs_conductor_safety_statement_holds] and
    [acs_conductor_liveness_statement_holds].

    The remaining premises are exactly the timed-wrapper and cross-validator
    obligations that are not local properties of the ACS state machine:
    replay source/coverage, watched-slot trigger evidence, clock skew, and the
    prefix-discipline facts.
  *)
  Theorem
    mcp_paper_orchestrator_safety_and_liveness_from_executable_acs_replay
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_timed_open_replay_trace entries) ->
    McpPaperOrchestratorSafety
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      (acs_timed_open_replay_trace entries) /\
    McpPaperOrchestratorLiveness
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hprefix_resolution.
    eapply
      (mcp_paper_orchestrator_safety_and_liveness_from_watched_replay_triggers
         (local_tr:=fun v =>
            acs_conductor_execution cfg (startup_time v) (inputs v))).
    {
      exact Hcfg.
    }
    {
      exact Hskew.
    }
    {
      intros v Hhonest.
      eapply acs_conductor_safety_statement_holds.
      exact (HsafetyEnv v Hhonest).
    }
    {
      intros v _Hhonest.
      apply acs_conductor_liveness_statement_holds.
    }
    {
      exact HslotsScheduled.
    }
    {
      exact Htriggers.
    }
    {
      exact Hwf.
    }
    {
      exact Hcovers.
    }
    {
      exact Hnodup.
    }
    {
      exact Hwatched.
    }
    {
      exact Hunique.
    }
    {
      exact Hprefix_agreement.
    }
    {
      exact Hprefix_resolution.
    }
  Qed.

  (**
    Executable-local-trace bridge using the replay-local prefix-resolution
    condition.  Compared with
    [mcp_paper_orchestrator_safety_and_liveness_from_executable_acs_replay],
    callers no longer provide the paper-level
    [mcp_paper_orchestrator_prefix_resolution] predicate directly; they provide
    the local replay fact that no watched opening is preceded by an unresolved
    lower opening for the same validator.
  *)
  Theorem
    mcp_paper_orchestrator_safety_and_liveness_from_executable_acs_replay_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    McpPaperOrchestratorSafety
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      (acs_timed_open_replay_trace entries) /\
    McpPaperOrchestratorLiveness
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hno_lower.
    eapply
      mcp_paper_orchestrator_safety_and_liveness_from_watched_replay_triggers_no_lower_open_before.
    {
      exact Hcfg.
    }
    {
      exact Hskew.
    }
    {
      intros v Hhonest.
      eapply acs_conductor_safety_statement_holds.
      exact (HsafetyEnv v Hhonest).
    }
    {
      intros v _Hhonest.
      apply acs_conductor_liveness_statement_holds.
    }
    {
      exact HslotsScheduled.
    }
    {
      exact Htriggers.
    }
    {
      exact Hwf.
    }
    {
      exact Hcovers.
    }
    {
      exact Hnodup.
    }
    {
      exact Hwatched.
    }
    {
      exact Hunique.
    }
    {
      exact Hprefix_agreement.
    }
    {
      exact Hno_lower.
    }
  Qed.

  (**
    Chorus-facing interface form of the executable ACS replay bridge.  The
    theorem above is phrased in the paper-style orchestrator vocabulary.  This
    one immediately converts those paper-style records to the
    [McpConductorSafetyInterface] and [McpConductorLivenessInterface] records
    consumed by the existing Chorus safety and liveness proofs.
  *)
  Theorem mcp_conductor_interfaces_from_executable_acs_replay
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      (acs_timed_open_replay_trace entries) /\
    McpConductorLivenessInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hprefix_resolution.
    destruct
      (mcp_paper_orchestrator_safety_and_liveness_from_executable_acs_replay
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (mvba_latency:=mvba_latency)
         (watched_slots:=watched_slots)
         (entries:=entries)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hnodup Hwatched Hunique
         Hprefix_agreement Hprefix_resolution)
      as [Hsafety Hliveness].
    split.
    {
      exact
        (mcp_conductor_safety_interface_from_paper_orchestrator_safety
           Hsafety).
    }
    {
      exact
        (mcp_conductor_liveness_interface_from_paper_orchestrator_liveness
           Hliveness).
    }
  Qed.

  (**
    Chorus-facing interface bridge with replay-local prefix resolution.  This
    is the interface-record counterpart of
    [mcp_paper_orchestrator_safety_and_liveness_from_executable_acs_replay_no_lower_open_before].
  *)
  Theorem mcp_conductor_interfaces_from_executable_acs_replay_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    McpConductorSafetyInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      (acs_timed_open_replay_trace entries) /\
    McpConductorLivenessInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hno_lower.
    assert (Hpaper :
      McpPaperOrchestratorSafety
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        slot_at
        (acs_timed_open_replay_trace entries) /\
      McpPaperOrchestratorLiveness
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        slot_at
        GST ell conductor_open_lag mvba_latency (length watched_slots)
        watched_slots (acs_timed_open_replay_trace entries)).
    {
      eapply
        mcp_paper_orchestrator_safety_and_liveness_from_executable_acs_replay_no_lower_open_before;
        eauto.
    }
    destruct Hpaper as [Hsafety Hliveness].
    split.
    {
      exact
        (mcp_conductor_safety_interface_from_paper_orchestrator_safety
           Hsafety).
    }
    {
      exact
        (mcp_conductor_liveness_interface_from_paper_orchestrator_liveness
           Hliveness).
    }
  Qed.

  (**
    Full-trace form of the executable ACS replay bridge.  The replay theorem
    above proves the Conductor interfaces on the small trace consisting only of
    replayed open-slot events.  This theorem transfers those interfaces to a
    larger Chorus execution trace when the caller proves that the larger trace
    preserves the Conductor/log observations relevant to safety and liveness.

    This keeps the remaining composition obligation explicit: replaying local
    ACS schedule outputs is not, by itself, a proof about an arbitrary full MCP
    trace.  The full trace must embed the replayed openings and must not add
    Conductor observations that violate the proved prefix discipline.
  *)
  Theorem mcp_conductor_interfaces_from_executable_acs_replay_embedding
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    McpConductorSafetyInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    McpConductorLivenessInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots target.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hprefix_resolution
      Hsafety_embedding Hliveness_embedding.
    destruct
      (mcp_conductor_interfaces_from_executable_acs_replay
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (mvba_latency:=mvba_latency)
         (watched_slots:=watched_slots)
         (entries:=entries)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hnodup Hwatched Hunique
         Hprefix_agreement Hprefix_resolution)
      as [Hsafety Hliveness].
    eapply mcp_conductor_interfaces_transfer; eauto.
  Qed.

  (**
    Full-trace embedding bridge with replay-local prefix resolution.  This is
    the embedding counterpart of
    [mcp_conductor_interfaces_from_executable_acs_replay_no_lower_open_before]:
    the replay trace is proved using the no-lower-open condition, then the
    existing trace-embedding records transfer the Conductor interfaces to the
    larger Chorus trace.
  *)
  Theorem mcp_conductor_interfaces_from_executable_acs_replay_embedding_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    McpConductorSafetyInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    McpConductorLivenessInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots target.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hno_lower
      Hsafety_embedding Hliveness_embedding.
    assert (Hinterfaces :
      McpConductorSafetyInterface
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        slot_at
        (acs_timed_open_replay_trace entries) /\
      McpConductorLivenessInterface
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        slot_at
        GST ell conductor_open_lag mvba_latency (length watched_slots)
        watched_slots (acs_timed_open_replay_trace entries)).
    {
      eapply
        mcp_conductor_interfaces_from_executable_acs_replay_no_lower_open_before;
        eauto.
    }
    destruct Hinterfaces as [Hsafety Hliveness].
    eapply mcp_conductor_interfaces_transfer; eauto.
  Qed.

  (**
    Full-trace embedding bridge with target-side completion-or-skip evidence.

    This is the embedding shape expected for a real Conductor/Chorus trace.
    The small replay trace is still used to justify ACS-sourced openings and
    safety-side schedule integrity, but prefix resolution is proved directly on
    the full target trace through
    [mcp_paper_orchestrator_lower_resolved_at_open].  Therefore this theorem
    does not require the pure replay trace to satisfy prefix resolution or the
    replay-local no-lower-open shortcut.
  *)
  Theorem mcp_conductor_interfaces_from_executable_acs_replay_embedding_lower_resolved_at_open
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    mcp_paper_orchestrator_lower_resolved_at_open
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    McpConductorSafetyInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    McpConductorLivenessInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots target.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding Hlower_resolved.
    set
      (local_tr :=
         fun v => acs_conductor_execution cfg (startup_time v) (inputs v)).
    set (source := acs_timed_open_replay_trace entries).
    assert
      (Hlocal_safety :
        @acs_honest_local_safety Validator node_is_honest cfg local_tr).
    {
      intros v Hhonest.
      subst local_tr.
      eapply acs_conductor_safety_statement_holds.
      exact (HsafetyEnv v Hhonest).
    }
    assert
      (Hscheduled :
        @acs_watched_slots_scheduled
          Validator node_is_honest network_delta
          GST ell watched_slots local_tr).
    {
      subst local_tr.
      eapply acs_watched_slots_scheduled_from_local_liveness.
      {
        exact Hcfg.
      }
      {
        intros v _Hhonest.
        apply acs_conductor_liveness_statement_holds.
      }
      {
        exact HslotsScheduled.
      }
      {
        exact Htriggers.
      }
    }
    assert
      (Hsource_adapter :
        AcsConductorTimedOpenAdapter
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
          (byzantine_init:=byzantine_init)
          (byzantine_net_handler:=byzantine_net_handler)
          (byzantine_input_handler:=byzantine_input_handler)
          (byzantine_startup_handler:=byzantine_startup_handler)
          (byzantine_timer_handler:=byzantine_timer_handler)
          (local_clock:=local_clock)
          GST ell conductor_open_lag watched_slots local_tr source).
    {
      subst local_tr source.
      eapply acs_timed_open_replay_adapter; eauto.
    }
    assert
      (Htarget_adapter :
        AcsConductorTimedOpenAdapter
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
          (byzantine_init:=byzantine_init)
          (byzantine_net_handler:=byzantine_net_handler)
          (byzantine_input_handler:=byzantine_input_handler)
          (byzantine_startup_handler:=byzantine_startup_handler)
          (byzantine_timer_handler:=byzantine_timer_handler)
          (local_clock:=local_clock)
          GST ell conductor_open_lag watched_slots local_tr target).
    {
      eapply acs_conductor_timed_open_adapter_transfer.
      {
        exact Hliveness_embedding.
      }
      {
        exact Hsource_adapter.
      }
    }
    assert
      (Hsource_safety :
        McpConductorSafetyInterface
          (validators:=validators)
          (validators_all:=validators_all)
          (validators_nodup:=validators_nodup)
          (node_is_honest:=node_is_honest)
          (network_delta:=network_delta)
          (phase_gap:=phase_gap)
          (clock_epsilon:=clock_epsilon)
          slot_at source).
    {
      subst source.
      apply mcp_conductor_safety_interface_from_paper_orchestrator_safety.
      eapply mcp_paper_orchestrator_safety_from_replay.
      {
        exact Hcfg.
      }
      {
        exact Hlocal_safety.
      }
      {
        subst local_tr.
        exact Hwf.
      }
      {
        exact Hprefix_agreement.
      }
    }
    assert
      (Htarget_safety :
        McpConductorSafetyInterface
          (validators:=validators)
          (validators_all:=validators_all)
          (validators_nodup:=validators_nodup)
          (node_is_honest:=node_is_honest)
          (network_delta:=network_delta)
          (phase_gap:=phase_gap)
          (clock_epsilon:=clock_epsilon)
          slot_at target).
    {
      eapply mcp_conductor_safety_interface_transfer; eauto.
    }
    split.
    {
      exact Htarget_safety.
    }
    {
      apply mcp_conductor_liveness_interface_from_paper_orchestrator_liveness.
      eapply mcp_paper_orchestrator_liveness_from_acs_adapter_lower_resolved_at_open.
      {
        exact Hcfg.
      }
      {
        exact Hskew.
      }
      {
        exact Hlocal_safety.
      }
      {
        exact Hscheduled.
      }
      {
        exact Htarget_adapter.
      }
      {
        exact (mcp_conductor_liveness_embedding_active_bound Hliveness_embedding).
      }
      {
        intros v_open v_skip t_open t_skip slot_no
          HopenHonest HskipHonest Hopened Hskipped.
        eapply (mcp_conductor_safety_no_open_skip_conflict Htarget_safety).
        {
          exact HopenHonest.
        }
        {
          exact HskipHonest.
        }
        {
          exact Hopened.
        }
        {
          exact Hskipped.
        }
      }
      {
        exact Hlower_resolved.
      }
    }
  Qed.

  (**
    Turn the concrete "prior lower opens complete" wrapper obligation into the
    older completion-or-skip shape consumed by the existing Conductor interface.

    The proof first decides whether the lower slot is completed by the watched
    deadline.  If it is not, then any prior lower open would contradict the
    prior-open-completes premise, and any prior completion would itself be a
    completion by the deadline because the watched open occurs before that
    deadline.
  *)
  Lemma mcp_paper_orchestrator_open_input_lower_resolved_from_prior_lower_open_completed
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT) (target : list McpEventT) :
    mcp_paper_orchestrator_prior_lower_open_completed
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    mcp_paper_orchestrator_open_input_lower_resolved
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target.
  Proof.
    intros Hprior s v slot_no ev Hwatched Heligible Hhonest Hpositive
      Hlower Hin Hinput Hopened Hdeadline.
    destruct
      (mcp_slot_completed_by_time_decision
         target
         (mcp_liveness_observation_deadline
            network_delta phase_gap conductor_open_lag mvba_latency s)
         v slot_no)
      as [Hcompleted | Hnot_completed].
    {
      left.
      exact Hcompleted.
    }
    right.
    split.
    {
      intros [lower [ev_lower [Hlower_number [Hlower_in
        [Hlower_time Hlower_opened]]]]].
      apply Hnot_completed.
      eapply Hprior.
      {
        exact Hwatched.
      }
      {
        exact Heligible.
      }
      {
        exact Hhonest.
      }
      {
        exact Hpositive.
      }
      {
        exact Hlower.
      }
      {
        exact Hin.
      }
      {
        exact Hinput.
      }
      {
        exact Hopened.
      }
      {
        exact Hdeadline.
      }
      {
        exact Hlower_number.
      }
      {
        exact Hlower_in.
      }
      {
        exact Hlower_time.
      }
      {
        exact Hlower_opened.
      }
    }
    {
      intros [ev_completed [Hcompleted_in [Hcompleted_time
        Hcompleted_output]]].
      apply Hnot_completed.
      exists ev_completed.
      split.
      {
        exact Hcompleted_in.
      }
      split.
      {
        lia.
      }
      {
        exact Hcompleted_output.
      }
    }
  Qed.

  (**
    If lower opened slots complete by their own liveness deadlines, then they
    also complete by the later watched-slot deadline.  The only nontrivial
    ingredient is schedule monotonicity: the scheduled lower slot has a smaller
    slot number than the watched slot, so its deadline and observation deadline
    are no later.
  *)
  Lemma mcp_paper_orchestrator_prior_lower_open_completed_from_own_deadline
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT) (target : list McpEventT) :
    slot_schedule_deadlines_monotone slot_at ->
    mcp_paper_orchestrator_openings_scheduled
      (node_is_honest:=node_is_honest) slot_at target ->
    mcp_paper_orchestrator_prior_lower_open_completed_at_own_deadline
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    mcp_paper_orchestrator_prior_lower_open_completed
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target.
  Proof.
    intros Hdeadline_monotone Hscheduled Hown
      s v slot_no ev lower ev_lower
      Hwatched Heligible Hhonest Hpositive Hlower_slot Hin Hinput
      Hopened Hopen_deadline Hlower_number Hlower_in Hlower_time
      Hlower_opened.
    eapply
      (mcp_slot_completed_by_time_monotone
         (t:=mcp_liveness_observation_deadline
           network_delta phase_gap conductor_open_lag mvba_latency lower)).
    {
      assert (Hscheduled_s : mcp_slot_in_schedule slot_at s).
      {
        eapply (Hscheduled v (te_time ev)).
        {
          exact Hhonest.
        }
        {
          exists ev.
          split.
          {
            exact Hin.
          }
          split.
          {
            lia.
          }
          {
            exact Hopened.
          }
        }
      }
      assert (Hscheduled_lower : mcp_slot_in_schedule slot_at lower).
      {
        eapply (Hscheduled v (te_time ev_lower)).
        {
          exact Hhonest.
        }
        {
          exists ev_lower.
          split.
          {
            exact Hlower_in.
          }
          split.
          {
            lia.
          }
          {
            exact Hlower_opened.
          }
        }
      }
      unfold mcp_slot_in_schedule, slot_in_schedule in *.
      destruct Hscheduled_s as [Hs_positive Hs_schedule].
      destruct Hscheduled_lower as [_Hlower_positive Hlower_schedule].
      pose proof
        (Hdeadline_monotone slot_no (slot_number s)
           Hpositive Hlower_slot) as Hdeadline_order.
      rewrite Hlower_number in Hlower_schedule.
      rewrite Hlower_schedule in Hdeadline_order.
      rewrite Hs_schedule in Hdeadline_order.
      unfold mcp_liveness_observation_deadline, slot_start.
      lia.
    }
    {
      eapply Hown.
      {
        exact Hwatched.
      }
      {
        exact Heligible.
      }
      {
        exact Hhonest.
      }
      {
        exact Hpositive.
      }
      {
        exact Hlower_slot.
      }
      {
        exact Hin.
      }
      {
        exact Hinput.
      }
      {
        exact Hopened.
      }
      {
        exact Hopen_deadline.
      }
      {
        exact Hlower_number.
      }
      {
        exact Hlower_in.
      }
      {
        exact Hlower_time.
      }
      {
        exact Hlower_opened.
      }
    }
  Qed.

  (**
    Full-trace embedding bridge with invariant-shaped target-side prefix
    evidence.  This packages the more convenient wrapper obligation
    [mcp_paper_orchestrator_open_input_lower_resolved]: every relevant
    target-side open input resolves its lower prefix.  The proof derives the
    existential [mcp_paper_orchestrator_lower_resolved_at_open] premise used by
    the previous theorem from ACS-sourced recovery plus that invariant.
  *)
  Theorem mcp_conductor_interfaces_from_executable_acs_replay_embedding_open_input_lower_resolved
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    mcp_paper_orchestrator_open_input_lower_resolved
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    McpConductorSafetyInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    McpConductorLivenessInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots target.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding Hopen_input_resolved.
    eapply
      mcp_conductor_interfaces_from_executable_acs_replay_embedding_lower_resolved_at_open;
      try eassumption.
    set
      (local_tr :=
         fun v => acs_conductor_execution cfg (startup_time v) (inputs v)).
    set (source := acs_timed_open_replay_trace entries).
    eapply
      mcp_paper_orchestrator_lower_resolved_at_open_from_open_input_lower_resolved.
    {
      eapply mcp_paper_orchestrator_recovery_from_acs_adapter.
      {
        subst local_tr.
        eapply acs_watched_slots_scheduled_from_local_liveness.
        {
          exact Hcfg.
        }
        {
          intros v _Hhonest.
          apply acs_conductor_liveness_statement_holds.
        }
        {
          exact HslotsScheduled.
        }
        {
          exact Htriggers.
        }
      }
      {
        eapply acs_conductor_timed_open_adapter_transfer.
        {
          exact Hliveness_embedding.
        }
        {
          subst local_tr source.
          eapply acs_timed_open_replay_adapter; eauto.
        }
      }
    }
    {
      exact Hopen_input_resolved.
    }
  Qed.

  (**
    Full-trace embedding bridge using the concrete prior-open completion
    obligation.  Compared with
    [mcp_conductor_interfaces_from_executable_acs_replay_embedding_open_input_lower_resolved],
    callers no longer need to decide the skip case themselves: unopened lower
    slots are handled by the executable open-skip rule, while previously opened
    lower slots must complete by the watched deadline.
  *)
  Theorem mcp_conductor_interfaces_from_executable_acs_replay_embedding_prior_lower_open_completed
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    mcp_paper_orchestrator_prior_lower_open_completed
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    McpConductorSafetyInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    McpConductorLivenessInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots target.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding Hprior_open_completed.
    eapply
      mcp_conductor_interfaces_from_executable_acs_replay_embedding_open_input_lower_resolved;
      try eassumption.
    eapply
      mcp_paper_orchestrator_open_input_lower_resolved_from_prior_lower_open_completed.
    exact Hprior_open_completed.
  Qed.

  (**
    Full-trace embedding bridge using the sharper own-deadline obligation for
    lower opened slots.  The only extra scheduling premise is monotonicity of
    slot deadlines; the needed fact that target-trace openings are scheduled is
    derived from the safety replay/embedding hypotheses already present here.
  *)
  Theorem mcp_conductor_interfaces_from_executable_acs_replay_embedding_prior_lower_open_completed_at_own_deadline
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    slot_schedule_deadlines_monotone slot_at ->
    mcp_paper_orchestrator_prior_lower_open_completed_at_own_deadline
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    McpConductorSafetyInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    McpConductorLivenessInterface
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots target.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding
      Hdeadline_monotone Hprior_open_completed_at_own_deadline.
    set
      (local_tr :=
         fun v => acs_conductor_execution cfg (startup_time v) (inputs v)).
    set (source := acs_timed_open_replay_trace entries).
    assert
      (Hlocal_safety :
        @acs_honest_local_safety Validator node_is_honest cfg local_tr).
    {
      intros v Hhonest.
      subst local_tr.
      eapply acs_conductor_safety_statement_holds.
      exact (HsafetyEnv v Hhonest).
    }
    assert
      (Hsource_safety :
        McpConductorSafetyInterface
          (validators:=validators)
          (validators_all:=validators_all)
          (validators_nodup:=validators_nodup)
          (node_is_honest:=node_is_honest)
          (network_delta:=network_delta)
          (phase_gap:=phase_gap)
          (clock_epsilon:=clock_epsilon)
          slot_at source).
    {
      subst source.
      apply mcp_conductor_safety_interface_from_paper_orchestrator_safety.
      eapply mcp_paper_orchestrator_safety_from_replay.
      {
        exact Hcfg.
      }
      {
        exact Hlocal_safety.
      }
      {
        subst local_tr.
        exact Hwf.
      }
      {
        exact Hprefix_agreement.
      }
    }
    assert
      (Htarget_safety :
        McpConductorSafetyInterface
          (validators:=validators)
          (validators_all:=validators_all)
          (validators_nodup:=validators_nodup)
          (node_is_honest:=node_is_honest)
          (network_delta:=network_delta)
          (phase_gap:=phase_gap)
          (clock_epsilon:=clock_epsilon)
          slot_at target).
    {
      eapply mcp_conductor_safety_interface_transfer; eauto.
    }
    eapply
      mcp_conductor_interfaces_from_executable_acs_replay_embedding_prior_lower_open_completed;
      try eassumption.
    eapply mcp_paper_orchestrator_prior_lower_open_completed_from_own_deadline.
    {
      exact Hdeadline_monotone.
    }
    {
      exact (mcp_conductor_safety_openings_scheduled Htarget_safety).
    }
    {
      exact Hprior_open_completed_at_own_deadline.
    }
  Qed.

  (**
    Full public-environment form of the executable ACS replay bridge.  This
    theorem composes the executable ACS/median Conductor proof, the timed-open
    replay embedding into a full Chorus trace, and the non-Conductor module
    assumptions.  Its conclusion is the monolithic public environment shape
    still consumed by the existing Chorus safety and liveness theorem scripts.
  *)
  Theorem mcp_environments_from_executable_acs_replay_embedding
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    McpSafetyEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    McpLivenessEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hprefix_resolution
      Hsafety_embedding Hliveness_embedding
      Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_conductor_interfaces_from_executable_acs_replay_embedding
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (mvba_latency:=mvba_latency)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hnodup Hwatched Hunique
         Hprefix_agreement Hprefix_resolution
         Hsafety_embedding Hliveness_embedding)
      as [Hsafety_interface Hliveness_interface].
    split.
    {
      exact
        (mcp_safety_environment_from_module_and_conductor
           Hmodule_safety Hsafety_interface).
    }
    {
      exact
        (mcp_liveness_environment_from_module_and_conductor
           Hmodule_liveness Hliveness_interface).
    }
  Qed.

  (**
    Public-environment embedding bridge with replay-local prefix resolution.
    This is the same environment composition as
    [mcp_environments_from_executable_acs_replay_embedding], but the Conductor
    interface is obtained from the replay no-lower-open condition instead of a
    raw [mcp_paper_orchestrator_prefix_resolution] premise.
  *)
  Theorem mcp_environments_from_executable_acs_replay_embedding_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    McpSafetyEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    McpLivenessEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hno_lower
      Hsafety_embedding Hliveness_embedding
      Hmodule_safety Hmodule_liveness.
    assert (Hinterfaces :
      McpConductorSafetyInterface
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        slot_at target /\
      McpConductorLivenessInterface
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        slot_at
        GST ell conductor_open_lag mvba_latency (length watched_slots)
        watched_slots target).
    {
      eapply
        mcp_conductor_interfaces_from_executable_acs_replay_embedding_no_lower_open_before;
        eauto.
    }
    destruct Hinterfaces as [Hsafety_interface Hliveness_interface].
    split.
    {
      exact
        (mcp_safety_environment_from_module_and_conductor
           Hmodule_safety Hsafety_interface).
    }
    {
      exact
        (mcp_liveness_environment_from_module_and_conductor
           Hmodule_liveness Hliveness_interface).
    }
  Qed.

  (**
    Public-environment embedding bridge with target-side
    completion-or-skip prefix evidence.  This is the environment-level
    counterpart of
    [mcp_conductor_interfaces_from_executable_acs_replay_embedding_lower_resolved_at_open].
    The pure replay trace supplies ACS-sourced openings and safety schedule
    integrity, while the full target trace supplies the lower-slot
    completion-or-skip evidence needed for liveness.
  *)
  Theorem mcp_environments_from_executable_acs_replay_embedding_lower_resolved_at_open
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    mcp_paper_orchestrator_lower_resolved_at_open
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    McpSafetyEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    McpLivenessEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding Hlower_resolved
      Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_conductor_interfaces_from_executable_acs_replay_embedding_lower_resolved_at_open
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (mvba_latency:=mvba_latency)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hprefix_agreement
         Hsafety_embedding Hliveness_embedding Hlower_resolved)
      as [Hsafety_interface Hliveness_interface].
    split.
    {
      exact
        (mcp_safety_environment_from_module_and_conductor
           Hmodule_safety Hsafety_interface).
    }
    {
      exact
        (mcp_liveness_environment_from_module_and_conductor
           Hmodule_liveness Hliveness_interface).
    }
  Qed.

  (**
    Public-environment embedding bridge using invariant-shaped target-side
    prefix evidence.  This is the environment-level counterpart of
    [mcp_conductor_interfaces_from_executable_acs_replay_embedding_open_input_lower_resolved].
  *)
  Theorem mcp_environments_from_executable_acs_replay_embedding_open_input_lower_resolved
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    mcp_paper_orchestrator_open_input_lower_resolved
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    McpSafetyEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    McpLivenessEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding Hopen_input_resolved
      Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_conductor_interfaces_from_executable_acs_replay_embedding_open_input_lower_resolved
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (mvba_latency:=mvba_latency)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hprefix_agreement
         Hsafety_embedding Hliveness_embedding Hopen_input_resolved)
      as [Hsafety_interface Hliveness_interface].
    split.
    {
      exact
        (mcp_safety_environment_from_module_and_conductor
           Hmodule_safety Hsafety_interface).
    }
    {
      exact
        (mcp_liveness_environment_from_module_and_conductor
           Hmodule_liveness Hliveness_interface).
    }
  Qed.

  (**
    Public-environment embedding bridge using the prior-open completion
    obligation.
  *)
  Theorem mcp_environments_from_executable_acs_replay_embedding_prior_lower_open_completed
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    mcp_paper_orchestrator_prior_lower_open_completed
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    McpSafetyEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    McpLivenessEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding Hprior_open_completed
      Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_conductor_interfaces_from_executable_acs_replay_embedding_prior_lower_open_completed
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (mvba_latency:=mvba_latency)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hprefix_agreement
         Hsafety_embedding Hliveness_embedding Hprior_open_completed)
      as [Hsafety_interface Hliveness_interface].
    split.
    {
      exact
        (mcp_safety_environment_from_module_and_conductor
           Hmodule_safety Hsafety_interface).
    }
    {
      exact
        (mcp_liveness_environment_from_module_and_conductor
           Hmodule_liveness Hliveness_interface).
    }
  Qed.

  (**
    Public-environment embedding bridge using the own-deadline completion
    obligation for lower opened slots.
  *)
  Theorem mcp_environments_from_executable_acs_replay_embedding_prior_lower_open_completed_at_own_deadline
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    slot_schedule_deadlines_monotone slot_at ->
    mcp_paper_orchestrator_prior_lower_open_completed_at_own_deadline
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    McpSafetyEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    McpLivenessEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding
      Hdeadline_monotone Hprior_open_completed_at_own_deadline
      Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_conductor_interfaces_from_executable_acs_replay_embedding_prior_lower_open_completed_at_own_deadline
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (mvba_latency:=mvba_latency)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hprefix_agreement
         Hsafety_embedding Hliveness_embedding
         Hdeadline_monotone Hprior_open_completed_at_own_deadline)
      as [Hsafety_interface Hliveness_interface].
    split.
    {
      exact
        (mcp_safety_environment_from_module_and_conductor
           Hmodule_safety Hsafety_interface).
    }
    {
      exact
        (mcp_liveness_environment_from_module_and_conductor
           Hmodule_liveness Hliveness_interface).
    }
  Qed.

  (**
    Public-environment form for the pure replay trace.  Unlike the embedding
    theorem above, this theorem does not require the caller to relate the replay
    trace to a larger Chorus trace: the target trace is exactly the list of
    replayed [MInputOpenSlot] events.
  *)
  Theorem mcp_environments_from_executable_acs_replay
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_timed_open_replay_trace entries) ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_timed_open_replay_trace entries) net ->
    McpSafetyEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at (acs_timed_open_replay_trace entries) /\
    McpLivenessEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_timed_open_replay_trace entries) net.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hprefix_resolution
      Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_conductor_interfaces_from_executable_acs_replay
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (mvba_latency:=mvba_latency)
         (watched_slots:=watched_slots)
         (entries:=entries)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hnodup Hwatched Hunique
         Hprefix_agreement Hprefix_resolution)
      as [Hsafety_interface Hliveness_interface].
    split.
    {
      exact
        (mcp_safety_environment_from_module_and_conductor
           Hmodule_safety Hsafety_interface).
    }
    {
      exact
        (mcp_liveness_environment_from_module_and_conductor
           Hmodule_liveness Hliveness_interface).
    }
  Qed.

  (**
    Public-environment form for the pure replay trace with replay-local prefix
    resolution.  It has the same target trace as
    [mcp_environments_from_executable_acs_replay], but uses
    [acs_timed_open_replay_no_lower_open_before_watched] for the finite
    liveness prefix discipline.
  *)
  Theorem mcp_environments_from_executable_acs_replay_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_timed_open_replay_trace entries) net ->
    McpSafetyEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at (acs_timed_open_replay_trace entries) /\
    McpLivenessEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_timed_open_replay_trace entries) net.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hno_lower
      Hmodule_safety Hmodule_liveness.
    assert (Hinterfaces :
      McpConductorSafetyInterface
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        slot_at
        (acs_timed_open_replay_trace entries) /\
      McpConductorLivenessInterface
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        slot_at
        GST ell conductor_open_lag mvba_latency (length watched_slots)
        watched_slots (acs_timed_open_replay_trace entries)).
    {
      eapply
        mcp_conductor_interfaces_from_executable_acs_replay_no_lower_open_before;
        eauto.
    }
    destruct Hinterfaces as [Hsafety_interface Hliveness_interface].
    split.
    {
      exact
        (mcp_safety_environment_from_module_and_conductor
           Hmodule_safety Hsafety_interface).
    }
    {
      exact
        (mcp_liveness_environment_from_module_and_conductor
           Hmodule_liveness Hliveness_interface).
    }
  Qed.

  Lemma acs_timed_open_replay_trace_fast_block_honest_vote_causality
      (entries : list AcsTimedOpenReplayEntry) :
    mcp_fast_block_honest_vote_causality
      (acs_timed_open_replay_trace entries).
  Proof.
    intros ev p sender s mb proposer entry votes signed
      Hin Hp _Hsender _Hbody _Hvalid _Hqc _Hsigned_in _Hhonest_signed.
    unfold acs_timed_open_replay_trace in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [replay_entry [Hev _HinEntry]].
    subst ev.
    unfold acs_timed_open_replay_event in Hp.
    simpl in Hp.
    contradiction.
  Qed.

  (**
    End-to-end Chorus property form of the executable ACS replay bridge.  This
    theorem uses the environment bridge above to feed the already proved
    public Chorus safety and liveness theorems.

    The final liveness premise is the remaining FastBlock authenticity
    boundary for the non-parametric model.  The key-parametric public theorem
    proves that premise from Byzantine handler parametricity and signature
    soundness; this generic composition theorem keeps it explicit.
  *)
  Theorem mcp_properties_from_executable_acs_replay_embedding
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    @initialized_timed_execution McpTimedParamsT target net ->
    mcp_fast_block_honest_vote_causality target ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots target.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hprefix_resolution
      Hsafety_embedding Hliveness_embedding
      Hexec Hfast_causality Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_environments_from_executable_acs_replay_embedding
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag)
         (mvba_latency:=mvba_latency)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         (net:=net)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hnodup Hwatched Hunique
         Hprefix_agreement Hprefix_resolution
         Hsafety_embedding Hliveness_embedding
         Hmodule_safety Hmodule_liveness)
      as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      eapply
        (mcp_liveness_property_from_fast_block_causality
           fast_metablock_assignment_usable).
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        exact Hfast_causality.
      }
    }
  Qed.

  (**
    End-to-end Chorus property bridge for a full target trace, using
    replay-local prefix resolution for the Conductor replay slice.
  *)
  Theorem mcp_properties_from_executable_acs_replay_embedding_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    @initialized_timed_execution McpTimedParamsT target net ->
    mcp_fast_block_honest_vote_causality target ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots target.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hno_lower
      Hsafety_embedding Hliveness_embedding
      Hexec Hfast_causality Hmodule_safety Hmodule_liveness.
    assert (Henv :
      McpSafetyEnvironment
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        slot_at target /\
      McpLivenessEnvironment
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        slot_at
        GST ell conductor_open_lag timer_lag mvba_latency
        (length watched_slots) queue_capacity watched_slots target net).
    {
      eapply
        mcp_environments_from_executable_acs_replay_embedding_no_lower_open_before;
        eauto.
    }
    destruct Henv as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      eapply
        (mcp_liveness_property_from_fast_block_causality
           fast_metablock_assignment_usable).
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        exact Hfast_causality.
      }
    }
  Qed.

  (**
    End-to-end Chorus property bridge for a full target trace, using
    target-side completion-or-skip evidence for lower-slot prefix resolution.
    This is the property-level counterpart of
    [mcp_environments_from_executable_acs_replay_embedding_lower_resolved_at_open].
  *)
  Theorem mcp_properties_from_executable_acs_replay_embedding_lower_resolved_at_open
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    mcp_paper_orchestrator_lower_resolved_at_open
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    @initialized_timed_execution McpTimedParamsT target net ->
    mcp_fast_block_honest_vote_causality target ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots target.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding Hlower_resolved
      Hexec Hfast_causality Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_environments_from_executable_acs_replay_embedding_lower_resolved_at_open
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag)
         (mvba_latency:=mvba_latency)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         (net:=net)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hprefix_agreement
         Hsafety_embedding Hliveness_embedding Hlower_resolved
         Hmodule_safety Hmodule_liveness)
      as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      eapply
        (mcp_liveness_property_from_fast_block_causality
           fast_metablock_assignment_usable).
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        exact Hfast_causality.
      }
    }
  Qed.

  (**
    End-to-end property bridge for a full target trace, using the
    invariant-shaped target-side prefix evidence.  This is the property-level
    counterpart of
    [mcp_environments_from_executable_acs_replay_embedding_open_input_lower_resolved].
  *)
  Theorem mcp_properties_from_executable_acs_replay_embedding_open_input_lower_resolved
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    mcp_paper_orchestrator_open_input_lower_resolved
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    @initialized_timed_execution McpTimedParamsT target net ->
    mcp_fast_block_honest_vote_causality target ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots target.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding Hopen_input_resolved
      Hexec Hfast_causality Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_environments_from_executable_acs_replay_embedding_open_input_lower_resolved
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag)
         (mvba_latency:=mvba_latency)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         (net:=net)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hprefix_agreement
         Hsafety_embedding Hliveness_embedding Hopen_input_resolved
         Hmodule_safety Hmodule_liveness)
      as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      eapply
        (mcp_liveness_property_from_fast_block_causality
           fast_metablock_assignment_usable).
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        exact Hfast_causality.
      }
    }
  Qed.

  (**
    End-to-end property bridge for a full target trace, using the concrete
    prior-open completion obligation.
  *)
  Theorem mcp_properties_from_executable_acs_replay_embedding_prior_lower_open_completed
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    mcp_paper_orchestrator_prior_lower_open_completed
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    @initialized_timed_execution McpTimedParamsT target net ->
    mcp_fast_block_honest_vote_causality target ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots target.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding Hprior_open_completed
      Hexec Hfast_causality Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_environments_from_executable_acs_replay_embedding_prior_lower_open_completed
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag)
         (mvba_latency:=mvba_latency)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         (net:=net)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hprefix_agreement
         Hsafety_embedding Hliveness_embedding Hprior_open_completed
         Hmodule_safety Hmodule_liveness)
      as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      eapply
        (mcp_liveness_property_from_fast_block_causality
           fast_metablock_assignment_usable).
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        exact Hfast_causality.
      }
    }
  Qed.

  (**
    End-to-end property bridge for a full target trace, using the own-deadline
    completion obligation for lower opened slots.
  *)
  Theorem mcp_properties_from_executable_acs_replay_embedding_prior_lower_open_completed_at_own_deadline
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (target : list McpEventT) (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    McpConductorSafetyTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      (acs_timed_open_replay_trace entries) target ->
    McpConductorLivenessTraceEmbedding
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency (length watched_slots)
      watched_slots (acs_timed_open_replay_trace entries) target ->
    slot_schedule_deadlines_monotone slot_at ->
    mcp_paper_orchestrator_prior_lower_open_completed_at_own_deadline
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots target ->
    @initialized_timed_execution McpTimedParamsT target net ->
    mcp_fast_block_honest_vote_causality target ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots target net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at target /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots target.
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hprefix_agreement
      Hsafety_embedding Hliveness_embedding
      Hdeadline_monotone Hprior_open_completed_at_own_deadline
      Hexec Hfast_causality Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_environments_from_executable_acs_replay_embedding_prior_lower_open_completed_at_own_deadline
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag)
         (mvba_latency:=mvba_latency)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (target:=target)
         (net:=net)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hprefix_agreement
         Hsafety_embedding Hliveness_embedding
         Hdeadline_monotone Hprior_open_completed_at_own_deadline
         Hmodule_safety Hmodule_liveness)
      as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      eapply
        (mcp_liveness_property_from_fast_block_causality
           fast_metablock_assignment_usable).
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        exact Hfast_causality.
      }
    }
  Qed.

  (**
    End-to-end property form for the pure replay trace.  Replayed open events
    send no packets, so the FastBlock causality obligation required by the
    monomorphic liveness proof is discharged by
    [acs_timed_open_replay_trace_fast_block_honest_vote_causality].
  *)
  Theorem mcp_properties_from_executable_acs_replay
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_timed_open_replay_trace entries) ->
    @initialized_timed_execution McpTimedParamsT
      (acs_timed_open_replay_trace entries) net ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_timed_open_replay_trace entries) net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at (acs_timed_open_replay_trace entries) /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hprefix_resolution
      Hexec Hmodule_safety Hmodule_liveness.
    destruct
      (mcp_environments_from_executable_acs_replay
         (cfg:=cfg)
         (GST:=GST)
         (ell:=ell)
         (conductor_open_lag:=conductor_open_lag)
         (timer_lag:=timer_lag)
         (mvba_latency:=mvba_latency)
         (queue_capacity:=queue_capacity)
         (watched_slots:=watched_slots)
         (entries:=entries)
         (net:=net)
         startup_time inputs
         Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
         Hwf Hcovers Hnodup Hwatched Hunique
         Hprefix_agreement Hprefix_resolution
         Hmodule_safety Hmodule_liveness)
      as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      eapply
        (mcp_liveness_property_from_fast_block_causality
           fast_metablock_assignment_usable).
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        apply acs_timed_open_replay_trace_fast_block_honest_vote_causality.
      }
    }
  Qed.

  (**
    End-to-end property theorem for the pure replay trace with replay-local
    prefix resolution.  As in [mcp_properties_from_executable_acs_replay], the
    replay trace emits no FastBlock packets, so vote causality is discharged by
    the replay-shape lemma.
  *)
  Theorem mcp_properties_from_executable_acs_replay_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    @initialized_timed_execution McpTimedParamsT
      (acs_timed_open_replay_trace entries) net ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_timed_open_replay_trace entries) net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at (acs_timed_open_replay_trace entries) /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hno_lower
      Hexec Hmodule_safety Hmodule_liveness.
    assert (Henv :
      McpSafetyEnvironment
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        slot_at (acs_timed_open_replay_trace entries) /\
      McpLivenessEnvironment
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (node_is_honest:=node_is_honest)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        slot_at
        GST ell conductor_open_lag timer_lag mvba_latency
        (length watched_slots) queue_capacity watched_slots
        (acs_timed_open_replay_trace entries) net).
    {
      eapply
        mcp_environments_from_executable_acs_replay_no_lower_open_before;
        eauto.
    }
    destruct Henv as [Henv_safety Henv_liveness].
    split.
    {
      eapply mcp_safety_statement_holds.
      {
        exact Hexec.
      }
      {
        exact Henv_safety.
      }
    }
    {
      eapply
        (mcp_liveness_property_from_fast_block_causality
           fast_metablock_assignment_usable).
      {
        exact Hexec.
      }
      {
        exact Henv_liveness.
      }
      {
        apply acs_timed_open_replay_trace_fast_block_honest_vote_causality.
      }
    }
  Qed.

  (**
    Pure replay property theorem with the execution premise discharged from the
    concrete replay-step skeleton above.

    Compared with [mcp_properties_from_executable_acs_replay], callers no
    longer have to separately prove [initialized_timed_execution] for the
    replay trace.  They instead prove the more local
    [acs_timed_open_replay_realizable_execution] obligations: each replayed
    open starts from the matching honest local Chorus state, is strictly later
    than the previous network time, and carries the log computed by the honest
    [MInputOpenSlot] handler.
  *)
  Theorem mcp_properties_from_realizable_executable_acs_replay
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    mcp_paper_orchestrator_prefix_resolution
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      GST ell conductor_open_lag mvba_latency watched_slots
      (acs_timed_open_replay_trace entries) ->
    acs_timed_open_replay_realizable_execution
      (@timed_init_network McpTimedParamsT) net entries ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_timed_open_replay_trace entries) net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at (acs_timed_open_replay_trace entries) /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hprefix_resolution
      Hreplay_exec Hmodule_safety Hmodule_liveness.
    eapply mcp_properties_from_executable_acs_replay; eauto.
    unfold initialized_timed_execution.
    apply acs_timed_open_replay_realizable_execution_step_star.
    exact Hreplay_exec.
  Qed.

  (**
    Realizable pure replay property theorem with replay-local prefix
    resolution.  This is the strongest pure replay bridge in this file: the
    timed execution is derived from local replay-step realizability, and the
    finite liveness prefix discipline is derived from the no-lower-open replay
    condition rather than assumed as a paper-level prefix-resolution record.
  *)
  Theorem mcp_properties_from_realizable_executable_acs_replay_no_lower_open_before
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    acs_timed_open_replay_no_lower_open_before_watched
      watched_slots entries ->
    acs_timed_open_replay_realizable_execution
      (@timed_init_network McpTimedParamsT) net entries ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_timed_open_replay_trace entries) net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at (acs_timed_open_replay_trace entries) /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hno_lower
      Hreplay_exec Hmodule_safety Hmodule_liveness.
    eapply mcp_properties_from_executable_acs_replay_no_lower_open_before;
      eauto.
    unfold initialized_timed_execution.
    apply acs_timed_open_replay_realizable_execution_step_star.
    exact Hreplay_exec.
  Qed.

  (**
    Realizable pure replay property theorem with a skip-only replay-order
    premise.  This is the same endpoint as
    [mcp_properties_from_realizable_executable_acs_replay_no_lower_open_before],
    but callers prove the concrete per-validator replay ordering condition
    [acs_timed_open_replay_watched_prefix_ordered].  The theorem derives the
    no-lower-open condition internally.  This theorem is useful for pure open
    replay slices; it is not the final shape expected from a full Conductor
    wrapper that also emits slot-completion observations.
  *)
  Theorem mcp_properties_from_realizable_executable_acs_replay_watched_prefix_ordered
      (cfg : @AcsConductorConfig Validator)
      (GST ell conductor_open_lag timer_lag mvba_latency queue_capacity : nat)
      (watched_slots : list SlotT)
      (startup_time : Validator -> LocalTime)
      (inputs : Validator -> list (@AcsConductorInput Validator))
      (entries : list AcsTimedOpenReplayEntry)
      (net : McpNetworkT) :
    @acs_mcp_config_matches
      Validator network_delta clock_epsilon slot_at cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      AcsConductorSafetyEnvironment
        cfg (honest_node node_is_honest)
        (acs_conductor_execution cfg (startup_time v) (inputs v))) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger
        cfg (acs_conductor_execution cfg (startup_time v) (inputs v)) s) ->
    acs_timed_open_replay_wf
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    acs_timed_open_replay_covers_watched
      GST ell conductor_open_lag watched_slots
      (fun v => acs_conductor_execution cfg (startup_time v) (inputs v))
      entries ->
    List.NoDup watched_slots ->
    acs_timed_open_replay_entries_in_watched watched_slots entries ->
    acs_timed_open_replay_slots_unique entries ->
    mcp_paper_orchestrator_prefix_agreement
      (node_is_honest:=node_is_honest)
      (acs_timed_open_replay_trace entries) ->
    acs_timed_open_replay_watched_prefix_ordered watched_slots entries ->
    acs_timed_open_replay_realizable_execution
      (@timed_init_network McpTimedParamsT) net entries ->
    McpSafetyModuleEnvironmentT ->
    McpLivenessModuleEnvironment
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at
      GST ell conductor_open_lag timer_lag mvba_latency
      (length watched_slots) queue_capacity watched_slots
      (acs_timed_open_replay_trace entries) net ->
    mcp_safety_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (node_is_honest:=node_is_honest)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      slot_at (acs_timed_open_replay_trace entries) /\
    mcp_liveness_property
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      GST ell conductor_open_lag mvba_latency
      watched_slots (acs_timed_open_replay_trace entries).
  Proof.
    intros Hcfg Hskew HsafetyEnv HslotsScheduled Htriggers
      Hwf Hcovers Hnodup Hwatched Hunique
      Hprefix_agreement Hordered
      Hreplay_exec Hmodule_safety Hmodule_liveness.
    eapply mcp_properties_from_realizable_executable_acs_replay_no_lower_open_before;
      eauto.
    eapply acs_timed_open_replay_no_lower_from_watched_prefix_ordered.
    exact Hordered.
  Qed.
End McpConductorAcsTimedOpen.
