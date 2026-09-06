(**
  Public theorem statements for the MCP/Cadence model.

  This file is intentionally a statement surface, not a proof file.  It
  instantiates the concrete timed event and network types from
  [mcp_protocol.v], defines the externally visible log vocabulary, and states
  the paper-level safety and liveness properties from
  [p2_problem_definition.tex].

  The key public guarantees are:

  - [mcp_safety_statement]: honest validators' emitted local-log snapshots are
    well-formed, append-only over time, and mutually consistent.
  - [mcp_liveness_statement]: for every watched slot whose start time is at
    least [ell] after GST, every honest validator emits a log containing a
    well-formed proposal vector for that slot by an explicit finite deadline,
    assuming bounded local-clock skew, bounded local-timer lag, bounded
    Conductor-open serialization, bounded active slots, and post-GST delivery of
    retained honest-to-honest packets.
  - [mcp_correctness_statement]: the bundle of safety and finite-observation
    liveness used by this formalization.

  The MCP paper also states censorship-resistance and hiding guarantees.  They
  are deliberately not part of [mcp_correctness_statement] yet.  The current
  surface covers only the safety/liveness milestone requested here; proposal
  inclusion and hiding need additional DA/crypto/adversary interfaces beyond
  the log-safety and log-liveness statements below.

  The current liveness statement is finite-observation rather than an infinite
  trace theorem: it quantifies over a finite list of slots under observation and
  a finite timed execution prefix that is assumed long enough to observe them.
  It also exposes the Conductor/log-layer premise that lower slot numbers have
  been completed or implicitly skipped by the same observation deadline.  That
  premise is the finite-prefix form of the induction in the paper's Cadence
  liveness proof; it must eventually be derived from a concrete Conductor model,
  not treated as a Chorus progress fact.  The paper's universal "every
  post-grace slot" claim is recovered only after quantifying over arbitrary
  finite slot sets with their resolved prefixes, or after adding an infinite
  trace wrapper plus a Conductor proof.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpTheoremStatements.
  (** * Parameters of the concrete MCP model *)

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

  (**
    Boolean classifier for honest validators.  Honest protocol handlers do not
    get to branch on this classifier; it is used by the wrapper to select the
    honest or Byzantine handler and by theorem statements to quantify over the
    correct validators.
  *)
  Variable node_is_honest : Validator -> bool.

  (**
    Post-GST message delay parameter used by the Chorus slot protocol.  A slot
    starts at [slot_deadline s - network_delta], which is when proposers must
    disseminate if their chunks are to reach honest validators by the deadline.
  *)
  Variable network_delta : nat.
  (**
    Public global-time spacing between the post-deadline Chorus phases.  The
    paper writes these phases as [deadline + Delta] and [deadline + 2Delta]
    under ideal local timers.  In the timed executable model, [phase_gap] is
    the configured spacing used by the protocol; liveness requires it to cover
    both network delivery and local timer reaction lag.
  *)
  Variable phase_gap : nat.
  (**
    Public local-clock skew bound used by the honest protocol when it schedules
    local timers.  The timed semantics interprets timer deadlines as local
    clock readings; scheduling a phase at [phase_time + clock_epsilon] prevents
    a fast local clock from firing the phase before the corresponding global
    physical time.
  *)
  Variable clock_epsilon : nat.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let McpLogT : Type := McpLog Validator Payload.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.

  (**
    The paper treats slots as a global read-only schedule: for every positive
    slot number there is exactly one slot record, and deadlines are monotone in
    slot number.  [slot_at n] is that canonical slot for number [n].  Protocol
    handlers do not compute from [slot_at]; it is statement-level environment
    data used to rule out impossible traces that mix two different slot records
    with the same slot number.
  *)
  Variable slot_at : nat -> SlotT.

  Definition mcp_slot_in_schedule (s : SlotT) : Prop :=
    slot_in_schedule slot_at s.

  (**
    Finite theorem statements use this record as the paper's slot-schedule
    assumption.  The first-deadline condition is the paper's requirement that
    the first slot starts at nonnegative time, i.e. its deadline is at least
    the network-delay parameter used in [slot_start].
  *)
  Record McpSlotScheduleEnvironment : Prop := {
    mcp_slot_schedule_wf :
      slot_schedule_wf slot_at;
    (**
      The paper's proposer set for each slot is a subset of the validator set.
      This also justifies later finite-buffer accounting that bounds per-slot
      proposer traffic by [length validators].
    *)
    mcp_slot_schedule_proposers_subset :
      slot_schedule_proposers_subset validators slot_at;
    mcp_slot_schedule_first_deadline :
      network_delta <= slot_deadline (slot_at 1)
  }.

  (** Abstract DA/crypto/MVBA hooks used by [mcp_protocol.v]. *)
  Variable proposal_root : ProposalT -> Root.
  Variable proposal_chunk : ProposalT -> Validator -> Chunk.
  Variable proposal_merkle_proof : ProposalT -> Validator -> MerkleProof.
  (**
    DA-side re-encoding hooks used by the fallback path.  When
    [fallback_decoded_root] says an honest validator has decoded a positive
    fallback root, the paper's fallback algorithm re-encodes that proposal and
    sends every validator its assigned chunk.  These hooks abstract the
    re-encoded chunk and its Merkle proof while keeping the emitted traffic
    bounded by the validator set.
  *)
  Variable fallback_reencoded_chunk :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list (@Entry Validator Root) ->
    list (@ChunkMessage Validator Root Chunk MerkleProof Sig) ->
    list (Validator * Share) -> option ProposalVectorT.
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator ->
    list (@VoteMessage Validator Root Chunk MerkleProof Sig) ->
    list (@ChunkMessage Validator Root Chunk MerkleProof Sig) ->
    option (Root * Sig).

  Variable sign_proposal_root : Validator -> SlotT -> Root -> Sig.
  Variable sign_entry : Validator -> @Entry Validator Root -> Sig.
  Variable sign_fallback_entry : Validator -> @Entry Validator Root -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.
  Variable sign_commit_entries :
    Validator -> SlotT -> list (@Entry Validator Root) -> Sig.

  Variable valid_chunk_message :
    @ChunkMessage Validator Root Chunk MerkleProof Sig -> bool.
  (**
    Verify a first-round proposal vote under the validator identity carried in
    [vote_message_voter].  Forwarded votes are allowed; packet source is not
    the signer identity.
  *)
  Variable valid_vote_message :
    Validator ->
    @VoteMessage Validator Root Chunk MerkleProof Sig -> bool.
  Variable valid_fast_metablock : @MetaBlock Validator Root Sig -> bool.
  (**
    Verify a fast commit vote under [commit_vote_voter].
  *)
  Variable valid_commit_vote :
    Validator -> @CommitVoteRecord Validator Root Share Sig -> bool.
  Variable valid_fast_commit_certificate :
    SlotT -> list (@Entry Validator Root) -> FastCommitCert -> bool.
  (**
    Verify a fallback vote under [fallback_vote_voter].
  *)
  Variable valid_fallback_vote :
    Validator -> @FallbackVoteMessage Validator Root Sig -> bool.
  (**
    External-validity predicate for values proposed to the black-box MVBA
    module.  The paper's MVBA accepts proposals only for valid meta-blocks; this
    predicate models that precondition separately from certificate checking.
  *)
  Variable valid_mvba_input :
    @MetaBlock Validator Root Sig -> bool.
  Variable valid_mvba_certificate :
    @MetaBlock Validator Root Sig -> MvbaCert -> bool.

  (**
    Construct a fast-path meta-block from the first-round votes currently
    stored by an honest validator.  This is an abstract aggregation hook, not
    Byzantine code, so the Byzantine-handler parametricity theorem does not
    constrain it.  The key-parametric public statement therefore includes a
    separate preservation theorem saying that every signature in a returned
    meta-block came from the supplied vote list.
  *)
  Variable try_fast_metablock :
    SlotT ->
    list (@VoteMessage Validator Root Chunk MerkleProof Sig) ->
    option (@MetaBlock Validator Root Sig).
  Variable try_fast_commit_certificate :
    SlotT ->
    list (@Entry Validator Root) ->
    list (@CommitVoteRecord Validator Root Share Sig) ->
    option FastCommitCert.
  Variable try_fallback_metablock :
    SlotT ->
    list (@FallbackVoteMessage Validator Root Sig) ->
    option (@MetaBlock Validator Root Sig).

  (**
    Byzantine handlers are abstract pure functions plugged into the same timed
    execution interface as honest handlers.  The monomorphic theorem statements
    constrain their observable behavior through environment fields.  The
    key-parametric public statements instead instantiate polymorphic Byzantine
    handlers and derive the needed signature-authenticity facts from a
    relational parametricity theorem plus cryptographic domain-separation
    assumptions.
  *)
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
    Validator -> @McpInput Validator Payload Root Sig MvbaCert ->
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
    list (timer_command McpTimerT).
  Variable byzantine_timer_handler :
    Validator -> McpTimerT -> ByzantineData ->
    list (@McpOutput Validator Payload Root Sig) * ByzantineData *
    list (Validator *
      @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert) *
    list (timer_command McpTimerT).

  (**
    [local_clock v t] is validator [v]'s local clock reading at global physical
    time [t].  Timer assumptions use it to express bounded clock skew without
    giving protocol handlers access to the clock as ordinary state.
  *)
  Variable local_clock : Validator -> GlobalTime -> LocalTime.

  (**
    Concrete timed-network parameter package obtained by plugging the MCP
    protocol and Byzantine handlers into [timed_nw_semantics.v].
  *)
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

  (**
    Concrete packet, event, and network-state types for this MCP instantiation.
    These are the actual timed semantics artifacts: events include packet
    delivery/drop, external input, startup, timer firing, and idle time advance.
  *)
  Let McpPacketT : Type := @timed_packet McpTimedParamsT.
  Let McpEventT : Type := @timed_event McpTimedParamsT.
  Let McpNetworkT : Type := @timed_network McpTimedParamsT.
  Let McpInputT : Type := @input McpTimedParamsT.
  Let McpSlotStateT : Type :=
    @McpSlotState Validator Root Chunk MerkleProof Share Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.

  Definition honest_node (v : Validator) : Prop :=
    node_is_honest v = true.

  (** * Trace vocabulary *)

  (**
    A packet is covered by the post-GST synchrony assumption only when both
    endpoints are honest.  Byzantine senders and Byzantine destinations remain
    unconstrained.
  *)
  Definition mcp_reliable_packet (p : McpPacketT) : Prop :=
    honest_node (tp_sender p) /\ honest_node (tp_dst p).

  (**
    Extract the externally visible outputs of a timed event.  For delivery
    events, the handler node is the packet destination; for input, startup, and
    timer events, it is the node named directly in the event.
  *)
  Definition mcp_event_outputs
      (h : Validator) (out : @McpOutput Validator Payload Root Sig)
      (ev : McpEventT) : Prop :=
	    match te_kind ev with
	    | TimedEventDeliver p outputs _ =>
	        tp_dst p = h /\ In out outputs
	    | TimedEventDeliverTimers p outputs _ _ =>
	        tp_dst p = h /\ In out outputs
	    | TimedEventInput h' _ outputs _ _ =>
	        h' = h /\ In out outputs
    | TimedEventStartup h' outputs _ _ =>
        h' = h /\ In out outputs
    | TimedEventTimer h' _ outputs _ _ =>
        h' = h /\ In out outputs
    | TimedEventDrop _ => False
    | TimedEventIdle => False
    end.

  (**
    A validator emitted [log] as its current local log no later than physical
    time [t].  The paper speaks about a local log at every time; this finite
    trace model observes those logs through explicit [MOutputLog] snapshots.
  *)
  Definition mcp_log_output_by_time
      (tr : list McpEventT) (t : nat)
      (v : Validator) (log : McpLogT) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= t /\
      mcp_event_outputs v (MOutputLog log) ev.

  (**
    A validator emitted a finalization output for proposal vector [pv] no later
    than [t].  Finalization is useful for stating slot-consensus claims, while
    MCP safety/liveness are phrased over log outputs.
  *)
  Definition mcp_finalized_by_time
      (tr : list McpEventT) (t : nat)
      (v : Validator) (pv : ProposalVectorT) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= t /\
      mcp_event_outputs v (MOutputFinalized pv) ev.

  (**
    The Conductor-to-protocol boundary is an actual open-slot input event.  The
    accompanying [MOutputOpened] snapshot is useful for trace observations, but
    liveness assumptions should still identify the event as the input that
    causes the honest handler to start the slot instance and schedule its
    timers.
  *)
  Definition mcp_open_slot_input_event
      (v : Validator) (s : SlotT) (ev : McpEventT) : Prop :=
    @event_input McpTimedParamsT v (MInputOpenSlot s) ev.

  (**
    A validator opened slot [s] by time [t].  Opening is the observable event
    that starts the local slot-consensus instance and, by the framework
    algorithm, implicitly skips smaller slot numbers that were not already
    opened.
  *)
  Definition mcp_slot_opened_by_time
      (tr : list McpEventT) (t : nat)
      (v : Validator) (s : SlotT) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= t /\
      mcp_event_outputs v (MOutputOpened s) ev.

  Definition mcp_slot_number_opened_by_time
      (tr : list McpEventT) (t : nat)
      (v : Validator) (slot_no : nat) : Prop :=
    exists s,
      slot_number s = slot_no /\
      mcp_slot_opened_by_time tr t v s.

  (**
    Slot consensus reported completion for [slot_no] by time [t].  In the
    handler this is emitted when a slot finalizes and notifies the Conductor.
  *)
  Definition mcp_slot_completed_by_time
      (tr : list McpEventT) (t : nat)
      (v : Validator) (slot_no : nat) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= t /\
      mcp_event_outputs v (MOutputCompleted slot_no) ev.

  (**
    Slot [slot_no] was implicitly skipped by time [t].  This follows the
    framework line that, when a validator opens a higher slot, it marks every
    lower-numbered slot it has neither opened nor completed as skipped.  The
    negative opening condition ranges over any opened slot with the same number,
    not just the canonical schedule slot, so it matches the executable handler's
    number-based skip frontier.  The exclusions are strict in event time because
    a timed event is atomic: opening a higher slot skips lower numbers from the
    pre-state of that same event, so only strictly earlier openings/completions
    can block the skip interpretation.  The completion exclusion matters because
    transferable commit proofs have no active-participation precondition: an
    honest validator can learn a valid commitment for an unopened lower slot
    before it later opens a higher slot, and that lower slot should then count
    as completed rather than skipped.
  *)
  Definition mcp_slot_skipped_by_time
      (tr : list McpEventT) (t : nat)
      (v : Validator) (slot_no : nat) : Prop :=
    exists higher ev,
      slot_no < slot_number higher /\
      In ev tr /\
      te_time ev <= t /\
      mcp_event_outputs v (MOutputOpened higher) ev /\
      ( ~ exists lower ev_lower,
          slot_number lower = slot_no /\
          In ev_lower tr /\
          te_time ev_lower < te_time ev /\
          mcp_event_outputs v (MOutputOpened lower) ev_lower) /\
      ~ exists ev_completed,
          In ev_completed tr /\
          te_time ev_completed < te_time ev /\
          mcp_event_outputs
            v (MOutputCompleted slot_no) ev_completed.

  Definition mcp_slot_resolved_by_time
      (tr : list McpEventT) (t : nat)
      (v : Validator) (slot_no : nat) : Prop :=
    mcp_slot_completed_by_time tr t v slot_no \/
    mcp_slot_skipped_by_time tr t v slot_no.

  (**
    Slot [s] is still active for validator [v] at time [t] when [v] has opened
    it but has not yet emitted the completion notification for that slot number.
    This is the observable trace form of the framework's "opened but not yet
    abandoned" slot-consensus instances.
  *)
  Definition mcp_slot_active_by_time
      (tr : list McpEventT) (t : nat)
      (v : Validator) (s : SlotT) : Prop :=
    mcp_slot_opened_by_time tr t v s /\
    ~ mcp_slot_completed_by_time tr t v (slot_number s).

  (**
    Trace-level form of the Conductor bounded-concurrency guarantee from the
    paper: at any physical time, an honest validator has at most [bound]
    distinct opened-but-not-completed slots.  The property is phrased over any
    duplicate-free list of active slots, avoiding a need to enumerate all slots
    in the model.
  *)
  Definition mcp_honest_active_slot_bound
      (tr : list McpEventT) (bound : nat) : Prop :=
    forall v t active_slots,
      honest_node v ->
      List.NoDup active_slots ->
      (forall s,
        In s active_slots ->
        mcp_slot_active_by_time tr t v s) ->
      length active_slots <= bound.

  (**
    An honest validator proposed [mb] to the black-box MVBA module for slot [s]
    by time [t].  In the executable model, MVBA invocation is visible as an
    [MOutputMvbaPropose] output rather than as an internal oracle step.
  *)
  Definition mcp_mvba_proposed_by_time
      (tr : list McpEventT) (t : nat)
      (v : Validator) (s : SlotT)
      (mb : @MetaBlock Validator Root Sig) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= t /\
      mcp_event_outputs v (MOutputMvbaPropose s mb) ev.

  (**
    Validator [v] has made a well-formed MVBA proposal for slot [s] by time
    [t].  The concrete metablock is existential because MVBA agreement does not
    require every honest validator to propose the same value.
  *)
  Definition mcp_mvba_valid_proposal_by_time
      (tr : list McpEventT) (t : nat)
      (v : Validator) (s : SlotT) : Prop :=
    exists mb,
      mcp_mvba_proposed_by_time tr t v s mb /\
      valid_mvba_input mb = true /\
      metablock_slot mb = s.

  (**
    Validator [v] is participating in the slot-[s] MVBA instance at time [t].
    The validator must have visibly opened the slot and must not already have
    completed or skipped it.  Later completion does not remove this obligation:
    it may be the result of receiving the MVBA decision itself.
  *)
  Definition mcp_mvba_participating_by_time
      (tr : list McpEventT) (t : nat)
      (v : Validator) (s : SlotT) : Prop :=
    mcp_slot_opened_by_time tr t v s /\
    ~ mcp_slot_completed_by_time tr t v (slot_number s) /\
    ~ mcp_slot_skipped_by_time tr t v (slot_number s).

  (**
    At least one honest validator has actually joined the slot-[s] MVBA
    instance by cutoff [t].  The black-box MVBA termination contract is only
    required for instances that have such an honest participant.
  *)
  Definition mcp_mvba_honest_participant_by_time
      (tr : list McpEventT) (t : nat) (s : SlotT) : Prop :=
    exists v,
      honest_node v /\
      mcp_mvba_participating_by_time tr t v s.

  (**
    Every honest validator that is participating in slot [s] at the proposal
    cutoff [t] has proposed some externally valid input to that MVBA instance by
    [t].
  *)
  Definition mcp_mvba_all_participating_honest_proposed_by_time
      (tr : list McpEventT) (t : nat) (s : SlotT) : Prop :=
    forall v,
      honest_node v ->
      mcp_mvba_participating_by_time tr t v s ->
      mcp_mvba_valid_proposal_by_time tr t v s.

  (**
    The black-box MVBA module returned a decision callback to validator [v].
    The protocol handles this as an external input carrying the decided
    metablock and the MVBA certificate that makes the decision transferable.
  *)
  Definition mcp_mvba_decision_input_by_time
      (tr : list McpEventT) (t : nat)
      (v : Validator) (s : SlotT)
      (mb : @MetaBlock Validator Root Sig) (cert : MvbaCert) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= t /\
      match te_kind ev with
      | TimedEventInput h (MInputMvbaDecision s' mb' cert') _ _ _ =>
          h = v /\ s' = s /\ mb' = mb /\ cert' = cert
      | _ => False
      end.

  (**
    Causal form of an MVBA decision callback.  The callback must occur in the
    interval chosen by the module-progress assumption.  For post-GST liveness
    this lower bound is [max t GST], where [t] is the proposal cutoff: a
    callback delivered before the protocol emits [MOutputMvbaPropose], or before
    the synchronous part of the execution starts, cannot justify the MVBA
    latency guarantee.
  *)
  Definition mcp_mvba_decision_input_between
      (tr : list McpEventT) (start deadline : nat)
      (v : Validator) (s : SlotT)
      (mb : @MetaBlock Validator Root Sig) (cert : MvbaCert) : Prop :=
    exists ev,
      In ev tr /\
      start <= te_time ev /\
      te_time ev <= deadline /\
      match te_kind ev with
      | TimedEventInput h (MInputMvbaDecision s' mb' cert') _ _ _ =>
          h = v /\ s' = s /\ mb' = mb /\ cert' = cert
      | _ => False
      end.

  (**
    A distributed MVBA instance for slot [s] has decided one value [mb].
    The value is externally valid and for the right slot.  Every honest
    validator that was participating at [proposal_cutoff] receives a callback
    for the same [mb] between [callback_start] and [deadline], and no certified
    callback delivered to such a participant in that interval carries a
    different metablock.  Certificates are allowed to be per-recipient:
    agreement is on the decided metablock.
  *)
  Definition mcp_mvba_common_decision_between
      (tr : list McpEventT)
      (proposal_cutoff callback_start deadline : nat)
      (s : SlotT) (mb : @MetaBlock Validator Root Sig) : Prop :=
    valid_mvba_input mb = true /\
    metablock_slot mb = s /\
    (forall v,
      honest_node v ->
      mcp_mvba_participating_by_time tr proposal_cutoff v s ->
      exists cert,
        valid_mvba_certificate mb cert = true /\
        mcp_mvba_decision_input_between
          tr callback_start deadline v s mb cert) /\
    forall v mb' cert',
      honest_node v ->
      mcp_mvba_participating_by_time tr proposal_cutoff v s ->
      valid_mvba_certificate mb' cert' = true ->
      mcp_mvba_decision_input_between
        tr callback_start deadline v s mb' cert' ->
      mb' = mb.

  (**
    Validator [v] has emitted a well-formed log snapshot by time [t] that
    contains the paper vector [pv].  The contained vector is compared
    extensionally, but the log snapshot itself must still satisfy [log_wf], so
    liveness cannot be witnessed by a malformed representation artifact.
  *)
  Definition mcp_vector_in_log_by_time
      (tr : list McpEventT) (t : nat)
      (v : Validator) (pv : ProposalVectorT) : Prop :=
    exists log,
      mcp_log_output_by_time tr t v log /\
      log_wf log /\
      log_contains_vector pv log.

  (**
    Paper logs contain proposal vectors for slots from the global schedule.
    This is separate from [log_wf], which only checks increasing slot numbers
    and per-vector proposal shape.
  *)
  Definition mcp_log_uses_scheduled_slots (log : McpLogT) : Prop :=
    forall pv,
      In pv log ->
      mcp_slot_in_schedule (pv_slot pv).

  (**
    Timer deadlines used by the executable MCP model.  Slot openings schedule
    one-shot timers for the paper's four local phase guards: slot start,
    deadline, [deadline + phase_gap], and [deadline + 2 * phase_gap].
  *)
  Definition mcp_timer_deadline
      (tm : McpTimerT) : LocalTime :=
    match tm with
    | MTimerSlotStart s => slot_start network_delta s + clock_epsilon
    | MTimerVote s => slot_deadline s + clock_epsilon
    | MTimerFallback s => slot_deadline s + phase_gap + clock_epsilon
    | MTimerMvba s => slot_deadline s + 2 * phase_gap + clock_epsilon
    end.

  (** * Safety *)

  (**
    Module-level safety assumptions for abstract certificate/recovery hooks.
    These are not network-progress assumptions.  They say that the abstract
    verifiers exposed to the protocol cannot validate two different committed
    entry lists for the same slot, and that DA recovery returns a vector for the
    slot whose entries were committed.
  *)
  Record McpSafetyEnvironment (tr : list McpEventT) : Prop := {
    (**
      The global slot schedule satisfies the paper's uniqueness, positivity,
      proposer-set, and deadline-ordering conditions.
    *)
    mcp_safety_slot_schedule :
      McpSlotScheduleEnvironment;
    (**
      Fast commit certificates can only validate canonical paper slots.  This
      prevents an abstract verifier from certifying impossible slot records,
      such as slot 0 or two different slots with the same number.
    *)
    mcp_fast_commit_certificate_scheduled :
      forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        mcp_slot_in_schedule s;
    (**
      Transferable fallback commit certificates can only validate canonical
      paper slots.  This is the fallback-path analogue of
      [mcp_fast_commit_certificate_scheduled].
    *)
    mcp_fallback_commit_certificate_scheduled :
      forall s entries
        (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)),
        fallback_commit_certificate_valid
          validators sign_fallback_entry sign_commit_entries
          valid_commit_vote
          s entries cert = true ->
        mcp_slot_in_schedule s;
    (**
      MVBA certificates likewise identify only canonical paper slots.
    *)
    mcp_mvba_certificate_scheduled :
      forall mb cert,
        valid_mvba_certificate mb cert = true ->
        mcp_slot_in_schedule (metablock_slot mb);
    (**
      Honest Conductor openings are for canonical paper slots.  This is the
      safety side of the Conductor interface: the slot-consensus handler may
      trust [MInputOpenSlot], but the composed theorem must assume those inputs
      come from a Conductor that respects the global schedule.
    *)
    mcp_conductor_honest_openings_scheduled :
      forall v t s,
        honest_node v ->
        mcp_slot_opened_by_time tr t v s ->
        mcp_slot_in_schedule s;
    (**
      No honest validator may skip a slot number that any honest validator
      opens.  This is the trace form of the paper's Conductor totality and
      monotonicity consequence: up to any opened slot, correct validators agree
      which slot numbers are opened and which are skipped.
    *)
    mcp_conductor_no_honest_open_skip_conflict :
      forall v_open v_skip t_open t_skip slot_no,
        honest_node v_open ->
        honest_node v_skip ->
        mcp_slot_number_opened_by_time tr t_open v_open slot_no ->
        mcp_slot_skipped_by_time tr t_skip v_skip slot_no ->
        False;
    (**
      No honest validator may skip a slot number that any honest validator
      completes.  This is distinct from the open/skip rule because transferable
      commit proofs are intentionally accepted even by validators that never
      opened the completed slot locally.  Without this interface property, one
      honest validator could log a later completed slot after locally skipping
      an earlier number, while another honest validator logs the earlier slot
      from a transferable proof; those logs would disagree at their first list
      position.
    *)
    mcp_conductor_no_honest_complete_skip_conflict :
      forall v_complete v_skip t_complete t_skip slot_no,
        honest_node v_complete ->
        honest_node v_skip ->
        mcp_slot_completed_by_time tr t_complete v_complete slot_no ->
        mcp_slot_skipped_by_time tr t_skip v_skip slot_no ->
        False;
    (**
      Abstract fast-commit certificate agreement.  In the paper this follows
      from quorum intersection and the fact that an honest validator sends at
      most one fast commit vote for a slot.  Because this model leaves
      signatures and certificate aggregation abstract, the public statement
      exposes exactly the verifier contract needed by the safety theorem:
      two valid fast certificates for the same slot cannot certify different
      entry lists.
    *)
    mcp_fast_commit_certificate_agreement :
      forall s entries entries' cert cert',
        valid_fast_commit_certificate s entries cert = true ->
        valid_fast_commit_certificate s entries' cert' = true ->
        entries = entries';
    (**
      Two valid fallback commit certificates for the same slot certify the
      same entry list.  The certificate format is concrete, but its signature
      primitives remain abstract, so the public module contract records the
      agreement property required of those primitives.
    *)
    mcp_fallback_commit_certificate_agreement :
      forall s entries entries'
        (cert cert' :
          list (@FallbackCommitVoteRecord Validator Root Share Sig)),
        fallback_commit_certificate_valid
          validators sign_fallback_entry sign_commit_entries
          valid_commit_vote
          s entries cert = true ->
        fallback_commit_certificate_valid
          validators sign_fallback_entry sign_commit_entries
          valid_commit_vote
          s entries' cert' = true ->
        entries = entries';
    (**
      Abstract MVBA certificate agreement.  This is the MVBA module's agreement
      property specialized to the value that matters to MCP safety: for a fixed
      slot, two valid MVBA certificates cannot certify meta-blocks with
      different entries.
    *)
    mcp_mvba_certificate_agreement :
      forall mb mb' cert cert',
        valid_mvba_certificate mb cert = true ->
        valid_mvba_certificate mb' cert' = true ->
        metablock_slot mb = metablock_slot mb' ->
        metablock_entries mb = metablock_entries mb';
    (**
      Cross-path agreement between the fast path and fallback/MVBA path.  The
      paper proves this from the [pathVote] mutual-exclusion rule: a fast commit
      quorum contains enough honest validators that no fallback certificate can
      form for conflicting entries.  Since commitment proofs are still abstract
      here, this field records that cross-path certificate contract directly.
      A later proof with concrete vote provenance should derive it instead of
      assuming it as a verifier property.
    *)
    mcp_fast_mvba_certificate_agreement :
      forall s entries cert mb mvba_cert,
        valid_fast_commit_certificate s entries cert = true ->
        valid_mvba_certificate mb mvba_cert = true ->
        metablock_slot mb = s ->
        entries = metablock_entries mb;
    (**
      Fast and fallback commit certificates for one slot agree on the entry
      list.  This is the direct cross-path case needed when comparing logs
      finalized by different Chorus commit paths.
    *)
    mcp_fast_fallback_commit_certificate_agreement :
      forall s entries fast_cert fallback_entries
        (fallback_cert :
          list (@FallbackCommitVoteRecord Validator Root Share Sig)),
        valid_fast_commit_certificate s entries fast_cert = true ->
        fallback_commit_certificate_valid
          validators sign_fallback_entry sign_commit_entries
          valid_commit_vote
          s fallback_entries fallback_cert = true ->
        entries = fallback_entries;
    (**
      A fallback commit certificate agrees with an MVBA decision certificate
      for the same slot.  Together with the preceding fields this covers all
      pairs of finalization paths represented by the executable protocol.
    *)
    mcp_fallback_mvba_certificate_agreement :
      forall s entries
        (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig))
        mb mvba_cert,
        fallback_commit_certificate_valid
          validators sign_fallback_entry sign_commit_entries
          valid_commit_vote
          s entries cert = true ->
        valid_mvba_certificate mb mvba_cert = true ->
        metablock_slot mb = s ->
        entries = metablock_entries mb;
    (**
      DA recovery must produce a proposal vector for the slot being committed.
      Otherwise a valid commitment proof for slot [s] could cause an honest
      validator to log a vector for some other slot.
    *)
    mcp_recover_proposals_slot :
      forall s entries chunks shares vector,
        recover_proposals s entries chunks shares = Some vector ->
        pv_slot vector = s;
    (**
      DA recovery must return a well-formed paper proposal vector: one
      extensional entry for each proposer of the slot, and no malformed
      proposal under a proposer's identity.
    *)
    mcp_recover_proposals_wf :
      forall s entries chunks shares vector,
        recover_proposals s entries chunks shares = Some vector ->
        proposal_vector_wf vector;
    (** Internal recovery-module contract: sufficient local evidence subsets
        yield the same plaintext vector. The decoded Cadence instance proves
        this from Merkle binding, erasure decoding, and key reconstruction;
        it is not a primitive/environment premise of that final theorem. *)
    mcp_recover_proposals_agree :
      forall s entries chunks shares chunks' shares' vector vector',
        recover_proposals s entries chunks shares = Some vector ->
        recover_proposals s entries chunks' shares' = Some vector' ->
        vector = vector'
  }.

  (**
    Every observed honest local-log snapshot is a well-formed paper log.
    In the LaTeX problem definition, this is part of what it means to be a
    log; in Coq, [McpLogT] is represented as a plain list, so we state the
    well-formedness obligation explicitly.
  *)
  Definition mcp_log_wf_property (tr : list McpEventT) : Prop :=
    forall v t log,
      honest_node v ->
      mcp_log_output_by_time tr t v log ->
      log_wf log /\ mcp_log_uses_scheduled_slots log.

  (**
    Paper-level MCP consistency: any two honest validators' observed local-log
    snapshots are consistent, even if the snapshots are taken at different
    physical times.
  *)
  Definition mcp_log_consistency_property (tr : list McpEventT) : Prop :=
    forall v1 v2 t1 t2 log1 log2,
      honest_node v1 ->
      honest_node v2 ->
      mcp_log_output_by_time tr t1 v1 log1 ->
      mcp_log_output_by_time tr t2 v2 log2 ->
      logs_consistent log1 log2.

  (**
    The problem definition's interface says each correct validator maintains an
    append-only local log.  Since this finite model observes logs through
    explicit output snapshots, append-only is stated over the concrete output
    events: a log snapshot emitted by an honest validator at a later physical
    event time must extend one emitted earlier.  This deliberately does not use
    [mcp_log_output_by_time] for the later snapshot, because "by time [t]"
    is existential and may be witnessed by an older output event.
  *)
  Definition mcp_log_append_only_property (tr : list McpEventT) : Prop :=
    forall v ev_earlier ev_later log_earlier log_later,
      honest_node v ->
      In ev_earlier tr ->
      In ev_later tr ->
      te_time ev_earlier <= te_time ev_later ->
      mcp_event_outputs v (MOutputLog log_earlier) ev_earlier ->
      mcp_event_outputs v (MOutputLog log_later) ev_later ->
      log_extends log_earlier log_later.

  Definition mcp_safety_property (tr : list McpEventT) : Prop :=
    mcp_log_wf_property tr /\
    mcp_log_append_only_property tr /\
    mcp_log_consistency_property tr.

  Definition mcp_safety_statement : Prop :=
    forall (tr : list McpEventT) (net : McpNetworkT),
      @initialized_timed_execution McpTimedParamsT tr net ->
      McpSafetyEnvironment tr ->
      mcp_safety_property tr.

  (** * Liveness *)

  (**
    A finite-observation version of the paper's [ell]-liveness definition.
    Every watched slot that starts at least [ell] after GST must eventually
    appear in every honest validator's emitted local log as a well-formed
    proposal vector.  Membership is extensional: association-list order in the
    executable representation is not part of the paper vector.  The finite
    version strengthens "eventually" to an explicit observation horizon.  The
    horizon is anchored at the latest time when the Conductor may open the slot
    for honest validators, namely [slot_start network_delta s +
    conductor_open_lag], and then adds the Chorus phase budget and MVBA
    latency.

    The paper-level Chorus part contributes five post-deadline phase gaps plus
    the MVBA latency.  The executable model schedules one-shot timers at slot
    open, so [phase_gap] must be large enough to cover both message delivery
    and bounded timer reaction lag from local-clock skew and scheduler lag.

    Full well-formedness of every emitted local log is stated separately in
    [mcp_log_wf_property], which is part of [mcp_safety_statement].  The
    liveness observation predicate still requires the witnessing log snapshot
    to be well-formed, so liveness cannot be witnessed by malformed log output
    even when inspected on its own.
  *)
  Definition mcp_timer_reaction_lag
      (timer_lag : nat) : nat :=
    2 * clock_epsilon + timer_lag + 1.

  (**
    [ev] schedules the four one-shot timers needed for slot [s], using the
    local-clock deadlines from [mcp_timer_deadline].  This is intended to hold
    of the honest [MInputOpenSlot s] event; it says nothing about votes,
    certificates, MVBA decisions, or log output.
  *)
  Definition mcp_slot_phase_timers_scheduled
      (v : Validator) (s : SlotT) (ev : McpEventT) : Prop :=
    @event_schedules_timer McpTimedParamsT
      v (mcp_timer_deadline (MTimerSlotStart s)) (MTimerSlotStart s) ev /\
    @event_schedules_timer McpTimedParamsT
      v (mcp_timer_deadline (MTimerVote s)) (MTimerVote s) ev /\
    @event_schedules_timer McpTimedParamsT
      v (mcp_timer_deadline (MTimerFallback s))
        (MTimerFallback s) ev /\
    @event_schedules_timer McpTimedParamsT
      v (mcp_timer_deadline (MTimerMvba s))
        (MTimerMvba s) ev.

  Definition mcp_liveness_slot_eligible
      (GST ell : nat) (s : SlotT) : Prop :=
    GST + ell <= slot_start network_delta s.

  Definition mcp_liveness_observation_deadline
      (conductor_open_lag mvba_latency : nat)
      (s : SlotT) : nat :=
    slot_start network_delta s + conductor_open_lag +
      5 * phase_gap + mvba_latency.

  Definition mcp_liveness_property
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) : Prop :=
    forall s v,
      In s watched_slots ->
      honest_node v ->
      mcp_liveness_slot_eligible GST ell s ->
      exists pv,
        slot_number (pv_slot pv) = slot_number s /\
        proposal_vector_wf pv /\
        mcp_vector_in_log_by_time
          tr
            (mcp_liveness_observation_deadline
               conductor_open_lag mvba_latency s)
            v pv.

  (**
    Validator-set condition needed for progress: honest validators alone can
    reach the protocol quorum size.  This is the liveness form of the usual
    Byzantine-fault threshold; it does not say that honest votes have already
    been sent.
  *)
  Definition mcp_honest_quorum : Prop :=
    mcp_quorum_size validators <=
      length (List.filter node_is_honest validators).

  (**
    Conservative per-event send budget used to size the per-sender queue.
    [active_slot_bound] bounds proposals due for dissemination at a timer
    event.  [length validators] bounds the proposers in the timer's slot, and
    the constant allowance covers phase traffic plus retained finalization
    evidence retried for an unresolved slot.  Each logical broadcast contributes
    one packet per validator.  The liveness proof derives the generic
    [event_sender_packet_bound_for] fact from this bound and the executable
    handlers, then uses it to prove that needed honest packets are retained by
    the bounded sender queue.
  *)
  Definition mcp_liveness_sender_packet_budget
      (active_slot_bound : nat) : nat :=
    (active_slot_bound + length validators + 9) * length validators.

  (**
    A first-round vote is usable for slot [s] when the payload names [s] and
    the vote verifier accepts it under a validator identity named inside the
    payload.
  *)
  Definition mcp_valid_vote_for_slot
      (s : SlotT)
      (vote : @VoteMessage Validator Root Chunk MerkleProof Sig)
      : Prop :=
    vote_message_slot vote = s /\
    In (vote_message_voter vote) validators /\
    valid_vote_message (vote_message_voter vote) vote = true.

  (**
    Structural content of one FastQC in a fast meta-block.  The predicate says
    that [votes] are a quorum of distinct validator identities, all signing the
    same [entry] for slot [s].  It intentionally does not say that those
    signatures have already been observed in the execution trace; that causal
    provenance is separated below so the liveness proof can distinguish
    verifier well-formedness from message-delivery facts.
  *)
  Definition mcp_fast_qc_for_entry
      (s : SlotT) (entry : @Entry Validator Root)
      (votes : list (@SignedEntry Validator Root Sig)) : Prop :=
    entry_slot entry = s /\
    In (entry_proposer entry) (slot_proposers s) /\
    mcp_quorum_size validators <= length votes /\
    List.NoDup (List.map signed_entry_voter votes) /\
    forall signed,
      In signed votes ->
      signed_entry_entry signed = entry /\
      In (signed_entry_voter signed) validators.

  (**
    [mb] carries FastQC evidence for proposer [proposer] in slot [s].  The
    executable representation stores meta-block evidence as an association
    list from proposer identity to evidence payload, so this predicate exposes
    the concrete list member the verifier must justify.
  *)
  Definition mcp_fast_metablock_has_fast_qc
      (s : SlotT) (mb : @MetaBlock Validator Root Sig)
      (proposer : Validator)
      (entry : @Entry Validator Root)
      (votes : list (@SignedEntry Validator Root Sig)) : Prop :=
    metablock_slot mb = s /\
    In proposer (slot_proposers s) /\
    In (proposer, EvidenceFastQC entry votes) (metablock_evidence mb) /\
    entry_proposer entry = proposer /\
    mcp_fast_qc_for_entry s entry votes.

  (**
    A valid fast meta-block should be made entirely from FastQC evidence and
    should have one FastQC carrier for each scheduled proposer.  This is the
    certificate-shape part of the paper's "valid fast metablock" condition.
    The current executable verifier is abstract, so this predicate records the
    structure that a later verifier-soundness lemma must expose.
  *)
  Definition mcp_fast_metablock_fast_qc_shape
      (s : SlotT) (mb : @MetaBlock Validator Root Sig) : Prop :=
    metablock_slot mb = s /\
    metablock_fallback_certificate mb = None /\
    forall proposer,
      In proposer (slot_proposers s) ->
      exists entry votes,
        mcp_fast_metablock_has_fast_qc s mb proposer entry votes.

  (**
    A vote message sent by an honest validator can carry several signed
    entries, one per proposer.  This predicate names the relation between one
    signed entry and the vote message that carries it.
  *)
  Definition mcp_vote_message_carries_signed_entry
      (s : SlotT)
      (signed : @SignedEntry Validator Root Sig)
      (vote : @VoteMessage Validator Root Chunk MerkleProof Sig)
      : Prop :=
    vote_message_slot vote = s /\
    In signed (vote_message_entries vote) /\
    signed_entry_voter signed = vote_message_voter vote.

  (**
    A concrete [MMsgVote] packet was emitted by [sender] no later than [t].
    Packet source is recorded separately from the signer identity because
    forwarded messages are possible elsewhere in the model; for the deadline
    causality argument we care about votes emitted by the signer itself.
  *)
  Definition mcp_vote_message_sent_by_time
      (tr : list McpEventT) (t : nat) (sender : Validator)
      (vote : @VoteMessage Validator Root Chunk MerkleProof Sig)
      : Prop :=
    vote_message_voter vote = sender /\
    exists ev p,
      In ev tr /\
      te_time ev <= t /\
      In p (@event_sent_packets McpTimedParamsT ev) /\
      tp_sender p = sender /\
      tp_src p = sender /\
      tp_body p = MMsgVote vote /\
      tp_sent_at p = te_time ev.

  (**
    Trace-level provenance for one signed entry: the signer emitted a vote
    message carrying that signed entry by time [t].  This is the missing
    causal fact needed to turn an abstract valid FastQC into a timing fact.
    It should ultimately be derived from signature authenticity, FastQC
    verifier soundness, and the honest vote handler, not assumed as protocol
    progress.
  *)
  Definition mcp_signed_entry_sent_by_signer_by_time
      (tr : list McpEventT) (t : nat) (s : SlotT)
      (signed : @SignedEntry Validator Root Sig) : Prop :=
    exists vote,
      mcp_vote_message_carries_signed_entry s signed vote /\
      mcp_vote_message_sent_by_time
        tr t (signed_entry_voter signed) vote.

  (**
    Vote-signature provenance for one piece of evidence carried by a message.
    FastQC-style evidence contains signed first-round entries.  For liveness
    timing, an honest signed entry is usable only if the signer had already
    emitted a vote carrying that exact signed entry by the time the enclosing
    message was sent.

    Fallback-signed and equivocation evidence contain other signature shapes,
    so this predicate is intentionally silent about them.
  *)
  Definition mcp_evidence_vote_provenance_by_time
      (tr : list McpEventT) (t : nat) (s : SlotT)
      (evidence : @Evidence Validator Root Sig) : Prop :=
    match evidence with
    | EvidenceFastQC _ votes
    | EvidenceFallbackQC _ votes =>
        forall signed,
          In signed votes ->
          honest_node (signed_entry_voter signed) ->
          mcp_signed_entry_sent_by_signer_by_time tr t s signed
    | EvidenceFallbackSigned _ _ _ _
    | EvidenceEquivCert _ _ _ _ _ _ => True
    end.

  (**
    Every FastQC-like component of a meta-block has vote provenance.  The slot
    argument is the enclosing protocol slot; verifier-shape assumptions relate
    it to the entries inside the evidence.
  *)
  Definition mcp_metablock_vote_provenance_by_time
      (tr : list McpEventT) (t : nat) (s : SlotT)
      (mb : @MetaBlock Validator Root Sig) : Prop :=
    forall proposer evidence,
      In (proposer, evidence) (metablock_evidence mb) ->
      mcp_evidence_vote_provenance_by_time tr t s evidence.

  Definition mcp_buffered_message_vote_provenance_by_time
      (tr : list McpEventT) (t : nat)
      (msg : @BufferedMcpMessage
        Validator Root Chunk MerkleProof Share Sig) : Prop :=
    match msg with
    | BufferedVote vote =>
        valid_vote_message (vote_message_voter vote) vote = true ->
        forall signed,
          mcp_vote_message_carries_signed_entry
            (vote_message_slot vote) signed vote ->
          honest_node (signed_entry_voter signed) ->
          mcp_signed_entry_sent_by_signer_by_time
            tr t (vote_message_slot vote) signed
    | BufferedFastBlock s mb =>
        valid_fast_metablock mb = true ->
        mcp_metablock_vote_provenance_by_time tr t s mb
    | BufferedFallbackVote vote =>
        valid_fallback_vote (fallback_vote_voter vote) vote = true ->
        forall proposer evidence,
          In (proposer, evidence) (fallback_vote_evidence vote) ->
          mcp_evidence_vote_provenance_by_time
            tr t (fallback_vote_slot vote) evidence
    | BufferedCommitVote _
    | BufferedFallbackCommitVote _ => True
    end.

  (**
    Sent-message provenance invariant for first-round vote signatures in
    verifier-accepted messages.  Byzantine nodes may send arbitrary invalid
    evidence, and the protocol is allowed to ignore it.  The invariant
    therefore asks for provenance only after the corresponding message-level
    verifier accepts the evidence carrier.

    This is intentionally stronger than the narrow FastBlock causality
    condition below because it also tracks accepted fallback/commit evidence.
    It is still weak enough to be derivable from Byzantine key parametricity:
    invalid Byzantine garbage need not be explained by a prior honest vote.
  *)
  Definition mcp_message_vote_provenance_by_time
      (tr : list McpEventT) (t : nat) (msg : McpMessageT) : Prop :=
    match msg with
    | MMsgVote vote =>
        valid_vote_message (vote_message_voter vote) vote = true ->
        forall signed,
          mcp_vote_message_carries_signed_entry
            (vote_message_slot vote) signed vote ->
          honest_node (signed_entry_voter signed) ->
          mcp_signed_entry_sent_by_signer_by_time
            tr t (vote_message_slot vote) signed
    | MMsgFastBlock s mb =>
        valid_fast_metablock mb = true ->
        mcp_metablock_vote_provenance_by_time tr t s mb
    | MMsgFallbackVote vote =>
        valid_fallback_vote (fallback_vote_voter vote) vote = true ->
        forall proposer evidence,
          In (proposer, evidence) (fallback_vote_evidence vote) ->
          mcp_evidence_vote_provenance_by_time
            tr t (fallback_vote_slot vote) evidence
    | MMsgCommit s mb cert =>
        valid_mvba_input mb = true ->
        valid_mvba_certificate mb cert = true ->
        mcp_metablock_vote_provenance_by_time tr t s mb
    | MMsgChunk _
    | MMsgCommitVote _
    | MMsgFastCommitQC _ _ _
    | MMsgFallbackCommitVote _
    | MMsgFallbackCommitQC _ _ _
    | MMsgRecoveryBundle _ _ => True
    | MMsgBufferedReplay _ buffered =>
        mcp_buffered_message_vote_provenance_by_time tr t buffered
    end.

  (**
    Trace-level sent-message provenance.  This is a strong proof-adapter
    predicate: every sent message that carries vote evidence must carry only
    causally justified first-round vote signatures.  Unlike the narrower
    FastBlock condition below, it is closed under messages that carry evidence
    without immediately triggering the fast path.

    The key-parametric public liveness proof no longer assumes this predicate
    directly.  It derives the FastBlock signature-safety fact it needs from
    timed execution invariants, input/decoder signature safety, and Byzantine
    handler parametricity.
  *)
  Definition mcp_trace_sent_message_vote_provenance
      (tr : list McpEventT) : Prop :=
    forall ev p,
      In ev tr ->
      In p (@event_sent_packets McpTimedParamsT ev) ->
      mcp_message_vote_provenance_by_time
        tr (te_time ev) (tp_body p).

  (**
    The exact sent-message provenance fact needed by the fast-path liveness
    proof.  It ignores fallback and commit messages and focuses only on
    verifier-accepted [FastBlock] packets: every honest vote signature in the
    carried FastQC evidence must already have been emitted by its signer by
    the packet's send event.

    This is the smaller causality fact consumed by the generic liveness proof.
    The key-parametric public proof establishes the corresponding
    signature-safety version for sent [FastBlock] packets, then converts it to
    honest-vote causality.
  *)
  Definition mcp_sent_fast_block_vote_provenance
      (tr : list McpEventT) : Prop :=
    forall ev p s mb,
      In ev tr ->
      In p (@event_sent_packets McpTimedParamsT ev) ->
      tp_body p = MMsgFastBlock s mb ->
      valid_fast_metablock mb = true ->
      mcp_metablock_vote_provenance_by_time tr (te_time ev) s mb.

  (**
    Vote-signature provenance for externally injected inputs.  Proposal/open
    inputs contain no vote signatures.  MVBA-decision inputs can carry a
    meta-block, so a composed system must justify the vote evidence in that
    meta-block before a Byzantine input handler may safely replay it.

    This predicate is not a progress condition: it does not require any MVBA
    decision input to happen.  It says only that, if the environment injects a
    verifier-accepted decision value containing honest vote signatures, those
    signatures are trace-causal.
  *)
  Definition mcp_input_vote_provenance_by_time
      (tr : list McpEventT) (t : nat) (inp : McpInputT) : Prop :=
    match inp with
    | MInputProposal _
    | MInputOpenSlot _ => True
    | MInputMvbaDecision s mb _ =>
        valid_mvba_input mb = true ->
        mcp_metablock_vote_provenance_by_time tr t s mb
    end.

  (**
    Trace-wide provenance for external inputs.  This is the missing boundary
    condition for deriving Byzantine signature-safety invariants through input
    handlers: parametricity preserves safe signatures in an input, but cannot
    by itself prove that an arbitrary external [MInputMvbaDecision] was
    generated by a sound MVBA module.
  *)
  Definition mcp_trace_external_input_vote_provenance
      (tr : list McpEventT) : Prop :=
    forall ev h inp,
      In ev tr ->
      @event_input McpTimedParamsT h inp ev ->
      mcp_input_vote_provenance_by_time tr (te_time ev) inp.

  (**
    Signature-safety predicate used at the external MVBA boundary.  A raw
    signature is safe at time [t] when any successful interpretation of that
    raw value as an honest first-round signed entry is backed by a vote packet
    already sent by the claimed signer.

    This is stronger than [mcp_input_vote_provenance_by_time].  Vote
    provenance only talks about signatures already sitting in first-round vote
    evidence.  Signature safety also rules out replaying an unrelated honest
    signature from a fallback/proposal/commit field as if it were an honest
    first-round vote signature.
  *)
  Definition mcp_signature_vote_provenance_by_time
      (tr : list McpEventT) (t : nat) (sig : Sig) : Prop :=
    forall s signed,
      signed_entry_signature signed = sig ->
      entry_slot (signed_entry_entry signed) = s ->
      honest_node (signed_entry_voter signed) ->
      mcp_signed_entry_sent_by_signer_by_time tr t s signed.

  Definition mcp_input_sigs_safe_for_vote_provenance_by_time
      (tr : list McpEventT) (t : nat) (inp : McpInputT) : Prop :=
    @InputSigsSafe
      Validator Payload Root MvbaCert Sig
      (mcp_signature_vote_provenance_by_time tr t) inp.

  (**
    Trace-wide signature safety for externally injected inputs.  This is the
    honest module-boundary condition needed by the key-parametric Byzantine
    proof: if the environment injects an input containing signatures, then a
    Byzantine handler may replay only signatures that are already safe for the
    first-round vote interpretation used by FastQC reasoning.

    It is still not a progress assumption.  It does not require any external
    MVBA decision input to occur; it constrains only the authentication content
    of inputs that do occur.
  *)
  Definition mcp_trace_external_input_sigs_safe
      (tr : list McpEventT) : Prop :=
    forall ev h inp,
      In ev tr ->
      @event_input McpTimedParamsT h inp ev ->
      mcp_input_sigs_safe_for_vote_provenance_by_time tr (te_time ev) inp.

  (**
    Signature-safety contract for the abstract fallback decoder.  The
    executable vote phase may call [fallback_decoded_root] after merging local
    votes and chunks.  If that decoder returns a proposer signature, then the
    raw signature must already be safe for the first-round vote interpretation
    used by FastQC reasoning.

    This is a decoder/verifier soundness assumption, not a progress
    assumption: it does not say that fallback decoding succeeds, that votes
    are present, or that any FastBlock is produced.  It only prevents the
    abstract decoder from manufacturing an honest-looking first-round vote
    signature out of unrelated local evidence.
  *)
  Definition mcp_trace_fallback_decoded_sigs_safe
      (tr : list McpEventT) : Prop :=
    forall ev h (st_for_vote : McpLocalStateT)
      (s : SlotT) (slot_state1 : McpSlotStateT)
      (sent_vote : list (Validator * McpMessageT))
      proposer root proposer_sig,
      In ev tr ->
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share sign_entry
        h (local_clock h (te_time ev)) s
        (get_slot_state s st_for_vote) =
      (slot_state1, sent_vote) ->
      In proposer (slot_proposers s) ->
      fallback_decoded_root
        h s proposer (mss_votes slot_state1) (mss_chunks slot_state1) =
      Some (root, proposer_sig) ->
      mcp_signature_vote_provenance_by_time tr (te_time ev) proposer_sig.

  (**
    Certificate causality obligation for FastBlock messages.  If a valid
    FastBlock packet is sent at event time [te_time ev], then every honest
    signed entry in any FastQC carried by that meta-block has already been
    emitted by its signer by that time.  This is not a network-delivery
    assumption: it is the trace form of the cryptographic/verifier fact that a
    FastQC cannot contain fresh honest signatures that were never cast.
  *)
  Definition mcp_fast_block_honest_vote_causality
      (tr : list McpEventT) : Prop :=
    forall ev p sender s mb proposer entry votes signed,
      In ev tr ->
      In p (@event_sent_packets McpTimedParamsT ev) ->
      tp_sender p = sender ->
      tp_body p = MMsgFastBlock s mb ->
      valid_fast_metablock mb = true ->
      mcp_fast_metablock_has_fast_qc s mb proposer entry votes ->
      In signed votes ->
      honest_node (signed_entry_voter signed) ->
      mcp_signed_entry_sent_by_signer_by_time
        tr (te_time ev) s signed.

  (**
    Slot-scoped form of [mcp_fast_block_honest_vote_causality].  A liveness
    proof for one projected Chorus instance only observes FastBlock traffic for
    that instance; it should not require a projection to explain unrelated
    slots that the standalone execution may also contain.

    This is weaker than the trace-wide predicate above: it imposes the same
    causal requirement, but only on FastBlock packets whose body names
    [watched_slot].
  *)
  Definition mcp_fast_block_honest_vote_causality_for_slot
      (tr : list McpEventT) (watched_slot : SlotT) : Prop :=
    forall ev p sender mb proposer entry votes signed,
      In ev tr ->
      In p (@event_sent_packets McpTimedParamsT ev) ->
      tp_sender p = sender ->
      tp_body p = MMsgFastBlock watched_slot mb ->
      valid_fast_metablock mb = true ->
      mcp_fast_metablock_has_fast_qc
        watched_slot mb proposer entry votes ->
      In signed votes ->
      honest_node (signed_entry_voter signed) ->
      mcp_signed_entry_sent_by_signer_by_time
        tr (te_time ev) watched_slot signed.

  (**
    Causal DA support for a fallback meta-block returned by MVBA.  Every
    positive fallback QC in the callback value has an earlier honest send of
    the assigned chunk addressed to each validator.  The source event need not
    be a callback or a delivery event: in the executable Chorus handler it is
    the fallback-vote event that simultaneously broadcasts the signed entry
    and the re-encoded per-recipient chunks.

    This predicate is an internal interface between the generic Chorus
    liveness proof and the closed Cadence proof.  It applies only to callbacks
    at or after [callback_start], the proof's recovery cutoff.  Earlier
    callbacks can precede chunk delivery and leave a pending decision in the
    handler.  Negative entries need no chunks.  The obligation is to derive
    this predicate from certificate provenance and the timed handlers; it is
    not a public environment assumption.
  *)
  Definition mcp_mvba_fallback_chunk_causality_for_slot
      (GST network_delay callback_start : nat)
      (tr : list McpEventT) (watched_slot : SlotT) : Prop :=
    forall callback sender mb cert,
      In callback tr ->
      callback_start <= te_time callback ->
      @event_input McpTimedParamsT
        sender (MInputMvbaDecision watched_slot mb cert) callback ->
      honest_node sender ->
      valid_mvba_input mb = true ->
      metablock_slot mb = watched_slot ->
      length (metablock_evidence mb) <= length validators /\
      forall proposer entry votes root dst,
        In (proposer, EvidenceFallbackQC entry votes)
          (metablock_evidence mb) ->
        entry_root entry = Some root ->
        In dst validators ->
        exists source_event source_packet chunk,
          In source_event tr /\
          te_time source_event <= te_time callback /\
          In source_packet
            (@event_sent_packets McpTimedParamsT source_event) /\
          honest_node (tp_sender source_packet) /\
          tp_dst source_packet = dst /\
          tp_body source_packet = MMsgChunk chunk /\
          mcp_message_slot (tp_body source_packet) = watched_slot /\
          valid_chunk_message chunk = true /\
          chunk_matches_entry_for_recipient entry dst chunk = true /\
          reliable_delivery_deadline
            GST network_delay (tp_sent_at source_packet) <=
          te_time callback.

  (**
    A fast commit vote is usable for committing [entries] in slot [s] when the
    payload names exactly that slot and entry list, and verifies under a
    validator identity named inside the payload.
  *)
  Definition mcp_valid_commit_vote_for_entries
      (s : SlotT) (entries : list (@Entry Validator Root))
      (vote : @CommitVoteRecord Validator Root Share Sig) : Prop :=
    commit_vote_slot vote = s /\
    commit_vote_entries vote = entries /\
    In (commit_vote_voter vote) validators /\
    valid_commit_vote (commit_vote_voter vote) vote = true.

  (**
    A fallback vote is usable for slot [s] when the payload names [s] and
    verifies under a validator identity named inside the payload.
  *)
  Definition mcp_valid_fallback_vote_for_slot
      (s : SlotT)
      (vote : @FallbackVoteMessage Validator Root Sig) : Prop :=
    fallback_vote_slot vote = s /\
    In (fallback_vote_voter vote) validators /\
    valid_fallback_vote (fallback_vote_voter vote) vote = true.

  (**
    Every fallback-vote packet actually emitted by an honest validator is
    signed for that validator and accepted by the fallback-vote verifier.

    This predicate is deliberately trace-scoped.  Honest handlers can be
    applied as Gallina functions to arbitrary malformed local states, but only
    states reached by an initialized execution matter to protocol liveness.
    The executable Cadence composition proves this property from its handler
    invariant; it is not a public progress assumption.
  *)
  Definition mcp_honest_fallback_packets_verify
      (tr : list McpEventT) : Prop :=
    forall ev p vote,
      In ev tr ->
      In p (@event_sent_packets McpTimedParamsT ev) ->
      honest_node (tp_sender p) ->
      tp_body p = MMsgFallbackVote vote ->
      fallback_vote_voter vote = tp_sender p /\
      valid_fallback_vote (tp_sender p) vote = true.

  (**
    A local commit-vote list contains a quorum for [entries] when some sublist
    of that local list has quorum size, distinct voter identities, and every
    element is a valid commit vote for the same slot and entries.  This permits
    extra Byzantine, stale, or otherwise irrelevant votes in the local list, but
    does not let duplicated copies of one vote count as a quorum.
  *)
  Definition mcp_contains_commit_quorum_for_entries
      (s : SlotT) (entries : list (@Entry Validator Root))
      (votes : list (@CommitVoteRecord Validator Root Share Sig)) : Prop :=
    exists quorum_votes,
      mcp_quorum_size validators <= length quorum_votes /\
      List.NoDup (List.map commit_vote_voter quorum_votes) /\
      forall vote,
        In vote quorum_votes ->
        In vote votes /\
        mcp_valid_commit_vote_for_entries s entries vote.

  (**
    A local fallback-vote list contains a quorum for [s] when some sublist of
    that local list has quorum size, distinct voter identities, and every
    element is a valid fallback vote for [s].
  *)
  Definition mcp_contains_fallback_quorum_for_slot
      (s : SlotT)
      (votes : list (@FallbackVoteMessage Validator Root Sig)) : Prop :=
    exists quorum_votes,
      mcp_quorum_size validators <= length quorum_votes /\
      List.NoDup (List.map fallback_vote_voter quorum_votes) /\
      forall vote,
        In vote quorum_votes ->
        In vote votes /\
        mcp_valid_fallback_vote_for_slot s vote.

  (**
    Environment assumptions for finite MCP liveness observations.  They cover
    the generic network/timer facts and the paper's black-box components
    (Conductor, DA, crypto verification, aggregation, and MVBA).  They
    deliberately do not assert that votes, certificates, finalizations, or log
    entries already occur.
  *)
  Definition mcp_liveness_timer_watched
      (watched_slots : list SlotT) (tm : McpTimerT) : Prop :=
    match tm with
    | MTimerSlotStart s
    | MTimerVote s
    | MTimerFallback s
    | MTimerMvba s => In s watched_slots
    end.

  (**
    Clock and scheduler facts used by the finite-slot Chorus proof.

    The projection theorem retains only one watched Chorus instance.  It
    therefore needs timer facts only for honest validators and timer payloads
    belonging to watched slots.  In particular, this record does not constrain
    Byzantine timers, off-slot timers, or the order in which simultaneously
    overdue timers fire.
  *)
  Record McpLocalTimerClockEnvironment
      (timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (end_time : GlobalTime) : Prop := {
    mcp_local_clock_skew :
      @bounded_clock_skew
        McpTimedParamsT honest_node clock_epsilon;
    mcp_local_clock_monotone :
      @monotone_local_clock McpTimedParamsT honest_node;
    mcp_local_clock_timer_not_early :
      forall h tm ev,
        honest_node h ->
        mcp_liveness_timer_watched watched_slots tm ->
        In ev tr ->
        @event_timer McpTimedParamsT h tm ev ->
        mcp_timer_deadline tm <= local_clock h (te_time ev);
    mcp_local_clock_timer_fairness :
      @bounded_local_timer_fairness_for
        McpTimedParamsT
        honest_node
        (mcp_liveness_timer_watched watched_slots)
        timer_lag tr end_time;
  }.

  Definition mcp_timer_clock_skew
      (timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (end_time : GlobalTime)
      (Hclock :
        McpLocalTimerClockEnvironment
          timer_lag watched_slots tr end_time) :
      @bounded_clock_skew
        McpTimedParamsT honest_node clock_epsilon.
  Proof.
    destruct Hclock as [Hskew _ _ _].
    exact Hskew.
  Defined.

  Definition mcp_timer_clock_monotone
      (timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (end_time : GlobalTime)
      (Hclock :
        McpLocalTimerClockEnvironment
          timer_lag watched_slots tr end_time) :
      @monotone_local_clock McpTimedParamsT honest_node.
  Proof.
    destruct Hclock as [_ Hmonotone _ _].
    exact Hmonotone.
  Defined.

  Definition mcp_timer_clock_not_early
      (timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (end_time : GlobalTime)
      (Hclock :
        McpLocalTimerClockEnvironment
          timer_lag watched_slots tr end_time) :
      forall h tm ev,
        honest_node h ->
        mcp_liveness_timer_watched watched_slots tm ->
        In ev tr ->
        @event_timer McpTimedParamsT h tm ev ->
        mcp_timer_deadline tm <= local_clock h (te_time ev).
  Proof.
    destruct Hclock as [_ _ Hnot_early _].
    exact Hnot_early.
  Defined.

  Definition mcp_timer_clock_fairness
      (timer_lag : nat) (watched_slots : list SlotT)
      (tr : list McpEventT) (end_time : GlobalTime)
      (Hclock :
        McpLocalTimerClockEnvironment
          timer_lag watched_slots tr end_time) :
      @bounded_local_timer_fairness_for
        McpTimedParamsT
        honest_node
        (mcp_liveness_timer_watched watched_slots)
        timer_lag tr end_time.
  Proof.
    destruct Hclock as [_ _ _ Hfairness].
    exact Hfairness.
  Defined.

  Record McpLivenessEnvironment
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT) : Prop := {
    (**
      The watched slots are interpreted against the same global paper schedule
      used by safety.
    *)
    mcp_liveness_slot_schedule :
      McpSlotScheduleEnvironment;
    (**
      Liveness is only a claim about actual paper slots, not arbitrary slot
      records supplied by the environment.
    *)
    mcp_liveness_watched_slots_scheduled :
      forall s,
        In s watched_slots ->
        mcp_slot_in_schedule s;
    (**
      Watched liveness slots have at least one scheduled proposer.  This is a
      slot-configuration fact, not a statement that any proposal or vote has
      happened.  The fast-path causality proof needs a concrete proposer whose
      FastQC can expose an honest signed entry; for an empty proposer set,
      that FastQC evidence is vacuous.
    *)
    mcp_liveness_watched_slots_have_proposers :
      forall s,
        In s watched_slots ->
        exists proposer,
          In proposer (slot_proposers s);
    (**
      Honest Conductor openings are for canonical paper slots.  The event
      sender-budget proof must account for all active slots in an honest local
      state, not only the slots watched by a particular liveness conclusion.
      This is a Conductor/environment validity condition: it does not assert
      that any slot makes progress, only that slots supplied to honest
      validators have the public schedule's bounded proposer set.
    *)
    mcp_liveness_conductor_honest_openings_scheduled :
      forall v t s,
        honest_node v ->
        mcp_slot_opened_by_time tr t v s ->
        mcp_slot_in_schedule s;
    (**
      The MVBA module has at least the two-network-delay budget required by
      the paper's fallback argument.
    *)
    mcp_liveness_mvba_latency_lower :
      2 * network_delta <= mvba_latency;
    (**
      One post-deadline phase must be long enough for all honest nodes to run
      the previous phase timer and for the resulting honest-to-honest packets
      to arrive within the finite deadline used by the liveness conclusion.
      The executable handlers also recheck due phase guards on message
      delivery, so this field is not a hidden "votes happen" assumption and is
      not compensating for a missed one-shot timer edge.  It is the timing
      budget that makes the stated observation horizon large enough.
    *)
    mcp_liveness_phase_gap_sufficient :
      network_delta + mcp_timer_reaction_lag timer_lag <= phase_gap;
    (**
      The Conductor's bounded open serialization window must fit before the
      first post-deadline phase in the paper-level deadline accounting.  The
      timed semantics serializes honest openings, so [conductor_open_lag] is
      the cost of representing a simultaneous Conductor action as a finite
      sequence of events.  Bounding that cost by one phase budget keeps the
      advertised liveness deadline aligned with the paper proof's phase
      schedule; late message-triggered rechecks still handle state guards that
      become true after a timer fires.
    *)
    mcp_liveness_open_lag_within_phase :
      conductor_open_lag + mcp_timer_reaction_lag timer_lag <= phase_gap;
    (**
      Every honest validator opens the watched slot before first-round votes
      sent at the slot deadline can arrive.  This is needed because the
      executable network handler records votes only for slots that are already
      active locally; without this bound, serialized Conductor openings could
      make a slow honest receiver drop otherwise timely post-GST vote packets.
    *)
    mcp_liveness_open_lag_within_network_delta :
      conductor_open_lag <= network_delta;
    (**
      The grace period [ell] before a watched slot becomes eligible, together
      with the pre-deadline network window, covers local-clock skew.  This
      ensures that a vote triggered by a fast local clock for an eligible
      post-GST slot is still sent after GST, so bounded post-GST delivery can
      apply to that vote packet.
    *)
    mcp_liveness_clock_skew_within_gst_grace :
      clock_epsilon <= ell + network_delta;
    (**
      Even with a fast local clock, an honest vote for an eligible slot should
      not be deliverable to another honest validator before that receiver's
      serialized Conductor opening has happened.  The handlers intentionally
      ignore votes for inactive slots, so this clock/opening budget is needed
      to use message-triggered early votes in liveness without assuming that
      such votes are magically buffered by the network.
    *)
    mcp_liveness_fast_clock_votes_after_open :
      conductor_open_lag + clock_epsilon <= network_delta;
    (**
      Honest validators are numerous enough to form a quorum without Byzantine
      help.  This is a validator-set/fault-threshold assumption, not a claim
      that any particular vote is present in the trace.
    *)
    mcp_liveness_honest_quorum :
      mcp_honest_quorum;
    (**
      First-round votes produced by honest handlers pass the abstract vote
      verifier.  This rules out a degenerate verifier that rejects every honest
      vote while still keeping vote creation as protocol behavior to be
      derived from timers, openings, and packet delivery.
    *)
    mcp_liveness_honest_votes_verify :
      forall v s slot_state,
        honest_node v ->
        valid_vote_message v
          (vote_message_for decrypt_share sign_entry v s slot_state) = true;
    (**
      Fast-path commit votes produced by honest handlers pass the abstract
      commit-vote verifier.
    *)
    mcp_liveness_honest_commit_votes_verify :
      forall v s entries,
        honest_node v ->
        valid_commit_vote v
          (mkCommitVoteRecord
             s v entries (sign_commit_entries v s entries)
             (decrypt_share v s)) = true;
    (**
      Fallback votes actually emitted by honest handlers pass the abstract
      fallback verifier.  Unlike the former arbitrary-state premise, this does
      not require verifier acceptance for votes manufactured from unreachable
      malformed local states.
    *)
    mcp_liveness_honest_fallback_packets_verify :
      mcp_honest_fallback_packets_verify tr;
    (**
      Any meta-block accepted as a fast meta-block is also externally valid for
      MVBA.  This is a consistency contract between the two abstract verifiers,
      not a claim that a fast meta-block has appeared.  The executable MVBA
      timer checks for an all-FastQC meta-block before trying fallback
      aggregation; without this contract, a degenerate [valid_mvba_input] could
      reject every fast meta-block and make that branch silently block progress.
    *)
    mcp_liveness_fast_metablock_mvba_valid :
      forall mb,
        valid_fast_metablock mb = true ->
        valid_mvba_input mb = true;
    (**
      The abstract fast-metablock verifier exposes the concrete FastQC shape
      used by the paper proof: for each scheduled proposer, the accepted
      meta-block carries a quorum certificate over that proposer's entry.

      This is a verifier-soundness obligation, not a progress assumption.  It
      does not say that a fast meta-block was sent or delivered; it only rules
      out a degenerate abstract verifier that accepts a meta-block while hiding
      the quorum evidence needed for causality and quorum-intersection
      reasoning.
    *)
    mcp_liveness_valid_fast_metablock_fast_qc_shape :
      forall s mb,
        valid_fast_metablock mb = true ->
        metablock_slot mb = s ->
        mcp_fast_metablock_fast_qc_shape s mb;
    (**
      A fast meta-block accepted by the abstract verifier carries fast-path
      evidence in the concrete format consumed by the executable handler.
      After the handler merges that evidence into any local evidence store,
      [fast_metablock_from_evidence] can reconstruct some valid fast
      meta-block for the same slot.

      This is a verifier/encoding consistency condition, not a progress
      assumption: it does not say that any [FastBlock] message is sent or
      delivered.  Without it, a degenerate abstract [valid_fast_metablock]
      could accept a message whose evidence is unusable by the later MVBA
      timer.  An honest node would then consume its one path vote on the fast
      branch while the timer cannot actually invoke fast MVBA from the merged
      evidence.
    *)
    mcp_liveness_valid_fast_metablock_merge_usable :
      forall s mb evidence,
        valid_fast_metablock mb = true ->
        metablock_slot mb = s ->
        exists reconstructed,
          fast_metablock_from_evidence
            s (metablock_evidence mb ++ evidence) =
              Some reconstructed /\
          valid_fast_metablock reconstructed = true;
    (**
      The fallback aggregation hook implements the paper's concrete builder on
      quorum-containing local fallback-vote lists.  In the current paper,
      fallback votes carry only [FastQC] evidence or the sender's own fallback
      signed entry; [fallback_metablock_from_votes] harvests the [FastQC]s and
      derives [EquivCert] or [FallbackQC] evidence from the collected fallback
      signed entries.
    *)
    mcp_liveness_fallback_aggregation_harvests :
      forall s votes,
        mcp_contains_fallback_quorum_for_slot s votes ->
        try_fallback_metablock s votes =
          Some
            (fallback_metablock_from_votes
               validators sign_proposal_root sign_entry
               sign_fallback_entry sign_fallback_slot s votes);
    (**
      MVBA external validity accepts the concrete fallback meta-block built
      from a quorum of local fallback votes.  This is a verifier/encoding
      contract, not a protocol-progress shortcut: the quorum itself is still
      derived in the liveness proof from honest fallback votes and post-GST
      delivery.
    *)
    mcp_liveness_fallback_harvested_mvba_valid :
      forall s votes,
        mcp_contains_fallback_quorum_for_slot s votes ->
        valid_mvba_input
          (fallback_metablock_from_votes
             validators sign_proposal_root sign_entry
             sign_fallback_entry sign_fallback_slot s votes) = true;
    (**
      The finite execution prefix reaches the observation deadline for every
      watched slot covered by the post-GST liveness claim.  Watched slots whose
      starts are still inside the paper's grace period may be present in the
      finite set, but they do not create progress obligations.
    *)
    mcp_liveness_trace_reaches_deadline :
      forall s,
        In s watched_slots ->
        mcp_liveness_slot_eligible GST ell s ->
        mcp_liveness_observation_deadline
          conductor_open_lag mvba_latency s <=
        tn_time net;
    (**
      Honest nodes have started by the beginning of the post-GST eligibility
      boundary.  This is intentionally not "by time 0": the timed semantics
      starts at physical time 0 and every real event has a strictly later
      timestamp, so requiring an event at or before 0 would make the
      environment unsatisfiable.
    *)
    mcp_liveness_honest_startup :
      @startup_by McpTimedParamsT honest_node (fun _ => GST + ell) tr;
    (**
      Honest watched-slot timers obey bounded clock skew and bounded scheduler
      lag up to the observed horizon.  The [clock_epsilon] and
      [timer_lag] parameters are public because the phase-spacing assumptions
      require each configured [phase_gap] to absorb [mcp_timer_reaction_lag].
      The observation horizon pays for those configured phase gaps rather than
      adding a separate timer-lag term.  Off-slot and Byzantine timers are not
      constrained, and overdue timers need not fire in deadline order.
    *)
    mcp_liveness_timer_clock :
      McpLocalTimerClockEnvironment
        timer_lag watched_slots tr (tn_time net);
    (**
      The Conductor keeps each honest validator's number of active slot
      consensus instances bounded by [active_slot_bound].  This is the paper's
      bounded-concurrency property; without it, a phase-timer handler could
      process an unbounded open-slot list and overflow any finite per-sender
      queue even after GST.
    *)
    mcp_liveness_conductor_bounded_active_slots :
      mcp_honest_active_slot_bound tr active_slot_bound;
    (**
      [queue_capacity] is the capacity of the sender-fair network queue used by
      the finite liveness window.  The lower bound is chosen from the protocol's
      per-event send budget and the network delay: if honest sends respect
      [mcp_liveness_sender_packet_budget], then the generic timed-network lemma
      can prove that every needed honest packet remains retained until its
      delivery deadline.
    *)
    mcp_liveness_queue_capacity_bound :
      mcp_liveness_sender_packet_budget
        active_slot_bound * (network_delta + 1) <
      queue_capacity;
    (**
      Every honest-to-honest packet for a watched slot is delivered by the
      paper's reliable partial-synchrony deadline, including packets sent
      before GST.  Restricting this internal, watched-instance theorem to the
      relevant packets weakens its premise; the composed Cadence theorem uses
      the paper's global honest-channel contract and projects the covered
      packets into each watched Chorus instance.  Delivery identifies packets
      by their operational contents rather than the ghost [tp_id].
    *)
    mcp_liveness_reliable_delivery :
      @same_contents_reliable_delivery_across_gst McpTimedParamsT
        GST network_delta
        (fun p =>
          mcp_reliable_packet p /\
          In (mcp_message_slot (tp_body p)) watched_slots)
        tr (tn_time net);
    (**
      Conductor opens every eligible watched slot for every honest validator
      within a bounded physical-time serialization window after the slot's
      start.  The paper says these openings happen exactly at the start time;
      the Coq network semantics serializes events with strictly increasing
      timestamps, so simultaneous opens by several honest validators are
      represented by a small bounded window.  Timer scheduling is deliberately
      not assumed here: after the generic timed semantics rules out silent
      loss of nonempty [input_timer_commands], the proof can derive the four
      scheduled phase timers from the honest [MInputOpenSlot] handler.  The
      separate no-early-open field below prevents this from becoming a shortcut
      where slot consensus starts before the slot's official start time.

      The [MOutputOpened] requirement is semantically important, not just an
      observation convenience.  A raw open input after the slot was already
      resolved would be ignored by the executable handler and would neither
      schedule phase timers nor run the "skip lower unresolved slots" step used
      to flush logs in slot-number order.  Requiring the actual opened output
      rules out the liveness counterexample where a node accepts a transferable
      commit for a watched slot before its local Conductor opening and later
      receives an inert open input that cannot make the finalized vector visible
      in its log by the observation deadline.
    *)
    mcp_liveness_conductor_opens_watched_slots :
      forall s v,
        In s watched_slots ->
        mcp_liveness_slot_eligible GST ell s ->
        honest_node v ->
        exists ev,
          In ev tr /\
          mcp_open_slot_input_event v s ev /\
          mcp_event_outputs v (MOutputOpened s) ev /\
          te_time ev <= slot_start network_delta s + conductor_open_lag;
    (**
      Conductor integrity for eligible watched slots: honest validators do not
      open those slots before [slot_start].  Combined with the previous field,
      this matches the paper's post-recovery behavior that slots are opened at
      their start time rather than earlier.
    *)
    mcp_liveness_conductor_no_early_open :
      forall s v ev,
        In s watched_slots ->
        mcp_liveness_slot_eligible GST ell s ->
        honest_node v ->
        In ev tr ->
        mcp_event_outputs v (MOutputOpened s) ev ->
        slot_start network_delta s <= te_time ev;
    (**
      Conductor consistency for liveness: once an honest validator opens a
      slot number, no honest validator may later classify that same number as
      skipped.  This is the liveness-side analogue of the safety environment's
      open/skip consistency field.  It is needed because the executable
      handler treats opening a higher slot as an implicit skip of lower
      unopened slots; without this interface condition, a higher-slot open can
      abort the watched slot before its MVBA timer fires.
    *)
    mcp_liveness_conductor_no_honest_open_skip_conflict :
      forall v_open v_skip t_open t_skip slot_no,
        honest_node v_open ->
        honest_node v_skip ->
        mcp_slot_number_opened_by_time tr t_open v_open slot_no ->
        mcp_slot_skipped_by_time tr t_skip v_skip slot_no ->
        False;
    (**
      The Conductor/log layer resolves the earlier slot-number prefix needed to
      emit watched slots in log order.  Lower slot numbers are resolved either
      by slot-consensus completion output or by the paper's implicit skip rule
      when a higher slot is opened.  Resolution is required by the same
      observation deadline used in the liveness conclusion, not merely by the
      end of the finite trace.

      This field is deliberately phrased as a Conductor/log-layer obligation.
      It does not say that the watched slot itself finalizes or appears in the
      log.  It does, however, stand in for the paper proof's induction over all
      lower slot numbers; a full Cadence proof should derive it from the
      Conductor totality, monotonicity, boundedness, and recovery properties.

      The premise is necessary for this executable model, not just proof
      bookkeeping.  The commit handler can emit [MOutputFinalized] and
      [MOutputCompleted] for a higher watched slot even while a lower slot
      number remains unresolved.  In that case [flush_completed_log] cannot add
      the higher vector to the externally visible log, because logs are emitted
      in slot-number order.  A concrete bad execution shape is: a lower slot is
      opened before GST, never completes, and therefore is not implicitly
      skipped by the later open handler; after GST the watched higher slot can
      complete locally, but the liveness conclusion about a log containing the
      higher vector still fails.  Thus a later full Conductor proof must rule
      out opened-but-uncompleted lower prefixes, or explicitly abandon them.

      The executable bad shape is now formalized in the proof files.  See
      mcp_protocol_proofs.v for the handler-level
      honest_input_handler_mvba_decision_outputs_commit_but_log_omits_recovered_vector_when_next_unresolved
      lemma, and mcp_liveness_proofs.v for the trace-level
      mcp_mvba_decision_input_by_time_outputs_commit_but_log_omits_recovered_vector_when_next_unresolved
      theorem.
    *)
    mcp_liveness_conductor_resolves_prefix :
      forall s v slot_no,
        In s watched_slots ->
        mcp_liveness_slot_eligible GST ell s ->
        honest_node v ->
        0 < slot_no ->
        slot_no < slot_number s ->
        mcp_slot_resolved_by_time
          tr
            (mcp_liveness_observation_deadline
               conductor_open_lag mvba_latency s)
            v slot_no;
    (**
      Internal recovery adapter: a successful local computation returns the
      requested slot. This says nothing about when recovery succeeds; concrete
      instantiations prove it from the recovery implementation.
    *)
    mcp_liveness_da_recovery_available :
      forall s entries chunks shares vector,
        recover_proposals s entries chunks shares = Some vector ->
        pv_slot vector = s;
    (**
      DA recovery returns a well-formed paper proposal vector, not just an
      arbitrary Coq record with the right slot field.  Without this, liveness
      could be satisfied by logging malformed vectors whose entries do not
      correspond to the slot's proposer set.
    *)
    mcp_liveness_da_recovery_wf :
      forall s entries chunks shares vector,
        recover_proposals s entries chunks shares = Some vector ->
        proposal_vector_wf vector;
    (**
      Black-box MVBA termination and agreement for one slot instance.  If at
      least one honest validator is participating at cutoff [t], and every
      honest validator participating at cutoff [t] has proposed some externally
      valid metablock by [t], then after GST the instance has one externally
      valid decided metablock [mb], and every such participant receives a
      certified callback for that same [mb] by [deadline].

      This is the distributed-module contract from the paper, not a local
      oracle assumption.  In particular, it does not say that a single local
      [MOutputMvbaPropose] immediately determines the decided value, and it does
      not allow different honest validators to receive different decided
      metablocks for the same MVBA instance.
    *)
    mcp_liveness_mvba_decisions :
      forall s t deadline,
        In s watched_slots ->
        mcp_liveness_slot_eligible GST ell s ->
        mcp_mvba_honest_participant_by_time tr t s ->
        mcp_mvba_all_participating_honest_proposed_by_time tr t s ->
        Nat.max t GST + mvba_latency <= deadline ->
        exists mb,
          mcp_mvba_common_decision_between
            tr t (Nat.max t GST) deadline s mb
  }.

  Definition mcp_liveness_statement : Prop :=
    forall
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT)
      (net : McpNetworkT),
      @initialized_timed_execution McpTimedParamsT tr net ->
      McpLivenessEnvironment
        GST ell conductor_open_lag timer_lag mvba_latency
        active_slot_bound queue_capacity
        watched_slots tr net ->
      mcp_liveness_property
        GST ell conductor_open_lag mvba_latency
        watched_slots tr.

  Definition mcp_correctness_statement : Prop :=
    mcp_safety_statement /\ mcp_liveness_statement.
End McpTheoremStatements.
