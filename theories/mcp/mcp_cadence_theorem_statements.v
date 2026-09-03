(**
  Public theorem targets for executable Cadence.

  The older MCP statements talk about a Chorus/MCP node where slot openings
  arrive as external [MInputOpenSlot] inputs.  The executable Cadence model is
  different: one timed node contains Chorus, the ACS/median Conductor, and an
  executable ACS component.  Conductor scheduling outputs create local
  [CTimerOpenSlot] timers, ACS proposals are routed to ACS handlers, and ACS
  decisions are routed back into Conductor.

  This file states the intended safety and liveness properties over those real
  Cadence timed events.  The visible log and finalization observations are
  still Chorus/MCP outputs, but they appear through the Cadence output tag
  [COutputChorus].  ACS and MVBA are exposed through explicit
  distributed-module contracts at their Cadence boundary events.  Cadence still
  has no external MCP open-slot input: Conductor schedule outputs must become
  local timers, and the timer handler opens the embedded Chorus slot.

  The current executable model is still an open model: several paper helper
  functions, such as Conductor's search/median hooks and Chorus aggregation
  helpers, are Section parameters.  The honest current theorem statements are
  therefore conditional adapters over explicitly named internal obligations.
  The records named "public" below describe the third-party portion of the
  desired final environment, but they are not sufficient by themselves until
  the open protocol helpers are made concrete or their construction theorems
  are proved from code.
*)

From Stdlib Require Import Arith Bool List Lia Sorting.Permutation.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_cadence_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_cadence_trace_observations.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_periodic_config.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

(**
  Relation used by relational parametricity to say that a signature is
  unchanged and satisfies the chosen availability predicate.
*)
Definition cadence_safe_signature_relation
    {Sig : Type} (SignatureSafe : Sig -> Prop)
    (left right : Sig) : Prop :=
  left = right /\ SignatureSafe right.

Section McpCadenceTheoremStatements.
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
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Share Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpLogT : Type := McpLog Validator Payload.
  Let McpTimerT : Type := @McpTimer Validator.
  Let CadenceOutputT : Type :=
    @CadenceOutput Validator Payload Root Sig.
  Let CadenceTimerT : Type := @CadenceTimer Validator.
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.

  Variable validators : list Validator.
  Hypothesis validators_all : forall v : Validator, In v validators.
  Hypothesis validators_nodup : List.NoDup validators.

  (**
    Boolean classifier used by the wrapper to choose honest or Byzantine
    handlers.  The honest handlers themselves do not get this classifier.
  *)
  Variable node_is_honest : Validator -> bool.

  (**
    [network_delta] is the post-GST message-delay bound used by the Chorus
    slot protocol.  [phase_gap] is the configured spacing between Chorus
    post-deadline phases.  [clock_epsilon] is the public bound used when
    scheduling local-clock timers so a fast local clock does not fire a phase
    before its intended global time.
  *)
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

  (**
    Cadence uses the active ACS/median Conductor configuration as its single
    public slot schedule.  There is no separate theorem-level [slot_at]
    parameter here.  The search and median fields in this configuration are
    still abstract implementation hooks; an honest final theorem must make
    them concrete or prove their correctness, not assume Conductor progress in
    the public environment.
  *)
  Variable conductor_config : @AcsConductorConfig Validator.

  (**
    Delay between an honest node proposing to its local ACS component and
    reading out the delivered ACS values.  Liveness proofs must relate this to
    the network bound for ACS init/echo/ready messages.
  *)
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

  (**
    Local clock reading for validator [v] at global physical time [t].  This is
    part of the timed environment, not protocol state available to honest
    handlers.
  *)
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
  Let CadencePacketT : Type := @timed_packet CadenceTimedParamsT.

  Definition cadence_honest_node (v : Validator) : Prop :=
    node_is_honest v = true.

  (**
    Post-GST packet delivery only constrains honest-to-honest traffic.  Packets
    sent by Byzantine validators, or destined for Byzantine validators, remain
    adversarially scheduled.
  *)
  Definition cadence_reliable_packet (p : CadencePacketT) : Prop :=
    cadence_honest_node (tp_sender p) /\
    cadence_honest_node (tp_dst p).

  Definition cadence_slot_in_schedule (s : SlotT) : Prop :=
    slot_in_schedule (acs_slot_at conductor_config) s.

  (**
    Public schedule facts for Cadence slots.

    This record describes static configuration facts: the public slot schedule
    is well formed, proposer sets are drawn from the validator set, and the
    public timing parameters agree with the configuration used by the
    executable Conductor.  It deliberately does not assume correctness of the
    local-search or median helper hooks; those are implementation facts to be
    proved by closing the hooks.
  *)
  Record CadencePublicSlotScheduleEnvironment : Prop := {
    cadence_public_slot_schedule_config_wf :
      acs_conductor_config_wf conductor_config;
    cadence_public_slot_schedule_network_delta_matches :
      acs_conductor_network_delta conductor_config = network_delta;
    cadence_public_slot_schedule_clock_epsilon_matches :
      acs_conductor_clock_epsilon conductor_config = clock_epsilon;
    cadence_public_slot_schedule_wf :
      slot_schedule_wf (acs_slot_at conductor_config);
    cadence_public_slot_schedule_proposers_subset :
      slot_schedule_proposers_subset
        validators (acs_slot_at conductor_config);
    cadence_public_slot_schedule_first_deadline :
      network_delta <= slot_deadline (acs_slot_at conductor_config 1)
  }.

  (**
    Internal schedule/config facts consumed by the current proof adapters.

    This extends the public slot-schedule shape with Conductor configuration
    well-formedness.  It is not used by the public theorem environments.
  *)
  Record CadenceInternalSlotScheduleEnvironment : Prop := {
    cadence_slot_schedule_config_wf :
      acs_conductor_config_wf conductor_config;
    cadence_slot_schedule_proposers_subset :
      slot_schedule_proposers_subset
        validators (acs_slot_at conductor_config);
    cadence_slot_schedule_first_deadline :
      network_delta <= slot_deadline (acs_slot_at conductor_config 1)
  }.

  (**
    Internal implementation facts about the executable ACS/median Conductor
    configuration.

    These are not third-party module assumptions.  They are the obligations
    that remain because [conductor_config] still contains abstract hooks for
    slot search and median selection.  The final construction proof should
    discharge these by either making those hooks concrete or proving their
    contracts from a concrete configuration.
  *)
  Record CadenceConductorImplementationObligations : Prop := {
    cadence_conductor_config_wf :
      acs_conductor_config_wf conductor_config;
    cadence_conductor_schedule :
      CadenceInternalSlotScheduleEnvironment;
    cadence_conductor_network_delta_matches :
      acs_conductor_network_delta conductor_config = network_delta;
    cadence_conductor_clock_epsilon_matches :
      acs_conductor_clock_epsilon conductor_config = clock_epsilon;
    cadence_conductor_first_slot_oracle_correct :
      acs_conductor_first_slot_oracle_correct conductor_config;
    cadence_conductor_median_positive :
      forall pairs,
        (forall origin first_slot,
          In (origin, first_slot) pairs ->
          0 < first_slot) ->
        cadence_quorum_size validators <= length pairs ->
        0 < acs_conductor_decision_first_slot conductor_config pairs;
    cadence_conductor_median_range :
      forall pairs,
        (forall origin first_slot,
          In (origin, first_slot) pairs ->
          0 < first_slot) ->
        List.NoDup (List.map fst pairs) ->
        cadence_quorum_size validators <= length pairs ->
        acs_conductor_decision_range_valid
          conductor_config cadence_honest_node pairs
  }.

  Definition cadence_vector_in_log_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (pv : ProposalVectorT) : Prop :=
    exists log,
      cadence_log_output_by_time
        tr t v log /\
      log_wf log /\
      log_contains_vector pv log.

  Definition cadence_log_uses_scheduled_slots (log : McpLogT) : Prop :=
    forall pv,
      In pv log ->
      cadence_slot_in_schedule (pv_slot pv).

  (**
    Slot [slot_no] was implicitly skipped by validator [v] by time [t].  This
    is copied from the MCP statement shape but observes real Cadence
    [COutputChorus] events.
  *)
  Definition cadence_slot_skipped_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (slot_no : nat) : Prop :=
    exists higher ev,
      slot_no < slot_number higher /\
      In ev tr /\
      te_time ev <= t /\
      cadence_chorus_event_outputs
        v (MOutputOpened higher) ev /\
      ( ~ exists lower ev_lower,
          slot_number lower = slot_no /\
          In ev_lower tr /\
          te_time ev_lower <= te_time ev /\
          cadence_chorus_event_outputs
            v (MOutputOpened lower) ev_lower) /\
      ~ exists ev_completed,
          In ev_completed tr /\
          te_time ev_completed <= te_time ev /\
          cadence_chorus_event_outputs
            v (MOutputCompleted slot_no) ev_completed.

  (**
    Slot-number resolution as seen through Cadence's public Chorus outputs.
    A lower slot number can stop blocking the visible log either by completing
    slot consensus or by being implicitly skipped when a later scheduled slot
    is opened.
  *)
  Definition cadence_slot_resolved_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (slot_no : nat) : Prop :=
    cadence_slot_completed_by_time tr t v slot_no \/
    cadence_slot_skipped_by_time tr t v slot_no.

  (**
    Cadence's embedded Chorus instance proposed [mb] to MVBA for slot [s] by
    global time [t].  The observation is a real Cadence output tagged as
    [COutputChorus]; MVBA is still an abstract module, but invocation is not an
    oracle event hidden from the trace.
  *)
  Definition cadence_mvba_proposed_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (s : SlotT) (mb : MetaBlockT) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= t /\
      cadence_chorus_event_outputs v (MOutputMvbaPropose s mb) ev.

  (**
    Validator [v] has supplied some externally valid MVBA input for slot [s] by
    [t].  The concrete input is existential because MVBA agreement does not
    require each local proposal to be the decided value.
  *)
  Definition cadence_mvba_valid_proposal_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (s : SlotT) : Prop :=
    exists mb,
      cadence_mvba_proposed_by_time tr t v s mb /\
      valid_mvba_input mb = true /\
      metablock_slot mb = s.

  (**
    Validator [v] is participating in the slot-[s] MVBA instance at time [t].
    The embedded Chorus slot must have been visibly opened and must not already
    be completed or implicitly skipped.  Later completion does not remove the
    obligation to receive the MVBA callback; it may be caused by that callback.
  *)
  Definition cadence_mvba_participating_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (s : SlotT) : Prop :=
    cadence_slot_opened_by_time tr t v s /\
    ~ cadence_slot_completed_by_time tr t v (slot_number s) /\
    ~ cadence_slot_skipped_by_time tr t v (slot_number s).

  (**
    At least one honest validator has joined the slot-[s] MVBA instance by
    cutoff [t].  The abstract MVBA module is only required to terminate
    instances that have an honest participant.
  *)
  Definition cadence_mvba_honest_participant_by_time
      (tr : list CadenceEventT) (t : GlobalTime) (s : SlotT) : Prop :=
    exists v,
      cadence_honest_node v /\
      cadence_mvba_participating_by_time tr t v s.

  (**
    All honest validators participating in slot [s] at the proposal cutoff [t]
    have provided an externally valid input by [t].
  *)
  Definition cadence_mvba_all_participating_honest_proposed_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (s : SlotT) : Prop :=
    forall v,
      cadence_honest_node v ->
      cadence_mvba_participating_by_time tr t v s ->
      cadence_mvba_valid_proposal_by_time tr t v s.

  (**
    Cadence receives an MVBA decision callback for validator [v] between
    [start] and [deadline].  The local-time argument in the concrete input is
    exactly the node's local clock at the global event time; honest handlers do
    not get global time directly.
  *)
  Definition cadence_mvba_decision_input_between
      (tr : list CadenceEventT) (start deadline : GlobalTime)
      (v : Validator) (s : SlotT)
      (mb : MetaBlockT) (cert : MvbaCert) : Prop :=
    exists ev,
      In ev tr /\
      start <= te_time ev /\
      te_time ev <= deadline /\
      @event_input CadenceTimedParamsT
        v (CInputMvbaDecision
             (local_clock v (te_time ev)) s mb cert)
        ev.

  (**
    Cadence has received the slot-[s] MVBA decision at validator [v] by
    [deadline].  There is deliberately no lower time bound: MVBA is a one-shot
    distributed module, so a validator that decided before a later
    all-proposals cutoff need not receive the same callback again.
  *)
  Definition cadence_mvba_decision_input_by
      (tr : list CadenceEventT) (deadline : GlobalTime)
      (v : Validator) (s : SlotT)
      (mb : MetaBlockT) (cert : MvbaCert) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= deadline /\
      @event_input CadenceTimedParamsT
        v (CInputMvbaDecision
             (local_clock v (te_time ev)) s mb cert)
        ev.

  (**
    Distributed MVBA termination and agreement for Cadence: one externally valid
    metablock [mb] is the decided value for slot [s].  Every honest validator
    participating at [proposal_cutoff] receives a certified callback for that
    same [mb] between [callback_start] and [deadline], and no certified callback
    delivered to such a participant in that interval carries a different
    metablock.  Certificates may differ by recipient; agreement is on the
    decided metablock.
  *)
  Definition cadence_mvba_common_decision_between
      (tr : list CadenceEventT)
      (proposal_cutoff callback_start deadline : GlobalTime)
      (s : SlotT) (mb : MetaBlockT) : Prop :=
    valid_mvba_input mb = true /\
    metablock_slot mb = s /\
    (forall v,
      cadence_honest_node v ->
      cadence_mvba_participating_by_time tr proposal_cutoff v s ->
      exists cert,
        valid_mvba_certificate mb cert = true /\
        cadence_mvba_decision_input_between
          tr callback_start deadline v s mb cert) /\
    forall v mb' cert',
      cadence_honest_node v ->
      cadence_mvba_participating_by_time tr proposal_cutoff v s ->
      valid_mvba_certificate mb' cert' = true ->
      cadence_mvba_decision_input_between
        tr callback_start deadline v s mb' cert' ->
      mb' = mb.

  (**
    One common valid MVBA result has reached every honest participant present
    at [proposal_cutoff] by [deadline].  Agreement ranges over all certified
    callbacks to those participants by the deadline.  Earlier callbacks count;
    this is the appropriate termination contract for a one-shot MVBA instance.
  *)
  Definition cadence_mvba_common_decision_by
      (tr : list CadenceEventT)
      (proposal_cutoff deadline : GlobalTime)
      (s : SlotT) (mb : MetaBlockT) : Prop :=
    valid_mvba_input mb = true /\
    metablock_slot mb = s /\
    (forall v,
      cadence_honest_node v ->
      cadence_mvba_participating_by_time tr proposal_cutoff v s ->
      exists cert,
        valid_mvba_certificate mb cert = true /\
        cadence_mvba_decision_input_by tr deadline v s mb cert) /\
    forall v mb' cert',
      cadence_honest_node v ->
      cadence_mvba_participating_by_time tr proposal_cutoff v s ->
      valid_mvba_certificate mb' cert' = true ->
      cadence_mvba_decision_input_by tr deadline v s mb' cert' ->
      mb' = mb.

  (**
    Causal validity of the abstract distributed MVBA module.  Every callback
    value delivered to Cadence must previously have crossed the Cadence--MVBA
    boundary as an [MOutputMvbaPropose] output for the same slot.  The proposer
    may be Byzantine; this contract does not require an honest proposal or
    select any particular honest value.

    The source event is required to occur in the trace prefix before the
    callback, rather than merely somewhere in the completed finite trace.
    This prevents an abstract MVBA input from anticipating an honest signature
    that is emitted only later.  It is the trace form of the usual MVBA
    external-validity requirement that a decision is one of the values
    submitted to that MVBA instance.
  *)
  Definition cadence_mvba_decisions_have_prior_proposals
      (tr : list CadenceEventT) : Prop :=
    forall prefix callback suffix v now s mb cert,
      tr = prefix ++ callback :: suffix ->
      @event_input CadenceTimedParamsT
        v (CInputMvbaDecision now s mb cert) callback ->
      exists proposer proposal_event,
        In proposal_event prefix /\
        cadence_chorus_event_outputs
          proposer (MOutputMvbaPropose s mb) proposal_event.

  (**
    The timestamp carried by an MVBA callback is the receiving validator's
    local-clock reading when the callback is injected into the timed
    execution.  Cadence currently carries this reading in
    [CInputMvbaDecision] because the generic input-handler interface does not
    pass a clock reading to protocol code.  This contract constrains only that
    environment-provided timestamp; it does not assert that MVBA decides or
    that Chorus completes.
  *)
  Definition cadence_mvba_callbacks_use_local_clock
      (tr : list CadenceEventT) : Prop :=
    forall v ev now s mb cert,
      cadence_honest_node v ->
      In ev tr ->
      @event_input CadenceTimedParamsT
        v (CInputMvbaDecision now s mb cert) ev ->
      now = local_clock v (te_time ev).

  (**
    Integrity of the distributed ACS module at the Cadence boundary.

    If ACS returns a decision for [window] to an honest validator, that same
    validator must previously have invoked [propose] for the instance.  The
    source event is local to the deciding validator and lies strictly before
    the callback in the trace.  This is the paper's ACS Integrity property; it
    constrains a third-party callback but does not assert that Conductor ever
    becomes ready or invokes ACS.
  *)
  Definition cadence_acs_decisions_have_prior_local_proposals
      (tr : list CadenceEventT) : Prop :=
    forall prefix callback suffix v window pairs,
      tr = prefix ++ callback :: suffix ->
      cadence_honest_node v ->
      cadence_event_outputs
        v (COutputAcs (CAcsOutputDecided window pairs)) callback ->
      exists first_slot proposal_event,
        In proposal_event prefix /\
        cadence_event_outputs
          v
          (COutputConductor
             (AcsCOutputAcsPropose window first_slot))
          proposal_event.

  (**
    Conductor submitted [first_slot] as validator [v]'s estimate to ACS window
    [window] by global time [t].  This is observed at the Cadence boundary as a
    [COutputConductor] output; the ACS implementation itself is treated as a
    module by the liveness statement below.
  *)
  Definition cadence_acs_proposed_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (window first_slot : nat) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= t /\
      cadence_event_outputs
        v (COutputConductor (AcsCOutputAcsPropose window first_slot)) ev.

  (**
    Honest validator [v] has supplied a positive ACS estimate for [window] by
    [t].  Positivity is the external validity condition Conductor needs: ACS
    estimates are slot numbers, and slot number [0] is outside the paper's
    canonical schedule.
  *)
  Definition cadence_acs_valid_proposal_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (window : nat) : Prop :=
    exists first_slot,
      0 < first_slot /\
      cadence_acs_proposed_by_time tr t v window first_slot.

  (**
    At least one honest validator has submitted an ACS estimate for [window] by
    cutoff [t].  As with MVBA, the abstract ACS progress contract is only
    required for an instance that has an honest participant.
  *)
  Definition cadence_acs_honest_participant_by_time
      (tr : list CadenceEventT) (t : GlobalTime) (window : nat) : Prop :=
    exists v,
      cadence_honest_node v /\
      cadence_acs_valid_proposal_by_time tr t v window.

  (**
    All honest validators have submitted positive estimates to ACS window
    [window] by cutoff [t].  ACS is a global Conductor subprotocol rather than a
    per-slot instance, so its normal termination premise is over all honest
    validators, not just validators that opened a particular Chorus slot.
  *)
  Definition cadence_acs_all_honest_proposed_by_time
      (tr : list CadenceEventT) (t : GlobalTime) (window : nat) : Prop :=
    forall v,
      cadence_honest_node v ->
      cadence_acs_valid_proposal_by_time tr t v window.

  (**
    ACS delivered decision [pairs] for [window] to validator [v] between
    [start] and [deadline].  The concrete Cadence model represents this as the
    visible output [COutputAcs (CAcsOutputDecided ...)] before routing the same
    decision back into Conductor.
  *)
  Definition cadence_acs_decision_output_between
      (tr : list CadenceEventT) (start deadline : GlobalTime)
      (v : Validator) (window : nat)
      (pairs : list (Validator * nat)) : Prop :=
    exists ev,
      In ev tr /\
      start <= te_time ev /\
      te_time ev <= deadline /\
      cadence_event_outputs
        v (COutputAcs (CAcsOutputDecided window pairs)) ev.

  (**
    ACS has delivered [pairs] for [window] to validator [v] by [deadline].
    Earlier delivery remains a valid witness after other validators finish
    proposing; the executable ACS emits each local decision only once.
  *)
  Definition cadence_acs_decision_output_by
      (tr : list CadenceEventT) (deadline : GlobalTime)
      (v : Validator) (window : nat)
      (pairs : list (Validator * nat)) : Prop :=
    exists ev,
      In ev tr /\
      te_time ev <= deadline /\
      cadence_event_outputs
        v (COutputAcs (CAcsOutputDecided window pairs)) ev.

  (**
    Validity of an ACS decided set.  The set has no duplicate validators,
    contains at least a quorum of estimates, and every estimate is a positive
    slot number.  An estimate attributed to an honest validator must have been
    proposed by that validator before [proposal_cutoff].  Byzantine estimates
    need no such Cadence-level provenance witness: validity of Byzantine ACS
    inputs is governed by the abstract ACS implementation.
  *)
  Definition cadence_acs_decision_valid_by_time
      (tr : list CadenceEventT) (proposal_cutoff : GlobalTime)
      (window : nat) (pairs : list (Validator * nat)) : Prop :=
    List.NoDup (List.map fst pairs) /\
    cadence_quorum_size validators <= length pairs /\
    forall origin first_slot,
      In (origin, first_slot) pairs ->
      0 < first_slot /\
      (cadence_honest_node origin ->
       cadence_acs_proposed_by_time
         tr proposal_cutoff origin window first_slot).

  (**
    Distributed ACS termination and agreement for one Conductor window.  One
    valid decided estimate set [pairs] is delivered to every honest validator
    between [callback_start] and [deadline], possibly in a different list order
    at each validator.  Every honest validator receives the same set of
    estimates for the same window in that interval, modulo permutation, because
    ACS messages need not preserve a canonical list order.
  *)
  Definition cadence_acs_common_decision_between
      (tr : list CadenceEventT)
      (proposal_cutoff callback_start deadline : GlobalTime)
      (window : nat) (pairs : list (Validator * nat)) : Prop :=
    cadence_acs_decision_valid_by_time tr proposal_cutoff window pairs /\
    (forall v,
      cadence_honest_node v ->
      exists pairs_v,
        cadence_acs_decision_output_between
          tr callback_start deadline v window pairs_v /\
        Permutation pairs_v pairs) /\
    forall v pairs',
      cadence_honest_node v ->
      cadence_acs_decision_output_between
        tr callback_start deadline v window pairs' ->
      Permutation pairs' pairs.

  (**
    One valid ACS estimate set has reached every honest validator by
    [deadline], up to permutation.  Agreement covers all honest callbacks by
    that deadline.  This definition has no callback lower bound because ACS is
    one-shot: a decision produced before [proposal_cutoff] is not re-emitted
    merely because the final honest proposal arrives later.
  *)
  Definition cadence_acs_common_decision_by
      (tr : list CadenceEventT)
      (proposal_cutoff deadline : GlobalTime)
      (window : nat) (pairs : list (Validator * nat)) : Prop :=
    cadence_acs_decision_valid_by_time tr proposal_cutoff window pairs /\
    (forall v,
      cadence_honest_node v ->
      exists pairs_v,
        cadence_acs_decision_output_by
          tr deadline v window pairs_v /\
        Permutation pairs_v pairs) /\
    forall v pairs',
      cadence_honest_node v ->
      cadence_acs_decision_output_by tr deadline v window pairs' ->
      Permutation pairs' pairs.

  (**
    Safety validity for ACS decisions that actually reach Cadence.

    This is the trace-level version of the usual ACS validity contract:
    a decided estimate set is quorum-sized, has no duplicate origins, contains
    only positive slot estimates, and every estimate attributed to an honest
    validator was previously proposed by that validator.  The cutoff is the
    decision event's own timestamp, so this assumption does not say ACS makes
    progress; it constrains only the validity of callbacks that occur.
  *)
  Definition cadence_acs_decisions_valid
      (tr : list CadenceEventT) : Prop :=
    forall v ev window pairs,
      cadence_honest_node v ->
      In ev tr ->
      cadence_event_outputs
        v (COutputAcs (CAcsOutputDecided window pairs)) ev ->
      cadence_acs_decision_valid_by_time
        tr (te_time ev) window pairs.

  (**
    The standard ACS agreement contract at the Cadence boundary.  Honest
    callbacks for one ACS instance contain the same set of validator estimates;
    list order is irrelevant.  Unlike the median properties below, this is a
    contract of the third-party ACS module itself.
  *)
  Definition cadence_acs_decision_sets_agree
      (tr : list CadenceEventT) : Prop :=
    forall v1 v2 ev1 ev2 window pairs1 pairs2,
      cadence_honest_node v1 ->
      cadence_honest_node v2 ->
      In ev1 tr ->
      In ev2 tr ->
      cadence_event_outputs
        v1 (COutputAcs (CAcsOutputDecided window pairs1)) ev1 ->
      cadence_event_outputs
        v2 (COutputAcs (CAcsOutputDecided window pairs2)) ev2 ->
      Permutation pairs1 pairs2.

  (**
    Each honest participant receives at most one decision callback from a
    given ACS instance.  Different honest validators still receive separate
    callbacks, as required by a distributed ACS implementation.  This is the
    usual one-shot output discipline of an ACS module; it does not assert that
    any callback occurs.
  *)
  Definition cadence_acs_decisions_once
      (tr : list CadenceEventT) : Prop :=
    forall v ev ev' window pairs pairs',
      cadence_honest_node v ->
      In ev tr ->
      In ev' tr ->
      cadence_event_outputs
        v (COutputAcs (CAcsOutputDecided window pairs)) ev ->
      cadence_event_outputs
        v (COutputAcs (CAcsOutputDecided window pairs')) ev' ->
      ev = ev'.

  (**
    ACS decision outputs select positive slot numbers.  This is a safety
    property of the ACS/median boundary for decisions that actually occur; it
    does not require ACS to make progress or produce any decision.
  *)
  Definition cadence_acs_decisions_positive
      (tr : list CadenceEventT) : Prop :=
    forall v ev window pairs,
      cadence_honest_node v ->
      In ev tr ->
      cadence_event_outputs
        v (COutputAcs (CAcsOutputDecided window pairs)) ev ->
      0 < acs_conductor_decision_first_slot conductor_config pairs.

  (**
    ACS decision outputs have enough valid honest support for the median slot
    selected by Conductor to lie between honest estimates.  This is the direct
    Cadence-trace version of the standalone Conductor's
    [acs_conductor_all_decisions_range_valid] premise.
  *)
  Definition cadence_acs_decisions_range_valid
      (tr : list CadenceEventT) : Prop :=
    forall v ev window pairs,
      cadence_honest_node v ->
      In ev tr ->
      cadence_event_outputs
        v (COutputAcs (CAcsOutputDecided window pairs)) ev ->
      acs_conductor_decision_range_valid
        conductor_config cadence_honest_node pairs.

  (**
    Same-window ACS agreement, stated at the Conductor boundary.

    Full ACS agreement would identify the decided estimate set for each
    window, up to permutation.  The Conductor consumes only the selected first
    slot, so the safety proof needs the weaker consequence below: honest ACS
    decision callbacks for the same window select the same first slot.  This is
    an ACS module safety contract, not a Conductor or Chorus progress
    assumption.
  *)
  Definition cadence_acs_decisions_agree
      (tr : list CadenceEventT) : Prop :=
    forall v1 v2 ev1 ev2 window pairs1 pairs2,
      cadence_honest_node v1 ->
      cadence_honest_node v2 ->
      In ev1 tr ->
      In ev2 tr ->
      cadence_event_outputs
        v1 (COutputAcs (CAcsOutputDecided window pairs1)) ev1 ->
      cadence_event_outputs
        v2 (COutputAcs (CAcsOutputDecided window pairs2)) ev2 ->
      acs_conductor_decision_first_slot conductor_config pairs1 =
      acs_conductor_decision_first_slot conductor_config pairs2.

  (**
    Consecutive ACS windows do not select overlapping slot ranges.  This is an
    ACS/median safety condition over decided estimate sets, not a Conductor
    progress assumption: it only relates pairs of decision outputs already
    present in the trace.
  *)
  Definition cadence_acs_decisions_nonoverlap
      (tr : list CadenceEventT) : Prop :=
    forall v1 v2 ev1 ev2 window1 window2 pairs1 pairs2,
      cadence_honest_node v1 ->
      cadence_honest_node v2 ->
      In ev1 tr ->
      In ev2 tr ->
      cadence_event_outputs
        v1 (COutputAcs (CAcsOutputDecided window1 pairs1)) ev1 ->
      cadence_event_outputs
        v2 (COutputAcs (CAcsOutputDecided window2 pairs2)) ev2 ->
      2 <= window1 ->
      S window1 = window2 ->
      acs_conductor_decision_first_slot conductor_config pairs1 +
      acs_conductor_window_size conductor_config <=
      acs_conductor_decision_first_slot conductor_config pairs2.

  (** * Safety *)

  (**
    Prefix agreement between the executable Conductor/ACS scheduler and the
    embedded Chorus log.

    This is the remaining composition obligation for direct Cadence safety:
    if one honest validator has visibly completed a slot number, no honest
    validator may later treat that same slot number as implicitly skipped by
    opening a higher slot first.  The existing direct proof derives all Chorus
    log facts from executable handlers, but this cross-validator prefix fact
    still needs a real ACS/Conductor agreement proof.  Keeping it as a named
    field is more honest than hiding the obligation inside the log-safety
    theorem.
  *)
  Definition cadence_conductor_prefix_agreement_obligation
      (tr : list CadenceEventT) : Prop :=
    forall v_complete v_skip t_complete t_skip slot_no,
      cadence_honest_node v_complete ->
      cadence_honest_node v_skip ->
      cadence_slot_completed_by_time
        tr t_complete v_complete slot_no ->
      cadence_slot_skipped_by_time
        tr t_skip v_skip slot_no ->
      False.

  (**
    Internal residual completed/skip obligation.

    The executable handler proof already rules out the same validator both
    completing and implicitly skipping the same positive slot number.  Slot
    number [0] is the genesis/log sentinel, and cross-validator conflicts are
    the genuinely distributed Conductor/ACS agreement obligation.

    This predicate is intentionally not part of the public composition
    environment.  It is the portion still carried by the intermediate
    [CadenceInternalSafetyEnvironment] until the Conductor proof derives it.
  *)
  Definition cadence_internal_residual_conductor_prefix_obligation
      (tr : list CadenceEventT) : Prop :=
    forall v_complete v_skip t_complete t_skip slot_no,
      cadence_honest_node v_complete ->
      cadence_honest_node v_skip ->
      slot_no = 0 \/ v_complete <> v_skip ->
      cadence_slot_completed_by_time
        tr t_complete v_complete slot_no ->
      cadence_slot_skipped_by_time
        tr t_skip v_skip slot_no ->
      False.

  (**
    Internal residual open/skip obligation used by the current liveness proof
    adapters.

    As with completed/skip safety, same-validator positive-slot open/skip
    conflicts are a handler invariant.  The remaining cross-validator and
    slot-0 cases are Conductor/ACS facts that the final composition proof must
    derive, not assume through the public environment.
  *)
  Definition cadence_internal_residual_conductor_open_skip_obligation
      (tr : list CadenceEventT) : Prop :=
    forall v_open v_skip t_open t_skip slot_no,
      cadence_honest_node v_open ->
      cadence_honest_node v_skip ->
      slot_no = 0 \/ v_open <> v_skip ->
      cadence_slot_number_opened_by_time tr t_open v_open slot_no ->
      cadence_slot_skipped_by_time tr t_skip v_skip slot_no ->
      False.

  (**
    Internal safety environment used by the current proof script.  This is not
    the public Conductor/Chorus composition environment because it still contains
    the Conductor-derived prefix-agreement obligation.  A top-level composition
    theorem must derive that field from the modeled Conductor/ACS/timer
    semantics, not assume it.
  *)
  Record CadenceInternalSafetyEnvironment (tr : list CadenceEventT) : Prop := {
    cadence_safety_slot_schedule :
      CadenceInternalSlotScheduleEnvironment;
    cadence_safety_conductor_implementation :
      CadenceConductorImplementationObligations;
    (**
      At most one third of the validator set is Byzantine.  This finite-set
      form is what the executable ACS proof uses: a quorum-sized decision set
      with no duplicate origins must contain an honest origin.
    *)
    cadence_safety_byzantine_bound :
      forall byz,
        List.NoDup byz ->
        (forall v, In v byz -> node_is_honest v = false) ->
        length byz <= length validators / 3;
    cadence_safety_conductor_prefix_agreement :
      cadence_internal_residual_conductor_prefix_obligation tr;
    cadence_fast_commit_certificate_scheduled :
      forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        cadence_slot_in_schedule s;
    cadence_mvba_certificate_scheduled :
      forall mb cert,
        valid_mvba_certificate mb cert = true ->
        cadence_slot_in_schedule (metablock_slot mb);
    cadence_fast_commit_certificate_agreement :
      forall s entries entries' cert cert',
        valid_fast_commit_certificate s entries cert = true ->
        valid_fast_commit_certificate s entries' cert' = true ->
        entries = entries';
    cadence_mvba_certificate_agreement :
      forall mb mb' cert cert',
        valid_mvba_certificate mb cert = true ->
        valid_mvba_certificate mb' cert' = true ->
        metablock_slot mb = metablock_slot mb' ->
        metablock_entries mb = metablock_entries mb';
    cadence_fast_mvba_certificate_agreement :
      forall s entries cert mb mvba_cert,
        valid_fast_commit_certificate s entries cert = true ->
        valid_mvba_certificate mb mvba_cert = true ->
        metablock_slot mb = s ->
        entries = metablock_entries mb;
    cadence_recover_proposals_slot :
      forall s entries,
        pv_slot (recover_proposals s entries) = s;
    cadence_recover_proposals_wf :
      forall s entries,
        proposal_vector_wf (recover_proposals s entries)
  }.

  (**
    Third-party portion of the desired executable Cadence safety environment.
    These fields are static configuration, fault-threshold, and
    third-party module contracts for DA, ACS decision safety, certificate
    domain checking, and MVBA.

    The ACS fields are trace-dependent because they constrain decisions that
    actually occurred.  They are safety contracts for the ACS/median boundary:
    they do not assert that ACS decides, that Conductor opens slots, or that
    Chorus logs/finalizes anything.
  *)
  Record CadenceOpenSafetyEnvironment
      (tr : list CadenceEventT) : Prop := {
    cadence_public_safety_slot_schedule :
      CadencePublicSlotScheduleEnvironment;
    cadence_public_safety_acs_decisions_valid :
      cadence_acs_decisions_valid tr;
    cadence_public_safety_acs_decision_sets_agree :
      cadence_acs_decision_sets_agree tr;
    cadence_public_safety_byzantine_bound :
      forall byz,
        List.NoDup byz ->
        (forall v, In v byz -> node_is_honest v = false) ->
        length byz <= length validators / 3;
    cadence_public_fast_commit_certificate_scheduled :
      forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        cadence_slot_in_schedule s;
    cadence_public_mvba_certificate_scheduled :
      forall mb cert,
        valid_mvba_certificate mb cert = true ->
        cadence_slot_in_schedule (metablock_slot mb);
    cadence_public_mvba_certificate_agreement :
      forall mb mb' cert cert',
        valid_mvba_certificate mb cert = true ->
        valid_mvba_certificate mb' cert' = true ->
        metablock_slot mb = metablock_slot mb' ->
        metablock_entries mb = metablock_entries mb';
    (**
      Fast-commit certificates are an abstract certificate-library boundary in
      this model.  If two certificates verify for the same slot, the verifier
      must bind them to the same entry vector.
    *)
    cadence_public_fast_commit_certificate_agreement :
      forall s entries entries' cert cert',
        valid_fast_commit_certificate s entries cert = true ->
        valid_fast_commit_certificate s entries' cert' = true ->
        entries = entries';
    (**
      Fast-commit and MVBA certificates are two certificate formats for the
      same slot value.  Verifying one of each for the same slot must identify
      the same entry vector.
    *)
    cadence_public_fast_mvba_certificate_agreement :
      forall s entries cert mb mvba_cert,
        valid_fast_commit_certificate s entries cert = true ->
        valid_mvba_certificate mb mvba_cert = true ->
        metablock_slot mb = s ->
        entries = metablock_entries mb;
    cadence_public_recover_proposals_slot :
      forall s entries,
        pv_slot (recover_proposals s entries) = s;
    cadence_public_recover_proposals_wf :
      forall s entries,
        proposal_vector_wf (recover_proposals s entries)
  }.

  Definition cadence_log_wf_property (tr : list CadenceEventT) : Prop :=
    forall v t log,
      cadence_honest_node v ->
      cadence_log_output_by_time
        tr t v log ->
      log_wf log /\ cadence_log_uses_scheduled_slots log.

  Definition cadence_log_consistency_property
      (tr : list CadenceEventT) : Prop :=
    forall v1 v2 t1 t2 log1 log2,
      cadence_honest_node v1 ->
      cadence_honest_node v2 ->
      cadence_log_output_by_time
        tr t1 v1 log1 ->
      cadence_log_output_by_time
        tr t2 v2 log2 ->
      logs_consistent log1 log2.

  Definition cadence_log_append_only_property
      (tr : list CadenceEventT) : Prop :=
    forall v ev_earlier ev_later log_earlier log_later,
      cadence_honest_node v ->
      In ev_earlier tr ->
      In ev_later tr ->
      te_time ev_earlier <= te_time ev_later ->
      cadence_chorus_event_outputs
        v (MOutputLog log_earlier) ev_earlier ->
      cadence_chorus_event_outputs
        v (MOutputLog log_later) ev_later ->
      log_extends log_earlier log_later.

  (**
    Visible finalization outputs must carry well-formed vectors for scheduled
    slots.  This is a public-output safety property, separate from the older
    internal log-only adapter.
  *)
  Definition cadence_finalization_wf_property
      (tr : list CadenceEventT) : Prop :=
    forall v t pv,
      cadence_honest_node v ->
      cadence_finalized_by_time tr t v pv ->
      proposal_vector_wf pv /\
      cadence_slot_in_schedule (pv_slot pv).

  (**
    Honest finalization outputs for the same slot number agree extensionally.
    The relation ignores association-list order inside proposal vectors.
  *)
  Definition cadence_finalization_consistency_property
      (tr : list CadenceEventT) : Prop :=
    forall v1 v2 t1 t2 pv1 pv2,
      cadence_honest_node v1 ->
      cadence_honest_node v2 ->
      cadence_finalized_by_time tr t1 v1 pv1 ->
      cadence_finalized_by_time tr t2 v2 pv2 ->
      slot_number (pv_slot pv1) = slot_number (pv_slot pv2) ->
      proposal_vectors_identical pv1 pv2.

  Definition cadence_safety_property (tr : list CadenceEventT) : Prop :=
    cadence_log_wf_property tr /\
    cadence_log_append_only_property tr /\
    cadence_log_consistency_property tr.

  Definition cadence_public_safety_property
      (tr : list CadenceEventT) : Prop :=
    cadence_safety_property tr /\
    cadence_finalization_wf_property tr /\
    cadence_finalization_consistency_property tr.

  (**
    Open-model safety adapter retained for the generic proof infrastructure.

    This is not the public theorem: its environment still assumes abstract
    fast-certificate agreement and fast/MVBA compatibility.  The concrete
    public target below replaces those fields with executable certificate
    verifiers and a key-parametric Byzantine handler package.
  *)
  Definition cadence_open_safety_target : Prop :=
    forall (tr : list CadenceEventT) (net : CadenceNetworkT),
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceOpenSafetyEnvironment tr ->
      cadence_public_safety_property tr.

  (** * Liveness *)

  Definition cadence_timer_reaction_lag
      (timer_lag : nat) : nat :=
    2 * clock_epsilon + timer_lag + 1.

  Definition cadence_liveness_slot_eligible
      (GST ell : nat) (s : SlotT) : Prop :=
    GST + ell <= slot_start network_delta s.

  Definition cadence_liveness_observation_deadline
      (conductor_open_lag mvba_latency : nat)
      (s : SlotT) : nat :=
    slot_start network_delta s + conductor_open_lag +
      5 * phase_gap + mvba_latency.

  (**
    Time from the public start of a slot until all honest validators can have
    completed it in the composed proof.  [conductor_open_lag] accounts for the
    serialized local-timer openings, and the remaining terms are the Chorus
    fallback bound.
  *)
  Definition cadence_open_to_complete_bound
      (conductor_open_lag mvba_latency : nat) : nat :=
    conductor_open_lag + 5 * phase_gap + mvba_latency.

  Definition cadence_slot_active_by_time
      (tr : list CadenceEventT) (t : GlobalTime)
      (v : Validator) (s : SlotT) : Prop :=
    cadence_slot_opened_by_time tr t v s /\
    ~ cadence_slot_completed_by_time tr t v (slot_number s).

  (**
    Trace-level bounded-concurrency property for the executable Cadence node.
    It is phrased over the Cadence observations, so an active slot means the
    combined node has visibly opened the slot through [CTimerOpenSlot] routing
    and has not yet surfaced the corresponding Chorus completion output.
  *)
  Definition cadence_honest_active_slot_bound
      (tr : list CadenceEventT) (bound : nat) : Prop :=
    forall v t active_slots,
      cadence_honest_node v ->
      List.NoDup active_slots ->
      (forall s,
        In s active_slots ->
        cadence_slot_active_by_time tr t v s) ->
      length active_slots <= bound.

  (**
    Conservative per-event send budget for bounded per-sender queues.  The MCP
    slot-protocol part scales with the active Chorus slots.  The extra
    Conductor-window term covers executable ACS init/echo/ready broadcasts
    triggered by Conductor window proposals.
  *)
  Definition cadence_liveness_sender_packet_budget
      (active_slot_bound : nat) : nat :=
    (length validators + 4) *
      (active_slot_bound + acs_conductor_window_size conductor_config + 1) *
      length validators.

  (**
    Static active-slot budget used only to size sender-fair network queues in
    the public liveness statement.  The public environment does not assume
    that Cadence stays below this number; the composition proof must derive
    the corresponding traffic bound from the executable Conductor/ACS
    scheduler.  The value is deliberately conservative and depends only on
    public configuration.
  *)
  Definition cadence_public_active_slot_budget : nat :=
    (length validators + 1) *
      (acs_conductor_window_size conductor_config + 1).

  Definition cadence_liveness_property
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadenceEventT) : Prop :=
    forall s v,
      In s watched_slots ->
      cadence_honest_node v ->
      cadence_liveness_slot_eligible GST ell s ->
      exists pv,
        pv_slot pv = s /\
        proposal_vector_wf pv /\
        cadence_vector_in_log_by_time
          tr
            (cadence_liveness_observation_deadline
               conductor_open_lag mvba_latency s)
            v pv.

  (**
    Public finite-observation liveness target.

    This is intentionally scoped to [watched_slots]: it is a finite-prefix
    theorem, not an infinite-run fairness theorem over every future slot.  For
    each eligible watched slot, every honest validator must visibly finalize a
    well-formed vector for that slot and have that vector in its visible log by
    the observation deadline.
  *)
  Definition cadence_public_liveness_property
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadenceEventT) : Prop :=
    forall s v,
      In s watched_slots ->
      cadence_honest_node v ->
      cadence_liveness_slot_eligible GST ell s ->
      exists pv,
        pv_slot pv = s /\
        proposal_vector_wf pv /\
        cadence_finalized_by_time
          tr
            (cadence_liveness_observation_deadline
               conductor_open_lag mvba_latency s)
            v pv /\
        cadence_vector_in_log_by_time
          tr
            (cadence_liveness_observation_deadline
               conductor_open_lag mvba_latency s)
            v pv.

  (**
    Bounded callback liveness contract for the ACS module used by Cadence.

    This is a third-party-module assumption, not a Conductor progress
    assumption.  The premise talks about requests that have actually reached
    the ACS boundary: at least one honest validator has proposed to the window,
    and all honest validators have supplied positive estimates by cutoff [t].
    The conclusion is the ACS response obligation: by [deadline], every honest
    validator receives one common valid decided set for that ACS window, up to
    permutation of the list.  The contract does not assert that Conductor ever
    makes those proposals.
  *)
  Definition cadence_acs_boundary_liveness_contract
      (GST : nat) (tr : list CadenceEventT) : Prop :=
    forall window t deadline,
      0 < window ->
      cadence_acs_honest_participant_by_time tr t window ->
      cadence_acs_all_honest_proposed_by_time tr t window ->
      Nat.max t GST + acs_decision_delay <= deadline ->
      exists pairs,
        cadence_acs_common_decision_by
          tr t deadline window pairs.

  (**
    Bounded totality contract for the third-party ACS module.

    If one honest participant receives a decision callback at global time
    [t], every honest participant receives a callback for that ACS instance by
    [max GST t + network_delta].  Agreement, stated separately by
    [cadence_acs_decision_sets_agree], identifies the returned estimate sets up
    to permutation.  This is the ACS [Delta]-Totality property used by the
    paper's window-synchronization induction; it does not assert that
    Conductor invokes ACS or that any first callback occurs.
  *)
  Definition cadence_acs_boundary_totality_contract
      (GST : nat) (tr : list CadenceEventT) : Prop :=
    forall source source_ev window source_pairs deadline,
      cadence_honest_node source ->
      In source_ev tr ->
      cadence_event_outputs
        source (COutputAcs (CAcsOutputDecided window source_pairs))
        source_ev ->
      reliable_delivery_deadline
        GST network_delta (te_time source_ev) <= deadline ->
      forall v,
        cadence_honest_node v ->
        exists pairs,
          cadence_acs_decision_output_by
            tr deadline v window pairs.

  (**
    Bounded callback liveness contract for the MVBA module used by Cadence.

    This is the distributed MVBA assumption: once a slot instance has an
    honest participant and every honest participant has submitted a valid MVBA
    input by cutoff [t], the MVBA module eventually returns certified callbacks
    for one common valid metablock to those participants.  It does not say that
    Chorus opens the slot, proposes any particular value, or completes the
    slot; those facts must be proved from the Cadence/Chorus handlers.
  *)
  Definition cadence_mvba_boundary_liveness_contract
      (GST mvba_latency : nat) (tr : list CadenceEventT) : Prop :=
    forall s t deadline,
      cadence_mvba_honest_participant_by_time tr t s ->
      cadence_mvba_all_participating_honest_proposed_by_time tr t s ->
      Nat.max t GST + mvba_latency <= deadline ->
      exists mb,
        cadence_mvba_common_decision_between
          tr t (Nat.max t GST) deadline s mb.

  (**
    Byzantine validators satisfy the paper's fault bound.  Conductor's ACS
    median proof uses this bound independently of the progress requirement
    that honest validators alone can form a concrete Chorus quorum.
  *)
  Definition cadence_honest_quorum : Prop :=
    forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3.

  (**
    Static timing constraints used by the paper's Conductor recovery proof.

    [slot_period] is the paper's [tau].  The first field identifies the public
    schedule with a fixed-period schedule without exposing Conductor's local
    state.  The recovery-grace field requires the theorem's [ell] to cover the
    paper bound [2 * W * tau] plus the model's explicit local-clock skew.

    The four pipeline inequalities are the assumptions stated in the recovery
    argument: enough of the current window completes before its end, ACS fits
    before the next window, ACS latency exceeds one network delay, and the
    readiness prefix leaves enough time for Conductor totality plus ACS.
    [cadence_public_timer_open_bound] accounts for nonzero clock skew and local
    scheduler lag in the executable timed semantics.  None of these fields says
    that Conductor opens, Chorus completes, or ACS decides in the trace.
  *)
  Record CadenceRecoveryTimingEnvironment
      (ell conductor_open_lag timer_lag mvba_latency slot_period : nat)
      : Prop := {
    cadence_public_slot_period_positive :
      0 < slot_period;
    cadence_public_network_delta_positive :
      0 < network_delta;
    cadence_public_periodic_slot_starts :
      forall slot_no,
        0 < slot_no ->
        slot_start network_delta
          (acs_slot_at conductor_config slot_no) =
        (slot_no - 1) * slot_period;
    cadence_public_recovery_grace :
      2 * acs_conductor_window_size conductor_config * slot_period +
        clock_epsilon <= ell;
    cadence_public_timer_open_bound :
      cadence_timer_reaction_lag timer_lag <= conductor_open_lag;
    cadence_public_mvba_latency_lower :
      2 * network_delta <= mvba_latency;
    cadence_public_window_pipeline_fits :
      (acs_conductor_readiness_threshold conductor_config - 1) *
          slot_period +
        cadence_open_to_complete_bound
          conductor_open_lag mvba_latency +
        acs_decision_delay <=
      acs_conductor_window_size conductor_config * slot_period;
    cadence_public_readiness_before_window_end :
      (acs_conductor_readiness_threshold conductor_config - 1) *
          slot_period +
        cadence_open_to_complete_bound
          conductor_open_lag mvba_latency +
        clock_epsilon <=
      (acs_conductor_window_size conductor_config - 1) * slot_period;
    cadence_public_acs_slower_than_network :
      network_delta < acs_decision_delay;
    (**
      A proposal made by one honest Conductor may reach another honest
      Conductor after one network delay, and an overdue opening timer may then
      consume [conductor_open_lag].  The source's local clock may also be
      [clock_epsilon] behind global time.  The readiness prefix must absorb
      those three effects plus the ACS decision latency; otherwise a decided
      window can arrive after its readiness point even though every primitive
      meets its own bound.
    *)
    cadence_public_readiness_absorbs_totality_and_acs :
      clock_epsilon + conductor_open_lag + network_delta +
        acs_decision_delay <=
      (acs_conductor_readiness_threshold conductor_config - 1) *
        slot_period
  }.

  (**
    Internal liveness environment used by the current proof script.  This is not
    the public Conductor/Chorus composition environment because it still contains
    Conductor-derived obligations: active-slot boundedness, no-early opening,
    open/skip agreement, and lower-prefix resolution.  A top-level composition
    theorem must derive those from the modeled Conductor/ACS/timer semantics.
  *)
  Record CadenceInternalLivenessEnvironment
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list CadenceEventT) (net : CadenceNetworkT) : Prop := {
    cadence_liveness_slot_schedule :
      CadenceInternalSlotScheduleEnvironment;
    cadence_liveness_conductor_implementation :
      CadenceConductorImplementationObligations;
    cadence_liveness_watched_slots_scheduled :
      forall s,
        In s watched_slots ->
        cadence_slot_in_schedule s;
    cadence_liveness_watched_slots_have_proposers :
      forall s,
        In s watched_slots ->
        exists proposer,
          In proposer (slot_proposers s);
    (**
      Black-box ACS termination and agreement for one Conductor window.  If at
      least one honest validator has joined a positive ACS window, and all
      honest validators have submitted positive estimates by cutoff [t], then
      after GST ACS delivers one common valid estimate set to all honest
      validators by [deadline].  This is a distributed module contract: it does
      not say that a local Conductor proposal wins, and it does not allow
      different honest validators to observe different decided sets for the same
      window.
    *)
    cadence_liveness_acs_decisions :
      forall window t deadline,
        0 < window ->
        cadence_acs_honest_participant_by_time tr t window ->
        cadence_acs_all_honest_proposed_by_time tr t window ->
        Nat.max t GST + acs_decision_delay <= deadline ->
        exists pairs,
          cadence_acs_common_decision_between
            tr t (Nat.max t GST) deadline window pairs;
    cadence_liveness_trace_reaches_deadlines :
      forall s,
        In s watched_slots ->
        cadence_liveness_slot_eligible GST ell s ->
        cadence_liveness_observation_deadline
          conductor_open_lag mvba_latency s <= tn_time net;
    cadence_liveness_bounded_clock_skew :
      @bounded_clock_skew
        CadenceTimedParamsT cadence_honest_node clock_epsilon;
    cadence_liveness_timer_fairness :
      @bounded_local_timer_fairness
        CadenceTimedParamsT timer_lag tr (tn_time net);
    cadence_liveness_network_delivery :
      @bounded_queue_delivery_after
        CadenceTimedParamsT
        GST network_delta queue_capacity
        cadence_reliable_packet tr (tn_time net);
    (**
      Honest Cadence nodes have started before the liveness window.  Requiring
      startup only by the end of the trace would be too weak: the trace could
      reach the observation deadline before any honest node initialized its
      Chorus/Conductor/ACS state.
    *)
    cadence_liveness_honest_startup :
      @startup_by
        CadenceTimedParamsT cadence_honest_node (fun _ => GST + ell) tr;
    cadence_liveness_conductor_bounded_active_slots :
      cadence_honest_active_slot_bound tr active_slot_bound;
    cadence_liveness_queue_capacity_bound :
      cadence_liveness_sender_packet_budget
        active_slot_bound * (network_delta + 1) <
      queue_capacity;
    cadence_liveness_phase_gap_sufficient :
      network_delta + cadence_timer_reaction_lag timer_lag <= phase_gap;
    cadence_liveness_open_lag_within_phase :
      conductor_open_lag + cadence_timer_reaction_lag timer_lag <= phase_gap;
    cadence_liveness_clock_skew_within_gst_grace :
      clock_epsilon <= ell + network_delta;
    cadence_liveness_fast_clock_votes_after_open :
      conductor_open_lag + clock_epsilon <= network_delta;
    (**
      The wrapper must not start an eligible watched slot before its public
      global start time.  This keeps the liveness proof from exploiting a
      premature local-clock timer to manufacture extra time for the slot
      protocol.
    *)
    cadence_liveness_conductor_no_early_open :
      forall s v ev,
        In s watched_slots ->
        cadence_liveness_slot_eligible GST ell s ->
        cadence_honest_node v ->
        In ev tr ->
        cadence_chorus_event_outputs v (MOutputOpened s) ev ->
        slot_start network_delta s <= te_time ev;
    (**
      Opening a watched slot and later skipping the same slot number at another
      honest validator are incompatible.  This is the liveness-side form of
      the prefix agreement needed for visible logs: otherwise a higher-slot
      open could abort the watched slot before its MVBA timer has a chance to
      make the vector visible.
    *)
    cadence_liveness_conductor_no_honest_open_skip_conflict :
      cadence_internal_residual_conductor_open_skip_obligation tr;
    (**
      Earlier slot numbers are resolved by the same observation deadline used
      for the watched-slot log conclusion.  Cadence's embedded Chorus log is
      emitted in slot-number order, so a completed watched slot can still be
      invisible if some lower number remains neither completed nor skipped.

      This should ultimately be proved from Conductor window totality and the
      executable skip-on-higher-open rule.
    *)
    cadence_liveness_conductor_resolves_prefix :
      forall s v slot_no,
        In s watched_slots ->
        cadence_liveness_slot_eligible GST ell s ->
        cadence_honest_node v ->
        0 < slot_no ->
        slot_no < slot_number s ->
        cadence_slot_resolved_by_time
          tr
            (cadence_liveness_observation_deadline
               conductor_open_lag mvba_latency s)
            v slot_no;
    (**
      Data-availability recovery returns a vector for the requested slot.  The
      recovery procedure is an abstract module hook, so this is a module
      contract rather than a protocol-progress assumption.
    *)
    cadence_liveness_da_recovery_available :
      forall s entries,
        pv_slot (recover_proposals s entries) = s;
    (**
      Recovered vectors are structurally well formed.  Liveness needs this
      because the public conclusion promises a well-formed vector in the
      visible log, while the actual reconstruction function is abstract.
    *)
    cadence_liveness_da_recovery_wf :
      forall s entries,
        proposal_vector_wf (recover_proposals s entries);
    cadence_liveness_honest_quorum :
      cadence_honest_quorum;
    cadence_liveness_honest_votes_verify :
      forall v s slot_state,
        cadence_honest_node v ->
        valid_vote_message v
          (vote_message_for decrypt_share sign_entry v s slot_state) = true;
    cadence_liveness_honest_commit_votes_verify :
      forall v s entries,
        cadence_honest_node v ->
        valid_commit_vote v
          (mkCommitVoteRecord
             s v entries (sign_commit_entries v s entries)
             None) = true;
    cadence_liveness_honest_fallback_votes_verify :
      forall v s slot_state,
        cadence_honest_node v ->
        valid_fallback_vote v
          (@fallback_vote_for
             Validator Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ validators
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             fallback_decoded_root sign_fallback_entry sign_fallback_slot
             v s slot_state) = true;
    cadence_liveness_fast_commit_certificate_scheduled :
      forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        cadence_slot_in_schedule s;
    cadence_liveness_mvba_certificate_scheduled :
      forall mb cert,
        valid_mvba_certificate mb cert = true ->
        cadence_slot_in_schedule (metablock_slot mb);
    cadence_liveness_try_fast_metablock_wf :
      forall s votes mb,
        try_fast_metablock s votes = Some mb ->
        metablock_slot mb = s /\
        valid_fast_metablock mb = true;
    cadence_liveness_try_fast_commit_certificate_valid :
      forall s entries votes cert,
        try_fast_commit_certificate s entries votes = Some cert ->
        valid_fast_commit_certificate s entries cert = true;
    cadence_liveness_try_fallback_metablock_wf :
      forall s votes mb,
        try_fallback_metablock s votes = Some mb ->
        metablock_slot mb = s /\
        valid_mvba_input mb = true;
    (**
      Black-box MVBA termination and agreement for the Cadence wrapper.  Once at
      least one honest validator is participating at cutoff [t], and every
      honest validator participating at cutoff [t] has proposed some valid input
      for the slot, MVBA decides one valid metablock after GST and supplies
      certified callbacks for that same metablock to those participants by
      [deadline].  This is not the older local-oracle assumption that a node's
      own proposal must win.
    *)
    cadence_liveness_mvba_decisions :
      forall s t deadline,
        In s watched_slots ->
        cadence_liveness_slot_eligible GST ell s ->
        cadence_mvba_honest_participant_by_time tr t s ->
        cadence_mvba_all_participating_honest_proposed_by_time tr t s ->
        Nat.max t GST + mvba_latency <= deadline ->
        exists mb,
          cadence_mvba_common_decision_between
            tr t (Nat.max t GST) deadline s mb
  }.

  (**
    Third-party portion of the desired executable Cadence liveness environment.
    It contains only static configuration, network/timer/fault
    assumptions, and contracts for third-party modules such as DA, ACS, MVBA,
    signatures, and certificate domain checking.

    This record deliberately omits Conductor progress facts, active-slot
    accounting, and Chorus aggregation-helper completeness.  Those are
    obligations of the concrete ACS/Conductor/Chorus/timer composition, not
    assumptions about third-party libraries.  Consequently this record is not,
    by itself, a complete premise for a theorem over the current open model.
  *)
  Record CadenceLivenessPublicEnvironment
      (GST ell conductor_open_lag timer_lag mvba_latency
       slot_period : nat)
      (watched_slots : list SlotT)
      (tr : list CadenceEventT) (net : CadenceNetworkT) : Prop := {
    cadence_public_liveness_slot_schedule :
      CadencePublicSlotScheduleEnvironment;
    cadence_public_liveness_recovery_timing :
      CadenceRecoveryTimingEnvironment
        ell conductor_open_lag timer_lag mvba_latency slot_period;
    cadence_public_liveness_watched_slots_scheduled :
      forall s,
        In s watched_slots ->
        cadence_slot_in_schedule s;
    cadence_public_liveness_watched_slots_have_proposers :
      forall s,
        In s watched_slots ->
        exists proposer,
          In proposer (slot_proposers s);
    cadence_public_liveness_acs_decisions_valid :
      cadence_acs_decisions_valid tr;
    cadence_public_liveness_acs_decision_sets_agree :
      cadence_acs_decision_sets_agree tr;
    cadence_public_liveness_acs_decisions_once :
      cadence_acs_decisions_once tr;
    cadence_public_liveness_acs_liveness :
      cadence_acs_boundary_liveness_contract GST tr;
    cadence_public_liveness_acs_totality :
      cadence_acs_boundary_totality_contract GST tr;
    cadence_public_liveness_trace_reaches_deadlines :
      forall s,
        In s watched_slots ->
        cadence_liveness_slot_eligible GST ell s ->
        cadence_liveness_observation_deadline
          conductor_open_lag mvba_latency s <= tn_time net;
    cadence_public_liveness_bounded_clock_skew :
      @bounded_clock_skew
        CadenceTimedParamsT cadence_honest_node clock_epsilon;
    (**
      Honest synchronized clocks do not move backward.  Bounded skew alone
      does not imply this: a clock can remain within [clock_epsilon] of global
      time while decreasing between two observations.  Monotonicity is needed
      by the one-shot recovery argument when a quorum-forming packet is handled
      after its phase timer has already fired.
    *)
    cadence_public_liveness_monotone_local_clock :
      @monotone_local_clock
        CadenceTimedParamsT cadence_honest_node;
    cadence_public_liveness_timer_fairness :
      @bounded_local_timer_fairness
        CadenceTimedParamsT timer_lag tr (tn_time net);
    (**
      Reliable partially synchronous packet delivery.  An honest-to-honest
      packet sent at global time [r], including before GST, is delivered by
      [max GST r + network_delta] whenever the finite trace reaches that
      deadline.  This is the paper's reliable-channel model; it does not depend
      on protocol retransmission.
    *)
    cadence_public_liveness_network_delivery :
      @reliable_delivery_across_gst
        CadenceTimedParamsT
        GST network_delta
        cadence_reliable_packet tr (tn_time net);
    (**
      Honest validators have started by GST.  The paper's recovery argument
      assumes Conductor is already running when the network stabilizes; allowing
      startup only at [GST + ell] would be too weak because the conclusion
      already covers slots starting at that recovery boundary.
    *)
    cadence_public_liveness_honest_startup :
      @startup_by
        CadenceTimedParamsT cadence_honest_node (fun _ => GST) tr;
    cadence_public_liveness_phase_gap_sufficient :
      network_delta + cadence_timer_reaction_lag timer_lag <= phase_gap;
    cadence_public_liveness_open_lag_within_phase :
      conductor_open_lag + cadence_timer_reaction_lag timer_lag <= phase_gap;
    cadence_public_liveness_clock_skew_within_gst_grace :
      clock_epsilon <= ell + network_delta;
    cadence_public_liveness_fast_clock_votes_after_open :
      conductor_open_lag + clock_epsilon <= network_delta;
    cadence_public_liveness_da_recovery_available :
      forall s entries,
        pv_slot (recover_proposals s entries) = s;
    cadence_public_liveness_da_recovery_wf :
      forall s entries,
        proposal_vector_wf (recover_proposals s entries);
    (**
      A successful fallback decode returns the proposal-root signature for the
      requested proposer, slot, and decoded root.  This is a partial
      correctness contract for the erasure-code/DA decoder: it constrains only
      successful results and does not require any root to decode.
    *)
    cadence_public_liveness_fallback_decode_authentic :
      forall me s proposer votes chunks root proposer_signature,
        fallback_decoded_root me s proposer votes chunks =
          Some (root, proposer_signature) ->
        proposer_signature =
          sign_proposal_root proposer s root;
    cadence_public_liveness_honest_quorum :
      cadence_honest_quorum;
    (**
      Honest validators alone reach the concrete Chorus quorum.  This is not
      implied by the preceding floor-based Byzantine bound for validator-set
      sizes divisible by three, so liveness states the required cardinality
      explicitly.
    *)
    cadence_public_liveness_chorus_honest_quorum :
      mcp_quorum_size validators <=
        length (List.filter node_is_honest validators);
    (**
      First-round votes produced by honest handlers pass the abstract
      vote-message verifier.  This is signature/verifier compatibility for the
      cryptographic primitives, not a claim that those votes occur in the
      trace.  Vote occurrence must still be derived from openings, timers, and
      packet delivery.
    *)
    cadence_public_liveness_honest_votes_verify :
      forall v s slot_state,
        cadence_honest_node v ->
        valid_vote_message v
          (vote_message_for decrypt_share sign_entry v s slot_state) = true;
    (**
      Fast commit votes produced by honest handlers pass the abstract
      commit-vote verifier.  This rules out a degenerate verifier/signature
      instantiation that rejects every honest commit vote.
    *)
    cadence_public_liveness_honest_commit_votes_verify :
      forall v s entries,
        cadence_honest_node v ->
        valid_commit_vote v
          (mkCommitVoteRecord
             s v entries (sign_commit_entries v s entries)
             None) = true;
    (**
      MVBA callbacks are causally sourced from earlier proposals to the same
      distributed instance.  This is a third-party MVBA validity contract, not
      an assumption that Chorus produces a proposal.
    *)
    cadence_public_liveness_mvba_proposal_source :
      cadence_mvba_decisions_have_prior_proposals tr;
    cadence_public_liveness_mvba_callback_clock :
      cadence_mvba_callbacks_use_local_clock tr;
    cadence_public_liveness_mvba_liveness :
      cadence_mvba_boundary_liveness_contract
        GST mvba_latency tr
  }.

  (**
    Open-model liveness adapter over the helper functions supplied to this
    section.  This is not the public executable theorem: arbitrary helper
    instantiations can refuse to form certificates even from a quorum.  The
    closed target below instantiates these helpers with the concrete Chorus
    constructions.
  *)
  Definition cadence_open_liveness_target : Prop :=
    forall
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (slot_period : nat)
      (watched_slots : list SlotT)
      (tr : list CadenceEventT)
      (net : CadenceNetworkT),
      @initialized_timed_execution CadenceTimedParamsT tr net ->
      CadenceLivenessPublicEnvironment
        GST ell conductor_open_lag timer_lag mvba_latency
        slot_period
        watched_slots tr net ->
      cadence_public_liveness_property
        GST ell conductor_open_lag mvba_latency
        watched_slots tr.

  Definition cadence_open_correctness_target : Prop :=
    cadence_open_safety_target /\ cadence_open_liveness_target.
End McpCadenceTheoremStatements.

(** * Closed public safety statement *)

Section McpCadencePublicSafetyStatement.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           MvbaCert PrivateKey : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.
  Context `{!EqDecision MvbaCert}.
  Context `{!EqDecision PrivateKey}.

  Let SlotT : Type := @Slot Validator.
  Let ProposalT : Type := @Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let SignedEntryT : Type := @SignedEntry Validator Root Sig.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Share Sig.
  Let FallbackCommitVoteRecordT : Type :=
    @FallbackCommitVoteRecord Validator Root Share Sig.
  Let FallbackVoteMessageT : Type := @FallbackVoteMessage Validator Root Sig.
  Let FastCommitCertT : Type := list CommitVoteRecordT.
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert.
  Let CadenceByzantineDataT : Type :=
    @CadenceByzantineData PrivateKey Sig.
  Let SigningPayloadT : Type := @McpSigningPayload Validator Root.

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

  (** Third-party erasure-code reconstruction operation. *)
  Variable recover_proposals :
    SlotT -> list EntryT -> @ProposalVector Validator Payload.
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator ->
    list VoteMessageT -> list ChunkMessageT -> option (Root * Sig).

  Variable validator_private_key : Validator -> PrivateKey.
  Variable registered_signer : PrivateKey -> Validator.
  (** The one domain-separated signing primitive available to protocol code. *)
  Variable sign : PrivateKey -> SigningPayloadT -> Sig.

  Definition cadence_validator_sign_proposal_root
      (v : Validator) (s : SlotT) (root : Root) : Sig :=
    @sign_proposal_root_with Validator Root PrivateKey Sig
      sign (validator_private_key v) s root.

  Definition cadence_validator_sign_entry
      (v : Validator) (entry : EntryT) : Sig :=
    @sign_entry_with Validator Root PrivateKey Sig
      sign (validator_private_key v) entry.

  Definition cadence_validator_sign_fallback_entry
      (v : Validator) (entry : EntryT) : Sig :=
    @sign_fallback_entry_with Validator Root PrivateKey Sig
      sign (validator_private_key v) entry.

  Definition cadence_validator_sign_fallback_slot
      (v : Validator) (s : SlotT) : Sig :=
    @sign_fallback_slot_with Validator Root PrivateKey Sig
      sign (validator_private_key v) s.

  Definition cadence_validator_sign_commit_entries
      (v : Validator) (s : SlotT) (entries : list EntryT) : Sig :=
    @sign_commit_entries_with Validator Root PrivateKey Sig
      sign (validator_private_key v) s entries.

  Variable valid_chunk_message : ChunkMessageT -> bool.
  Variable valid_vote_message : Validator -> VoteMessageT -> bool.
  (** Third-party distributed MVBA certificate verifier. *)
  Variable valid_mvba_certificate : MetaBlockT -> MvbaCert -> bool.

  Let cadence_valid_commit_vote :
      Validator -> CommitVoteRecordT -> bool :=
    concrete_valid_commit_vote cadence_validator_sign_commit_entries.

  Let cadence_valid_fast_commit_certificate :
      SlotT -> list EntryT -> FastCommitCertT -> bool :=
    fast_commit_certificate_valid
      validators cadence_validator_sign_commit_entries.

  Let cadence_try_fast_commit_certificate :
      SlotT -> list EntryT -> list CommitVoteRecordT ->
      option FastCommitCertT :=
    try_concrete_fast_commit_certificate
      validators cadence_validator_sign_commit_entries.

  Let cadence_valid_fast_metablock : MetaBlockT -> bool :=
    concrete_valid_fast_metablock validators cadence_validator_sign_entry.

  Let cadence_valid_mvba_input : MetaBlockT -> bool :=
    concrete_valid_mvba_input
      validators
      cadence_validator_sign_proposal_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot.

  Let cadence_valid_fallback_vote :
      Validator -> FallbackVoteMessageT -> bool :=
    concrete_valid_fallback_vote
      validators
      cadence_validator_sign_proposal_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot.

  Let cadence_try_fast_metablock :
      SlotT -> list VoteMessageT -> option MetaBlockT :=
    try_concrete_fast_metablock
      validators cadence_validator_sign_entry.

  Let cadence_try_fallback_metablock :
      SlotT -> list FallbackVoteMessageT -> option MetaBlockT :=
    fun s votes =>
      Some
        (fallback_metablock_from_votes
           validators
           cadence_validator_sign_proposal_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           s votes).

  Variable window_size readiness_threshold slot_period : nat.
  Variable slot_proposers_at : nat -> list Validator.

  (**
    The closed public model uses the executable periodic Conductor
    configuration.  In particular, the slot-search operation is
    [periodic_first_slot_starting_at_or_after], rather than an unconstrained
    Section parameter.
  *)
  Let conductor_config : @AcsConductorConfig Validator :=
    periodic_conductor_config
      window_size readiness_threshold network_delta clock_epsilon
      slot_period slot_proposers_at.
  Variable acs_decision_delay : LocalTime.
  Variable byzantine_handlers :
    @CadenceByzantineHandlers
      Validator Payload Root Chunk MerkleProof Share MvbaCert.
  Variable local_clock : Validator -> GlobalTime -> LocalTime.

  Definition cadence_byzantine_initial_keys : list PrivateKey :=
    List.map validator_private_key
      (List.filter (fun v => negb (node_is_honest v)) validators).

  Definition cadence_public_byzantine_init
      (v : Validator) : CadenceByzantineDataT :=
    @cadence_parametric_init
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig
      cadence_byzantine_initial_keys v.

  Definition cadence_public_byzantine_net_handler :=
    @cadence_parametric_net_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Definition cadence_public_byzantine_input_handler :=
    @cadence_parametric_input_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Definition cadence_public_byzantine_startup_handler :=
    @cadence_parametric_startup_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Definition cadence_public_byzantine_timer_handler :=
    @cadence_parametric_timer_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Let CadencePublicTimedParamsT : TimedParams :=
    CadenceTimedParams
      (validators:=validators)
      validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      cadence_valid_fallback_vote cadence_valid_mvba_input
      valid_mvba_certificate
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_public_byzantine_init cadence_public_byzantine_net_handler
      cadence_public_byzantine_input_handler
      cadence_public_byzantine_startup_handler
      cadence_public_byzantine_timer_handler local_clock.

  Let CadencePublicEventT : Type := @timed_event CadencePublicTimedParamsT.
  Let CadencePublicPacketT : Type := @timed_packet CadencePublicTimedParamsT.
  Let CadencePublicNetworkT : Type := @timed_network CadencePublicTimedParamsT.

  Definition cadence_public_honest_node (v : Validator) : Prop :=
    node_is_honest v = true.

  (**
    The exact protocol payload directly authenticated by a signature carried in
    a Cadence packet.  This relation distinguishes signatures created by an
    honest handler from signatures merely copied inside a relayed certificate.
  *)
  Inductive cadence_direct_signed_payload
      (signer : Validator)
      : SigningPayloadT -> Sig ->
        @CadenceMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert -> Prop :=
  | CadenceDirectProposalRoot
      (chunk : ChunkMessageT) :
      chunk_header_proposer (chunk_message_header chunk) = signer ->
      cadence_direct_signed_payload
        (SignProposalRootPayload
           (chunk_header_slot (chunk_message_header chunk))
           (chunk_header_root (chunk_message_header chunk)))
        (chunk_header_signature (chunk_message_header chunk))
        (CMsgChorus (MMsgChunk chunk))
  | CadenceDirectFirstRoundEntry
      (vote : VoteMessageT) (signed : SignedEntryT) :
      vote_message_voter vote = signer ->
      In signed (vote_message_entries vote) ->
      signed_entry_voter signed = signer ->
      cadence_direct_signed_payload
        (SignFirstRoundEntryPayload (signed_entry_entry signed))
        (signed_entry_signature signed)
        (CMsgChorus (MMsgVote vote))
  | CadenceDirectFallbackEntry
      (vote : FallbackVoteMessageT)
      (proposer : Validator) (entry : EntryT)
      (signature : Sig) (proposer_signature : option Sig) :
      fallback_vote_voter vote = signer ->
      In
        (proposer,
         EvidenceFallbackSigned
           entry signer signature proposer_signature)
        (fallback_vote_evidence vote) ->
      cadence_direct_signed_payload
        (SignFallbackEntryPayload entry) signature
        (CMsgChorus (MMsgFallbackVote vote))
  | CadenceDirectFallbackPath
      (vote : FallbackVoteMessageT) :
      fallback_vote_voter vote = signer ->
      cadence_direct_signed_payload
        (SignFallbackSlotPayload (fallback_vote_slot vote))
        (fallback_vote_signature vote)
        (CMsgChorus (MMsgFallbackVote vote))
  | CadenceDirectFastCommit
      (vote : CommitVoteRecordT) :
      commit_vote_voter vote = signer ->
      cadence_direct_signed_payload
        (SignCommitEntriesPayload
           (commit_vote_slot vote) (commit_vote_entries vote))
        (commit_vote_signature vote)
        (CMsgChorus (MMsgCommitVote vote))
  | CadenceDirectFallbackCommitDomain
      (vote : FallbackCommitVoteRecordT) :
      fallback_commit_vote_voter vote = signer ->
      cadence_direct_signed_payload
        (SignFallbackEntryPayload
           (fallback_commit_marker signer
              (fallback_commit_vote_slot vote)))
        (fallback_commit_vote_domain_signature vote)
        (CMsgChorus (MMsgFallbackCommitVote vote))
  | CadenceDirectFallbackCommitEntries
      (vote : FallbackCommitVoteRecordT) :
      fallback_commit_vote_voter vote = signer ->
      cadence_direct_signed_payload
        (SignCommitEntriesPayload
           (fallback_commit_vote_slot vote)
           (fallback_commit_vote_entries vote))
        (fallback_commit_vote_entries_signature vote)
        (CMsgChorus (MMsgFallbackCommitVote vote)).

  (**
    An honest signature is available by time [t] only if the corresponding
    honest validator previously emitted that exact domain-separated payload.
  *)
  Definition cadence_honest_signature_sent_by_time
      (tr : list CadencePublicEventT) (t : GlobalTime)
      (signer : Validator) (payload : SigningPayloadT)
      (signature : Sig) : Prop :=
    node_is_honest signer = true /\
    exists ev packet,
      In ev tr /\
      te_time ev <= t /\
      In packet (@event_sent_packets CadencePublicTimedParamsT ev) /\
      tp_sender packet = signer /\
      @cadence_direct_signed_payload
        signer payload signature (tp_body packet).

  (**
    Symbolic signature availability.  Byzantine validators may create and
    equivocate with any configured Byzantine key.  A signature under an honest
    key must instead have an earlier honest-handler send event for its exact
    payload.
  *)
  Definition cadence_concrete_signature_safe
      (tr : list CadencePublicEventT) (t : GlobalTime)
      (signature : Sig) : Prop :=
    (exists key payload,
      In key cadence_byzantine_initial_keys /\
      signature = sign key payload) \/
    exists signer payload,
      signature = sign (validator_private_key signer) payload /\
      cadence_honest_signature_sent_by_time
        tr t signer payload signature.

  (**
    Safety assumptions for the closed Cadence model.  Every field is a static
    environment fact or a contract of a third-party primitive: signatures,
    erasure-code recovery, ACS, or distributed MVBA.  No field assumes a
    Chorus vote/certificate, a Conductor opening, a finalization, or agreement
    of a construction defined by this development.
  *)
  Record CadenceSafetyEnvironment
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT) : Prop := {
    cadence_public_schedule_config_wf :
      acs_conductor_config_wf conductor_config;
    cadence_public_acs_decisions_valid :
      cadence_acs_decisions_valid tr;
    cadence_public_acs_decision_sets_agree :
      cadence_acs_decision_sets_agree tr;
    cadence_public_byzantine_bound :
      forall byz,
        List.NoDup byz ->
        (forall v, In v byz -> node_is_honest v = false) ->
        length byz <= length validators / 3;
    (** Every configured validator key verifies as that validator. *)
    cadence_public_validator_keys_registered :
      forall v,
        registered_signer (validator_private_key v) = v;
    (**
      Symbolic cryptographic binding.  Equal signatures have the same
      registered signer and domain-tagged payload.  Replaying a signature for
      that same signer and payload remains allowed.
    *)
    cadence_public_signature_binding :
      forall key payload key' payload',
        sign key payload = sign key' payload' ->
        registered_signer key = registered_signer key' /\
        payload = payload';
    cadence_public_byzantine_handler_parametricity :
      @CadenceByzantineHandlerRelParametricity
        Validator Payload Root Chunk MerkleProof Share MvbaCert
        byzantine_handlers;
    (** MVBA certificates only certify externally valid Chorus values. *)
    cadence_public_mvba_external_validity :
      forall mb cert,
        valid_mvba_certificate mb cert = true ->
        cadence_valid_mvba_input mb = true;
    (**
      Distributed MVBA agreement, restricted to certified decisions delivered
      to honest validators.  This is the paper's agreement interface; it does
      not assert agreement of arbitrary values accepted by the certificate
      verifier but never delivered as MVBA decisions.
    *)
    cadence_public_mvba_agreement :
      forall v v' ev ev' now now' s mb mb' cert cert',
        node_is_honest v = true ->
        node_is_honest v' = true ->
        In ev tr ->
        In ev' tr ->
        @event_input CadencePublicTimedParamsT
          v (CInputMvbaDecision now s mb cert) ev ->
        @event_input CadencePublicTimedParamsT
          v' (CInputMvbaDecision now' s mb' cert') ev' ->
        valid_mvba_certificate mb cert = true ->
        valid_mvba_certificate mb' cert' = true ->
        mb = mb';
    (**
      MVBA treats proposed values opaquely: a callback may select and relay a
      value, but it cannot synthesize signatures inside that value.  Byzantine
      signatures may be newly created with Byzantine keys; signatures under
      honest keys must already have been emitted by an honest Cadence handler.

      This is the data-parametricity contract of the abstract third-party MVBA
      module.  Unlike the former callback-origin premise, it does not require
      the entire decided meta-block to equal an earlier Cadence proposal.
    *)
    cadence_public_mvba_preserves_signatures :
      forall v ev now s mb cert,
        In ev tr ->
        @event_input CadencePublicTimedParamsT
          v (CInputMvbaDecision now s mb cert) ev ->
        @MetaBlock_R Validator Root Sig Sig
          (cadence_safe_signature_relation
            (cadence_concrete_signature_safe tr (tn_time net))) mb mb;
    (**
      The DA decoder returns a proposer signature already carried by one of
      its chunk inputs.  Erasure-code reconstruction may combine chunk data,
      but it cannot synthesize a new cryptographic signature.
    *)
    cadence_public_fallback_decode_source :
      forall me s proposer votes chunks root proposer_sig,
        fallback_decoded_root me s proposer votes chunks =
          Some (root, proposer_sig) ->
        exists chunk,
          In chunk
            (chunks ++ List.flat_map vote_message_chunks votes) /\
          chunk_header_slot (chunk_message_header chunk) = s /\
          chunk_header_proposer (chunk_message_header chunk) = proposer /\
          chunk_header_root (chunk_message_header chunk) = root /\
          chunk_header_signature (chunk_message_header chunk) = proposer_sig;
    cadence_safety_recover_proposals_slot :
      forall s entries,
        pv_slot (recover_proposals s entries) = s;
    cadence_safety_recover_proposals_wf :
      forall s entries,
        proposal_vector_wf (recover_proposals s entries)
  }.

  (**
    Every message representation through which the current datatype could
    expose a slot-key share.  The two commit-vote cases cover legacy optional
    fields as well as Byzantine messages; the final case is the corrected
    certificate-carrying release message.  Proposal votes have no share field.
  *)
  Inductive cadence_message_exposes_share
      : SlotT -> Share -> CadenceMessageT -> Prop :=
  | CadenceFastCommitVoteExposesShare
      (vote : CommitVoteRecordT) (share : Share) :
      commit_vote_share vote = Some share ->
      cadence_message_exposes_share
        (commit_vote_slot vote) share
        (CMsgChorus (MMsgCommitVote vote))
  | CadenceFallbackCommitVoteExposesShare
      (vote : FallbackCommitVoteRecordT) (share : Share) :
      fallback_commit_vote_share vote = Some share ->
      cadence_message_exposes_share
        (fallback_commit_vote_slot vote) share
        (CMsgChorus (MMsgFallbackCommitVote vote))
  | CadenceCertifiedMessageExposesShare
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCertT)
      (share : Share) (mvba_witness : option MvbaCert) :
      cadence_message_exposes_share
        (retained_finalization_slot cert) share
        (CMsgChorus (MMsgShareRelease cert share mvba_witness)).

  (**
    Causal gate for every decryption-share exposure by an honest validator.

    Any honest packet that exposes a share must be the corrected release form:
    the legacy commit-vote share fields are empty.  The release carries a valid
    fast- or fallback-finalization certificate, contains the sender's canonical
    share for that certificate's slot, and has no unauthenticated MVBA witness.
    The same handler event visibly finalizes the vector recovered from the
    certificate.  Thus the vector is fixed by finalization evidence before the
    share becomes observable; neither synchronized clocks nor a packet-order
    premise appears in this property.

    This is the protocol part of the paper's hiding argument.  Turning it into
    semantic secrecy of proposal plaintext additionally requires the external
    threshold-encryption assumption that at most [f] shares reveal no
    information and [f+1] valid shares reconstruct.
  *)
  Definition cadence_honest_share_release_gated
      (tr : list CadencePublicEventT) : Prop :=
    forall ev packet s share,
      In ev tr ->
      In packet (@event_sent_packets CadencePublicTimedParamsT ev) ->
      node_is_honest (tp_sender packet) = true ->
      cadence_message_exposes_share s share (tp_body packet) ->
      exists cert,
        tp_body packet =
          CMsgChorus (MMsgShareRelease cert share None) /\
        retained_finalization_slot cert = s /\
        retained_finalization_certificate_valid
          validators cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_fast_commit_certificate cert = true /\
        share =
          decrypt_share
            (tp_sender packet) (retained_finalization_slot cert) /\
        cadence_chorus_event_outputs
          (tp_sender packet)
          (MOutputFinalized
            (recover_proposals
              (retained_finalization_slot cert)
              (retained_finalization_entries cert))) ev.

  (**
    A share-release fixation remains authoritative for the rest of the slot.

    The release event itself exposes the proposal vector selected by its
    certificate.  Any honest finalization event for the same slot that occurs
    at or after the release must expose an extensionally identical vector.
    Together with [cadence_honest_share_release_gated], this is the causal
    protocol premise in the paper's hiding simulation: the adversary cannot
    wait for an honest share and then make a different proposal eligible.
  *)
  Definition cadence_share_release_fixes_later_finalizations
      (tr : list CadencePublicEventT) : Prop :=
    forall release_event packet cert share mvba_witness
      finalization_event validator proposal_vector,
      In release_event tr ->
      In packet
        (@event_sent_packets CadencePublicTimedParamsT release_event) ->
      node_is_honest (tp_sender packet) = true ->
      tp_body packet =
        CMsgChorus (MMsgShareRelease cert share mvba_witness) ->
      In finalization_event tr ->
      node_is_honest validator = true ->
      te_time release_event <= te_time finalization_event ->
      cadence_chorus_event_outputs
        validator (MOutputFinalized proposal_vector) finalization_event ->
      slot_number (retained_finalization_slot cert) =
        slot_number (pv_slot proposal_vector) ->
      proposal_vectors_identical
        (recover_proposals
          (retained_finalization_slot cert)
          (retained_finalization_entries cert))
        proposal_vector.

  (**
    The complete protocol-side causal hiding condition.  It says both that
    honest shares are released only with fixing evidence and that the fixed
    vector cannot subsequently change.  It deliberately does not assert the
    paper's computational real/ideal indistinguishability definition: that
    final step additionally uses the external threshold IB-KEM and
    random-oracle security theorem.
  *)
  Definition cadence_causal_hiding_property
      (tr : list CadencePublicEventT) : Prop :=
    cadence_honest_share_release_gated tr /\
    cadence_share_release_fixes_later_finalizations tr.

  Definition cadence_public_safety_target : Prop :=
    forall (tr : list CadencePublicEventT) (net : CadencePublicNetworkT),
      @initialized_timed_execution CadencePublicTimedParamsT tr net ->
      CadenceSafetyEnvironment tr net ->
      cadence_public_safety_property tr /\
      cadence_honest_share_release_gated tr.

  Definition cadence_public_causal_hiding_target : Prop :=
    forall (tr : list CadencePublicEventT) (net : CadencePublicNetworkT),
      @initialized_timed_execution CadencePublicTimedParamsT tr net ->
      CadenceSafetyEnvironment tr net ->
      cadence_causal_hiding_property tr.

  (**
    Public finite-observation liveness theorem for the executable
    Cadence/Conductor--Chorus composition.

    [CadenceLivenessPublicEnvironment] supplies only clock, timer, reliable
    partially synchronous
    network, validator-set, DA, ACS, MVBA, and verifier contracts.  The
    additional [CadenceSafetyEnvironment] premise supplies the cryptographic
    binding and third-party agreement contracts needed to establish causal
    authenticity of the evidence used by the liveness proof.  Neither record
    assumes a Conductor opening, a Chorus vote or certificate, a finalization,
    or a visible-log event.

    Unlike [cadence_open_liveness_target], this target fixes every construction
    owned by Chorus: fast certificates are concrete commit-vote lists, fast and
    fallback meta-blocks use the executable builders above, and Byzantine
    handlers run through the key-parametric wrapper.
  *)
  Definition cadence_public_liveness_target : Prop :=
    forall
      (GST ell conductor_open_lag timer_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list CadencePublicEventT)
      (net : CadencePublicNetworkT),
      @initialized_timed_execution CadencePublicTimedParamsT tr net ->
      CadenceSafetyEnvironment tr net ->
      CadenceLivenessPublicEnvironment
        GST ell conductor_open_lag timer_lag mvba_latency
        slot_period watched_slots tr net ->
      cadence_public_liveness_property
        GST ell conductor_open_lag mvba_latency watched_slots tr.

  Definition cadence_public_correctness_target : Prop :=
    cadence_public_safety_target /\ cadence_public_liveness_target.
End McpCadencePublicSafetyStatement.
