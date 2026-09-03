(**
  * MCP/Cadence paper-to-Coq correspondence

  This page records how the compiled Coq development corresponds to the LaTeX
  sources in [~/Downloads/MCP.zip].  The goal is to make the formalization
  navigable from the paper structure, not to add another wrapper around the
  theorem statements.

  The active paper sources used by this development are:

  - [p2_problem_definition.tex], especially the formal MCP definitions of
    slots, proposal vectors, logs, safety, and [ell]-liveness;
  - [p2_chorus.tex] and the algorithm files [alg_proposer.tex],
    [alg_voting.tex], [alg_fast.tex], [alg_fallback.tex], [alg_da.tex], and
    [alg_mvba.tex], which describe the slot-consensus/Chorus behavior; and
  - [p2_conductor_proofs.tex], which is the Conductor appendix actually
    included by [main.tex].  It presents the ACS/median Conductor algorithm
    and proves the orchestrator properties.  The older [p2_conductor.tex] path
    is commented out in [main.tex].
*)

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_interface.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_timed_open.
Require Import monad.proofs.consensus.mcp.mcp_counterexample_audit.
Require Import monad.proofs.consensus.mcp.mcp_parametric_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_parametric_public_safety_proofs.

(**
  ** Problem definition

  The paper's MCP problem definition starts with slots, proposals, proposal
  vectors, and logs.  These objects live in [core]:

  - [Slot] models the paper slot record: slot number, deadline, and proposer
    set.
  - [Proposal] models a proposer payload for one slot.
  - [ProposalVector] represents the paper's mapping from slot proposers to
    either a recovered proposal or bottom.  Since the executable representation
    is an association list, [proposal_vectors_identical] gives the paper's
    extensional equality rather than raw list equality.
  - [McpLog] is the observable local log.  [logs_consistent] is the prefix-style
    consistency relation from the paper.

  The public safety statement in [mcp_theorem_statements] turns those paper
  objects into trace properties:

  - [mcp_log_wf_property] says observed honest logs are well-formed paper logs.
  - [mcp_log_append_only_property] captures the interface requirement that each
    correct validator's local log is append-only over time.
  - [mcp_log_consistency_property] is the paper's cross-validator safety
    condition.
  - [mcp_safety_property] packages those three properties, and
    [mcp_safety_statement] states that they follow from initialized timed
    execution plus [McpSafetyEnvironment].

  The liveness side is [mcp_liveness_property].  It is a finite-observation
  version of the paper's [ell]-liveness: every watched slot whose start is at
  least [ell] after GST must appear in every honest validator's emitted log by
  the explicit observation deadline.
*)

(**
  ** Chorus executable model

  The executable handler model in [mcp_protocol] corresponds to the paper's
  Chorus/slot-consensus algorithms.

  - [MInputProposal] is the application/proposer input.  The honest handler
    records only the local validator's valid proposal and disseminates it only
    after the slot is opened and the slot-start phase is due, corresponding to
    [alg_proposer.tex].
  - [MMsgChunk] and the chunk state in [McpSlotState] correspond to the data
    availability module in [alg_da.tex].  The actual encoding, Merkle proof
    checking, and recovery function are abstract hooks; their safety/liveness
    contracts appear in [McpSafetyEnvironment] and [McpLivenessEnvironment].
  - [MMsgVote] and [vote_message_for] model the first-round vote broadcast in
    [alg_voting.tex].
  - [MMsgFastBlock], [MMsgCommitVote], and [MMsgCommit] model the fast-path
    meta-block, fast commit votes, and transferable commit certificate flow in
    [alg_fast.tex].
  - [MMsgFallbackVote] and the fallback evidence fields in [McpSlotState] model
    the transition to the fallback/MVBA path in [alg_fallback.tex].
  - [MOutputMvbaPropose] and [MInputMvbaDecision] are the boundary to the
    black-box MVBA module described in [alg_mvba.tex].

  The generic timed execution model calls [mcp_net_handler],
  [mcp_input_handler], [mcp_startup_handler], and [mcp_timer_handler].  Timers
  are absolute one-shot timers scheduled when the Conductor opens a slot; this
  avoids the unit-heartbeat counterexample described in
  [mcp_counterexample_audit].
*)

(**
  ** Conductor/window layer

  The active paper appendix uses the ACS/median Conductor algorithm from
  [p2_conductor_proofs.tex].  The local protocol definitions for that active
  algorithm live in [mcp_conductor_acs_protocol], and the corresponding local
  statement surface is [mcp_conductor_acs_theorem_statements].  The local
  safety and liveness facts proved in [mcp_conductor_acs_theorem_proofs] cover
  canonical scheduling, the local no-early scheduling cushion needed for
  bounded clock skew, uniqueness of the ACS proposal for each window, the
  paper's readiness guard, median extraction from ACS decisions, asynchronous
  scheduling of slot openings, and buffering of ACS decisions that arrive
  before the readiness guard becomes true.

  The older file [mcp_conductor_protocol] is a model of the commented-out
  deadline-agreement presentation from [p2_conductor_alg.tex].  Its local
  proofs remain useful as a small sanity check for the window-opening pattern,
  but it should not be read as the full Conductor model for the active paper
  build.

  The full composed Conductor/Chorus proof is still not complete.  The proved
  ACS Conductor model emits local scheduling outputs; it has not yet been
  wrapped as timed [MInputOpenSlot] events in the executable Chorus trace.  In
  that Chorus model, [MInputOpenSlot] is still the input by which Conductor
  opens a slot locally, and [MOutputOpened], [MOutputCompleted], and
  [MOutputLog] expose the resulting external behavior.  The proof-facing
  Conductor obligations are therefore still isolated in [mcp_conductor_interface]:

  - [McpPaperOrchestratorSafety] and [McpPaperOrchestratorLiveness] name the
    paper-style orchestrator slices that Chorus needs: schedule-canonical
    openings, finite-set no-early opening, prefix agreement, bounded active
    slots, finite-set recovery, and prefix resolution.
  - [McpConductorSafetyInterface] captures canonical openings and the absence
    of honest open/skip or complete/skip conflicts.
  - [McpConductorLivenessInterface] captures bounded active slots, timely
    non-early opening of watched slots, open/skip consistency, and resolution
    of lower slot numbers by the liveness deadline.
  - [AcsConductorTimedOpenAdapter] is the newly factored scheduler handoff:
    local ACS [AcsCOutputScheduleOpen] outputs are the source of timed
    [MInputOpenSlot]/[MOutputOpened] events, and bounded clock skew turns the
    local no-early schedule cushion into global no-early openings.
    [acs_timed_open_replay_adapter] proves that a concrete replay list of
    timed open inputs instantiates this handoff when each replay entry is
    sourced from a local ACS schedule output and the replay list covers the
    watched finite liveness set.  The same replay file also proves
    [acs_timed_open_replay_active_slot_bound], which derives the Chorus-facing
    bounded-active-slot property; [acs_timed_open_replay_slot_bound_from_count]
    derives the required abstract slot-set bound from a concrete per-validator
    count of replay entries, while
    [acs_timed_open_replay_count_bound_from_schedule_count] derives that
    replay-entry count from ACS schedule-output counts plus replay dedup, and
    [acs_timed_open_replay_count_bound_from_watched_slots] gives the finite
    watched-window version: a replay containing only duplicate-free watched
    slots is bounded by the watched set itself.  This finite replay fact should
    not be confused with the paper's unbounded active-concurrency property;
    long executions can schedule many historical slots while keeping only a
    bounded number active at any time.  For finite windows,
    [acs_timed_open_replay_adapter_with_watched_active_slot_bound] packages the
    watched-set conditions into both the timed-open adapter and the
    Chorus-facing active-slot bound.
    [acs_timed_open_replay_adapter_with_active_slot_bound], which packages
    those two replay consequences from an explicit per-validator replay-count
    bound, remains available for callers that prove a stronger scheduler-count
    invariant directly.  The theorem
    [mcp_paper_orchestrator_safety_from_replay] proves the safety-side
    paper orchestrator slice directly from replay source authenticity and
    local ACS safety, without requiring watched liveness coverage.  The theorem
    [mcp_paper_orchestrator_liveness_from_watched_replay] composes the watched
    replay bridge with the Chorus-facing interface adapter, leaving only local
    ACS safety, watched scheduling, and the remaining prefix-discipline facts
    as explicit premises.  The theorem
    [mcp_paper_orchestrator_liveness_from_watched_replay_no_lower_open_before]
    replaces the raw prefix-resolution premise with a replay-local condition:
    a watched-slot opening must not be preceded, for the same validator, by an
    opening of a lower positive slot number in the pure open replay.  This is
    enough because pure open replay traces have no completion outputs; the
    later watched opening then skips each lower unopened slot.  The theorem
    [mcp_paper_orchestrator_liveness_from_watched_replay_triggers] further
    derives watched scheduling from the local ACS liveness theorem surface plus
    explicit startup/ACS-decision/completion trigger evidence for the watched
    slots; [mcp_paper_orchestrator_liveness_from_watched_replay_triggers_no_lower_open_before]
    combines that trigger derivation with the replay-local prefix-resolution
    condition.  The theorem
    [mcp_paper_orchestrator_safety_and_liveness_from_watched_replay_triggers]
    packages the safety and finite-liveness replay bridges together, using the
    full prefix-agreement fact once and deriving the open/skip fragment needed
    by liveness from it.
    [mcp_paper_orchestrator_safety_and_liveness_from_watched_replay_triggers_no_lower_open_before]
    is the corresponding combined form that no longer takes raw prefix
    resolution as a premise.  The executable-local variant
    [mcp_paper_orchestrator_safety_and_liveness_from_executable_acs_replay]
    additionally discharges local ACS safety and liveness from the proved
    [acs_conductor_execution] theorem surface, so callers no longer need to
    assume those local properties for executable ACS/median Conductor traces.
    [mcp_paper_orchestrator_safety_and_liveness_from_executable_acs_replay_no_lower_open_before]
    is the corresponding executable variant whose liveness side uses the
    replay-local no-lower-open condition rather than raw paper-level prefix
    resolution.  [mcp_conductor_interfaces_from_executable_acs_replay] and
    [mcp_conductor_interfaces_from_executable_acs_replay_no_lower_open_before]
    then convert those replay packages to the exact
    [McpConductorSafetyInterface] and [McpConductorLivenessInterface] records
    consumed by the Chorus proofs.
    [McpConductorSafetyTraceEmbedding] and
    [McpConductorLivenessTraceEmbedding] make explicit the remaining
    composition obligation between such a small Conductor replay trace and a
    full Chorus execution trace: the larger trace must not introduce new
    Conductor/log observations that invalidate the proved interface, and it
    must contain the watched openings and prefix resolutions promised by the
    Conductor slice.  The theorems
    [mcp_conductor_interfaces_from_executable_acs_replay_embedding] and
    [mcp_conductor_interfaces_from_executable_acs_replay_embedding_no_lower_open_before]
    compose those embedding obligations with executable ACS replay to produce
    the Conductor interfaces on the larger trace, again offering both the raw
    paper-prefix premise and the replay-local no-lower-open premise.
    [mcp_conductor_interfaces_from_executable_acs_replay_embedding_lower_resolved_at_open]
    is the stronger full-trace route: it uses replay only for ACS-sourced
    openings and safety transfer, and gets prefix resolution from target-side
    completion-or-skip evidence.  The environment bridges have the analogous
    split:
    [mcp_environments_from_executable_acs_replay_embedding] and
    [mcp_environments_from_executable_acs_replay_embedding_no_lower_open_before]
    keep the raw prefix-resolution and pure-replay no-lower-open routes, while
    [mcp_environments_from_executable_acs_replay_embedding_lower_resolved_at_open]
    uses the target-side completion-or-skip condition.  The end-to-end property
    bridges have the analogous split:
    [mcp_properties_from_executable_acs_replay_embedding] keeps the raw
    prefix-resolution premise, while
    [mcp_properties_from_executable_acs_replay_embedding_no_lower_open_before]
    uses the replay-local no-lower-open condition, and
    [mcp_properties_from_executable_acs_replay_embedding_lower_resolved_at_open]
    uses target-side completion-or-skip evidence.  The pure replay trace has
    the corresponding no-embedding forms for the replay-local conditions:
    [mcp_environments_from_executable_acs_replay],
    [mcp_environments_from_executable_acs_replay_no_lower_open_before],
    [mcp_properties_from_executable_acs_replay], and
    [mcp_properties_from_executable_acs_replay_no_lower_open_before].  In that
    special trace, FastBlock
    causality is discharged by
    [acs_timed_open_replay_trace_fast_block_honest_vote_causality], because
    replayed open events emit no network packets.  The replay layer also proves
    [acs_timed_open_replay_realizable_execution_step_star], which turns a
    finite list of locally realizable replay opens into an actual
    [timed_step_star], and
    [mcp_properties_from_realizable_executable_acs_replay_no_lower_open_before],
    which uses that executable skeleton instead of assuming initialized
    execution for the replay trace separately while also avoiding the raw
    prefix-resolution premise.  The variant
    [mcp_properties_from_realizable_executable_acs_replay_watched_prefix_ordered]
    replaces the negative no-lower-open premise with
    [acs_timed_open_replay_watched_prefix_ordered], a concrete per-validator
    replay-order condition for the pure open replay.  That condition is not the
    final wrapper obligation for natural increasing-slot Conductor executions:
    those executions should prove prefix resolution from lower-slot completion
    events or implicit skips in the full trace.
    [mcp_parametric_properties_from_executable_acs_replay] gives the analogous
    pure replay bridge for the key-parametric public model, and
    [mcp_parametric_properties_from_executable_acs_replay_no_lower_open_before]
    is the replay-local no-lower-open version.  These instantiate the replay
    theorem with the private-key/parametric Byzantine-handler wrapper and,
    because the replay trace emits no network packets, do not need the
    adversary-parametricity premise used for arbitrary full target traces.
    For arbitrary full target traces,
    [mcp_parametric_properties_from_executable_acs_replay_embedding_lower_resolved_at_open]
    is the key-parametric target-side completion-or-skip route.  The variants
    [mcp_conductor_interfaces_from_executable_acs_replay_embedding_open_input_lower_resolved],
    [mcp_environments_from_executable_acs_replay_embedding_open_input_lower_resolved],
    [mcp_properties_from_executable_acs_replay_embedding_open_input_lower_resolved],
    and
    [mcp_parametric_properties_from_executable_acs_replay_embedding_open_input_lower_resolved]
    expose the same route with the invariant-shaped wrapper obligation
    [mcp_paper_orchestrator_open_input_lower_resolved], so callers do not need
    to construct the existential lower-resolved witness by hand.
    The preferred full-trace prefix route is now the prior-open completion
    bridge:
    [mcp_paper_orchestrator_prior_lower_open_completed] asks the wrapper to
    prove completion only for lower slot numbers that were actually opened
    before the watched open.  If a lower slot was not opened and not completed
    before the watched [MInputOpenSlot] event, the executable open handler's
    skip rule accounts for it.  The theorem
    [mcp_paper_orchestrator_open_input_lower_resolved_from_prior_lower_open_completed]
    proves this conversion once and the interface/environment/property
    adapters
    [mcp_conductor_interfaces_from_executable_acs_replay_embedding_prior_lower_open_completed],
    [mcp_environments_from_executable_acs_replay_embedding_prior_lower_open_completed],
    [mcp_properties_from_executable_acs_replay_embedding_prior_lower_open_completed],
    and
    [mcp_parametric_properties_from_executable_acs_replay_embedding_prior_lower_open_completed]
    expose it directly.
    For slot-number induction, the even more natural premise is
    [mcp_paper_orchestrator_prior_lower_open_completed_at_own_deadline]:
    each prior lower opening completes by that lower slot's own observation
    deadline.  The adapter
    [mcp_paper_orchestrator_prior_lower_open_completed_from_own_deadline]
    uses public schedule monotonicity to transport that completion to the
    later watched-slot deadline required by the full-trace bridge.  The
    corresponding interface/environment/property adapters are
    [mcp_conductor_interfaces_from_executable_acs_replay_embedding_prior_lower_open_completed_at_own_deadline],
    [mcp_environments_from_executable_acs_replay_embedding_prior_lower_open_completed_at_own_deadline],
    [mcp_properties_from_executable_acs_replay_embedding_prior_lower_open_completed_at_own_deadline],
    and
    [mcp_parametric_properties_from_executable_acs_replay_embedding_prior_lower_open_completed_at_own_deadline].
    [mcp_parametric_properties_from_realizable_executable_acs_replay_watched_prefix_ordered]
    is the strongest corresponding key-parametric pure replay variant: replay
    execution is derived from local handler-step realizability rather than
    assumed as initialized execution, and finite prefix discipline is supplied
    by the operational replay-order condition.
    [McpParametricCadenceAcsReplayEnvironment] packages the preferred
    finite-target composition boundary for the key-parametric model: concrete
    executable ACS/median Conductor traces, timed-open replay coverage,
    replay-to-target embedding, own-deadline completion of previously opened
    lower slots, initialized Chorus execution, and the remaining non-Conductor
    module/network assumptions.  The theorem
    [mcp_parametric_cadence_properties_from_acs_replay] consumes that record
    and proves the safety and finite-observation liveness properties for the
    full target trace without exposing [McpConductorSafetyInterface] or
    [McpConductorLivenessInterface] as public assumptions.
    [mcp_environments_from_executable_acs_replay_embedding] composes that same
    executable replay bridge with [McpSafetyModuleEnvironment] and
    [McpLivenessModuleEnvironment], yielding the full public
    [McpSafetyEnvironment] and [McpLivenessEnvironment] records consumed by the
    Chorus safety/liveness theorem scripts.  The theorem
    [mcp_properties_from_executable_acs_replay_embedding] then feeds those
    environments to the public Chorus proofs and concludes the actual safety
    and finite-observation liveness properties for the target trace, leaving
    only the generic FastBlock authenticity boundary explicit for the
    non-parametric model.

  The existing public environments still carry the individual fields because
  the large proof scripts project those fields directly.  The paper-named
  adapter lemmas
  [mcp_conductor_safety_interface_from_paper_orchestrator_safety] and
  [mcp_conductor_liveness_interface_from_paper_orchestrator_liveness] show that
  the paper-style slices imply the Chorus-facing records.  The environment
  bridge lemmas [mcp_paper_orchestrator_safety_from_safety_environment] and
  [mcp_paper_orchestrator_liveness_from_liveness_environment] show that the
  current public environments supply those paper-style slices.  The environment
  adapter lemmas [mcp_conductor_safety_interface_from_safety_environment] and
  [mcp_conductor_liveness_interface_from_liveness_environment] show that the
  factored interface is exactly the current Conductor slice.
  [McpSafetyModuleEnvironment] and [McpLivenessModuleEnvironment] factor the
  remaining Chorus/module/network assumptions away from the Conductor fields;
  [mcp_safety_environment_from_module_and_conductor] and
  [mcp_liveness_environment_from_module_and_conductor] reconstruct the public
  environments from those module assumptions plus the proved Conductor
  interfaces.  The ACS adapter
  lemmas [mcp_paper_orchestrator_safety_from_acs_adapter] and
  [mcp_paper_orchestrator_liveness_from_acs_adapter] show that local ACS
  Conductor safety plus the timed-open handoff already derive the paper's
  scheduled-opening, no-early, and recovery slices.  For executable local ACS
  traces, the replay theorem above now derives the local ACS safety/liveness
  components from the standalone ACS proof.  The remaining Conductor work is
  to instantiate the replay from a real distributed/timed Conductor wrapper,
  prove the active-slot bound from that wrapper's concurrency and completion
  invariants, and then derive the remaining paper-style orchestrator records,
  especially prefix agreement and prefix resolution, from the full trace's
  completion-or-skip observations rather than the pure open replay's skip-only
  no-lower-open shortcut.  The generic bridge
  [mcp_paper_orchestrator_prefix_resolution_from_lower_resolved_at_open]
  isolates that intended route: recovery supplies the watched open event, and
  the wrapper exhibits a timely watched open where every lower slot is either
  completed by the observation deadline or absent from the opening pre-state
  and therefore skipped by that same open.  This existential obligation is
  scoped to actual [MInputOpenSlot] events, matching the Conductor-to-Chorus
  boundary used by the liveness proof; it does not constrain every opened
  observation in the trace.  The ACS adapter variant
  [mcp_paper_orchestrator_liveness_from_acs_adapter_lower_resolved_at_open]
  composes that bridge with the existing timed-open adapter, so a wrapper proof
  can target the operational completion-or-skip condition directly.
  [mcp_paper_orchestrator_open_input_lower_resolved] is the invariant-shaped
  version for such a wrapper: every timely watched [MInputOpenSlot] event from
  an honest validator must either see each lower positive slot completed by the
  observation deadline or skip it at that open boundary.  The theorem
  [mcp_paper_orchestrator_liveness_from_acs_adapter_open_input_lower_resolved]
  combines that invariant with ACS-sourced recovery, avoiding a separate
  existential prefix-resolution premise at the call site.
  [mcp_paper_orchestrator_prior_lower_open_completed] is the sharper full-trace
  obligation behind that invariant: prior lower opens must complete, while
  non-prior lower opens are handled by the watched opening's skip side effect.
  [mcp_paper_orchestrator_prior_lower_open_completed_at_own_deadline] factors
  that obligation one step further so lower-slot progress can be proved at the
  lower slot's own deadline and then lifted by schedule monotonicity.
*)

(**
  ** Abstract modules and cryptographic boundaries

  The model intentionally leaves several paper modules abstract while exposing
  their required contracts:

  - certificate verification and aggregation hooks for fast commits, fast
    meta-blocks, fallback votes, and MVBA certificates;
  - DA recovery through [recover_proposals];
  - MVBA termination through the trace-level callback condition in
    [McpLivenessEnvironment]; and
  - signatures and Byzantine behavior through the key-parametric public model
    in [mcp_parametric_theorem_statements].

  The key-parametric theorem surface gives Byzantine handlers only Byzantine
  private keys and a polymorphic interface over private keys and signatures.
  [McpParametricAdversaryEnvironment] packages the relational parametricity and
  signature-soundness contracts needed to derive FastBlock vote provenance.
  The closed theorem adapters
  [mcp_parametric_safety_statement_holds],
  [mcp_parametric_liveness_statement_holds], and
  [mcp_parametric_correctness_statement_holds] prove the public safety and
  liveness statements for that key-parametric model.  The theorems
  [mcp_parametric_properties_from_executable_acs_replay_embedding] and
  [mcp_parametric_properties_from_executable_acs_replay_embedding_no_lower_open_before]
  compose this key-parametric liveness theorem with the executable ACS replay
  bridge, so the property-level replay theorem no longer needs to expose the
  monomorphic FastBlock causality premise; the latter theorem also uses the
  replay-local no-lower-open condition instead of raw prefix resolution.  The
  pure replay endpoint
  [mcp_parametric_properties_from_realizable_executable_acs_replay_watched_prefix_ordered]
  further packages that no-lower condition behind a concrete replay-order
  premise.
*)

(**
  ** Current proof boundary

  The current verified bundle covers MCP safety and finite-observation
  liveness for the executable Chorus model and the finite composed
  ACS/median-Conductor replay boundary under explicit module/network
  contracts.  For hiding, the deterministic protocol side is now captured by
  [cadence_share_reconstruction_threshold_fixes_protocol_path]: reconstructing
  from [2f+1] distinct shares implies either a certified MVBA decision or an
  honest fast-path blocking set that excludes fallback.  The cryptographic
  indistinguishability claim below that threshold remains the external TIBE
  contract; this development does not define a probabilistic game or prove
  computational secrecy.  Censorship resistance is also not yet claimed.  The
  development does not yet replace the finite replay/full-target bridge with a
  single coinductive infinite distributed wrapper that runs ACS, Conductor,
  Chorus, DA, and MVBA as one semantics.

  Counterexamples that were found while shaping the statements are recorded in
  [mcp_counterexample_audit].  That audit is part of the compiled Coq
  development so readers can check why the statement includes append-only log
  output, canonical slot schedules, timer-lag budgets, FastQC provenance,
  bounded sender queues, and MVBA input signature safety.
*)
