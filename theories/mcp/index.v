(**
  * MCP/Cadence: UNREVIEWED RESEARCH PROTOTYPE

  Codex wrote these proofs under human direction. The model, hypotheses and
  correspondence with the paper have not had a full independent human review.
  Do not rely on this work for deployment or security decisions. Rocq checks
  implications; the hypotheses can rule out important executions.

  ** Read these limitations first

  - The embedded ACS decides from a local snapshot. Two honest validators
    can see different quorums. The
    {{monad.proofs.consensus.mcp.mcp_cadence_theorem_statements.html#CadenceSafetyPrimitiveEnvironment}safety premises}
    assume common-set agreement. The code does not ensure it.
  - The {{monad.proofs.consensus.mcp.mcp_cadence_theorem_statements.html#CadenceLivenessPrimitiveEnvironment}liveness premises}
    include ACS progress and external MVBA callbacks. The MVBA contract
    can require a repeat callback after a decision. Both modules' response
    obligations can extend beyond the trace. Feasibility remains open.
  - This variant releases shares in commit votes. Its
    {{monad.proofs.consensus.mcp.mcp_cadence_share_exposure_proofs.html#cadence_derived_threshold_fixes_finalizations}symbolic fixation theorem}
    constrains future finalizations once enough shares are available.
    It establishes neither computational secrecy nor censorship resistance.

  ** Where to start

  Read the concrete {{monad.proofs.consensus.mcp.mcp_cadence_decoded_proofs.html#cadence_decoded_safety_holds}safety}
  and {{monad.proofs.consensus.mcp.mcp_cadence_decoded_proofs.html#cadence_decoded_liveness_holds}finite-observation liveness}
  theorems first. Safety has no clock bound. Liveness for eligible watched
  slots requires bounded clock skew, timer lag, sufficient phase spacing and
  reliable delivery of honest traffic, including outstanding pre-GST packets.
  Neither theorem verifies a deployed implementation.

  - [monad.proofs.consensus.mcp.index] is this page: the MCP-specific reading
    guide and Coqdoc landing page.

  - [monad.proofs.consensus.mcp.all] is the aggregate import for clients that
    want the whole MCP development in scope.

  ** Core Problem Objects

  - [monad.proofs.consensus.mcp.core] defines the paper-level data model:
    slots, proposals, proposal vectors, observable logs, well-formed logs, and
    prefix consistency.

  - [monad.proofs.consensus.mcp.core_proofs] proves reusable algebraic facts
    about that model, such as proposal-vector extensionality, well-formed log
    prefixes, and append-only log extension.

  ** Chorus Executable Protocol

  - [monad.proofs.consensus.mcp.mcp_protocol] is the executable functional
    model of Chorus, the MCP slot protocol.  It defines messages, inputs,
    timers, local state, honest and Byzantine node wrappers, proposal
    dissemination, deadline voting, fast-path commits, fallback/MVBA handling,
    and externally visible log/finalization outputs.

  - [monad.proofs.consensus.mcp.mcp_protocol_proofs] proves local facts about
    those pure handlers.  The main early safety ingredient is that flushing
    completed vectors extends the observable log rather than rewriting an old
    prefix.

  - [monad.proofs.consensus.mcp.mcp_fallback_construction_proofs] proves that
    the executable fallback path constructs its certificate and MVBA evidence
    from concretely verified fallback votes.  These are protocol facts derived
    from the construction, not environment progress assumptions.

  - [monad.proofs.consensus.mcp.mcp_pending_proofs] proves the pending-proposal
    list invariant used by liveness queue accounting: honest pending proposals
    are deduplicated by [(slot, proposer)], so slot-start dissemination has a
    finite per-event send bound.

  - [monad.proofs.consensus.mcp.mcp_timer_invariant_proofs] proves from the
    executable honest handlers that queued Chorus timers do not precede their
    protocol deadlines.  This discharges the protocol-specific half of the
    timer-not-early obligation; the generic timed semantics supplies the fact
    that a queued timer cannot fire before its stored local deadline.

  - [monad.proofs.consensus.mcp.mcp_safety_proofs] lifts local append-only
    handler facts through the timed-network wrapper one step at a time, then to
    timed traces.

  ** Public Chorus Statements And Proofs

  - [monad.proofs.consensus.mcp.mcp_theorem_statements] states the public MCP
    safety and finite-observation liveness properties over the executable timed
    model.  It also documents the environment boundaries: signature soundness,
    DA/MVBA module contracts, Conductor/log-layer obligations, bounded local
    timers, and post-GST delivery for retained honest traffic.

  - [monad.proofs.consensus.mcp.mcp_public_safety_proofs] packages the
    low-level trace-safety facts using the public statement vocabulary.

  - [monad.proofs.consensus.mcp.mcp_liveness_proofs] proves the finite
    observation liveness theorem from timed execution invariants and the public
    liveness environment.  The proof derives phase-timer scheduling, proposal
    dissemination, vote/commit message production, MVBA handoff, and log
    observation facts from the executable handlers rather than assuming those
    progress events directly.

  ** Conductor Models

  - [monad.proofs.consensus.mcp.mcp_conductor_protocol] models the older
    deadline-agreement Conductor loop from the paper sources as pure local
    state transitions.  Deadline agreement itself remains an external module.

  - [monad.proofs.consensus.mcp.mcp_conductor_protocol_proofs] proves local
    structural facts about that deadline-agreement Conductor model: which
    slots are opened, how decisions move the current window, and how
    completion callbacks are recorded.

  - [monad.proofs.consensus.mcp.mcp_conductor_theorem_statements] gives the
    deadline-agreement Conductor model an explicit trace vocabulary and states
    its local safety/liveness obligations.

  - [monad.proofs.consensus.mcp.mcp_conductor_theorem_proofs] proves those
    local deadline-agreement Conductor obligations over the pure model.

  - [monad.proofs.consensus.mcp.mcp_conductor_acs_protocol] models the active
    ACS/median Conductor algorithm from the appendix currently included by the
    LaTeX paper.  It tracks scheduled windows, readiness over completed
    prefixes, ACS proposals, median slot extraction, and schedule-open outputs.

  - [monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements] states
    the local safety/liveness obligations for the active ACS/median Conductor
    model.

  - [monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_proofs] proves the
    local ACS/median Conductor liveness surface, including the reordered case
    where an ACS decision is buffered before the Conductor later becomes ready.

  - [monad.proofs.consensus.mcp.mcp_conductor_periodic_config] instantiates
    Conductor with the paper's fixed-period public slot schedule.  It also
    proves that the executable arithmetic search returns the least slot whose
    start time has not passed, so that search property need not be assumed by
    the composed theorem.

  - [monad.proofs.consensus.mcp.mcp_conductor_interface] isolates the
    Conductor/log-layer records consumed by Chorus safety and liveness.  These
    records are the low-level Chorus-facing boundary.  The composed Cadence
    theorem below discharges them from the executable product handlers and
    their timed execution.

  - [monad.proofs.consensus.mcp.mcp_cadence_protocol] is the first executable
    product model of Cadence as one timed node.  Its local state pairs the
    Chorus/MCP state with the ACS/median Conductor state and an executable ACS
    component.  Its handlers route Chorus completions into Conductor,
    Conductor ACS proposals into ACS, ACS decisions back into Conductor, and
    Conductor open requests into local timers that open Chorus slots.

  - [monad.proofs.consensus.mcp.mcp_cadence_chorus_projection] constructs the
    standalone Chorus instance used to project one Cadence slot.  Honest nodes
    retain the original Chorus handlers, while Byzantine nodes replay only
    watched-slot traffic that the source Cadence execution actually emitted.

  - [monad.proofs.consensus.mcp.mcp_cadence_chorus_projection_proofs] proves
    that this per-slot projection preserves the watched honest Chorus state and
    the timed execution facts needed to reuse standalone Chorus liveness.

  - [monad.proofs.consensus.mcp.mcp_cadence_protocol_proofs] proves local
    routing facts about the executable product model: Conductor open requests
    schedule open-slot timers, Conductor ACS proposals schedule ACS decision
    timers, Chorus outputs remain visible as Cadence outputs, and open-slot
    timers invoke the Chorus open-slot handler.

  - [monad.proofs.consensus.mcp.mcp_cadence_acs_proofs] proves first local
    facts about the executable ACS component: fresh proposals broadcast init
    and echo messages, ACS decision outputs expose the locally delivered set,
    and Cadence ACS-decision timers surface those decisions as Cadence outputs.

  - [monad.proofs.consensus.mcp.mcp_cadence_trace_observations] defines the
    trace vocabulary for the executable product protocol.  In this vocabulary,
    a slot open is observed as [COutputChorus (MOutputOpened s)] in a real
    [CadenceEvent], usually caused by a [CTimerOpenSlot] timer, rather than as
    a replayed standalone MCP input.

  - [monad.proofs.consensus.mcp.mcp_cadence_safety_proofs] starts the direct
    safety proof path for executable Cadence by proving that every honest
    Cadence handler preserves append-only growth of the embedded Chorus log.

  - [monad.proofs.consensus.mcp.mcp_cadence_theorem_statements] states the
    executable-Cadence safety and liveness targets over real [CadenceEvent]
    traces.  Its liveness environment uses generic timed-network packet and
    timer assumptions plus the concrete Conductor/ACS schedule, and avoids
    replay assumptions that ACS decisions or MCP open-slot inputs are simply
    supplied by the environment.

  - [monad.proofs.consensus.mcp.mcp_cadence_concrete_safety_proofs] proves
    [cadence_public_safety_target_holds] directly over initialized executions
    of the executable Cadence product.  It derives Chorus finalization
    agreement, log well-formedness, append-only growth, and cross-validator log
    consistency from the handlers.  The public assumptions are limited to the
    static validator/schedule configuration and the stated cryptography, data
    availability, ACS, and MVBA interfaces.  It also proves
    [cadence_initialized_honest_fast_share_release_causal] and
    [cadence_initialized_honest_fallback_share_release_causal]: each honest
    decryption share is carried by a commit vote caused by a complete valid
    fast meta-block or a certified MVBA decision, respectively.  The threshold
    theorem [cadence_share_reconstruction_threshold_fixes_protocol_path] then
    proves that [2f+1] distinct available shares imply either a certified MVBA
    decision already exists or at least [f+1] honest fast-share owners exclude
    every safe fallback-path quorum.  These causal results use no clock or
    network assumptions.

  - [monad.proofs.consensus.mcp.mcp_cadence_hiding_proofs] proves
    [cadence_threshold_prefix_fixes_entries] and
    [cadence_threshold_prefix_fixes_finalizations]. A single meta-block,
    already observed in a threshold prefix, fixes certified entries and honest
    finalization outputs across EVERY admissible continuation of that prefix.
    This strengthens path exclusion to a fixed proposal vector; the witness
    does not depend on which continuation is chosen.
    This helper counts justified protocol-origin share releases. The following
    files derive that provenance from the adversary's actual share exposure.

  - [monad.proofs.consensus.mcp.mcp_share_support] proves that honest handlers
    only copy existing share fields or release their own shares in commit
    votes. It inspects certificates, recovery bundles, and buffered messages,
    including fields that the verifier would reject. Its generic
    [timed_execution_support] lifts handler preservation to timed executions.

  - [monad.proofs.consensus.mcp.mcp_cadence_share_parametricity] gives Byzantine
    code opaque shares as well as opaque signing keys and signatures. The code
    can retain received shares and obtain every colluding validator's own
    slot shares. [cadence_compile_share_handlers] embeds its persistent share
    memory in the existing node interface without exposing the memory codec
    to that code. Relational parametricity yields share preservation and the
    signature-parametricity contract used by the existing safety proofs.

  - [monad.proofs.consensus.mcp.mcp_cadence_share_exposure_proofs] proves
    [cadence_before_fixation_share_bound]: before one entry vector constrains
    all admissible continuations, the adversary has fewer than [2f+1] distinct canonical slot
    shares. The observer sees every sent packet, including packets never
    delivered, Byzantine memory, and all colluding validators' own shares.
    Its deductions may reconstruct further same-slot shares after a threshold.
    [cadence_derived_threshold_fixes_finalizations] proves one vector constrains
    every admissible continuation once that threshold is available. These
    results use explicit primitive share binding and source-code parametricity,
    not an assumed protocol no-leak invariant; no clock or delivery bound is
    needed. A probabilistic reduction from plaintext knowledge to share
    exposure remains outside these deterministic theorems.

  - [monad.proofs.consensus.mcp.mcp_cadence_public_liveness_proofs] proves
    [cadence_public_liveness_target_holds] and the combined
    [cadence_public_correctness_target_holds].  The proof derives open-slot
    timer scheduling from actual Conductor outputs, converts the generic
    bounded-skew timer contract into global firing bounds, derives Conductor
    recovery under the ACS contracts, and projects each selected
    slot to the established one-shot Chorus liveness theorem.  It then connects
    completed slot prefixes to visible logs and their causal finalization
    outputs.

  ** Adversary And Public Key-Parametric Statements

  - [monad.proofs.consensus.mcp.mcp_parametricity] defines the ParamCoq-style
    relational parametricity interface for Byzantine handlers.  Its purpose is
    to model Byzantine code that can use Byzantine keys and replay learned
    signatures, but cannot manufacture signatures from honest private keys it
    never received.

  - [monad.proofs.consensus.mcp.mcp_parametric_theorem_statements] instantiates
    the public MCP statement surface with the key-parametric Byzantine handler
    model and concrete validator private-key registry.

  - [monad.proofs.consensus.mcp.mcp_parametric_public_safety_proofs] specializes
    the standalone safety theorem to the key-parametric model.  The composed
    correctness theorem is in [mcp_cadence_public_liveness_proofs].

  ** Audit And Paper Map

  - [monad.proofs.consensus.mcp.mcp_counterexample_audit] records the main
    counterexamples and edge cases that shaped the statement surface: log
    finalization versus contiguous log output, Conductor boundaries, canonical
    slots, FastQC provenance, timer ordering, and bounded queues.

  - [monad.proofs.consensus.mcp.mcp_paper_correspondence] maps the paper's
    algorithms to the corresponding definitions and theorems in this variant.

  ** Main Names

  The concrete recovery instance is proved by [cadence_decoded_safety_holds]
  and [cadence_decoded_liveness_holds]. These instantiate both
  [fallback_decode] and [try_recover]; no recovery-success assumption is left
  to the environment. [try_recover_share_availability] proves that successful
  recovery uses a quorum of distinct verified shares actually supplied to it.

  For composed Cadence, start with [cadence_public_safety_target],
  [cadence_public_liveness_target], and [cadence_public_correctness_target].
  Their proofs are [cadence_public_safety_target_holds],
  [cadence_public_liveness_target_holds], and
  [cadence_public_correctness_target_holds].  The standalone Chorus interface
  remains in [mcp_safety_statement] and [mcp_liveness_statement]; the composed
  proof derives the required protocol facts rather than assuming a replay
  embedding or recovery availability.

  For executable behavior, start with [McpMessage], [McpInput], [McpTimer],
  [McpLocalState], [mcp_net_handler], [mcp_input_handler],
  [mcp_input_timer_commands], [mcp_timer_handler], and [mcp_execution].

  For the timed network layer used by MCP, see
  [monad.proofs.consensus.verditimed.timed_nw_semantics], especially
  [timed_step], [initialized_timed_execution], and the retained-packet
  delivery predicates used by [McpLivenessEnvironment].
*)

Set Default Goal Selector "!".

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.core_proofs.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_fallback_construction_proofs.
Require Import monad.proofs.consensus.mcp.mcp_pending_proofs.
Require Import monad.proofs.consensus.mcp.mcp_timer_invariant_proofs.
Require Import monad.proofs.consensus.mcp.mcp_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_theorem_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_periodic_config.
Require Import monad.proofs.consensus.mcp.mcp_conductor_interface.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_chorus_projection.
Require Import monad.proofs.consensus.mcp.mcp_cadence_chorus_projection_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_acs_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_trace_observations.
Require Import monad.proofs.consensus.mcp.mcp_cadence_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_cadence_concrete_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_hiding_proofs.
Require Import monad.proofs.consensus.mcp.mcp_share_support.
Require Import monad.proofs.consensus.mcp.mcp_cadence_share_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_cadence_share_exposure_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_public_liveness_proofs.

(** The executable decoder instance is the current concrete safety/liveness
    entry point. [cadence_decoded_safety_holds] and
    [cadence_decoded_liveness_holds] discharge the older proof adapters'
    decoder-source and decoder-authenticity obligations using
    [fallback_decode], and recovery completeness and agreement using
    [try_recover] and the primitive reconstruction laws. MVBA uses a local
    callback with a unit token, not a
    transferable certificate. These theorems use the same timed execution and
    finalization/log conclusions as the existing composition proof. *)
Require Import monad.proofs.consensus.mcp.mcp_fallback_decode.
(** [try_recover] reconstructs proposals from actual local chunks and indexed
    shares. Its readiness and output-validation lemmas are proved directly
    from the recovery code, independently of consensus progress. *)
Require Import monad.proofs.consensus.mcp.mcp_recovery.
Require Import monad.proofs.consensus.mcp.mcp_cadence_decoded_proofs.
Require Import monad.proofs.consensus.mcp.mcp_counterexample_audit.
Require Import monad.proofs.consensus.mcp.mcp_paper_correspondence.
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_parametric_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_public_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_parametric_public_safety_proofs.
