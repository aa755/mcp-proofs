(**
  * MCP/Cadence paper-to-Coq correspondence

  This guide maps the causal-share variant to the paper's algorithms. The
  source revision is recorded in the repository's provenance notes. This
  mapping has not undergone a full independent human review.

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
Require Import monad.proofs.consensus.mcp.mcp_cadence_share_exposure_proofs.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_interface.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_proofs.
Require Import monad.proofs.consensus.mcp.mcp_counterexample_audit.
Require Import monad.proofs.consensus.mcp.mcp_parametric_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_parametric_public_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_hiding_proofs.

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

  The composed proof now runs Conductor and Chorus in one executable timed
  node, [mcp_cadence_protocol]. Conductor outputs schedule local open-slot
  timers; completed Chorus slots update the Conductor state. The proof does
  not assume that a separate replay trace embeds into the distributed trace.

  [cadence_public_safety_target_holds] derives finalization agreement and log
  consistency from those handlers. [cadence_public_liveness_target_holds]
  derives the Conductor scheduling facts and projects selected slots to
  standalone Chorus executions using [mcp_cadence_chorus_projection_proofs].
  Its recovery proof obtains valid assigned chunks from actual first-round
  votes and fallback chunk forwarding, not from an MVBA availability premise.

  The records in [mcp_conductor_interface] remain internal interfaces for
  reusing standalone Chorus lemmas. They are not assumptions about Conductor
  in the public composed theorem.
*)

(**
  ** Abstract modules and cryptographic boundaries

  Older standalone Chorus interfaces parameterize certificate construction
  and recovery. The concrete composed instance in
  [mcp_cadence_decoded_proofs] instead uses the executable certificate builders,
  [fallback_decode], and [try_recover]. Recovery receives actual local chunks
  and indexed shares, and returns [None] while required material is absent.
  Its completeness and agreement laws are proved from the erasure-code,
  Merkle-binding, and threshold-key primitive contracts. Recovery success is
  not a public environment premise.

  ACS contracts restrict executions of the embedded local-snapshot algorithm,
  which does not itself ensure common-set agreement. MVBA decisions arrive as
  trusted local callbacks with unit tokens, not transferable certificates.
  Cryptographic operations, erasure coding, and their primitive correctness
  laws remain abstract.

  The key-parametric theorem surface gives Byzantine handlers only Byzantine
  private keys and a polymorphic interface over private keys and signatures.
  [McpParametricAdversaryEnvironment] packages the relational parametricity and
  signature-soundness contracts needed to derive FastBlock vote provenance.
  [mcp_parametric_safety_statement_holds] specializes standalone safety to
  that model. The concrete composed proof instead uses the signature-origin
  invariants in [mcp_cadence_concrete_safety_proofs], shared by its public
  safety and liveness theorems.
*)

(**
  ** Current proof boundary

  The current verified bundle covers MCP safety and finite-observation
  liveness for the executable Conductor/Chorus composition under module/network
  contracts. [cadence_threshold_prefix_fixes_entries] chooses one meta-block
  from a prefix containing [2f+1] distinct justified share releases and proves
  that its entries constrain every certified commit in every admissible
  continuation. [cadence_threshold_prefix_fixes_finalizations] lifts this to
  equality of the actual honest finalization outputs. Neither theorem assumes
  that a commit quorum or a finalization already exists in the prefix.

  [cadence_observer_share_has_release] now derives that release provenance
  from raw shares in every emitted packet and Byzantine memory, including
  malformed certificates and recovery bundles. The source Byzantine handlers
  abstract shares, private keys, and signatures; they can retain shares and
  obtain all colluding validators' own shares. Their compiler preserves the
  existing handler interface. Honest share preservation is proved from code,
  not assumed as a trace property.

  [cadence_before_fixation_share_bound] proves fewer than [2f+1] distinct
  canonical shares are derivable before fixation, even granting same-slot
  share reconstruction after a threshold. The explicit primitive binding
  assumption says a canonical share identifies its validator and encryption
  slot. [cadence_derived_threshold_fixes_finalizations] then connects the
  observed threshold to one fixed vector across all admissible continuations.
  These are symbolic share-exposure and fixation results, not a completed
  computational hiding proof: there is no probabilistic game or reduction
  connecting plaintext knowledge to the TIBE primitive's secrecy. That
  connection is not supplied merely by naming TIBE as an external library.
  Censorship resistance is also not yet claimed. The theorems quantify over
  finite observations of executable distributed traces. The ACS and MVBA
  response obligations can exclude finite prefixes that end before the
  corresponding deadlines. MVBA callbacks may also be required repeatedly.

  The causal-share variant also needs transferable recovery material.
  [cadence_public_valid_retained_certificate_carries_share_quorum] proves
  that the concrete certificates carry a quorum of slot-key shares, and
  [MMsgRecoveryBundle] transports the chunks used by a finalizer. The causal
  LaTeX draft now also retains indexed shares in commit certificates and
  broadcasts recovery material before abandoning the slot. This forwarding
  is necessary: Byzantine contributors may send their shares only to the first
  finalizer, so reliable honest packet delivery alone cannot supply another
  receiver with those shares.

  [try_recover_share_availability] proves that a successful local recovery
  used a quorum of distinct verified shares present in its inputs.
  [try_recover_plaintext] relates a positive result to the committed ciphertext
  and the primitive decryption, parsing, and payload-signature checks.
  [cadence_decoded_liveness_holds] derives recovery success from the received
  certificates and chunks; it does not assume that plaintext is available.

  Counterexamples that were found while shaping the statements are recorded in
  [mcp_counterexample_audit].  That audit is part of the compiled Coq
  development so readers can check why the statement includes append-only log
  output, canonical slot schedules, timer-lag budgets, FastQC provenance,
  bounded sender queues, and MVBA input signature safety.
*)
