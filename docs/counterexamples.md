# MCP Model Counterexamples And Proof Obligations

> **Historical notes on standalone Chorus.** The composed model now runs
> Conductor alongside Chorus. See the [current limitations](../README.md#known-limitations)
> for the assumptions on the embedded ACS and external MVBA.

This note records issues that the current Coq statements are meant to catch
rather than hide.

## Out-of-order slot finalization and log flushing

The model used to append a finalized proposal vector immediately whenever its
slot number was greater than the current last log slot.  That was unsafe for
the MCP log abstraction: if slot 10 finalized before slot 9 at one validator
and slot 9 finalized first at another, the two emitted logs could disagree at
their first entry.  It could also hide a liveness failure for slot 9, because a
later slot 9 vector could no longer be appended after slot 10.

The executable model now separates finalization from log emission:
`mls_finalized_vectors` buffers finalized vectors, `mls_completed_slots`
records slots that really completed, `mls_skipped_slots` records slots skipped
by opening a later slot, and `flush_completed_log` extends the emitted log only
across a contiguous resolved prefix.  A later slot may be finalized early, but
it is not externally logged until all earlier slots have been completed or
skipped.

The remaining proof obligation is on the Conductor interface: if earlier slots
are skipped rather than finalized, that skip must follow from the paper's
implicit-skip rule when a higher slot opens.  The executable model now updates
the local resolved frontier during `MInputOpenSlot`; the environment no
longer gets a direct completed-slot input that can advance the frontier by
fiat.  The liveness statement is intentionally phrased over `MOutputLog`, not
merely `MOutputFinalized`, so a missing frontier advance is still visible.

## Conductor is still an interface assumption

The protocol model has the Conductor-facing input `MInputOpenSlot`, but it
does not yet formalize the full Conductor window-agreement algorithm.  Slot
deadlines are carried by the opened slot record itself, matching the paper's
problem definition where the slot schedule is read-only.  The liveness
environment therefore assumes that watched slots are opened for honest
validators early enough.  This is an assumption about the unmodeled Conductor
component, not a Chorus progress fact.

The paper also uses Conductor integrity: correct validators do not open a slot
before its official start time `slot_deadline - Delta`.  Allowing early opens
would make the slot-consensus liveness statement too strong, because the
protocol could collect chunks and prepare votes before the time at which the
paper says the slot begins.  The liveness environment now separates the two
facts: watched slots are opened within a bounded serialization lag after their
start time, and honest openings of watched slots are not before their start
time.

For safety, Conductor assumptions are not only about timing.  If one honest
validator opens slot number `k` while another implicitly skips `k` and later
logs a higher slot, their logs can disagree at the same position.  The public
safety environment therefore includes the paper's open/skip agreement
consequence: honest openings are canonical schedule slots, and no honest
opening of slot number `k` can coexist with an honest skip of `k`.

## Slot records must come from one canonical schedule

The paper does not allow arbitrary slot records: for every positive slot
number there is exactly one slot, and deadlines are monotone in slot number.
Without a canonical schedule in the theorem statement, the executable model can
be tricked into mixing two distinct records with the same `slot_number` but
different deadlines or proposer sets.  This is especially dangerous because
the handler indexes local per-slot state by slot number, while certificates and
messages carry the full slot record.

The statement surface now has a `slot_at` schedule and requires accepted
fast/MVBA certificates, watched liveness slots, and emitted log slots to refer
to that schedule.  This is a paper-level environment condition, not a protocol
progress assumption.

The schedule environment also requires every scheduled slot proposer to be an
actual validator.  Without this, the Coq model would permit slots whose proposer
set contains arbitrary identities outside the validator set.  That is not a
paper slot, and it would also make finite-buffer accounting unsound: a slot
could contain more proposers than validators, so a fallback phase timer's
redissemination traffic would no longer be bounded by the validator-set size.

The executable handler must also avoid aliasing different slot records that
share a slot number.  Local logs and completion frontiers are ordered by slot
number, but the per-slot consensus instance is for a full slot record: number,
deadline, and proposer set.  If the handler indexed active participation by
number alone, a bogus early open for a fake slot with number `k` could unlock
message processing for the canonical slot `k`.  The protocol state and open-set
membership are now keyed by full slot identity; only the log frontier remains
number-based.

## Proposal-vector equality is extensional

The paper defines a proposal vector as a mapping from each slot proposer to a
proposal or `bottom`.  The Coq representation uses an association list, which
is convenient for executable handlers but would make list order observable if
we used raw record equality in log consistency.

That would be the wrong safety statement.  Two honest validators that recover
the same proposer-to-proposal mapping in different association-list orders have
the same paper proposal vector.  The core model therefore defines
`proposal_vectors_identical` extensionally and uses it inside `logs_consistent`.
The well-formedness predicate still rules out duplicate proposers and missing
entries, so the extensional comparison is the paper's mapping equality rather
than a permission to hide malformed vectors.

The same issue also applies to liveness log membership.  A statement that says
the exact Coq record `pv` must occur in the emitted log would be stronger than
the paper and would depend on association-list ordering choices inside DA
recovery.  `log_contains_vector` therefore uses `proposal_vectors_identical`
rather than raw record equality.  The liveness observation predicate still
requires the emitted log snapshot to satisfy `log_wf`; extensional membership
is not allowed to turn a malformed association-list artifact into progress.

## Consistency alone does not imply append-only logs

The paper's interface says every correct validator maintains an append-only
local log.  Cross-validator consistency does not enforce that by itself: a
validator could output `[V]` at time `t1` and later output `[]` at time `t2`.
Those two snapshots are still consistent under the paper's prefix-style
consistency definition because the empty log is consistent with every log, but
the validator clearly erased an already observed entry.

The public safety statement therefore includes `mcp_log_append_only_property`:
for one honest validator, every later observed log snapshot must extend every
earlier observed log snapshot.

The quantification has to be over the concrete output events, not merely over
"some log output by time `t`".  The by-time predicate is existential: at time
`t2`, it may still be witnessed by an old output from before `t1`.  A statement
of the form "if `log1` was output by `t1` and `log2` was output by `t2` with
`t1 <= t2`, then `log1` extends `log2`" is therefore too strong and points in
the wrong direction for old witnesses.  The corrected property compares the
timestamps of the two actual output events.

## Unit-step heartbeat timers are too weak for bounded liveness

An earlier executable model used one internal `MTimerHeartbeat now` pacemaker
per node: startup scheduled heartbeat 0, and heartbeat `now` scheduled
heartbeat `S now`.  The handler polled all open slots and pending proposals and
ran the paper's local actions when `now` reached the slot start, deadline,
fallback, or MVBA-proposal guard.

That design is too weak for a constant bounded-liveness statement.  If a
node's startup event occurs at global time 1000, startup still schedules
heartbeat 0.  Even with zero clock skew and zero timer lag, the timed semantics
serializes real events at strictly increasing timestamps, so reaching heartbeat
1000 requires roughly 1000 timer events.  A liveness statement that pays only a
constant pacemaker lag is therefore false for large slot deadlines.

The current generic timed-network interface lets input handlers schedule
timers, and the MCP model uses that directly: an honest `MInputOpenSlot s`
event schedules one-shot timers for slot start, deadline,
`deadline + phase_gap`, and `deadline + 2 * phase_gap`.  The generic timed
semantics must actually apply nonempty input timer commands; otherwise an
open-slot input could emit `MOutputOpened` while silently losing the scheduled
phase timers.  That would force liveness to assume timer scheduling as an
environment fact.  The semantics now permits the no-timer input step only when
`input_timer_commands` is empty, so MCP timer scheduling can be derived from
the honest open-slot handler rather than assumed.

The finite liveness deadline must still account for local timing uncertainty.
The generic timer model allows local clocks to be skewed and scheduled timers
to fire with bounded lag.  If the environment ignored those bounds, a trace
could satisfy timer fairness only vacuously: choose a large clock skew or timer
lag, stop the finite prefix before a scheduled phase timer is forced to fire,
and the statement would still demand log output by the paper-only Chorus
deadline.  The public liveness environment therefore exposes the clock-skew
and timer-lag bounds.  The observation deadline itself does not add a separate
timer-lag term; instead, the phase-gap assumptions require each configured
post-deadline gap to absorb the timer reaction budget.

Timer handlers must also receive the actual current local-clock reading, not
only the deadline carried by the timer payload.  A vote timer that fires late
may already be past the fallback or MVBA local-time guard from the paper.  If
the handler were run at the scheduled vote deadline, it could emit only the
vote and miss the already-due later phase transition; liveness would then
silently depend on exact timer delivery.  The generic timed semantics therefore
passes the owner's current local time to `handle_timer`, and the MCP timer
handler runs all slot phase guards against that value.

There is also an early-fire direction.  Timer deadlines in the generic timed
semantics are local-clock readings, not global physical times.  If the protocol
scheduled a vote timer at local deadline `slot_deadline s`, then a validator
whose local clock is fast by `epsilon` could fire the vote phase before the
global deadline.  Similarly, a fallback timer could fire before the first-round
votes are actually due to arrive; because these are one-shot timers, an early
fallback event that sees too few votes would not automatically retry.  The MCP
protocol therefore takes the public clock-skew bound as configuration and
schedules each local phase timer at `global_phase_time + clock_epsilon`.  The
liveness model defines this timer reaction budget as
`2 * clock_epsilon + timer_lag + 1`: one epsilon to avoid early global firing,
one epsilon for a slow local clock to catch up, plus the scheduler lag and the
strictly-increasing event-time convention.

That timer-reaction budget also has to be included between protocol phases.
The paper's pseudocode uses phase offsets `deadline`, `deadline + Delta`, and
`deadline + 2Delta`, which is reasonable under ideal local timers that run
exactly on time.  In the timed executable model, however, the vote timer may
fire late by the timer-reaction budget, and only then are first-round vote
packets sent.  If the fallback timer still fired at `deadline + Delta`, it
could run before those votes are delivered, see no quorum, and never retry.
The protocol model therefore has a public `phase_gap`; fallback and MVBA
timers use `deadline + phase_gap` and `deadline + 2 * phase_gap`, and the
liveness environment requires
`network_delta + timer_reaction_budget <= phase_gap`.

The Conductor open window must also fit inside that phase spacing.  The
executable model schedules all four one-shot timers when `MInputOpenSlot s` is
processed.  If the Conductor opened a watched slot only after `deadline +
phase_gap` or `deadline + 2 * phase_gap`, then the vote, fallback, and MVBA
timers would all already be overdue.  Timer fairness and deadline ordering
would still allow them to fire back-to-back, so the fallback handler could run
before first-round vote packets sent by the just-fired vote timer have crossed
the network.  The liveness environment therefore requires the bounded
Conductor-open lag plus timer-reaction budget to fit within one `phase_gap`.

## Proposal input must not bypass slot opening

The MCP problem statement says each proposer holds a single proposal for a
slot, and the framework invokes the slot-consensus `propose(P_s)` action only
after the Conductor opens slot `s`.  A too-permissive executable model can
accidentally be stronger than the paper: if it accepts arbitrary early
`MInputProposal` values and disseminates them before the slot is opened, then
late-opened slots may appear live even though the paper explicitly treats late
opening as too late for proposal inclusion.

The honest handler now records only proposals whose embedded proposer is the
local validator and whose proposer is designated for the slot.  It also keeps
at most one pending proposal per proposer/slot-number key and disseminates a
pending proposal only after the slot is locally opened and the start time has
arrived.  Dissemination is additionally gated by active participation, so a late
local proposal input for an already-resolved slot is dropped rather than being
broadcast from a stale `opened` entry.  This matches the framework boundary:
application proposal data may be known before opening, but the slot-consensus
proposal action is gated by Conductor opening and stops after completion or
implicit skip.

Proposal inputs also do not schedule slot-start timers.  The unique honest
source of the four phase timers is the `MInputOpenSlot` event.  Otherwise, a
proposal input delivered after the slot-start timer had already fired could
schedule a fresh timer at the old absolute deadline and later disseminate the
proposal as though it had been available at the paper's slot-start action.

## FastQC shape is not vote provenance

The current statement separates the structural shape of a FastQC from the
causal fact that the honest signed entries in that FastQC were actually sent by
the named honest validators.  This distinction is essential.

`mcp_fast_qc_for_entry` says that a FastQC contains a quorum of distinct
validator identities, all associated with the same entry.  It does not by
itself say that the signatures verify, or that an honest validator named in a
`SignedEntry` ever emitted a vote carrying that exact signed entry.  Therefore
the liveness proof cannot derive timing facts from `valid_fast_metablock` plus
FastQC shape alone: a raw Byzantine handler over a concrete `Sig` type could
send a `FastBlock` whose FastQC structurally names honest voters, even though
no corresponding honest vote event occurred.

The proof-level invariant `mcp_trace_sent_message_vote_provenance` is the right
causal statement: every honest signed entry carried by a sent vote/FastBlock/
fallback/commit message has a prior or same-time vote packet from that signer
carrying that entry.  It is not a progress assumption, but it also should not
be left as an unexplained environment premise.  For the final parametric
theorem it must be derived from:

- honest handlers, which create first-round signed entries only inside emitted
  `MMsgVote` packets;
- verifier soundness, which prevents a valid FastQC from treating a Byzantine
  signature as a signature by an honest voter on a different entry; and
- the key-parametric Byzantine model, which initially gives Byzantine handlers
  only Byzantine keys and observed signatures, while still allowing Byzantine
  validators to sign and equivocate with their own keys.

Without that derivation, the fast-path liveness argument would silently assume
the part of the proof that connects a FastQC's honest-voter quorum to actual
honest vote events.

## Mixed completion/unresolved liveness case

A late-stage liveness proof split must distinguish three cases for a watched
slot and an honest receiver:

1. the receiver has already completed the slot by the observation deadline;
2. no honest validator has completed it, so all honest fallback votes must be
   driven from the timer/message-delivery argument; or
3. some honest validator completed it, but the receiver has not yet logged it.

The current helper stack already handles the first case for the same receiver
and the second case for an all-honest-unresolved slot.  The third case is not
the same as either of those.  It must be handled by a commit-propagation
argument, or by refactoring the progress proof so that a completion broadcast
from the completed honest validator is delivered and logged by the receiver
within the same observation window.  Otherwise a proof that only assumes
"all honest unresolved" is too narrow to establish the public liveness
property for arbitrary initialized traces.

## Message-triggered phase guards must be rechecked

The paper phrases several Chorus transitions as "upon first time" a conjunction
of a time guard and a state guard holds.  Examples are entering fallback once
the local time is past `s.deadline + Delta` and enough proposal votes have been
received, and invoking MVBA once the local time is past
`s.deadline + 2Delta` and the relevant fast or fallback evidence is present.

A one-shot timer only observes the edge where the time guard becomes true.  If
the timer fires before the state guard is true, and a later message delivery
makes the state guard true, a handler that does not recheck due phase guards on
message delivery can miss the transition forever.  That is not the paper's
event-triggered algorithm.

The executable model therefore re-runs due slot-phase checks after recording
valid proposal votes and fallback votes, and after adopting a valid fast
meta-block.  The timers remain the mechanism that guarantees progress when no
message happens exactly at the phase boundary; message handlers cover the other
edge of the same paper guard.

## FastBlock validity must expose certificate causality

The paper's fast-path algorithm accepts a received
`<FastBlock, s, B>` as soon as `B` is a valid fast metablock and the receiver is
actively participating.  There is no additional local-time guard in the
receiver rule.  The executable Coq handler intentionally matches that rule:
`MMsgFastBlock s mb` is accepted when `valid_fast_metablock mb = true`,
`metablock_slot mb = s`, and the slot is active locally.

This means the liveness proof cannot justify FastBlock delivery to every
honest receiver merely from the sender being honest.  The timed network has no
minimum message delay, and inactive-slot messages are ignored by the handler.
If an honest sender can broadcast a valid FastBlock before the slot deadline,
another honest validator whose Conductor opening is serialized slightly later
can receive and drop that packet before it has opened the slot.  Later, that
receiver may reach the MVBA timer without the usable FastQC evidence that the
sender had already consumed its mutually exclusive second-phase vote for.

In the paper, the reason a valid fast metablock should not arise too early is
certificate causality: a FastQC contains `2f+1` first-round votes, and honest
first-round votes are created at the slot deadline (or when a validator enters
the slot later).  Thus every valid fast metablock contains vote evidence whose
honest signatures originate from deadline vote actions.  The current Coq
model keeps `valid_fast_metablock` abstract, so that causality is not available
from the verifier contract.  The existing liveness proof therefore gets stuck
exactly when trying to show that a sent `MMsgFastBlock` was sent at or after
`slot_deadline s`.

There are two honest ways to close this gap:

1. refine the fast-metablock verifier model so validity exposes the underlying
   FastQC vote quorum and prove, from signature authenticity and honest
   handlers, that any honest signed entry in that quorum was produced by a
   deadline vote event; or
2. strengthen the executable protocol with a real buffering rule for valid
   FastBlock messages that arrive before local slot opening.

The second option changes the paper algorithm.  The first option matches the
paper proof obligation: it is not a progress assumption that votes or
FastBlocks appear, but a soundness/provenance property of the abstract
certificate verifier.

### MVBA-decision inputs need the same provenance boundary

The parametric Byzantine-handler model only controls signatures that the
Byzantine code can manufacture from its state, received messages, or explicit
inputs.  That is not enough for a trace proof if the environment can inject an
arbitrary `MInputMvbaDecision s mb cert`: the `mb` payload can itself contain
FastQC evidence with signatures that never appeared in a network message.

Concrete counterexample shape: before any honest first-round vote for slot `s`,
the environment delivers a Byzantine node an `MInputMvbaDecision s mb cert`
where `valid_mvba_input mb = true` and `mb` contains a FastQC syntactically
naming honest voters.  The Byzantine input handler is allowed to replay data
from its input.  It can therefore send a `FastBlock` carrying the same `mb`.
Parametricity is not violated, because the Byzantine code did not create the
signatures; the external input supplied them.  But FastBlock causality is false
unless the MVBA/input layer is also required to provide signature safety for
those inputs.

The Coq predicates now separate these two obligations:

- `mcp_sent_fast_block_vote_provenance` covers FastBlock packets emitted by the
  execution;
- `mcp_trace_external_input_sigs_safe` covers externally injected inputs,
  especially `MInputMvbaDecision`, using the same signature-safety predicate
  consumed by the key-parametric Byzantine proof.

The remaining honest liveness proof should derive the first from verifier
soundness, honest vote handlers, Byzantine parametricity, and that external
input boundary.

### Local aggregation hooks must be signature-preserving

Byzantine-handler parametricity is not enough by itself to prove FastBlock
vote provenance, because honest handlers call abstract local aggregation hooks.
In particular, the honest fast-path handler may broadcast a `FastBlock` whose
payload is returned by:

```coq
try_fast_metablock : SlotT -> list VoteMessage -> option MetaBlock
```

This hook is currently a monomorphic section variable in the executable model.
It is not covered by the Byzantine-handler relational theorem.  Therefore a
Coq instantiation could choose a degenerate `try_fast_metablock` that ignores
the local vote list and returns `Some mb`, where `mb` contains a FastQC whose
signed entries name honest validators but whose signatures were never emitted
in an honest `MMsgVote`.  An honest validator would then broadcast that
`FastBlock`.  The Byzantine code has not forged anything in this
counterexample; the unconstrained local aggregation oracle fabricated the
evidence inside honest code.

This is not a protocol-progress issue.  It is an interface/soundness condition
for the abstract certificate-construction hooks.  To close the provenance
proof honestly, the model needs one of the following:

- make `try_fast_metablock` concrete enough that the returned meta-block is
  built only from the supplied vote messages, then prove the preservation
  lemma directly; or
- add a ParamCoq-style relational/preservation theorem for
  `try_fast_metablock`, saying that if the input votes contain only safe
  signatures then every signature in the returned meta-block is safe.

The same audit applies to any other abstract hook that can copy or construct
evidence-carrying payloads.  For current fast-path liveness, the immediate
blocking hook is `try_fast_metablock`, because it is the honest-code source of
sent `MMsgFastBlock` messages.

## Replay needs deduplication under bounded queues

The bounded-queue network model only promises delivery for packets that are
still retained by the sender's finite queue.  Without deduplication, a
Byzantine validator could replay a copied, valid message to an honest node and
use the honest handler itself as an amplifier:

- replaying a valid chunk addressed to the honest node could make it rebroadcast
  the same chunk every time;
- replaying votes could inflate local vote lists or repeatedly retrigger
  certificate construction;
- replaying commit certificates could make already-finalized honest nodes emit
  and broadcast the same commit result again.

The executable handler now filters exact duplicate chunks, one vote per
validator per slot, one commit vote per validator per slot, and one fallback
vote per validator per slot.  It also ignores repeated commit proofs once the
slot is locally finalized.  Normal chunk receipt follows the paper's DA path:
the first valid chunk assigned to an honest validator is rebroadcast once, but
later duplicate deliveries of the same chunk do not trigger another broadcast.
The fallback path still has the separate paper rule that re-disseminates
decoded positive fallback entries.  Chunks are also treated as ordinary slot
traffic: an honest node records and rebroadcasts them only while actively
participating in that slot.  Without that guard, an adversary could deliver a
valid chunk for a not-yet-open slot and affect the validator's later deadline
vote before the paper says the local slot-consensus instance has started.
These restrictions are needed before a later liveness proof can derive useful
bounded honest traffic from the protocol rather than assuming infinite network
buffers.

The fallback-entry guard must also count vote senders, not raw list cells.  The
paper's "2f+1 valid Vote messages" is a quorum over validator identities.  A
handler that checked only `length mss_votes` would be relying on a separate
deduplication invariant and could become unsound if local votes or future
message paths ever inserted a second list cell with the same voter.  The
executable fallback guard now counts the registered validators for which some
accepted first-round vote is present, so duplicate cells cannot by themselves
trigger the fallback path.

The liveness statement now also exposes the Conductor bounded-concurrency
parameter.  This is separate from deduplication: even with perfect duplicate
filtering, an honest fallback phase may re-disseminate evidence for locally
open slots.  If the Conductor could leave an unbounded number of slots open,
one honest timer event could emit an unbounded number of broadcasts, and any
finite per-sender queue could evict the packets needed for a watched slot.  The
paper's Conductor prevents this by
bounding the number of opened-but-not-completed slots.  The Coq statement records
that trace-level fact as `mcp_honest_active_slot_bound` and requires the
sender-fair queue capacity to exceed the resulting per-event send budget over a
`network_delta`-long delivery window.  It still does not assume that particular
packets are retained; the later proof must derive retention for the packets it
uses from bounded active slots, deduplication, and the handler definitions.

That derivation has a specific local-to-trace obligation.  Handler send bounds
are stated over the handler's current local state: a timer event can emit
traffic for every slot that is locally `active_participating`, and pending
proposal dissemination is bounded by the number of locally active slots.  The
environment bound, however, is trace-level: at any physical time, only
`active_slot_bound` slots may have been opened and not completed by that honest
validator.  A proof that skips the bridge between these two notions would be
too weak.  It must show that every slot locally active in an honest pre-state
has an earlier `MOutputOpened` event in the trace and no earlier
`MOutputCompleted` event for the same slot number.  Otherwise a buggy handler
could keep unbounded stale local slots without emitting matching trace
evidence, satisfy the trace-level Conductor assumption vacuously, and still
overflow any finite sender queue.

## Vote identity is the signed voter, not the packet source

Protocol messages may be forwarded.  A packet's immediate source is therefore
not the same thing as the validator whose signature is being verified.  The
paper's first-round votes, fast commit votes, and fallback votes all carry a
voter identity in the message payload, and the verifier must bind the signature
to that identity.  The executable handler now verifies proposal votes using
`vote_message_voter`, fast commit votes using `commit_vote_voter`, and fallback
votes using `fallback_vote_voter`; it does not use the network packet source as
the signing identity.

The same distinction matters for a validator's own deadline vote.  A local
"first time at the deadline" action should be guarded by local state saying
that the validator already executed that action, not by whether the local vote
set contains any message whose payload voter is `me`.  Otherwise a
Byzantine-delivered message that looks like a valid vote by `me` could suppress
the honest validator's actual deadline vote.  The executable slot state now has
`mss_own_vote_sent` for that local guard; received votes remain deduplicated by
their signed voter identity for the certificate-collection logic.

The local own vote also has to be able to complete the fast-path quorum.  A
validator's vote timer may fire after it has already received every other
honest validator's first-round vote.  In that trace, recording the local own
vote is the transition that makes the local vote set large enough for a
FastQC, but no fresh non-duplicate network vote remains to trigger the old
"try fast metablock after recording a received vote" path.  The handler now
rechecks fast-metablock formation on every valid vote delivery, including
duplicates and self-deliveries.  Deduplication still prevents the delivered
vote from being stored twice, and `mss_fast_block_sent` prevents repeated
valid replays from repeatedly broadcasting a fast block.

## MVBA is modeled as an external callback interface

The fallback path does not perform MVBA internally.  Honest validators emit
`MOutputMvbaPropose s mb` when the fallback evidence they have collected causes
them to propose a metablock to the black-box MVBA module.  The modeled module
returns a decision through `MInputMvbaDecision s mb cert`; the honest handler
accepts that callback only if the slot is active and the validator has already
invoked MVBA for that slot.  It then validates `cert`, finalizes the slot,
emits the usual log/finalization outputs, and rebroadcasts the transferable
commit certificate.  A validator that did not invoke MVBA can still learn the
same certified decision through the network-level `MMsgCommit` message.

The liveness statement therefore assumes a concrete trace-level MVBA callback
guarantee for watched slots: every honest MVBA proposal output receives a valid
decision input within the configured MVBA latency, provided the proposed
meta-block satisfies the MVBA external-validity predicate.  This matches the
paper's validated-MVBA interface: progress is promised for valid proposed
values, not for arbitrary records accidentally emitted by a buggy aggregation
hook.  The executable handler checks `valid_mvba_input` before proposing a
fallback metablock to MVBA or accepting an MVBA commit proof.

The finite liveness conclusion is bounded: for each watched slot it requires
the proposal vector to appear in the log by the slot start plus the serialized
Conductor-open lag, five configured post-deadline phase gaps, and the MVBA
latency.  The phase-gap assumption separately requires each phase to cover both
timer reaction lag and network delivery, which is why the observation horizon
no longer mentions the timer allowance as an extra addend.  This avoids a weak
finite-trace statement that merely says the vector appears at some unspecified
time if the trace happens to contain it.  The lower-slot
prefix-resolution assumption is tied to that same observation deadline;
resolving lower slots only by the end of a much longer finite trace would be
too late to justify the bounded log output.

The paper's `ell` parameter is the post-GST grace period before a slot's start
time is covered by the liveness theorem.  It is not itself the slot
deadline-to-finalization latency.  The Coq statement therefore does not require
`ell` to exceed the finite observation deadline above; `ell` selects eligible
slots, while the explicit deadline says when the finite trace must show their
log inclusion.

The same eligibility guard must apply to the environment fields that describe
Conductor openings, prefix resolution, finite trace length, and MVBA callbacks.
A finite watched set is just the finite slice of slots we inspect in Coq; it
may contain slots whose starts are still before `GST + ell`.  If the statement
forced those ineligible slots to open, resolve their lower prefixes, and receive
MVBA callbacks anyway, the environment would be stronger than the paper's
liveness claim.  The public liveness environment now guards those
progress-shaped obligations with the same `GST + ell <= slot_start s` condition
used by the conclusion.

The timed semantics serializes events: every real event has a timestamp
strictly greater than the previous network time.  Therefore a literal
trace-level assumption that every honest validator opens a watched slot at
exactly `slot_start` is impossible as soon as two honest validators must open
the same slot.  The liveness environment uses a bounded
`conductor_open_lag` window instead: openings are still forbidden before the
official start time, but they may be represented by nearby serialized events,
and the finite observation deadline pays for that lag.

## Chunk receipt is time-sensitive

The paper's voting algorithm records a positive entry for proposer `p` only
when the assigned chunk from `p` is validated before the slot deadline.  A
time-blind packet handler would be too strong: it could count a chunk delivered
after the paper deadline as a positive entry if the validator's delayed vote
timer had not fired yet.

The timed execution interface now passes the receiver's current local-clock
reading to packet handlers.  The MCP handler stores every valid chunk in
`mss_chunks`, so late chunks can still help DA/fallback recovery, but it stores
only chunks delivered before the local deadline in `mss_vote_chunks`.  Deadline
votes are built from `mss_vote_chunks`.  This matches the separation in the
paper between DA ingestion, which continues after the deadline, and the
deadline vote entry, which is fixed by what arrived in time.

The remaining timing proof obligation is to use the local-clock skew
assumptions correctly when relating "local time before the deadline" to global
delivery bounds.  The protocol surface no longer hides the issue by making all
active chunks vote-eligible.

There is also a boundary counterexample for future censorship/content
statements.  The paper's voting pseudocode uses the strict test "local time
`< s.deadline`".  If a proposer disseminates exactly at
`slot_start = s.deadline - Delta` and the post-GST network delivers exactly at
the `Delta` bound, then with an exact local clock the assigned chunk may arrive
at local time `s.deadline`, which is too late to become a positive entry.  This
does not refute the current liveness statement, which only asks that some
well-formed proposal vector for the slot appears in the log and may be an
all-bottom vector.  It would refute a naive censorship-resistance statement
that tries to prove inclusion of every honest timely proposal using the same
closed network-delay bound and no extra margin.  Such a statement will need
either an earlier dissemination/pre-deadline delivery margin, an explicit
strict-delivery assumption, or a protocol rule that treats boundary delivery as
deadline-eligible.

The lower-prefix resolution premise is the main place where the current finite
statement depends on the not-yet-modeled Conductor proof.  Without it, a
single watched slot can finalize internally but never appear in the external
log: the handler correctly buffers out-of-order finalizations until every lower
slot number is completed or implicitly skipped.  The premise is not a Chorus
progress assumption for the watched slot itself, but it is still a real proof
obligation.  A later full Cadence proof should replace it by a concrete
Conductor theorem showing that, for every post-recovery slot under
consideration, all lower slots have already been opened/completed or skipped by
the required deadline.

## Abstract certificates must be constrained

The protocol treats fast commit certificates and MVBA certificates abstractly.
If the verifier accepts two different entry lists for the same slot, safety is
false.  The public safety environment therefore exposes agreement assumptions
for those abstract verifiers.  These assumptions split into three cases:
fast-vs-fast agreement, MVBA-vs-MVBA agreement, and fast-vs-MVBA agreement.
The first is the paper's quorum-intersection argument for fast commit votes;
the second is the MVBA module's agreement property; the third is the
cross-path `pathVote` argument showing that a fast-commit quorum prevents a
conflicting fallback/MVBA certificate.  Later proofs should replace as much of
this as possible with concrete signature/quorum invariants and trace-level
vote provenance.

The executable handler also checks that a received or locally produced
metablock is for the message's slot before using it.  Without this check, a
Byzantine node could send a valid certificate for one slot inside a commit
message labelled with another slot, and the receiver would recover proposals
under the wrong slot label.

The executable handler now also models the paper's active-participation guard
for ordinary slot traffic: votes, fast blocks, fast commit votes, fallback
votes, and local vote/fallback/MVBA timers are ignored unless the slot has been
opened locally and has not already finalized.  Transferable commit proofs remain
accepted without this guard, matching the fast/fallback pseudocode.

## Abstract hook completeness is needed for liveness

Even with a perfect post-GST network, liveness can fail if the abstract crypto
and aggregation hooks are degenerate.  For example:

- if `valid_vote_message` rejects the vote record constructed by an honest
  handler, no honest node can collect a quorum of first-round votes;
- if `try_fast_commit_certificate` always returns `None`, a valid fast
  metablock can make honest validators cast fast-path commit votes but never
  produce the transferable fast commit certificate;
- if `try_fallback_metablock` always returns `None`, honest fallback votes can
  accumulate forever without any honest MVBA proposal output.

The public liveness environment therefore includes functional module contracts:
honest-generated vote records verify, honest validators alone can form a
quorum, and the aggregation hooks can extract a certificate or fallback
metablock from any local list containing a quorum of valid evidence.  These are
not trace-progress assumptions: they do not say the votes or certificates have
already appeared.  The protocol and network proof still have to derive those
lists from openings, timers, broadcasts, and bounded delivery.

The quorum predicates must count validator identities, not list cells.  A
too-weak statement that only requires `length quorum_votes >= quorum_size`
would treat repeated copies of one valid vote as a quorum and would force a
realistic aggregation hook to certify duplicates.  The statement surface
therefore requires each counted vote to come from a validator and requires
`NoDup` on the counted voter identities; stale or irrelevant extra votes may
still appear in the surrounding local list.

The executable handler mirrors the same boundary.  It does not trust the
network packet source as the signer, because protocol messages may be
forwarded, but it now requires the signer identity carried in first-round
votes, fast commit votes, and fallback votes to be a registered validator
before recording the vote.  Otherwise an abstract verifier that accidentally
accepted signatures for non-validator names could let a Byzantine node create
unbounded fake "voter" identities and could also trigger quorum-looking local
state that has no counterpart in the paper's validator-set quorums.

The local fast path also has to validate the fast metablock it constructs from
`try_fast_metablock`, not merely check that the metablock names the right slot.
Otherwise a bad abstract hook could return a slot-matching metablock that
`valid_fast_metablock` rejects.  The local validator would cast a fast commit
vote and set `pathVote = fast`, while peers would reject the broadcast
`FastBlock` and remain on the fallback path.  In the tight case where the
honest validators are exactly one quorum, removing that one validator from
fallback can prevent both a fallback quorum and a fast-commit quorum.  The
handler now uses the same `valid_fast_metablock` check before locally taking
the fast path that receivers use for incoming fastblock messages; invalid
abstract output falls through to fallback instead of consuming the second-phase
vote.

The same rule applies to fast commit certificates.  Even if
`try_fast_commit_certificate` returns `Some cert`, the local handler checks
`valid_fast_commit_certificate` before finalizing or broadcasting the
certificate, just as it does for a received `MMsgFastCommitQC`.

After separating MVBA external validity from MVBA certificate verification, the
liveness statement also needs the module consistency condition that every
`valid_fast_metablock` is a `valid_mvba_input`.  The MVBA timer considers the
all-FastQC branch before fallback aggregation.  If the fast verifier accepted a
metablock that MVBA external validity rejected, the handler would not safely
propose it and would not fall through to the fallback aggregation hook.  This is
not a trace-progress assumption; it is the paper's expectation that a fast
metablock is one kind of valid metablock for the validated MVBA module.

The liveness statement also needs agreement for `valid_fast_metablock` itself.
Receiving a valid `FastBlock` can make an honest validator cast its fast commit
vote and set `pathVote = fast`, which prevents a later fallback vote.  If the
abstract fast-block verifier accepted two different entry vectors for the same
slot, a Byzantine sender could deliver one valid fast block to part of the
honest validators and another valid fast block to the rest.  Honest fast
commit votes would be split across two entry lists, so no fast commit
certificate need form, and the same validators would be unable to contribute
fallback votes.  The paper rules this out because a valid fast meta-block is a
vector of FastQCs, and FastQCs for the same slot/proposer/root position are
unique by quorum intersection.  The Coq liveness environment now exposes that
as the abstract verifier contract: two valid fast meta-blocks for the same slot
have the same entries.

## Fallback evidence still has abstract validity

The Coq protocol now constructs one fallback evidence item per proposer when an
honest validator enters fallback: it reuses already-known stronger evidence
when available and otherwise casts a fallback signed entry.  This fixes the
obvious dead model where honest fallback votes could carry an empty evidence
list forever.

What remains abstract is the paper's evidence-validity logic:
`fallback_decoded_root` represents the DA-side check that there is enough
decoded evidence to cast a positive fallback entry; otherwise the honest
fallback entry is negative.  A fallback QC should aggregate enough fallback
signed entries, and an equivocation certificate should bind two distinct
proposer-signed roots.  The current model delegates those checks to
`valid_fallback_vote`, `try_fallback_metablock`, and
`valid_mvba_input`/`valid_mvba_certificate`.  A later proof must either refine
these modules or state their agreement/validity contracts precisely.

## DA recovery is abstract

`recover_proposals` is a pure function, so it is deterministic in Coq, but the
model still assumes that recovering from entries for slot `s` returns a proposal
vector whose `pv_slot` is `s` and whose non-empty entries are well-formed
proposals for that slot.  Stronger DA assumptions will be needed for proposal
inclusion/censorship resistance, which is outside the current safety/liveness
milestone.

The fallback algorithm has one concrete DA-related network action that is not
safe to hide: when a validator casts a positive fallback signed entry after
decoding a root, the paper re-encodes that proposal and sends each validator its
assigned chunk.  The executable model now emits those `MMsgChunk` packets from
the fallback phase transition through the abstract
`fallback_reencoded_chunk` and `fallback_reencoded_merkle_proof` hooks.  This
matters for bounded-buffer liveness because the fallback path can add one
validator-wide chunk dissemination per positive fallback entry; the public
sender-packet budget accounts for that traffic.

What remains abstract is the blocking behavior of `recover_proposals` itself.
The Coq handler treats recovery as a total pure call once a commit certificate is
accepted.  A future DA refinement should replace the current slot/well-formedness
assumptions with an interface theorem saying that the modeled chunk/share flow
makes each committed positive root either recover to the proposer’s payload or
settle invalid by the finalization deadline.

This well-formedness condition is needed in liveness too, not only in safety.
The paper's liveness definition says that a proposal vector for the slot
appears in every correct local log.  In Coq, `ProposalVector` is a record type
whose fields can be populated with malformed association lists unless we assume
or prove `proposal_vector_wf`.  A degenerate `recover_proposals` could otherwise
return a record with the right `pv_slot` but missing proposers, duplicate
proposers, or proposals for the wrong slot/proposer; a bare "slot field equals
`s`" liveness statement would incorrectly accept that as progress.

## Evidence harvesting must be monotone

The paper's fast/fallback state has a per-proposer `Ev` variable that evolves
monotonically from no evidence toward stronger evidence: fallback signed entry,
FallbackQC, EquivCert, and FastQC.  A received fallback vote is not supposed to
blindly replace `Ev` with every evidence item it carries.  The message is
recorded in the fallback-message set `M_i`; only stronger carried evidence is
harvested into `Ev`.

The executable model used to prepend all evidence carried by a received
fallback vote to `mss_evidence`.  Since `lookup_evidence` uses the first matching
item, a single fallback-signed entry from a Byzantine vote could shadow locally
known stronger evidence just before an honest validator casts its own fallback
vote.  That was not faithful to the paper and was also bad for later liveness
proofs, because the honest handler could broadcast weaker evidence than its
local state actually knew.

The handler now merges evidence by rank and ignores single fallback-signed
entries when harvesting from received fallback votes.  Single fallback-signed
entries from other validators are still stored in `M_i` through the recorded
fallback vote; they are just not treated as the node's current per-proposer
`Ev` unless a later aggregation step turns them into stronger evidence.  By
contrast, when an honest validator enters fallback, it stores the evidence set
it just placed in its own fallback vote into local `Ev`, matching the paper's
assignment to `Ev(pid)` during fallback-vote construction.

FastBlock processing also stores the FastQC evidence it carries, not just the
fast commit vote.  This matters after a validator has already entered fallback:
the paper can still use all-FastQC evidence at the MVBA phase, whereas the old
model forgot that evidence.  The MVBA timer now first checks whether local
`Ev` contains FastQC evidence for every proposer and proposes that fast
metablock to MVBA before falling back to the fallback-vote aggregation hook.

The all-FastQC transition is also a local "first time" action in the paper.
When it first holds, the validator broadcasts the FastBlock, casts a fast
commit vote if `pathVote = none`, and speculatively commits the recovered
proposal vector.  The executable model tracks this with `mss_fast_block_sent`.
Without that flag, every later accepted vote for the slot could retrigger a
FastBlock broadcast, and receiving a copied FastBlock could emit repeated
speculative outputs.  The current helper still lets a received FastBlock cause
the first local all-FastQC transition after it harvests evidence, but that
transition runs at most once per slot.

A validator that locally aggregates a fast commit certificate also already
holds a transferable commitment proof.  It should therefore finalize locally
when the certificate is formed, not wait until the network later delivers the
same certificate back through `MMsgFastCommitQC`.  Relying on self-delivery
would make fast-path liveness depend on an avoidable network echo.  The commit
vote handler now records the newly received commit vote, forms the fast commit
certificate, emits the finalization/log outputs, marks the slot finalized, and
broadcasts the certificate for peers.

## Implicit skips are not completions

The Cadence framework has no explicit skip output.  A validator implicitly
skips lower-numbered slots when it opens a higher slot without having opened
those lower slots; for a skipped slot, no slot-consensus instance is spawned and
no proposal vector is produced.

The executable model used to represent implicit skips by inserting the skipped
slot number into the same local `mls_completed_slots` list used for real
finalizations.  That conflates two different facts.  A completed slot has a
finalized proposal vector that may be appended to the log once the prefix is
resolved.  A skipped slot only advances the log frontier; it must not later
contribute a proposal vector.

There is a concrete counterexample to the conflated model.  Suppose a validator
opens slot `s2` without opening lower slot `s1`; the handler marks `s1` as
"completed" only to advance the prefix.  Later a Byzantine node delivers an
abstractly valid transferable commit proof for `s1`.  Since fast and fallback
commit proofs deliberately have no active-participation precondition in the
paper, the old handler accepted the proof and could append a vector for `s1` to
the log if no higher vector had yet advanced the log.  That violates the
framework interpretation of an implicit skip: a skipped slot contributes no
vector.

The model now keeps `mls_completed_slots` and `mls_skipped_slots` separate.
Both kinds of slot number can advance the local log frontier, but only real
completions can append a proposal vector.  Transferable commit proofs for a
locally skipped slot are ignored.  The trace predicate
`mcp_slot_skipped_by_time` also excludes slot numbers that had already completed
before the higher-slot open; such slots are resolved by completion, not by skip.

## Resolved slots must not be opened later

After the completion/skip split, there was still a smaller boundary bug.  If a
slot number had already been completed by a transferable commit proof, or had
already been implicitly skipped by opening a higher slot, a later
`MInputOpenSlot` for that same slot still emitted `MOutputOpened`, added the
slot to `mls_open_slots`, and scheduled the slot timers.  Active participation
guards prevented ordinary votes, but the external trace still claimed a fresh
slot-consensus instance had opened after the slot was already resolved.

That is not the framework behavior.  A completed slot has already produced its
proposal vector, and a skipped slot spawns no slot-consensus instance and
produces no proposal vector.  Late open inputs for either kind of resolved slot
are now no-ops, and they schedule no timers.  Proposal inputs for resolved
slots are also ignored, and pending proposals for a slot are discarded once the
slot becomes resolved.

## External MVBA inputs must be signature-safe, not only vote-causal

The liveness environment used to expose only
`mcp_trace_external_input_vote_provenance`: if the environment injects an
accepted MVBA decision value carrying honest first-round vote signatures, those
vote signatures must already have appeared in votes by their signers.  That was
the right causality condition for honest vote evidence, but it was not by
itself the same as the `InputSigsSafe` precondition used by the
key-parametric Byzantine-handler proof.

The distinction matters because Byzantine handlers are intentionally allowed to
copy any abstract `Sig` value they have received.  Parametricity prevents them
from manufacturing fresh signatures or honest private keys, but it does not
prevent replaying a signature value from one message field into another message
field.  If an external `MInputMvbaDecision` contains an honest fallback,
equivocation, proposal-root, or fallback-certificate signature, plain vote
provenance says nothing about that signature.  A Byzantine handler that receives
the input can later place the same raw signature value in a FastQC-style signed
entry field.  Unless verifier/domain soundness proves that such a replay cannot
validate as an honest first-round vote signature, the sent FastBlock provenance
bridge cannot be derived.

This is not a network-progress assumption and it is not solved by synchrony.
It is a module-boundary/authentication condition for the unmodeled MVBA and
signature-verifier layer.  The public liveness environment now uses the first
of the two honest interfaces: external inputs must be `InputSigsSafe` for the
same signature-safety predicate used by the parametric Byzantine proof.  A
future concrete verifier proof could instead derive that fact from the shape of
valid MVBA inputs plus domain separation between first-round vote signatures
and fallback/proposal/commit signatures.

Without one of those interfaces, an execution can satisfy external
vote-provenance for all honest FastQC votes while still giving Byzantine nodes
an unrelated honest signature value that the current abstract model cannot rule
out as a future FastQC signature.
