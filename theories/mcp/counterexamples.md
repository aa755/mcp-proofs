# MCP Model Counterexamples And Proof Obligations

This note records issues that the current Coq statements are meant to catch
rather than hide.

## Out-of-order log append can violate liveness

The current protocol model emits `MOutputLog` by calling
`append_vector_to_log`, which appends a proposal vector only when its slot
number is greater than the current last log slot.

That is safe for increasing logs, but it can skip a live slot permanently.  For
example, if slot 10 finalizes and is appended before slot 9 finalizes, then a
later proposal vector for slot 9 is not appended because `last_log_slot_number`
is already 10.  The paper permits skipped pre-GST slots, but its liveness
definition says sufficiently post-grace slots must appear in every correct
validator's local log.  Therefore the liveness statement is phrased over
`MOutputLog`, not merely `MOutputFinalized`, so this bug is visible.

A later protocol fix should either buffer finalized vectors until they can be
emitted in log order, or formalize a Conductor/log rule that prevents
post-grace slots from being completed out of the order needed by the external
log.

## Conductor is still an interface assumption

The protocol model has Conductor-facing inputs such as `MInputOpenSlot`,
`MInputSlotCompleted`, and `MInputDeadlineDecided`, but it does not yet
formalize the full Conductor window-agreement algorithm.  The liveness
environment therefore assumes that watched slots are opened for honest
validators early enough.  This is an assumption about the unmodeled Conductor
component, not a Chorus progress fact.

## Heartbeat timers are an idealized pacemaker

To avoid changing the generic timed-network interface, the MCP model currently
uses an internal `MTimerHeartbeat now` pacemaker: startup schedules heartbeat 0,
and each heartbeat schedules the next one.  Liveness will require a timer
fairness assumption strong enough to keep this heartbeat chain running.  If
heartbeats stop, proposals, votes, fallback votes, and MVBA proposals can stop
even in a synchronous network.

## Abstract certificates must be constrained

The protocol treats fast commit certificates and MVBA certificates abstractly.
If the verifier accepts two different entry lists for the same slot, safety is
false.  The public safety environment therefore exposes agreement assumptions
for those abstract verifiers.  Later proofs should replace as much of this as
possible with concrete signature/quorum invariants.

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
`valid_mvba_certificate`.  A later proof must either refine these modules or
state their agreement/validity contracts precisely.

## DA recovery is abstract

`recover_proposals` is a pure function, so it is deterministic in Coq, but the
model still assumes that recovering from entries for slot `s` returns a proposal
vector whose `pv_slot` is `s` and whose non-empty entries are well-formed
proposals for that slot.  Stronger DA assumptions will be needed for proposal
inclusion/censorship resistance, which is outside the current safety/liveness
milestone.
