# Cadence: deadline-based first-round share release

> [!WARNING]
> **UNREVIEWED RESEARCH PROTOTYPE. Do not use these results for deployment or security decisions.**
>
> Codex wrote the proofs under human direction. The model, theorem statements,
> assumptions and correspondence with the paper have not received a full
> independent human review. **This branch does not prove hiding.**

This branch preserves the Rocq sources from [August 5, 2026](https://github.com/aa755/mcp-proofs/commit/b0510feb60ee3fa6255975e5fdd5ce9c804afb3d),
the last snapshot before the September causal-release experiment. It follows
the [July paper](https://arxiv.org/abs/2607.02275v2) in releasing a decryption
share in the [first-round vote](theories/mcp/mcp_protocol.v#L1665)
when the [local deadline is reached](theories/mcp/mcp_protocol.v#L2253).
The standalone build and checks have been added to that snapshot.

The [main branch](https://github.com/aa755/mcp-proofs/tree/main) instead
releases shares with commit votes and models a reconstruction threshold of
`2f+1`. Its symbolic result about what is fixed before disclosure does
**not** apply to this branch.

## What is proved

The [composed Cadence statements](theories/mcp/mcp_cadence_theorem_statements.v#L2252)
cover Chorus and Conductor running together on a timed network.

- [Safety](theories/mcp/mcp_cadence_concrete_safety_proofs.v#L37810):
  honest finalizations agree for a slot, and honest logs are well formed,
  append-only and mutually consistent. No clock-skew bound is required.
- [Finite-observation liveness](theories/mcp/mcp_cadence_public_liveness_proofs.v#L36371):
  for each eligible slot in a finite watch list, every honest validator
  finalizes and logs a well-formed vector by the specified deadline, subject
  to the timing, network and module assumptions.

## What is not proved

- [Proposal recovery](theories/mcp/mcp_protocol.v#L311) is a function of the
  slot and certified entries. It does not check that the validator has enough
  chunks or shares to decrypt. The results do not establish the paper's
  `f+1` decryption threshold, secrecy, censorship resistance or transaction
  inclusion.
- The [safety](theories/mcp/mcp_cadence_theorem_statements.v#L2150) and
  [liveness](theories/mcp/mcp_cadence_theorem_statements.v#L1643) premises
  include contracts for asynchronous common subset (ACS) and multi-valued
  Byzantine agreement (MVBA). The embedded ACS code can see different local
  quorums and does not establish the required agreement. There is no proof
  that all the service and timing contracts are jointly realizable.
- Liveness needs monotone local clocks with bounded skew, sufficient phase
  spacing, bounded timer lag and reliable honest-to-honest delivery, including
  delivery of outstanding packets sent before network stabilization.
  These are not deployment guarantees.

## Build and check

Install Git, Python 3.9+, opam 2.2+, Make and an OCaml-compatible C toolchain.
The first build needs network access for the pinned public dependencies.

```sh
make bootstrap
make check
make docs
```

`make check` compiles and kernel-checks all local Rocq modules. It runs
`Print Assumptions` for the safety, liveness and combined correctness
theorems under `_build/check`. Read the theorem types as well: quantified
hypotheses do not appear in that report. `make docs` generates Coqdoc.
See [main's provenance notes](https://github.com/aa755/mcp-proofs/blob/main/docs/provenance.md)
for the history extraction and dependency sources.
