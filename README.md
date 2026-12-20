# MCP / Chorus / Cadence proofs

> [!WARNING]
> **UNREVIEWED RESEARCH PROTOTYPE. Do not rely on this repository for deployment or security decisions.**
>
> Codex wrote the proofs under human direction. The model, theorem statements,
> assumptions and correspondence with the paper have not had a full independent
> human review. Rocq checks that conclusions follow from the stated premises.
> It cannot tell us whether those premises exclude executions we need to cover.
> **Two known problems concern ACS agreement and MVBA callbacks.**

This standalone Rocq model runs Chorus slots alongside Conductor at each
validator, with explicit packets and local timers. Neither version certifies
the published protocol or a production implementation.

## Which version?

- [`paper-first-round`](https://github.com/aa755/mcp-proofs/tree/paper-first-round)
  preserves the August 5, 2026 proofs. As in [Figure 8 of the July paper](https://arxiv.org/pdf/2607.02275v2#page=13),
  validators release shares in their first-round votes at the local deadline.
  This branch proves conditional safety and finite-observation liveness.
  Proposal recovery is abstract; **it does not prove hiding**.
- **`main`** contains the causal-release experiment
  [started on September 2, 2026](https://github.com/aa755/mcp-proofs/commit/039c7fa5419104c2a0e4179f5293658ff7012b3f).
  Validators release shares in commit votes, and reconstruction requires
  `2f+1` distinct shares. The results below, including the symbolic
  share-exposure theorem, describe this modified protocol.

## What the theorems say

- [Safety](theories/mcp/mcp_cadence_decoded_proofs.v#L425). Under the safety
  premises, honest finalizations agree for a given slot and honest logs
  are well formed, append-only and mutually consistent. This result needs
  no clock-skew or delivery bound.
- [Liveness](theories/mcp/mcp_cadence_decoded_proofs.v#L449). For a finite list
  of watched slots, each eligible slot is finalized and logged by every honest
  validator by a specified deadline, subject to the premises below. A
  well-formed vector can omit proposals. This does not prove censorship
  resistance or transaction inclusion.
- [Symbolic share exposure](theories/mcp/mcp_cadence_share_exposure_proofs.v#L873).
  Once a quorum of distinct slot shares is derivable, one vector already
  constrains honest finalizations in every admissible continuation. No
  continuation is required to finalize. This is a prerequisite for hiding,
  not a computational proof of plaintext secrecy or MEV resistance.

## Known limitations

1. **The embedded asynchronous common subset (ACS) code does not guarantee
   agreement.** Its [timer reads the locally delivered set](theories/mcp/mcp_cadence_protocol.v#L469).
   With four validators, two timers can see different quorums, such as
   {A,B,C} and {A,B,D}, even when each sender supplied a single value.
   A timer that fires before a quorum has no retry on later delivery.
   The [safety](theories/mcp/mcp_cadence_theorem_statements.v#L2191) and
   [liveness](theories/mcp/mcp_cadence_theorem_statements.v#L1648) premises
   restrict executions to ones satisfying ACS contracts. They exclude these
   failures. The proofs do not establish those contracts for this code.
2. **The multi-valued Byzantine agreement (MVBA) callback contract is too
   strong for a one-shot service.** MVBA is external. The
   [termination premise](theories/mcp/mcp_cadence_theorem_statements.v#L1335)
   can require a repeat callback when a validator has already decided but
   still awaits data. The ACS and MVBA response obligations can also demand
   responses in a trace that ends before they are due. We have no general proof
   that the combined liveness assumptions admit the intended schedules.
3. **The [timed network](theories/verditimed/timed_nw_semantics.v) idealizes
   execution.** Events are atomic and advance a single integer clock strictly.
   Liveness requires monotone local clocks with bounded skew, bounded timer
   lag, sufficient phase spacing and reliable honest-to-honest delivery.
   Even packets sent before network stabilization (GST) must arrive by
   `max(GST, send time) + network delay` once the trace reaches that time.
   There is no deployment-level guarantee under overload, packet loss or
   crash recovery.
4. **The primitives and adversary are abstract.** Signature binding, erasure
   coding, Merkle commitments and key reconstruction rely on primitive laws.
   Byzantine handlers obey relational parametricity over opaque types. The
   symbolic share model does not cover arbitrary computations on raw bytes.

Read the hypotheses of the theorems and their environment records alongside
the [proof checks](docs/verification.md). `Print Assumptions` lists logical
axioms, not the hypotheses quantified in a theorem's type.

## Build

Prerequisites: Git, Python 3.9 or newer, opam 2.2 or newer, Make, and an OCaml-compatible
C toolchain. On macOS install the Xcode command-line tools; on Linux install
the system dependencies requested by opam (including GMP and pkg-config).

```sh
make bootstrap
make proofs
make check
make docs
```

Bootstrap creates a local `_opam` switch with OCaml 5.4.1 and installs the
locked OCaml build dependencies. Exact Rocq, Stdlib, stdpp, and Elpi sources
are fetched from public repositories into `_deps`. Lens and StructTact are
included under `vendor`, since their original revisions were local commits.
The compiler and all proof libraries are built from source by Dune. No
original workspace, global Rocq installation, editor session, or cached
proof object is required. The first bootstrap needs network access.

`make proofs` builds every file in `theories`, including the aggregate
`theories/mcp/all.v`. `make check` independently kernel-checks the modules and
records the public theorems' assumptions under `_build/check`. `make docs`
builds Coqdoc. `make clean` removes Dune output but retains the local switch
and fetched sources. Builds use Dune's normal parallelism.

The generated reading guide is
`_build/default/theories/monad.proofs.consensus.html/monad.proofs.consensus.mcp.index.html`.
Start with its links to the theorem statements and premises. Some automatic
links elsewhere in the HTML lack anchors, including links to hidden lens
lemmas and record constructors. Use the Rocq sources for those names.

To build one file:

```sh
sh scripts/run.sh dune build theories/mcp/mcp_protocol.vo
```

For an editor or interactive session, use Dune's generated load paths:

```sh
sh scripts/run.sh dune rocq top theories/mcp/all.v
```

## Reading

- `theories/mcp/index.v`: annotated overview and aggregate imports.
- `theories/mcp/mcp_protocol.v`: executable Chorus handlers.
- `theories/mcp/mcp_cadence_protocol.v`: composed Cadence protocol.
- `theories/mcp/mcp_cadence_decoded_proofs.v`: concrete safety/liveness entry points.
- `theories/mcp/mcp_cadence_share_exposure_proofs.v`: adversarial share-exposure results.
- `theories/verditimed/timed_nw_semantics.v`: shared timed network model.
- `docs/counterexamples.md`, `docs/review_repairs.md`: historical review notes.

## History and provenance

The extraction preserved 1,934 relevant commits and the logical namespaces
`monad.proofs.consensus.mcp` and `monad.proofs.consensus.verditimed`.
See [provenance](docs/provenance.md), the [commit map](docs/history-commit-map.txt),
and the [source manifest](docs/migration-manifest.json). The `migration-source`
tag identifies the extracted history before standalone infrastructure was added.
Earlier, subsequently deleted MCP files remain available in Git history.
The completed migration checks are recorded in [verification](docs/verification.md).

The existing source license is retained in `LICENSE`; vendored packages carry
their own license files. The paper is a separate reference, not a build input.
