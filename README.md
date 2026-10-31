# MCP / Chorus / Cadence proofs

Standalone Rocq development extracted from the Monad repository, preserving
1,934 relevant commits. The logical namespaces remain
`monad.proofs.consensus.mcp` and `monad.proofs.consensus.verditimed`.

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

See [provenance](docs/provenance.md), the [commit map](docs/history-commit-map.txt),
and the [source manifest](docs/migration-manifest.json). The `migration-source`
tag identifies the extracted history before standalone infrastructure was added.
Earlier, subsequently deleted MCP files remain available in Git history.
The completed migration checks are recorded in [verification](docs/verification.md).

The existing source license is retained in `LICENSE`; vendored packages carry
their own license files. The paper is a separate reference, not a build input.
