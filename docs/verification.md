# Migration verification

Verified on macOS/arm64 on 2026-10-30.

- `make bootstrap`: created a new project-local OCaml 5.4.1 switch, installed
  the locked dependencies, and fetched the pinned public source revisions.
  Repeating bootstrap completed with nothing to install.
- `make proofs`: compiled all 49 local Rocq modules, including `mcp/all.v`.
- `make check`: independently kernel-checked all 49 modules and their imported
  dependencies, then printed assumptions for the concrete safety/liveness,
  composed correctness, and share-exposure entry points.
- `make docs`: generated 50 HTML files. The MCP index is nonempty and includes
  links to the concrete Cadence proof entry points.
- The build/check/documentation commands passed inside a macOS sandbox denying
  all file reads under the original `fv-workspace`. The wrappers clear inherited
  Rocq/OCaml load paths and Dune workspace/cache overrides; shared Dune caching
  is disabled in this project.
- The history audit compared authors, committers, timestamps, and messages for
  all 1,934 retained commits, as well as their complete file trees. All 51
  current proof/document files match the source byte for byte.
- `git fsck --full --no-dangling` passed after extraction and garbage collection.
- The original Monad and paper repositories have no tracked modifications.
- The old `~/work/mcp` directory is absent; its local recovery archive is noted
  in `provenance.md`.

The checker reports no type-in-type constants, unsafe fixpoints, or assumed
inductive positivity. The concrete safety theorem uses the standard-library
`Eq_rect_eq.eq_rect_eq` axiom. The other four audited public theorems also use
`Classical_Prop.classic`. These are the existing proofs' assumptions, not
assumptions introduced by the migration. Reports are regenerated under
`_build/check` by `make check`.

The GitHub Actions workflow is configured but has not been run on a hosted
runner. No remote repository was created and nothing was pushed.
