# Working on these proofs

- Use `make bootstrap` for the local toolchain and pinned dependencies.
- Use `make proofs` after proof changes and `make check` before reporting a
  completed proof change. Keep every proof file reachable from `mcp/all.v`.
- Build an individual file with `sh scripts/run.sh dune build theories/...vo`.
  Let Dune use its default parallelism.
- Keep proof changes separate from build or dependency upgrades. Do not add
  admitted proofs or silently strengthen theorem assumptions.
- Preserve the existing logical namespaces unless a namespace migration is
  explicitly requested.
- Do not add absolute workspace paths, external symlinks, or dependencies on
  the original Monad/C++ workspace. Use `scripts/run.sh` for tool invocations.
- The migration manifest records the original extraction; do not regenerate
  it to hide subsequent intentional proof changes.
- Do not commit `_opam`, `_deps`, `_build`, editor backups, or compiled objects.
