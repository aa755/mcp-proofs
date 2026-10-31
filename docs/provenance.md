# Extraction provenance

Source repository: `category-labs/monad-private`.
Source branch: `aa755/causal-proposal-fix-before-reveal`.
Source commit: `0dc78d201162095eb95cc153f19a59ddc79115d3`.
Extracted commit: `0e7d8e798ff6bc8f5c843ce02111e33a9ec70267`.

The separate `mcpconsensus` paper checkout was at
`eb7e2cf328fd2865814c173f4840ada85871a675`, with no tracked modifications.
It is a reference only and is not included as a build dependency.

The extraction retained the history reachable from that source branch for:

- `monadproofs/proofs/consensus/mcp/`
- `monadproofs/proofs/consensus/verditimed/timed_nw_semantics.v`
- `monadproofs/proofs/execproofs/verditimed/timed_nw_semantics.v`

Both timed-semantics paths were mapped to
`theories/verditimed/timed_nw_semantics.v`, retaining its history from May 28,
2026, before the June directory move. MCP files were mapped to `theories/mcp`.
Markdown notes were subsequently moved to `docs` in a new commit.

`git-filter-repo` streamed the source into a separate, initially empty repository;
it did not rewrite or check out the source repository. Empty unrelated history
was pruned. All 1,934 retained commits preserve authors, committers, their
timestamps, and commit messages. Commit IDs changed because paths and ancestry
changed. `history-commit-map.txt` records both retained and pruned commits;
an all-zero destination denotes a pruned commit. Other source branches and
unrelated project history were not imported.

`migration-manifest.json` records the hashes of all 49 proof files and two
Markdown documents. The migration audit compared the original and extracted
contents byte for byte, compared every retained commit's metadata, and checked
the complete file tree at all 1,934 historical revisions. To repeat
that audit with a checkout containing the source commit:

```sh
python3 scripts/verify-migration.py /path/to/source-monad-repository --full-history
```

The source checkout is required only for this historical audit, never for
bootstrap, compilation, documentation, or proof checking.

## Dependencies

`deps/sources.json` records exact upstream source revisions. Lens is the
`rocq-lens` subproject of BRiCk; the rest of BRiCk is not included. StructTact
is an exact export of its committed source. An uncommitted trailing-space
deletion in its original checkout was not needed. Vendor license notices
are retained. Lens's root `dune` file replaces references to workspace-generated
Coqdoc flags, header, and footer with `--utf8`; its unused `flags` symlink was
removed. No vendor proof source changed.
The remaining sources are independently fetched from public
GitHub repositories. OCaml package versions are recorded in the opam lockfile.

## Previous standalone snapshot

The older `~/work/mcp` July snapshot was removed at the user's request.
A local recovery archive, including its untracked editor backups, was retained
at `.git/migration/legacy-work-mcp.tar.gz`. This archive is not part of the
tracked project and is not needed to build it.
