#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$ROOT"
unset COQPATH ROCQPATH COQLIB ROCQLIB OCAMLPATH CAML_LD_LIBRARY_PATH WORKSPACE COQ_DUNE_EXTRA_OPT
unset ROCQRUNTIMELIB COQCORELIB
unset DUNE_WORKSPACE DUNE_BUILD_DIR DUNE_ROOT DUNE_PROFILE DUNE_CACHE
if [ ! -d "$ROOT/_opam/.opam-switch" ]; then
    echo 'Run make bootstrap first.' >&2
    exit 1
fi
exec opam exec --switch "$ROOT" --set-switch -- "$@"
