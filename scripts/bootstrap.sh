#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$ROOT"
unset COQPATH ROCQPATH COQLIB ROCQLIB OCAMLPATH CAML_LD_LIBRARY_PATH WORKSPACE COQ_DUNE_EXTRA_OPT
unset ROCQRUNTIMELIB COQCORELIB
unset DUNE_WORKSPACE DUNE_BUILD_DIR DUNE_ROOT DUNE_PROFILE DUNE_CACHE
if [ ! -d "$ROOT/_opam/.opam-switch" ]; then
    opam switch create "$ROOT" ocaml-base-compiler.5.4.1 --no-install -y
fi
opam install --switch "$ROOT" . --deps-only --locked -y
python3 scripts/fetch-deps.py
