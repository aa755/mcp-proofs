#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$ROOT"
dune build --root . \
    _build/install/default/lib/coq/theories/Init/Prelude.vo \
    _build/install/default/lib/rocq-runtime/tools/coqdoc/coqdoc.css
export ROCQLIB="$ROOT/_build/install/default/lib/coq"
export ROCQRUNTIMELIB="$ROOT/_build/install/default/lib/rocq-runtime"
exec dune build --root . @theories/doc
