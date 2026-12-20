#!/usr/bin/env python3
"""Expose Dune's computed Rocq command for checking and editor configuration."""
import json
import os
import sys

print(json.dumps({"args": sys.argv[1:], "cwd": os.getcwd(),
                  "env": {key: value for key, value in os.environ.items()
                          if key in {"OCAMLPATH", "CAML_LD_LIBRARY_PATH", "COQLIB", "ROCQLIB", "PATH"}}}))
