#!/usr/bin/env python3
"""Kernel-check all local modules and record public theorem assumptions."""
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "_build/check"
REPORT.mkdir(exist_ok=True)
entry = "theories/mcp/all.v"
command = ["dune", "rocq", "top", "--root", str(ROOT), "--no-build",
           "--toplevel", str(ROOT / "scripts/rocq-config.py"), entry]
config = json.loads(subprocess.check_output(command, text=True, cwd=ROOT))
args = config["args"]
loadpath = []
for index, arg in enumerate(args):
    if arg in ("-Q", "-R"):
        loadpath.extend(args[index:index + 3])
        path = Path(config["cwd"], args[index + 1]).resolve()
        if not path.is_relative_to(ROOT):
            raise RuntimeError(f"Load path escapes standalone project: {path}")
env = dict(os.environ, **config["env"])
modules = ["monad.proofs.consensus." + str(path.relative_to(ROOT / "theories").with_suffix("")).replace(os.sep, ".")
           for path in sorted((ROOT / "theories").rglob("*.v"))]
with (REPORT / "kernel-check.log").open("w") as log:
    subprocess.run(["dune", "exec", "--root", str(ROOT), "--", "rocqchk", "-boot", "-o",
                    *loadpath, *modules], cwd=config["cwd"], env=env,
                   stdout=log, stderr=subprocess.STDOUT, check=True)
query = REPORT / "assumptions.v"
query.write_text("Require Import monad.proofs.consensus.mcp.all.\n" + "\n".join(
    "Print Assumptions monad.proofs.consensus.mcp." + theorem + "." for theorem in [
        "mcp_cadence_decoded_proofs.cadence_decoded_safety_holds",
        "mcp_cadence_decoded_proofs.cadence_decoded_liveness_holds",
        "mcp_cadence_public_liveness_proofs.cadence_public_correctness_target_holds",
        "mcp_cadence_share_exposure_proofs.cadence_before_fixation_share_bound",
        "mcp_cadence_share_exposure_proofs.cadence_derived_threshold_fixes_finalizations"]) + "\n")
with (REPORT / "assumptions.txt").open("w") as log:
    top_args = args.copy()
    index = top_args.index("-topfile")
    del top_args[index:index + 2]
    subprocess.run(["dune", "exec", "--root", str(ROOT), "--", "rocq", "top",
                    *top_args, "-topfile", str(query), "-batch", "-l", str(query)],
                   cwd=config["cwd"], env=env, stdout=log,
                   stderr=subprocess.STDOUT, check=True)
print(f"Kernel-checked {len(modules)} modules; reports: {REPORT}")
