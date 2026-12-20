#!/usr/bin/env python3
"""Fetch exact dependency revisions, independently of the original workspace."""
import concurrent.futures
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCES = json.loads((ROOT / "deps/sources.json").read_text())


def git(*args, cwd=None):
    return subprocess.check_output(["git", *args], cwd=cwd, text=True).strip()


def fetch(item):
    name, spec = item
    if "vendored" in spec:
        if not (ROOT / spec["vendored"] / "dune-project").is_file():
            raise RuntimeError(f"Missing vendored source: {name}")
        print(f"Vendored source ready: {name}", flush=True)
        return
    target = ROOT / "_deps" / name
    marker = target / ".mcp-source.json"
    if marker.exists() and json.loads(marker.read_text()) == spec:
        print(f"Pinned source ready: {name}", flush=True)
        return
    if target.exists():
        raise RuntimeError(f"Refusing to replace unexpected dependency directory: {target}")
    with tempfile.TemporaryDirectory(prefix=f"mcp-{name}-") as tmp:
        checkout = Path(tmp) / "checkout"
        git("init", "--quiet", str(checkout))
        git("-c", "advice.detachedHead=false", "fetch", "--quiet", "--depth=1",
            spec["url"], spec["revision"], cwd=checkout)
        git("checkout", "--quiet", "--detach", "FETCH_HEAD", cwd=checkout)
        if git("rev-parse", "HEAD", cwd=checkout) != spec["revision"]:
            raise RuntimeError(f"Revision mismatch: {name}")
        source = checkout / spec.get("subdirectory", ".")
        shutil.copytree(source, target, ignore=shutil.ignore_patterns(".git"))
        marker.write_text(json.dumps(spec, indent=2) + "\n")
    print(f"Fetched {name} at {spec['revision'][:12]}", flush=True)


if __name__ == "__main__":
    (ROOT / "_deps").mkdir(exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(fetch, SOURCES.items()))
