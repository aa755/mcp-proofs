#!/usr/bin/env python3
"""Audit an extraction against its source repository without modifying it."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SOURCE_HEAD = "0dc78d201162095eb95cc153f19a59ddc79115d3"
EXTRACTED_HEAD = "0e7d8e798ff6bc8f5c843ce02111e33a9ec70267"
STANDALONE_HEAD = "f4dbf855c780392d649e80e714626789793e0f08"
PREFIX = "monadproofs/proofs/consensus/"
OLD_TIMED = "monadproofs/proofs/execproofs/verditimed/timed_nw_semantics.v"


def tree(repo, revision, source=False):
    paths = [PREFIX + "mcp", PREFIX + "verditimed/timed_nw_semantics.v", OLD_TIMED] if source else []
    entries = git(repo, "ls-tree", "-rz", revision, "--", *paths).split(b"\0")
    result = {}
    for entry in entries:
        if not entry:
            continue
        metadata, filename = entry.split(b"\t", 1)
        filename = filename.decode()
        if source:
            filename = ("theories/verditimed/timed_nw_semantics.v" if filename == OLD_TIMED
                        else "theories/" + filename.removeprefix(PREFIX))
        result[filename] = metadata
    return result


def git(repo, *args, data=None):
    return subprocess.check_output(["git", "-C", str(repo), *args], input=data)


def metadata(repo, ids):
    raw = git(repo, "cat-file", "--batch", data=("\n".join(ids) + "\n").encode())
    found = {}
    offset = 0
    for oid in ids:
        end = raw.index(b"\n", offset)
        header = raw[offset:end].split()
        assert header[1] == b"commit", header
        size = int(header[2])
        body = raw[end + 1:end + 1 + size]
        offset = end + size + 2
        headers, message = body.split(b"\n\n", 1)
        fields = [line for line in headers.splitlines()
                  if line.startswith((b"author ", b"committer ", b"encoding "))]
        found[oid] = (fields, message)
    return found


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("--write-manifest", action="store_true")
    parser.add_argument("--full-history", action="store_true")
    args = parser.parse_args()
    pairs = [line.split() for line in (ROOT / "docs/history-commit-map.txt").read_text().splitlines()[1:]]
    pairs = [(old, new) for old, new in pairs if new != "0" * 40]
    before = metadata(args.source, [old for old, _ in pairs])
    after = metadata(ROOT, [new for _, new in pairs])
    for old, new in pairs:
        assert before[old] == after[new], f"Changed commit metadata: {old} -> {new}"
    assert len(pairs) == 1934, len(pairs)
    if args.full_history:
        for old, new in pairs:
            assert tree(args.source, old, source=True) == tree(ROOT, new), f"Changed historical tree: {old}"
        print(f"Verified complete file trees for all {len(pairs)} historical revisions.", flush=True)
    files = git(args.source, "ls-tree", "-r", "--name-only", SOURCE_HEAD, "--",
                PREFIX + "mcp", PREFIX + "verditimed/timed_nw_semantics.v").decode().splitlines()
    manifest = {}
    for source in files:
        relative = source.removeprefix(PREFIX)
        historical = "theories/" + relative
        current = "docs/" + Path(source).name if source.endswith(".md") else historical
        original = git(args.source, "show", SOURCE_HEAD + ":" + source)
        extracted = git(ROOT, "show", EXTRACTED_HEAD + ":" + historical)
        assert original == extracted, f"Extraction changed {source}"
        standalone = git(ROOT, "show", STANDALONE_HEAD + ":" + current)
        assert original == standalone, f"Standalone migration changed {current}"
        manifest[current] = {"source": source, "sha256": hashlib.sha256(original).hexdigest()}
    result = {"source_commit": SOURCE_HEAD, "extracted_commit": EXTRACTED_HEAD,
              "preserved_commits": len(pairs), "files": manifest}
    if args.write_manifest:
        (ROOT / "docs/migration-manifest.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"Verified {len(pairs)} commits (authors, committers, dates, messages) and {len(files)} unchanged files.")


if __name__ == "__main__":
    main()
