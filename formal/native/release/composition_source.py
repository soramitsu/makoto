"""Bind the native call-site Core to the canonical artifact accepted by Kamotsu."""

from collections import Counter
import hashlib
import io
import json
import os
import re
import subprocess

from core_binding import compare_core, core_check, encoded, run_checker
from macho import require
from norito import digest, sha


def signed_clauses(core, mode, fid=None):
    args = [] if fid is None else [str(fid)]
    return run_checker("release/signed", [mode], [encoded(core)], trailing=args).decode()


def bind_source(image, checked_bytes, canonical, ofuda, replay):
    # Preserve the verifier's raw bytes for every identity. Only the Core
    # transfer uses sorted JSON, independently of the linked entry map.
    receipt = json.loads(core_check("source", checked_bytes, canonical, ofuda, replay))
    checked, signed = json.loads(checked_bytes), json.loads(canonical)
    transfer = compare_core(checked, signed)
    entries = image.core_entries(checked)
    require(image.core_entries(signed) == entries, "signed Core-to-library entry bindings differ")
    return dict(receipt, linked_core_entries=len(entries),
                linked_generated_entries=len(image.starts) - len(entries), transfer=transfer)


def bind_revision_receipt(source, ofuda, replay, receipt, repositories):
    """Connect the signed-revision qualification record to the verifier transcript and source bytes."""
    cert = json.loads(ofuda)
    verified = json.loads(receipt)
    messages = [json.loads(line) for line in replay.splitlines()]
    statuses = [m["message"] for m in messages if m["kind"] == "status"]
    require(verified["independent_verifier"] == statuses
            and verified["sha256"]["norito"] == source["signed_core_sha256"]
            and verified["sha256"]["norito.ofuda"] == source["ofuda_sha256"]
            and verified["stage"] == source["stage"] and verified["core"] == source["core"]
            and verified["summary"] == source["obligations"] and verified["source_tree"] == source["source_tree"]
            and verified["source_files"] == len(cert["sources"]["files"]) and verified["assumptions"] == []
            and verified["rebuild"] == cert["codegen"] and verified["toolchain_build"] == cert["toolchain"]["build"],
            "signed package qualification differs from the accepted source evidence")
    pins = verified["pins"]
    require("norito" in pins and all(set(pin) == {"sha256", "revision"} for pin in pins.values()),
            "missing signed package revision")
    require(set(pins) == repositories.keys(), "signed package checkout inventory differs")
    sources, signatures = {}, {}
    for package, pin in pins.items():
        sources[package], signatures[package] = _commit_sources(repositories[package], pin)
    require(signatures["norito"], "invalid signature on Norito revision")
    counts = Counter()
    for f in cert["sources"]["files"]:
        path = f["path"]
        if path.startswith("dependencies/"):
            _, name, path = path.split("/", 2)
            owners = [name]
        elif path == "Kamotsu.toml":
            owners = ["norito"]
        else:
            owners = [name for name, files in sources.items() if path in files]
        require(len(owners) == 1 and sources.get(owners[0], {}).get(path) == f["digest"],
                f"Ofuda source differs from pinned Git blobs: {f['path']}")
        counts[owners[0]] += 1
    return {"pins": pins, "receipt_sha256": sha(receipt), "source_files": verified["source_files"],
            "matched_git_sources": dict(counts), "verified_commit_signatures": signatures}


def _commit_sources(repo, pin):
    """Read the pinned Git objects directly, including when the worktree has local edits."""
    rev = pin["revision"]
    require(re.fullmatch("[0-9a-f]{40}", rev) is not None, "invalid signed package revision")
    def git(*args, data=None):
        result = subprocess.run(["git", "-C", repo, *args], input=data, capture_output=True)
        require(result.returncode == 0, f"cannot read pinned Git revision {rev}")
        return result.stdout
    require(git("rev-parse", "--verify", rev + "^{commit}").decode().strip() == rev, "different Git commit")
    signed = subprocess.run(["git", "-C", repo, "verify-commit", rev], capture_output=True).returncode == 0
    files = []
    for row in git("ls-tree", "-rz", "--full-tree", rev).split(b"\0"):
        if not row:
            continue
        metadata, path = row.split(b"\t", 1)
        mode, kind, oid = metadata.split()
        require(kind == b"blob" and mode in (b"100644", b"100755"), "expected regular Git source file")
        files.append((path, mode, oid))
    files.sort()
    stream = io.BytesIO(git("cat-file", "--batch", data=b"".join(oid + b"\n" for _, _, oid in files)))
    snapshot = hashlib.sha256()
    sources = {}
    for path, mode, oid in files:
        entry_oid, kind, size = stream.readline().split()
        require(oid == entry_oid and kind == b"blob", "wrong pinned Git blob")
        raw = stream.read(int(size))
        require(len(raw) == int(size) and stream.read(1) == b"\n", "truncated pinned Git blob")
        snapshot.update(mode + b" " + path + b"\0" + hashlib.sha256(raw).digest())
        sources[os.fsdecode(path)] = digest("source", raw)
    require(stream.read() == b"" and snapshot.hexdigest() == pin["sha256"], "pinned Git source snapshot changed")
    return sources, signed
