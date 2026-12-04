"""Bind the native call-site Core to the canonical artifact accepted by Kamotsu."""

from collections import Counter
import hashlib
import io
import json
import os
import re
import subprocess

from macho import require
from norito import digest, sha
from release.core_equivalence import compare_core


def bind_source(image, checked_bytes, canonical, ofuda, replay):
    cert = json.loads(ofuda)
    summary = cert["summary"]
    count = len(cert["obligations"])
    require(cert["stage"] == "S0" and cert["package"]["name"] == "norito"
            and cert["package"]["kind"] == "lib" and cert["assumptions"] == []
            and summary == {"total": count, "proved": count, "open": 0, "assumed": 0} and count
            and all(o["status"] == "proved" and o["evidence"] for o in cert["obligations"]),
            "expected a fully proved Norito source Ofuda")
    core_id = digest("core", canonical)
    artifact_id = digest("artifact", canonical)
    ofuda_id = digest("ofuda", ofuda)
    require(cert["core"] == core_id and cert["artifact"]["digest"] == artifact_id
            and cert["artifact"]["size"] == len(canonical), "signed Core differs from source Ofuda")
    messages = [json.loads(line) for line in replay.splitlines()]
    verified = [m for m in messages if m["kind"] == "verify"]
    require(len(verified) == 1 and verified[0]["ofuda"] == ofuda_id
            and verified[0]["artifact"] == artifact_id and verified[0]["outcome"] == "accepted"
            and not any(m.get("severity") == "error" for m in messages),
            "independent verifier did not accept this source Ofuda and artifact")
    checked, signed = json.loads(checked_bytes), json.loads(canonical)
    transfer = compare_core(checked, signed)
    entries = image.core_entries(checked)
    require(image.core_entries(signed) == entries, "signed Core-to-library entry bindings differ")
    return dict(checked_core_sha256=sha(checked_bytes), signed_core_sha256=sha(canonical),
                ofuda_sha256=sha(ofuda), core=core_id, artifact=artifact_id, ofuda=ofuda_id,
                independent_verifier_sha256=sha(replay), source_tree=cert["sources"]["tree"],
                stage=cert["stage"], obligations=summary, linked_core_entries=len(entries),
                linked_generated_entries=len(image.starts) - len(entries), transfer=transfer,
                exact_canonical_bytes=checked_bytes == canonical,
                exact_emit_core_bytes=checked_bytes == canonical + b"\n")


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
