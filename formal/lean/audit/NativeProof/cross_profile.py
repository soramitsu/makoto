"""Verify two released Ofudas independently, then compare their source propositions in order."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from fixture_cli import rehearsal_flags

SOURCE_FIELDS = ("edition", "package", "core", "sources", "definitions", "interfaces", "examples",
                 "entry_points", "capabilities", "environment")
GOAL_FIELDS = ("id", "class", "span", "goal", "depends_on")
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}


def verified(package, verifier, certificate, checker, *, policy=None, reviews=None):
    raw = certificate.read_bytes()
    manifest = json.loads(raw)
    if manifest["toolchain"]["kernel"]["name"] != checker:
        raise ValueError(f"{certificate} was not issued under {checker}")
    if (policy is None) != (reviews is None):
        raise ValueError("provide both the operator policy and the detached reviews")
    flags = (rehearsal_flags(verifier.resolve()) if policy is None
             else ("--policy", policy.resolve(strict=True), "--reviews", reviews.resolve(strict=True)))
    command = [verifier.resolve(), "--message-format", "json", "--package", package,
               "verify", *flags, certificate.resolve(), certificate.resolve().with_suffix("")]
    replay = subprocess.run(command, stdout=subprocess.PIPE, text=True,
                            env={**os.environ, "KAMOTSU_EVIDENCE_CACHE": "off"})
    if replay.returncode:
        raise ValueError(f"{verifier} rejected {certificate}: {replay.stdout[-2000:]}")
    expected = "sha256:" + hashlib.sha256(b"makoto.ofuda.v1\0" + raw).hexdigest()
    receipts = [r for line in replay.stdout.splitlines()
                if (r := json.loads(line)).get("kind") == "verify"]
    if len(receipts) != 1 or receipts[0].get("outcome") != "accepted" or receipts[0].get("ofuda") != expected:
        raise ValueError(f"{verifier} did not accept the supplied bytes of {certificate}")
    if policy is not None and receipts[0].get("reviewed") is not True:
        raise ValueError(f"{verifier} did not confirm signed review of {certificate}")
    return manifest, expected


def compare(native, reference):
    for k in SOURCE_FIELDS:
        if native[k] != reference[k]:
            raise ValueError(f"different source field {k}")
    for k in ("prelude", "ukehi_rules"):
        if native["toolchain"][k] != reference["toolchain"][k]:
            raise ValueError(f"different toolchain field {k}")
    if native["assumptions"] or reference["assumptions"]:
        raise ValueError("a release declares assumptions")
    ns, rs = native["obligations"], reference["obligations"]
    if len(ns) != len(rs):
        raise ValueError(f"different numbers of obligations: {len(ns)} and {len(rs)}")
    ids = [o["id"] for o in ns]
    if len(set(ids)) != len(ids):
        raise ValueError("duplicate native obligation ID")
    for n, r in zip(ns, rs):
        for k in GOAL_FIELDS:
            if n[k] != r[k]:
                raise ValueError(f"source obligation {n['id']} differs in {k}")
        if n["status"] != "proved" or r["status"] != "proved" or not n["evidence"] or not r["evidence"]:
            raise ValueError(f"missing proof for {n['id']}")
        if n["axioms"] or not set(r["axioms"]).issubset(FOUNDATIONS):
            raise ValueError(f"unexpected axioms for {n['id']}")
    return len(ns)


NATIVE_PROFILES = {"makoto-linear/1", "makoto-linear/2", "makoto-linear/3"}
SANIWA = "saniwa/0.1"
TERM_KEYS = {"base", "decls", "evidence", "exprs", "goal", "levels", "names", "profile", "proof"}


def read_object(archive, obligation):
    digest = obligation["evidence"]
    if not isinstance(digest, str) or not re.fullmatch(r"sha256:[0-9a-f]{64}", digest):
        raise ValueError(f"invalid evidence digest for {obligation['id']}")
    data = (archive.with_suffix(".evidence") / digest[7:]).read_bytes()
    if "sha256:" + hashlib.sha256(b"makoto.evidence.v1\0" + data).hexdigest() != digest:
        raise ValueError(f"evidence bytes do not match {obligation['id']}")
    return json.loads(data)


def evidence_mode(obj, manifest, obligation):
    """Classify bound bytes after the matching verifier accepted their complete structure."""
    if not isinstance(obj, dict) or obj.get("base") != manifest["base"]:
        raise ValueError(f"unbound evidence for {obligation['id']}")
    profile = obj.get("profile")
    if profile == SANIWA:
        if (set(obj) != TERM_KEYS or type(obj["evidence"]) is not int or obj["evidence"] != 1
                or obj["goal"] != {"id": obligation["id"], "digest": obligation["goal"]}
                or not all(isinstance(obj[k], list) for k in ("names", "levels", "decls", "exprs"))
                or type(obj["proof"]) is not int or not 0 <= obj["proof"] < len(obj["exprs"])):
            raise ValueError(f"malformed or unbound Saniwa proof term for {obligation['id']}")
        return "saniwa_proof_term", None
    if profile in NATIVE_PROFILES:
        if (obj.get("id") != obligation["id"] or obj.get("goal") != obligation["goal"]
                or not isinstance(obj.get("translation"), str) or not obj["translation"]
                or not isinstance(obj.get("weights"), list) or "proof" in obj):
            raise ValueError(f"malformed or unbound native witness for {obligation['id']}")
        return "native_replay", obj["translation"]
    raise ValueError(f"unknown evidence profile {profile!r} for {obligation['id']}")


def verifier_id(path):
    with path.open("rb") as binary:
        checksum = hashlib.file_digest(binary, "sha256").hexdigest()
    return "sha256:" + checksum


def release_identity(manifest, digest, verifier, binary_hash):
    return {"ofuda": digest, "toolchain_build": manifest["toolchain"]["build"],
            "kernel": manifest["toolchain"]["kernel"], "profile": manifest["toolchain"]["saniwa_profile"],
            "verifier": str(verifier.resolve()), "verifier_sha256": binary_hash}


def selector_report(native, reference, na, ra, native_identity, reference_identity):
    compare(native, reference)
    if native_identity["profile"] not in NATIVE_PROFILES or reference_identity["profile"] != SANIWA:
        raise ValueError("unexpected native or reference release profile")
    totals = {"saniwa_proof_term": 0, "native_replay": 0}
    groups, fallback = {}, {}
    for n, r in zip(native["obligations"], reference["obligations"], strict=True):
        witness = read_object(na, n)
        kind, selector = evidence_mode(witness, native, n)
        if kind != "native_replay" or witness["profile"] != native_identity["profile"]:
            raise ValueError(f"native release used incompatible evidence for {n['id']}")
        alternative = read_object(ra, r)
        mode, reference_selector = evidence_mode(alternative, reference, r)
        bucket = groups.setdefault(selector, {}).setdefault(n["status"], {}).setdefault(n["class"], {})
        bucket.setdefault(mode, []).append(n["id"])
        totals[mode] += 1
        if mode == "native_replay":
            fallback.setdefault(alternative["profile"], {}).setdefault(reference_selector, []).append(n["id"])
    return {"format": "makoto.cross-profile-selectors/1", "package": native["package"],
            "source_tree": native["sources"]["tree"], "native": native_identity, "reference": reference_identity,
            "obligations": len(native["obligations"]), "reference_mode_counts": totals,
            "by_native_selector_status_class": groups, "reference_native_selectors": fallback}


def controls(native, reference, native_path, reference_path):
    def rejects(check):
        try:
            check()
        except ValueError:
            return
        raise ValueError("an invalid cross-profile control passed")

    rs = reference["obligations"]
    if not rs:
        return
    rejects(lambda: compare(native, dict(reference, obligations=rs[:-1])))
    rejects(lambda: compare(native, dict(reference, obligations=[dict(rs[0], evidence=None), *rs[1:]])))
    if len(rs) > 1:
        rejects(lambda: compare(native, dict(reference, obligations=[rs[1], rs[0], *rs[2:]])))
        swapped = read_object(reference_path, rs[1])
        rejects(lambda: evidence_mode(swapped, reference, rs[0]))
    n, r = native["obligations"][0], rs[0]
    # A native witness re-bound to the reference goal still provides native replay alone.
    fixture = dict(read_object(native_path, n), base=reference["base"])
    if evidence_mode(fixture, reference, r)[0] != "native_replay":
        raise ValueError("a reference native witness was reported as an independent Saniwa term")
    rejects(lambda: evidence_mode(dict(fixture, profile=SANIWA), reference, r))
    for r in rs:
        obj = read_object(reference_path, r)
        if obj.get("profile") == SANIWA:
            rejects(lambda: evidence_mode(dict(obj, proof=len(obj["exprs"])), reference, r))
            missing = dict(obj)
            del missing["proof"]
            rejects(lambda: evidence_mode(missing, reference, r))
            break


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--package", required=True, type=Path)
    cli.add_argument("--native", required=True, nargs=2, type=Path, metavar=("VERIFIER", "OFUDA"))
    cli.add_argument("--reference", required=True, nargs=2, type=Path, metavar=("VERIFIER", "OFUDA"))
    cli.add_argument("--selector-report", type=Path, metavar="JSON",
                     help="write source obligation IDs grouped by native selector, status, class and actual reference witness type")
    cli.add_argument("--mutations", action="store_true", help="check missing, reordered and misclassified evidence controls")
    args = cli.parse_args()
    args.native = [p.resolve() for p in args.native]
    args.reference = [p.resolve() for p in args.reference]
    if args.selector_report:
        before = [verifier_id(args.native[0]), verifier_id(args.reference[0])]
    native, n = verified(args.package.resolve(), *args.native, "makoto-linear")
    reference, r = verified(args.package.resolve(), *args.reference, "lean4")
    count = compare(native, reference)
    if args.selector_report:
        if before != [verifier_id(args.native[0]), verifier_id(args.reference[0])]:
            raise ValueError("an executing verifier changed during the qualification")
        report = selector_report(native, reference, args.native[1], args.reference[1],
                                 release_identity(native, n, args.native[0], before[0]),
                                 release_identity(reference, r, args.reference[0], before[1]))
    if args.mutations:
        controls(native, reference, args.native[1], args.reference[1])
    if args.selector_report:
        args.selector_report.write_text(json.dumps(report, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")
    print(f"Independently verified {count} identical ordered source obligations.")
    print(f"Source tree {native['sources']['tree']}")
    print(f"Native Ofuda {n}\nLean Ofuda {r}")


if __name__ == "__main__":
    main()
