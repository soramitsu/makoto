"""Verify two released Ofudas independently, then compare their source propositions in order."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

SOURCE_FIELDS = ("edition", "package", "core", "sources", "definitions", "interfaces", "examples",
                 "entry_points", "capabilities", "environment")
GOAL_FIELDS = ("id", "class", "span", "goal", "depends_on")
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}


def verified(package, verifier, certificate, checker):
    raw = certificate.read_bytes()
    manifest = json.loads(raw)
    if manifest["toolchain"]["kernel"]["name"] != checker:
        raise ValueError(f"{certificate} was not issued under {checker}")
    command = [verifier.resolve(), "--message-format", "json", "--package", package, "verify",
               certificate.resolve(), certificate.resolve().with_suffix("")]
    replay = subprocess.run(command, check=True, stdout=subprocess.PIPE, text=True,
                            env={**os.environ, "KAMOTSU_EVIDENCE_CACHE": "off"})
    expected = "sha256:" + hashlib.sha256(b"makoto.ofuda.v1\0" + raw).hexdigest()
    receipts = [r for line in replay.stdout.splitlines()
                if (r := json.loads(line)).get("kind") == "verify"]
    if len(receipts) != 1 or receipts[0].get("outcome") != "accepted" or receipts[0].get("ofuda") != expected:
        raise ValueError(f"{verifier} did not accept the supplied bytes of {certificate}")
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
    for n, r in zip(ns, rs):
        for k in GOAL_FIELDS:
            if n[k] != r[k]:
                raise ValueError(f"source obligation {n['id']} differs in {k}")
        if n["status"] != "proved" or r["status"] != "proved" or not n["evidence"] or not r["evidence"]:
            raise ValueError(f"missing proof for {n['id']}")
        if n["axioms"] or not set(r["axioms"]).issubset(FOUNDATIONS):
            raise ValueError(f"unexpected axioms for {n['id']}")
    return len(ns)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--package", required=True, type=Path)
    cli.add_argument("--native", required=True, nargs=2, type=Path, metavar=("VERIFIER", "OFUDA"))
    cli.add_argument("--reference", required=True, nargs=2, type=Path, metavar=("VERIFIER", "OFUDA"))
    args = cli.parse_args()
    native, n = verified(args.package.resolve(), *args.native, "makoto-linear")
    reference, r = verified(args.package.resolve(), *args.reference, "lean4")
    count = compare(native, reference)
    print(f"Independently verified {count} identical ordered source obligations.")
    print(f"Source tree {native['sources']['tree']}")
    print(f"Native Ofuda {n}\nLean Ofuda {r}")


if __name__ == "__main__":
    main()
