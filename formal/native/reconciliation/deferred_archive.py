#!/usr/bin/env python3
"""Read the two timing campaigns and the linked ARM64 qualification offline.

Use a trusted checkout. This checks retained data and regenerates the
proof inputs. Use deferred_verify.py to run Lean and leanchecker afresh.
"""
import argparse
import json
from pathlib import Path

if __package__:
    from . import deferred_timing, deferred_verify, delta_archive
else:
    import deferred_timing
    import deferred_verify
    import delta_archive

base = deferred_verify.base
verify, expect, require = base.verify, base.expect, base.require
RESULTS = "65a57406564b3c07cfab061f91b43597c59d6596ac4c835f2b490e43dba262be"


def fingerprint(root):
    files = verify.inventory(root)
    evidence = {key: value for key, value in files.items()
                if key not in ("README.md", "SHA256SUMS") and not key.startswith("reproduce/")}
    return verify.digest(base.delta_run.source.canonical(evidence))


def compare(path, record):
    require(path.read_bytes() == deferred_verify.encoded(record), "changed data in " + path.name)


def proof(previous, out):
    typed, core = base.projections(previous)
    prior = delta_archive.load(out / "report.json")
    compare(out / "report.json", base.report(out, typed, core, prior["lean"]))
    require((previous / "proof/report.json").read_bytes() == (out / "report.json").read_bytes(),
            "the typed proof rebuild differs from the earlier qualification")
    modules, machine, _ = deferred_verify.generate(previous, saved=out / "deferred-llvm.txt")
    names = [*typed, *modules]
    expected = {"report.json", "deferred-report.json", "deferred-llvm.txt",
                *(k + "." + ext for k in names for ext in ("lean", "olean", "log"))}
    require(set(verify.inventory(out)) == expected, "unexpected proof inventory")
    linked = deferred_verify.report(out, modules, machine, prior)
    compare(out / "deferred-report.json", linked)
    count = sum(len(m["theorems"]) for r in (prior, linked) for m in r["modules"].values())
    return {"modules": len(names), "reports": count, "core": linked["core"],
            "body_sha256": machine["body_sha256"], "instructions": machine["instructions"],
            "branches": machine["branches"], "changed": len(machine["changes"]),
            "invalid": len(machine["invalid"])}


def check(root, independent=False):
    count = delta_archive.room_archive.check_inventory(root)
    expect("retained qualification", fingerprint(root), RESULTS)
    previous = root / "validation"
    past = delta_archive.check(previous, independent)
    linked = proof(previous, root / "proof")
    timings = deferred_timing.check(previous, root / "retest")
    compare(root / "comparison.json", timings)
    return {"files": count, "source": past["source"], "correctness": past["correctness"],
            "proof": linked, "pairs": timings["pairs"], "changes": timings["changes"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--independent", action="store_true", help="regenerate 21 million input rows")
    args = parser.parse_args()
    print(json.dumps(check(args.archive, args.independent), indent=2, sort_keys=True))
