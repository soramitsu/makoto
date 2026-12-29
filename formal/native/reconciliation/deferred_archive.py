#!/usr/bin/env python3
"""Read the two timing campaigns and the linked ARM64 qualification offline.

Use a trusted checkout. This checks retained data and regenerates the
proof inputs. Use deferred_verify.py to run Lean and leanchecker afresh.
"""
import argparse
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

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
    return verify.digest(verify.source.canonical(evidence))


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


def controls(root):
    """Feed emitted changes back to the same listing, proof and trial readers."""
    previous, proof = root / "validation", root / "proof"
    image = previous / "delta-run/measure"
    code = deferred_verify
    address, raw = code.arm.Image(image).symbol(code.arm.SYMBOL)
    modules, machine, text = code.generate(previous, saved=proof / "deferred-llvm.txt")
    typed = json.loads((proof / "report.json").read_bytes())
    compare(proof / "deferred-report.json", code.report(proof, modules, machine, typed))
    changes = []
    reject = deferred_timing.rejects
    edits = json.loads(code.trajectory.run_checker(code.CHECKER, ["llvm"], [raw, text], trailing=[str(address)]))
    require(len(edits["words"]) == code.COUNT, "incomplete LLVM changes")
    listing = text.decode()
    for pc, encoded in enumerate(edits["words"]):
        with reject(changes, f"word {pc}", f"LLVM byte mismatch at {pc}"):
            code.arm.llvm_listing(listing, address, bytes.fromhex(encoded),
                                           count=code.COUNT, parse=code.operation)
    for label, reason, changed in edits["listings"]:
        with reject(changes, label, reason):
            code.arm.llvm_listing(changed, address, raw, count=code.COUNT, parse=code.operation)
    with TemporaryDirectory(prefix="deferred-tests-") as tmp:
        work = Path(tmp)
        edit = work / "edit.txt"
        for label, reason, changed in edits["operands"]:
            edit.write_text(changed)
            with reject(changes, label, reason):
                code.generate(previous, saved=edit)
        copy = shutil.copytree(proof, work / "proof")
        trials = root / "retest/hold-delta"
        files = [copy / name for name in ("DeferredFrame.lean", "DeferredLinked.log", "DeferredOutput.log")]
        evidence = json.loads(code.trajectory.run_checker(
            code.CHECKER, ["reader", *files, trials / "trials.csv"], ()))
        for path, (label, reason, changed) in zip(files, evidence["proof"], strict=True):
            with verify.edited(path, changed.encode()), reject(changes, label, reason):
                code.report(copy, modules, machine, typed)
        obj = copy / "DeferredCode.olean"
        with verify.edited(obj, obj.read_bytes() + b" "), reject(changes, "object", "changed data"):
            compare(copy / "deferred-report.json", code.report(copy, modules, machine, typed))
        seen = set()
        deferred_timing._trials(trials, seen)
        for prior, (label, reason, changed) in zip((seen, set()), evidence["clocks"], strict=True):
            (work / "trials.csv").write_text(changed)
            with reject(changes, label, reason):
                deferred_timing._trials(work, prior)
    require(len(changes) == code.COUNT + 13, "incomplete deferred controls")
    return {"word_edits": code.COUNT, "other_edits": changes[code.COUNT:], "total": len(changes)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--independent", action="store_true", help="regenerate 21 million input rows")
    parser.add_argument("--controls", action="store_true", help="run linked proof and timing changes")
    args = parser.parse_args()
    if args.controls:
        if args.independent:
            parser.error("use --controls separately from --independent")
        print(json.dumps(controls(args.archive), indent=2))
        raise SystemExit(0)
    print(json.dumps(check(args.archive, args.independent), indent=2, sort_keys=True))
