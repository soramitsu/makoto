#!/usr/bin/env python3
"""Check retained stack proofs and four timing studies as data.

Use a trusted checkout. Run stack_verify.py separately for an independent
Lean build, then supply that directory with --rebuilt for full comparison.
"""
import argparse
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import caller_archive as prior, stack_timing, stack_verify as stack
else:
    import caller_archive as prior
    import stack_timing
    import stack_verify as stack

verify, require, expect = stack.verify, stack.require, stack.expect
RESULTS = "3b888e0468b0ddf8f6c92aaa14505295daa82ab24352f04b20e0df1150992b71"


def proof(previous, out):
    modules = stack.sources()
    inherited = set(verify.inventory(previous / "proof"))
    added = {name + "." + ext for name in modules for ext in ("lean", "olean", "log")}
    require(not inherited.intersection(added), "stack proof shadows an earlier module")
    require(set(verify.inventory(out)) == inherited | added | {"stack-report.json"},
            "stack proof inventory")
    record = stack.report(previous, out, modules)
    prior.prior.compare(out / "stack-report.json", record)
    inventory = record["stack"]
    return {"modules": len(modules), "reports": sum(len(m["theorems"]) for m in record["modules"].values()),
            "body_sha256": record["body_sha256"], "sites": len(inventory["sites"]),
            "forms": inventory["counts"], "changed_bits": inventory["changed_bits"]}


def timings(root, previous_pairs):
    report = stack_timing.check(root / "caller", root / "full")
    prior.prior.compare(root / "comparison.json", report)
    expect("timing coverage", [report[k] for k in ("streams", "blocks", "new_pairs", "pairs")],
           [39, 219, 7440, 26280])
    require(previous_pairs + report["new_pairs"] == report["pairs"], "incorrect shared-primary accounting")
    result = {key: report[key] for key in ("streams", "blocks", "shared_primary_pairs", "new_pairs", "pairs")}
    result["fourth"] = report["studies"]["full"]["controls"]
    for subset in ("common", "full"):
        result[subset] = {key: {k: group[k] for k in ("cases", "pairs", "wall", "cpu")}
                          for key, group in report[subset].items()}
    return result


def check(root, independent=False, fresh=None):
    count = prior.prior.delta_archive.room_archive.check_inventory(root)
    expect("retained stack qualification", prior.prior.fingerprint(root), RESULTS)
    previous = root / "caller"
    base = prior.check(previous, independent)
    current = proof(previous, root / "proof")
    combined = {key: base["combined"][key] + current[key] for key in ("modules", "reports")}
    expect("combined proof", combined, {"modules": 78, "reports": 290})
    result = {"files": count, "source": base["source"], "correctness": base["correctness"],
              "stack": current, "combined": combined,
              "timing": timings(root, base["timing"]["pairs_including_previous"])}
    if fresh is not None:
        result["identical_rebuild_files"] = prior.compare_proofs(root / "proof", fresh)
    return result


def controls(root):
    """Run operand controls and feed separate proof edits to the archive reader."""
    previous, out = root / "caller", root / "proof"
    linked = proof(previous, out)
    modules = stack.sources()
    rejects = stack_timing.prefix.rejects
    with TemporaryDirectory(prefix="stack-tests-") as temp:
        work = Path(temp)
        raw, ops = stack.arm.listing(previous / "arm/validation/delta-run/measure",
                                                   work, saved=out / "deferred-llvm.txt")
        tested = stack.inventory(raw, ops, controls=True)
        require(linked["changed_bits"] == 1120 and len(tested) == 8, "wrong SP coverage")
        copy = shutil.copytree(out, work / "proof")
        prior.compare_proofs(out, copy)
        sources = stack.trajectory.encoded({k: v.decode() for k, v in modules.items()})
        edits = stack.trajectory.run_checker(stack.CHECKER, ["reader"],
                                             [sources, (copy / "SpillImage.log").read_bytes()])
        reasons = {".log": "unexpected dependencies", ".olean": "changed caller proof",
                   ".lean": "changed stack source"}
        for name, label, text in json.loads(edits):
            path = copy / name
            with verify.edited(path, text.encode()), rejects(tested, label, reasons[path.suffix]):
                stack.report(previous, copy, modules)
        with verify.edited(copy / "SpillRun.olean", b""):
            with rejects(tested, "object", "changed data"):
                proof(previous, copy)
            with rejects(tested, "rebuild", "different proof rebuild"):
                prior.compare_proofs(out, copy)
        (copy / "unknown.log").write_bytes(b"")
        with rejects(tested, "inventory", "stack proof inventory"):
            proof(previous, copy)
    require(len(tested) == 24, "incomplete stack archive controls")
    return {"reader_changes": tested, "changed_bits": linked["changed_bits"],
            "timing_changes": stack_timing.controls(previous, root / "full")}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--independent", action="store_true", help="regenerate the 21 million input rows")
    parser.add_argument("--rebuilt", type=Path, help="fresh output from stack_verify.py")
    parser.add_argument("--controls", action="store_true", help="run proof and timing mutation checks")
    args = parser.parse_args()
    if args.controls:
        if args.independent or args.rebuilt is not None:
            parser.error("use --controls separately from --independent and --rebuilt")
        print(json.dumps(controls(args.archive), indent=2))
        raise SystemExit(0)
    print(json.dumps(check(args.archive, args.independent, args.rebuilt), indent=2, sort_keys=True, allow_nan=False))
