#!/usr/bin/env python3
"""Check the deferred caller archive offline, without executing retained code.

Run from a trusted checkout. The proof logs and hashes describe one
qualification. To rerun Lean and leanchecker, use caller_verify.py.
"""
import argparse
import json
from math import isclose
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import caller_prefix, caller_verify as caller, deferred_archive as prior
else:
    import caller_prefix
    import caller_verify as caller
    import deferred_archive as prior

verify, expect, require = caller.verify, caller.expect, caller.require
RESULTS = "eb9ce9a06eee9e98504758443c5008a988451f5c0e6c7b5a91efacb099f8d525"


def rebuilt(previous, out, modules):
    """All 31 previously qualified modules must be present byte for byte."""
    original = verify.inventory(previous / "proof")
    files = verify.inventory(out)
    added = {name + "." + ext for name in modules for ext in ("lean", "olean", "log")}
    require(not added.intersection(original), "caller shadows a batch module")
    require(set(files) == set(original) | added | {"caller-report.json"}, "caller proof inventory")
    for name, digest in original.items():
        require(files[name] == digest, "changed batch rebuild " + name)


def proof(previous, out):
    modules, meta = caller.generate(previous)
    rebuilt(previous, out, modules)
    batch = json.loads((previous / "proof/deferred-report.json").read_bytes())
    record = caller.report(out, modules, meta, batch)
    prior.compare(out / "caller-report.json", record)
    return {"modules": len(modules), "reports": sum(len(v["theorems"]) for v in record["modules"].values()),
            "calls": len(meta["image"]["calls"]), "closure_sha256": meta["image"]["sha256"],
            "adapter_sha256": meta["image"]["adapter_sha256"], "rejected": meta["controls"]["rejected"],
            "equivalent_widths": len(meta["controls"]["movz_widths"])}


def timings(previous, root):
    campaign = caller_prefix.check(previous, root / "chains", "chains")
    prior.compare(root / "comparison.json", campaign)
    expect("fresh and total pairs", [campaign["new_pairs"], campaign["pairs_including_previous"]],
           [3840, 18840])
    common = caller_prefix.repeatability(root)
    prior.compare(root / "repeatability.json", common)
    expect("pairs on common workloads", common["pairs"], 11520)
    result = {k: campaign[k] for k in ("controls", "new_pairs", "pairs_including_previous", "load_range")}
    result["passed_in_all_three"] = {}
    for key, control in common["controls"].items():
        for case, studies in control["cases"].items():
            actual = studies["chains"]
            expected = campaign["cases"][key][case]
            expect("delayed pairs", actual["over_twice_cpu"], expected["over_twice_cpu"])
            for clock in ("wall", "cpu"):
                a, b = actual[clock], expected[clock]
                expect("gate and wins", [a["passed"], a["wins"]], [b["passed"], b["wins"]])
                # The harness rounds each ratio before averaging the middle two.
                require(isclose(a["rust_over_makoto"], b["rust_over_makoto"], rel_tol=1e-15),
                        "different paired median")
        result["passed_in_all_three"][key] = {
            clock: control[clock]["passed_every_time"] for clock in ("wall", "cpu")}
    return result


def compare_proofs(retained, fresh):
    expected = verify.inventory(retained)
    actual = verify.inventory(fresh)
    require(expected.keys() == actual.keys(), "different proof rebuild inventory")
    for name, digest in expected.items():
        require(actual[name] == digest, "different proof rebuild " + name)
    return len(expected)


def check(root, independent=False, fresh=None):
    count = prior.delta_archive.room_archive.check_inventory(root)
    expect("retained caller qualification", prior.fingerprint(root), RESULTS)
    previous = root / "arm"
    earlier = prior.check(previous, independent)
    linked = proof(previous, root / "proof")
    combined = {key: earlier["proof"][key] + linked[key] for key in ("modules", "reports")}
    expect("combined proof", combined, {"modules": 61, "reports": 247})
    result = {"files": count, "source": earlier["source"], "correctness": earlier["correctness"],
              "batch": earlier["proof"], "caller": linked, "combined": combined,
              "previous_pairs": earlier["pairs"], "timing": timings(previous, root)}
    if fresh is not None:
        result["identical_rebuild_files"] = compare_proofs(root / "proof", fresh)
    return result


def controls(root):
    """Replay changes against the proof and trial readers in a disposable tree."""
    previous, out = root / "arm", root / "proof"
    modules, meta = caller.generate(previous)
    batch = json.loads((previous / "proof/deferred-report.json").read_bytes())
    rebuilt(previous, out, modules)
    prior.compare(out / "caller-report.json", caller.report(out, modules, meta, batch))
    clocks = root / "chains/study/comparisons/delta"
    sources = {name: text.decode() for name, text in modules.items()}
    edits = json.loads(caller.trajectory.run_checker(
        caller.CHECKER, ["reader"], [caller.trajectory.encoded(meta), caller.trajectory.encoded(sources)],
        trailing=[out / "DeferredSequence.log", clocks / "first/trials.csv", clocks / "chain/first/trials.csv"]))
    tested = []
    reject = caller_prefix.rejects
    with TemporaryDirectory(prefix="caller-tests-") as temp:
        work = Path(temp)
        copy = shutil.copytree(out, work / "proof")
        compare_proofs(out, copy)
        for filename, label, text in edits["proof"]:
            reason = "source differs" if filename.endswith(".lean") else "unexpected dependencies"
            with verify.edited(copy / filename, text.encode()), reject(tested, label, reason):
                caller.report(copy, modules, meta, batch)
        obj = copy / "DeferredImage.olean"
        with verify.edited(obj, obj.read_bytes() + b" "), reject(tested, "object", "changed data"):
            prior.compare(copy / "caller-report.json", caller.report(copy, modules, meta, batch))
        with verify.edited(obj, b""), reject(tested, "rebuild object", "different proof rebuild"):
            compare_proofs(out, copy)
        with verify.edited(copy / "DeferredCode.olean", b""), reject(tested, "batch", "changed batch rebuild"):
            rebuilt(previous, copy, modules)
        (copy / "extra.log").write_bytes(b"")
        with reject(tested, "inventory", "caller proof inventory"):
            rebuilt(previous, copy, modules)
        with reject(tested, "schedule", "bound caller"):
            caller.report(copy, modules, edits["schedule"], batch)
        trial = work / "trial.csv"
        for reason, label, text in edits["clocks"]:
            trial.write_text(text)
            with reject(tested, label, reason):
                caller_prefix.clocks(trial, label in ("length", "duration"))
        tied = caller_prefix.summary(edits["tie"])
        require(tied["wall"]["rust_over_makoto"] > 1 and not tied["wall"]["passed"]
                and not tied["cpu"]["passed"], "changed strict gate")
    require(len(tested) == 17, "incomplete caller controls")
    return {"reader_changes": tested, "timing_changes": caller_prefix.controls(previous, root / "chains", "chains"),
            "rejected_bits": meta["controls"]["rejected"],
            "equivalent_bits": len(meta["controls"]["movz_widths"]),
            "lean_instruction_edits": len(meta["controls"]["lean_edits"])}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--independent", action="store_true", help="regenerate 21 million input rows")
    parser.add_argument("--rebuilt", type=Path, help="compare an independent caller_verify.py output byte for byte")
    parser.add_argument("--controls", action="store_true", help="run proof and timing mutation checks")
    args = parser.parse_args()
    if args.controls:
        if args.independent or args.rebuilt is not None:
            parser.error("use --controls separately from --independent and --rebuilt")
        print(json.dumps(controls(args.archive), indent=2))
        raise SystemExit(0)
    print(json.dumps(check(args.archive, args.independent, args.rebuilt), sort_keys=True, indent=2, allow_nan=False))
