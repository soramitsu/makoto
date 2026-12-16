#!/usr/bin/env python3
"""Replay the payment release, then compare three Core translations and three ARM64 bodies."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import tempfile

if __package__:
    from . import (arm, carry_run, compare_batches, execution, pay_arm, pay_arm_tests,
                   pay_core, source, verify)
else:
    import arm
    import carry_run
    import compare_batches
    import execution
    import pay_arm
    import pay_arm_tests
    import pay_core
    import source
    import verify

import pay
import mixes

HERE = Path(__file__).resolve().parent
CORE = "sha256:b5e12f68865b0199ad9f35fbeab4a7ed77a954f93d7f940f4e7fe618c23e05ba"
TREE = "sha256:cf2b17dc29754973b27d696c410a7b042d871c98688921f93af0aa5532a0ecfa"
TOTAL = 1162
GOALS = {"add_wide": 14, "record_one": 512, "record_batch": 366}
BASE = "0f04084d4511a3f8b3e2a174f913d31bfe2f5ba7ecafb735d7304d7ac31accbf"
RECEIPT = "6e20f006cdb47aa6dbf0bf9707b74eb0fdf2512471c8440b45b2aa4fb93806df"


def compare_goals(before, after):
    """Account for every goal, including changed statements under surviving IDs."""
    def index(receipt):
        return {p["id"]: [p["class"], p["goal"], p["depends_on"]] for p in receipt["obligations"]}

    old, new = index(before), index(after)
    both = old.keys() & new.keys()
    changed = sorted(k for k in both if old[k] != new[k])
    added, removed = sorted(new.keys() - both), sorted(old.keys() - both)
    affected = tuple("reconciliation::" + name + "#" for name in GOALS)
    arm.require(all(k.startswith(affected) for k in added + removed), "unexpected new or missing ID")
    source.expect("goal counts", [len(both), len(changed), len(added), len(removed)],
                  [714, 315, 448, 130])
    # The new ensures clauses also affect existing callers and examples.
    # Pin their complete ordered statements, dependencies and evidence.
    source.expect("baseline receipt", verify.digest(source.canonical(before)), BASE)
    source.expect("payment receipt", verify.digest(source.canonical(after)), RECEIPT)
    return {"unchanged": len(both) - len(changed), "changed": changed,
            "removed": removed, "added": added}


def check_source(package, base, expected):
    return carry_run.project(package, base, expected, pay.prepare, "payment", CORE, TREE, TOTAL,
                             GOALS, compare_goals)


def generate(base, carry, root, out):
    names, report = compare_batches.join(base, carry, out)
    raw = mixes.check_inputs(root, mixes.pay_fixture(root))
    entry, iteration, proof = pay_arm.lift(raw)
    core, proof["core"] = pay_core.generate(root / "package", base / "package", True)
    source.expect("payment projection", proof["core"]["core"], CORE)
    linked = (HERE / "PayLinked.lean.in").read_text(encoding="utf-8")
    linked = linked.replace("@ENTRY@", entry).replace("@ITERATION@", iteration)
    machine, proof["execution"] = execution.serialize(raw, entry, iteration, "PayExecution.lean.in")
    controls, proof["controls"] = pay_arm_tests.module(raw)
    compare_batches.check_driver(root, proof, out)
    for name, text in [("PayCore", core), ("PayLinked", linked),
                       ("PayExecution", machine), ("PayControls", controls)]:
        (out / (name + ".lean")).write_text(text, encoding="utf-8")
        names.append(name)
    for name in ("ByteBatch", "RecordMemory", "PayBridge"):
        shutil.copyfile(HERE / (name + ".lean"), out / (name + ".lean"))
        names.append(name)
    report["payment"] = proof
    report["source"] = verify.inventory(out)
    for label, directory in [("original", base), ("carry", carry), ("payment", root)]:
        report[label]["manifest_sha256"] = verify.digest((directory / "manifest.json").read_bytes())
    return names, report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("base", "carry", "archive", "tools", "output", "lean-bin"):
        p.add_argument("--" + arg, type=Path, required=True)
    args = p.parse_args()
    out = args.output.absolute()
    out.mkdir()
    with tempfile.TemporaryDirectory(prefix="pay-audit-") as tmp:
        work = Path(tmp)
        tools = work / "tools"
        tools.mkdir()
        for name in ("kamotsu", "makotoc"):
            shutil.copy2(args.tools / name, tools / name)
        base, carry, root = [shutil.copytree(src, work / name, symlinks=True)
                             for src, name in [(args.base, "base"), (args.carry, "carry"),
                                               (args.archive, "payment")]]
        verify.inputs(base, tools)
        verify.inputs(carry, tools, expected_obligations=carry_run.TOTAL)
        carry_run.check_source(carry / "package", base, work / "expected-carry")
        verify.inputs(root, tools, expected_obligations=TOTAL)
        check_source(root / "package", base, work / "expected")
        names, proof = generate(base, carry, root, out)
        with ThreadPoolExecutor(max_workers=1) as pool:
            replay = pool.submit(carry_run.check, root, base, tools, work / "replay",
                                 expected_obligations=TOTAL, project_source=check_source)
            proof["modules"] = compare_batches.build(names, out, args.lean_bin.absolute())
            report = replay.result()
        source.expect("linked function", report["rebuild"]["function_sha256"],
                      proof["payment"]["execution"]["sha256"])
        report["proof"] = proof
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Checked payment release and", len(names), "Lean modules", out / "report.json")


if __name__ == "__main__":
    main()
