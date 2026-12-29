#!/usr/bin/env python3
"""Regenerate the deferred maintenance proof from checked release inputs.

Build only local Lean sources and their generated projections in a fresh
directory. The archive supplies data, including tool hashes, never executables.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import count_verify, delta_checked, delta_columns, delta_core, delta_row, carry_run
else:
    import count_verify
    import delta_checked
    import delta_columns
    import delta_core
    import delta_row
    import carry_run

import delta
import mixes

HERE = Path(__file__).resolve().parent
verify, expect, require = count_verify.verify, count_verify.expect, count_verify.require
MANIFESTS = {
    "run": "68298d71ee374b2caab39110fe529c951b9d70de00628c3858196216f8d623de",
    "count-run": "e7f6a5ba3f610795f842d41e04800fcb233eb31e89c9fb751bda79a98ef2f327",
    "delta-run": "e0676329e6faa0ad46b6b46fbca14def0bcfb84dfa90a65da9e36da843bf061d",
}
PRINTS = {
    "Batch": ("Batch", "recordBatchPure Machine.returns.unique Exact.every recordBatch "
              "Exact.bounds Exact.projection"),
    "Spec": ("Batch", ""),
    "Headroom": ("Batch", "hasRoom_iff roomStepEq roomRemaining roomFast headroomBatch"),
    "Totals": ("Batch", "batchResult Exact.totals Exact.validRows Exact.conserves"),
    "DeltaLedger": ("Batch.DeltaLedger", "creditExact mergeExact capacity Live.next Live.receipts "
                    "Live.amounts Live.restore status accepted exactScan batch"),
    "DeltaPublish": ("Batch.DeltaPublish", "guardEq initialEq mergeEq safe refusal success"),
    "DeltaExecution": ("Batch.DeltaExecution", "heads completed stopped exactRun batch"),
    "DeltaRow": ("Batch.DeltaRow", "addEq rowEq liveEq"),
    "DeltaBatch": ("Batch.DeltaBatch", "rowCall loopEq runEq batch exact_iff sums"),
    "DeltaColumns": ("Batch.DeltaColumns", "validShape invalidShape reads stopped slowReads slowStopped"),
    "DeltaInput": ("Batch.DeltaInput", "loopEq invalid selected fallback batch noFault"),
    "DeltaChecked": ("Batch.DeltaChecked", "addEq rowEq"),
    "DeltaTotal": ("Batch.DeltaTotal", "heads completed stopped exactRun batch"),
    "DeltaStream": ("Batch.DeltaStream", "extend chunks regroup retry"),
}


def source(root):
    for name, total, fixture in (("run", 844, mixes.rebuilt_fixture),
                                 ("count-run", carry_run.RELEASES["count"]["total"], mixes.count_fixture),
                                 ("delta-run", carry_run.RELEASES["delta"]["total"], delta.fixture)):
        base = root / name
        expect(name + " manifest", mixes.digest(base / "manifest.json"), MANIFESTS[name])
        verify.inputs(base, root / "tools", expected_obligations=total)
        mixes.check_inputs(base, fixture(base))
    with TemporaryDirectory(prefix="delta-source-") as tmp:
        return carry_run.project("delta", root / "delta-run/package", root / "run",
                                 Path(tmp) / "expected", root / "count-run")


def projections(root):
    args = (root / "delta-run/package", root / "count-run/package")
    terms, core = delta_core.generate(*args)
    row, detail = delta_row.generate(*args)
    columns, reads = delta_columns.generate(*args)
    checked, fallback = delta_checked.generate(*args)
    for key, info in (("row", detail), ("columns", reads), ("fallback", fallback)):
        expect(key + " program bindings", [info["core"], info["baseline"]],
               [core["core"], core["baseline"]])
        core[key] = info
    expect("projected rows", detail["sites"], {"add_room": 11, "record_room": 92})
    expect("projected reads", reads["sites"], {"record_batch": 79})
    expect("projected fallback", fallback["sites"], {"add_wide": 16, "record_one": 131})
    for label, count, names in (("Core", 60, core["controls"]), ("row", 16, detail["controls"]),
                                ("columns", 57, reads["controls"])):
        require(len(names) == len(set(names)) == count, "incomplete controls for " + label)
    expect("executable sites", [sum(core["sites"].values()), core["bounds_checks"],
                                reads["bounds_checks"]], [484, 16, 16])
    generated = {"DeltaPublish": terms, "DeltaRow": row, "DeltaColumns": columns,
                 "DeltaChecked": checked}
    modules = {name: (generated[name].encode() if name in generated
                      else (HERE / (name + ".lean")).read_bytes()) for name in PRINTS}
    return modules, core


def report(out, modules, core, lean):
    require(lean.startswith("Lean (version 4.30.0,"), "unexpected Lean toolchain")
    checked = {}
    for name, text in modules.items():
        require((out / (name + ".lean")).read_bytes() == text, name + " source differs")
        checked[name] = {
            "sha256": {ext: mixes.digest(out / (name + "." + ext))
                       for ext in ("lean", "olean", "log")},
            "theorems": count_verify.checked(name, out, prints=PRINTS),
        }
    return {"lean": lean, "manifests": MANIFESTS, "projection": core, "modules": checked}


def build(root, out, lean_bin):
    source(root)
    modules, core = projections(root)
    out.mkdir(parents=True)
    for name, text in modules.items():
        (out / (name + ".lean")).write_bytes(text)
    proved = verify.prove(modules, {}, out.resolve(), lean_bin.resolve())
    result = report(out, modules, core, proved["lean"])
    (out / "report.json").write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("archive", "output", "lean-bin"):
        parser.add_argument("--" + option, type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("use a fresh output directory")
    result = build(args.archive, args.output, args.lean_bin)
    print("Modules checked", len(result["modules"]))
    print("Dependency reports", sum(len(m["theorems"]) for m in result["modules"].values()))
