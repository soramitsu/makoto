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
    from . import count_verify, carry_run
else:
    import count_verify
    import carry_run

import delta
import mixes

HERE = Path(__file__).resolve().parent
verify, expect, require = count_verify.verify, count_verify.expect, count_verify.require
ROWS = HERE / "delta_rows"
DELTA_CORE = "sha256:22057d9b6fd941ca33830f4387c0885f78b795d2df7fb15e63a1fae5f154bb0e"
count_core = count_verify.count_core
PLAN = (HERE / "proof_series/derivations.json").read_bytes()
DERIVATIONS = json.loads(PLAN)
MANIFESTS = DERIVATIONS["manifests"]


def module_plan(stage):
    return {name: tuple(row) for name, row in DERIVATIONS[stage].items()}


PRINTS = module_plan("delta")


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


def project_core(mode, programs, *sources, args=()):
    return verify.run_checker("reconciliation/delta_rows", [mode, *args],
                              [count_core.source.canonical(p) for p in programs], trailing=sources)


def checked_module(program):
    return project_core("checked-release", [program], ROWS / "program.json",
                        HERE / "DeltaChecked.lean.in", HERE / "GroupedCore.lean.in")


def projections(root):
    program, digest = count_core.room.carry_core.read(root / "delta-run/package")
    previous, pinned = count_core.room.carry_core.read(root / "count-run/package")
    expect("delta Core", [digest, pinned], [DELTA_CORE, count_core.CORE])
    for key in ("package", "types"):
        expect("delta " + key, program[key], previous[key])
    count_core.room.compare(previous, previous, grouped=True, count_first=True)
    terms, core = json.loads(project_core(
        "publish", [program], ROWS / "program.json", ROWS / "changes.json", HERE / "DeltaPublish.lean.in"))
    bindings = {"core": digest, "baseline": pinned}
    core.update(bindings)
    checked = project_core("compare", [program, previous],
                           HERE / "DeltaChecked.lean.in", HERE / "GroupedCore.lean.in").decode()
    row, edits = json.loads(project_core("room", [program], HERE / "DeltaRow.lean.in", ROWS / "edits.json"))
    columns, changes, visits, bounds = json.loads(project_core("columns", [program], HERE / "DeltaColumns.lean.in"))

    def projected(*names):
        return {**bindings, "sites": {name: core["sites"][name] for name in names}}

    fallback = projected("add_wide", "record_one")
    detail = dict(projected("add_room", "record_room"), controls=[edit[0] for edit in edits])
    reads = {**bindings, "sites": {"record_batch": visits}, "bounds_checks": bounds,
             "controls": [edit[0] for edit in changes]}
    for key, info in (("row", detail), ("columns", reads), ("fallback", fallback)):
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


def derivation(stage, out, modules, lean, **metadata):
    """Bind trusted source bytes and this run's Lean observations in Makoto."""
    sources = {name: text.decode() for name, text in modules.items()}
    inputs = [PLAN, verify.encoded(sources), verify.encoded(dict(metadata, lean=lean))]
    return json.loads(verify.run_checker("reconciliation/proof_series", ["derive", stage],
                                         inputs, trailing=[out]))


def report(out, modules, core, lean):
    return derivation("delta", out, modules, lean, projection=core)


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


def build_induction(root, out, lean_bin):
    """Regenerate Delta, then check the conditional adaptive induction in the same directory."""
    require(not out.exists(), "use a fresh output directory")
    previous = build(root, out, lean_bin)
    modules = {name: (HERE / (name + ".lean")).read_bytes() for name in module_plan("induction")}
    for name, source in modules.items():
        (out / (name + ".lean")).write_bytes(source)
    proved = verify.prove(modules, {}, out.resolve(), lean_bin.resolve())
    record = derivation("induction", out, modules, proved["lean"], prior=previous)
    (out / "adaptive-induction.json").write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--induction", action="store_true", help=build_induction.__doc__)
    for option in ("archive", "output", "lean-bin"):
        parser.add_argument("--" + option, type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("use a fresh output directory")
    if args.induction:
        result = build_induction(args.archive, args.output, args.lean_bin)
        print("Delta Core", result["delta_core"])
        print("Checked modules", result["total_modules"], "dependency reports", result["total_reports"])
        print("Conditional on the four local path equations. See", args.output / "adaptive-induction.json")
    else:
        result = build(args.archive, args.output, args.lean_bin)
        print("Modules checked", len(result["modules"]))
        print("Dependency reports", sum(len(m["theorems"]) for m in result["modules"].values()))
