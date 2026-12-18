#!/usr/bin/env python3
"""Rebuild the conditional adaptive induction over the pinned Delta Core.

Use a trusted Lean 4.30.0 installation. The archive is data only. Regenerate
the four Core projections and check every module in a fresh directory.
This command does not accept SMT results or executable path summaries as
Lean certificates. Adaptive.Equations remains an explicit hypothesis.
"""
import argparse
from pathlib import Path

if __package__:
    from . import deferred_verify as deferred
else:
    import deferred_verify as deferred

HERE = Path(__file__).resolve().parent
base = deferred.base
PRINTS = {
    "DeferredSpec": deferred.PRINTS["DeferredSpec"],
    "DeferredLoop": deferred.PRINTS["DeferredLoop"],
    "AdaptiveInduction": ("A64.Adaptive", "row advance simulation agreementRead agreement "
                          "independent batch immediate chunks regroup retry "
                          "Controls.consistent Controls.thresholds Controls.separate"),
}


def build(root: Path, out: Path, lean_bin: Path):
    deferred.require(not out.exists(), "use a fresh output directory")
    typed = base.build(root, out, lean_bin)
    modules = {name: (HERE / (name + ".lean")).read_bytes() for name in PRINTS}
    for name, source in modules.items():
        (out / (name + ".lean")).write_bytes(source)
    result = deferred.verify.prove(modules, {}, out.resolve(), lean_bin.resolve())
    deferred.expect("Lean version", result["lean"], typed["lean"])
    checked = {}
    for name, source in modules.items():
        deferred.require((out / (name + ".lean")).read_bytes() == source, name + " source differs")
        checked[name] = {
            "sha256": {ext: base.mixes.digest(out / (name + "." + ext)) for ext in ("lean", "olean", "log")},
            "theorems": base.count_verify.checked(name, out, prints=PRINTS),
        }
    report = {
        "lean": typed["lean"],
        "delta_core": typed["projection"]["core"],
        "delta_report_sha256": base.mixes.digest(out / "report.json"),
        "modules": checked,
        "total_modules": len(typed["modules"]) + len(checked),
        "total_reports": sum(len(module["theorems"]) for group in (typed["modules"], checked)
                             for module in group.values()),
        "hypotheses": [
            "Adaptive.Equations for entry, regular, mixed and checked paths",
            "Row count equals kind length for valid shapes, and reached input reads agree",
            "Each stream chunk has at most 65535 rows",
        ],
        "outside": "Binding machine code to these equations, sampling reads, memory layout and ABI",
    }
    (out / "adaptive-induction.json").write_bytes(deferred.encoded(report))
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True, help="7f2d9dfc-delta-arm/validation")
    parser.add_argument("--output", type=Path, required=True, help="new proof directory")
    parser.add_argument("--lean-bin", type=Path, required=True, help="trusted Lean 4.30.0 bin directory")
    args = parser.parse_args()
    report = build(args.archive, args.output, args.lean_bin)
    print("Delta Core", report["delta_core"])
    print("Checked modules", report["total_modules"], "dependency reports", report["total_reports"])
    print("Conditional on the four local path equations. See", args.output / "adaptive-induction.json")


if __name__ == "__main__":
    main()
