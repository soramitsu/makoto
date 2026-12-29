#!/usr/bin/env python3
"""Bind the indexed Lean batch induction to released adaptive Core.

Use a fresh output directory and a trusted Lean 4.30.0. Rebuild the
Delta and path proofs from source. Check typed executable syntax before
composing the selector, row and loop proofs. The generated row module
discharges the RowLaw premise for each implementation. No compiler,
solver or proof script from the archive is executed.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path

if __package__:
    from . import adaptive_core, adaptive_selector, delta_verify as base
else:
    import adaptive_core
    import delta_verify as base
    import adaptive_selector

HERE = Path(__file__).resolve().parent
require, expect = base.require, base.expect
PRINTS = base.module_plan("batch")


def project(program, previous, *, schedule="residual"):
    directory = base.ROWS
    return json.loads(base.project_core("adaptive", [program, previous], directory / "program.json",
                                        directory / "changes.json", directory / "variants.json", args=[schedule]))


def inputs(machine, archive, *, schedule="residual"):
    previous, digest = base.count_core.room.carry_core.read(archive / "delta-run/package")
    expect("Delta baseline", digest, base.DELTA_CORE)
    rows = adaptive_core.audit(machine, machine / "core-rows")
    variants = ["payment-first", "residual"]
    require(schedule in ("residual", "leading", "collected"), "unexpected load schedule")
    if schedule != "residual":
        variants.append(schedule)
    for name in variants:
        rows.update(adaptive_core.audit(machine, machine / name / "core-rows", names=(name,)))
    terms, projections = [], {}
    for name, report in rows.items():
        program, digest = base.count_core.room.carry_core.read(machine / name / "package")
        expect("release bound to row proof", digest, report["core"])
        order = name if name in ("leading", "collected") else "residual"
        report["batch"] = project(program, previous, schedule=order)
        terms.append(adaptive_selector.reify(program))
        projections[name] = json.loads(base.project_core("adaptive-terms", [program]))
        report["lean_terms_sha256"] = {key: sha256(term.encode()).hexdigest()
                                       for key, term in projections[name].items()}
    if schedule != "residual":
        # The schedule selects a distinct, exact caller grammar. It can
        # reuse the residual row theorem only after full term comparison.
        expect(schedule + " row terms", projections.pop(schedule), projections["residual"])
    require(len(set(terms)) == 1, "selectors differ")
    selector = f"""import AdaptiveSelector
namespace NiuePay.Selector
example : ({terms[0]} : Program) = released := by rfl
end NiuePay.Selector
"""
    module = base.project_core("adaptive-module", [projections], HERE / "AdaptiveBatchRows.lean.in",
                               HERE / "DeltaRow.lean.in")
    return rows, {"AdaptiveBatchIdentity": selector.encode(), "AdaptiveBatchRows": module}


def _modules(generated):
    return {name: generated[name] if name in generated else (HERE / (name + ".lean")).read_bytes()
            for name in PRINTS}


def build(machine, archive, out, lean_bin, *, schedule="residual"):
    require(not out.exists(), "use a fresh output directory")
    rows, generated = inputs(machine, archive, schedule=schedule)
    prev = base.build_induction(archive, out, lean_bin)
    modules = _modules(generated)
    for name, text in modules.items():
        (out / (name + ".lean")).write_bytes(text)
    result = base.verify.prove(modules, {}, out.resolve(), lean_bin.resolve())
    report = base.derivation("batch", out, modules, result["lean"], prior=prev, releases=rows)
    (out / "adaptive-batch.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("machine", "archive", "output", "lean-bin"):
        parser.add_argument("--" + option, type=Path, required=True)
    args = parser.parse_args()
    result = build(args.machine, args.archive, args.output, args.lean_bin)
    print("Releases", ", ".join(result["releases"]))
    print("Checked modules", result["total_modules"], "dependency reports", result["total_reports"])
    print("Trust assumptions in", args.output / "adaptive-batch.json")


if __name__ == "__main__":
    main()
