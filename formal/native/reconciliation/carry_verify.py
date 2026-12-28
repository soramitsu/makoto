#!/usr/bin/env python3
"""Prove the new Core and the linked ADDS/ADCS loop implement the original batch rule."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import tempfile

if __package__:
    from . import arm, carry_arm, carry_core, carry_run, core_row, source, verify
else:
    import arm
    import carry_arm
    import carry_core
    import carry_run
    import core_row
    import source
    import verify

import mixes

HERE = Path(__file__).resolve().parent


def generate(raw, package, base, output, controls):
    modules = ["Batch", "Spec", "Instructions", "Totals", "Linked", "CoreRow", "Decode",
               "Machine", "CarryCore", "CarryLinked", "CarryExecution"]
    for name in ("Batch", "Spec", "Instructions", "Totals", "Decode", "Machine"):
        shutil.copyfile(HERE / (name + ".lean"), output / (name + ".lean"))
    baseline = base / "package"
    source.check(baseline)
    linked, _ = arm.module(arm.linked(base / "measure"))
    (output / "Linked.lean").write_text(linked, encoding="utf-8")
    core, _ = core_row.generate(baseline, False)
    (output / "CoreRow.lean").write_text(core, encoding="utf-8")
    entry, iteration, report = carry_arm.lift(raw)
    candidate, report["core"] = carry_core.generate(package, baseline, controls)
    (output / "CarryCore.lean").write_text(candidate, encoding="utf-8")
    code = (HERE / "CarryLinked.lean.in").read_text(encoding="utf-8")
    code = code.replace("@ENTRY@", entry).replace("@ITERATION@", iteration)
    (output / "CarryLinked.lean").write_text(code, encoding="utf-8")
    code, report["execution"] = arm.batch_module("image", raw, "CarryExecution.lean.in", entry, iteration)
    (output / "CarryExecution.lean").write_text(code, encoding="utf-8")
    if controls:
        tests, report["controls"] = arm.batch_module("carry", raw, "CarryControls.lean.in")
        (output / "CarryControls.lean").write_text(tests, encoding="utf-8")
        modules.append("CarryControls")
    report["source"] = verify.inventory(output)
    return modules, report


def join(base, new, out):
    raw = mixes.check_inputs(new, mixes.carry_fixture(new))
    names, carry = generate(raw, new / "package", base, out, False)
    shared = verify.inventory(out)
    original, first = verify.generate(base / "measure", out, False)
    extra = ["Bridge", "ColumnMemory"]
    labels = "\n".join(names + original + extra).encode()
    modules = verify.schedule("join", verify.encoded(shared), verify.encoded(verify.inventory(out)), labels)
    verify.check_driver(new, carry, out)
    for report in (first, carry):
        report.pop("source")
    for name in extra:
        shutil.copyfile(HERE / (name + ".lean"), out / (name + ".lean"))
    return modules.decode().splitlines(), {
        "original": first, "carry": carry, "source": verify.inventory(out)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("archive", "base", "tools", "output", "lean-bin"):
        p.add_argument("--" + arg, type=Path, required=True)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--mutations", action="store_true")
    mode.add_argument("--compare", action="store_true",
                      help="compare the original and carry proofs without locked rebuilds")
    args = p.parse_args()
    out = args.output.absolute()
    out.mkdir()
    with tempfile.TemporaryDirectory(prefix="carry-audit-") as tmp:
        work = Path(tmp)
        # Freeze both inputs before launching the two independent checks.
        base = shutil.copytree(args.base, work / "base", symlinks=True)
        root = shutil.copytree(args.archive, work / "archive", symlinks=True)
        verify.inputs(base, args.tools)
        verify.inputs(root, args.tools, expected_obligations=carry_run.TOTAL)
        carry_run.check_source(root / "package", base, work / "expected")
        if args.compare:
            names, report = join(base, root, out)
            for label, folder in (("original", base), ("carry", root)):
                report[label]["manifest_sha256"] = verify.digest((folder / "manifest.json").read_bytes())
            report["modules"] = verify.prove_modules(names, out, args.lean_bin.absolute())
            (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
            print("Checked", len(names), "modules", out / "report.json")
            return
        raw = arm.linked(root / "measure")
        with ThreadPoolExecutor(max_workers=1) as pool:
            replay = pool.submit(carry_run.check, root, base, args.tools, work / "replay")
            modules, proof = generate(raw, root / "package", base, out, args.mutations)
            verify.prove(modules, proof, out, args.lean_bin.absolute())
            report = replay.result()
        arm.require(proof["execution"]["sha256"] == report["rebuild"]["function_sha256"],
                    "carry function changed on rebuild")
        report["proof"] = proof
    (out / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n",
                                     encoding="utf-8")
    print("Checked the carry release and both machines", out / "report.json")


if __name__ == "__main__":
    main()
