#!/usr/bin/env python3
"""Prove the new Core and the linked ADDS/ADCS loop implement the original batch rule."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import tempfile

if __package__:
    from . import arm, carry_arm, carry_core, carry_run, core_row, execution, source, verify
else:
    import arm
    import carry_arm
    import carry_core
    import carry_run
    import core_row
    import execution
    import source
    import verify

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
    code, report["execution"] = execution.serialize(raw, entry, iteration, "CarryExecution.lean.in")
    (output / "CarryExecution.lean").write_text(code, encoding="utf-8")
    if controls:
        if __package__:
            from . import carry_arm_tests
        else:
            import carry_arm_tests
        tests, report["controls"] = carry_arm_tests.module(raw)
        (output / "CarryControls.lean").write_text(tests, encoding="utf-8")
        modules.append("CarryControls")
    report["source"] = verify.inventory(output)
    return modules, report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("archive", "base", "tools", "output", "lean-bin"):
        p.add_argument("--" + arg, type=Path, required=True)
    p.add_argument("--mutations", action="store_true")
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
