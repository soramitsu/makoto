#!/usr/bin/env python3
"""Replay the payment release, then compare three Core translations and three ARM64 bodies."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import tempfile

if __package__:
    from . import (arm, carry_run, carry_verify,
                   pay_core, source, verify)
else:
    import arm
    import carry_run
    import carry_verify
    import pay_core
    import source
    import verify

import mixes

HERE = Path(__file__).resolve().parent
CORE = carry_run.RELEASES["payment"]["core"]
TOTAL = carry_run.RELEASES["payment"]["total"]


def check_source(package, base, expected):
    return carry_run.project("payment", package, base, expected, base)


def generate(base, carry, root, out):
    names, report = carry_verify.join(base, carry, out)
    raw = mixes.check_inputs(root, mixes.pay_fixture(root))
    linked, (entry, iteration, proof) = arm.generated("payment", raw, "PayLinked.lean.in")
    core, proof["core"] = pay_core.generate(root / "package", base / "package", True)
    source.expect("payment projection", proof["core"]["core"], CORE)
    machine, proof["execution"] = arm.batch_module("image", raw, "PayExecution.lean.in", entry, iteration)
    controls, proof["controls"] = arm.batch_module("pay", raw, "PayControls.lean.in")
    verify.check_driver(root, proof, out)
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
            proof["modules"] = verify.prove_modules(names, out, args.lean_bin.absolute())
            report = replay.result()
        source.expect("linked function", report["rebuild"]["function_sha256"],
                      proof["payment"]["execution"]["sha256"])
        report["proof"] = proof
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Checked payment release and", len(names), "Lean modules", out / "report.json")


if __name__ == "__main__":
    main()
