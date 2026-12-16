#!/usr/bin/env python3
"""Prove the linked capacity release against Core and three earlier ARM64 releases.

Use room_run.py for independent certificate replay and clean locked builds.
This audit recompiles all Lean imports from source. Never load an archived
object as a proof module or execute a benchmark during qualification.
"""
import argparse
import json
from pathlib import Path
import shutil
import tempfile

if __package__:
    from . import (carry_run, compare_batches, pay_verify, room_arm, room_core, room_iteration,
                   room_run, source, verify)
else:
    import carry_run
    import compare_batches
    import pay_verify
    import room_arm
    import room_core
    import room_iteration
    import room_run
    import source
    import verify

import mixes

HERE = Path(__file__).resolve().parent


def generate(base, carry, payment, root, out, objdump=None):
    names, audit = pay_verify.generate(base, carry, payment, out)
    image = root / "measure"
    raw = mixes.check_inputs(root, mixes.room_fixture(root))
    core, record = room_core.generate(root / "package", payment / "package", True)
    source.expect("projected Core", record["core"], room_run.CORE)
    source.expect("executable sites", sum(record["sites"].values()), 452)
    source.expect("bounds checks", record["bounds_checks"], 16)
    entry = room_arm.generate(image, out, objdump)
    loop, paths = room_iteration.generate(raw)
    source.expect("loop bytes", paths["sha256"], entry["body_sha256"])
    source.expect("full loop coverage", paths["sites"], 214)
    source.expect("linked function", entry["instructions"], 290)
    report = {"manifest_sha256": mixes.digest(root / "manifest.json"),
              "core": record, "entry": entry, "iteration": paths}
    compare_batches.check_driver(root, report, out)
    for name in ("Headroom", "RoomBridge", "RoomEntryControls", "RoomExecution",
                 "RoomMemory", "RoomWriteback", "RoomReturns", "RoomTrace", "RoomStores",
                 "RoomComplete", "RoomLedger"):
        shutil.copyfile(HERE / (name + ".lean"), out / (name + ".lean"))
        names.append(name)
    for name, text in [("RoomCore", core), ("RoomIteration", loop)]:
        (out / (name + ".lean")).write_text(text)
        names.append(name)
    names.append("RoomEntry")
    audit["capacity"] = report
    audit["source"] = verify.inventory(out)
    return names, audit


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("base", "carry", "payment", "archive", "tools", "output", "lean-bin"):
        p.add_argument("--" + arg, type=Path, required=True)
    p.add_argument("--objdump", type=Path, help="trusted llvm-objdump executable")
    args = p.parse_args()
    out = args.output.absolute()
    out.mkdir()
    with tempfile.TemporaryDirectory(prefix="room-qualification-") as tmp:
        work = Path(tmp)
        inputs = freeze(args.base, args.carry, args.payment, args.archive, args.tools, work)
        names, report = prepare(*inputs, out, work, args.objdump)
    report["modules"] = compare_batches.build(names, out, args.lean_bin.absolute())
    for name, digest in report["source"].items():
        source.expect("generated file " + name, mixes.digest(out / name), digest)
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Checked", len(names), "modules from source and", report["capacity"]["entry"]["instructions"],
          "ARM64 words.", out / "report.json")


def freeze(base, carry, payment, capacity, tools, work):
    inputs = []
    for label, src, total in [
        ("original", base, 844), ("carry", carry, carry_run.TOTAL),
        ("payment", payment, pay_verify.TOTAL), ("capacity", capacity, room_run.TOTAL),
    ]:
        local = shutil.copytree(src, work / label, symlinks=True)
        verify.inputs(local, tools, expected_obligations=total)
        inputs.append(local)
    return inputs


def prepare(base, carry, payment, root, out, work, objdump=None):
    carry_run.check_source(carry / "package", base, work / "expected-carry")
    projection = room_run.check_source(root / "package", base, work / "expected", payment)
    names, report = generate(base, carry, payment, root, out, objdump)
    report["projection"] = projection
    return names, report


if __name__ == "__main__":
    main()
