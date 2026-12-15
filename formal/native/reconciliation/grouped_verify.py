#!/usr/bin/env python3
"""Check the grouped release from five archived source and machine-code pairs.

Only read data from the bundle. Rebuild every import from source in a new
directory, checking each module before using it in a downstream proof.
See grouped_run.py for the separate native replay and locked rebuild.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import struct
import tempfile

if __package__:
    from . import grouped_arm, grouped_core, grouped_iteration, grouped_run, room_verify
else:
    import grouped_arm
    import grouped_core
    import grouped_iteration
    import grouped_run
    import room_verify

import mixes

HERE = Path(__file__).resolve().parent
room_run = room_verify.room_run
compare_batches = room_verify.compare_batches
verify = room_verify.verify
expect, require = room_verify.source.expect, verify.require
PARTS = (("AdapterGuard", "guardWords", 0, 34),
         ("DescriptorMemory", "adapterWords", 34, 71),
         ("AdapterExit", "returnWords", 72, 77))
FRAME = "linkedSlots slotAddress preserveCaller transferBytes spillDomain blockBytes headSpills saveRestore"
PRINTS = {
    "FrameBytes": ("", ""),
    "FrameMemory": ("A64.Room.FrameMemory", FRAME),
    "GroupedFrame": ("A64.Grouped.FrameMemory", FRAME + " reloadTotals storePointers"),
    "GroupedReturns": ("A64.Grouped", "lastEdge everyCall"),
    "GroupedWriteback": ("A64.Grouped.Writeback", "onlyCallerStores linkedBlock liveTransfers "
                          "exactWriteback liveWriteback returnedBytes liveReturn completeBank"),
    "GroupedTrace": ("A64.Grouped.Trace", "entryProjection rowProjection entryTrace rowTrace"),
    "GroupedStores": ("A64.Grouped", "actualReturn malformed Stored.bytes physicalCall "
                       "physicalMillion storedMillion"),
    "GroupedCore": ("Batch", "groupedRecordEq groupedRoomRecordEq groupedCoreMachineEq groupedCoreBatch"),
    "GroupedIteration": ("A64.Grouped", "headRoundTrip liftedFast liftedSlow"),
    "GroupedExecution": ("A64.Grouped", "sameIteration sameMachine execution"),
    "GroupedLedger": ("A64.Grouped", "byteInputs byteCall sameCalls million validMillion"),
    "DescriptorMemory": ("A64.DescriptorMemory", "Columns.read prepare outsideFrame readback "
                         "Descriptors.decode backingAfter stable stackArgument descriptorLoads "
                         "adapterTransfer locations"),
    "AdapterExit": ("A64.AdapterExit", "restore adapterReturn"),
    "AdapterGuard": ("A64.AdapterGuard", "guardResult guardedTransfer guardedReturn"),
}
GENERATED = ("GroupedEntry", "GroupedIteration", "GroupedCore")
MODULES = ["GroupedEntry", *PRINTS]


def checked(name, out):
    if name == "GroupedEntry":
        return grouped_arm.checked_axioms(out)
    namespace, targets = PRINTS[name]
    text = (out / (name + ".log")).read_text()
    require("error:" not in text and "sorry" not in text, "incomplete proof in " + name)
    messages = []
    for target in targets.split():
        prefix = f"'NiuePay.{namespace}.{target}' "
        lines = [s for s in text.splitlines() if s.startswith(prefix)]
        require(len(lines) == 1 and lines[0][len(prefix):] in (
            "does not depend on any axioms", "depends on axioms: [propext]",
            "depends on axioms: [propext, Quot.sound]",
            "depends on axioms: [propext, Classical.choice, Quot.sound]"), "unexpected proof " + target)
        messages.append(lines[0])
    return messages


def prove(names, report, out, lean_bin):
    [name] = names
    verify.prove(names, report, out, lean_bin)
    if name in MODULES:
        report["theorems"] = checked(name, out)
    return report


def check_adapter(image, out):
    # wrapper.lift also checks the omitted BL at PC 71, including its target.
    wrapper = verify.wrapper
    start, target, raw = wrapper.linked(image)
    require(len(raw) == 77 * 4 and wrapper.lift(image)["start"] == hex(start), "wrong adapter")
    bl, = struct.unpack_from("<I", raw, 71 * 4)
    require(bl >> 26 == 0b100101 and
            start + 4 * (71 + verify.arm.signed(bl & 0x3ffffff, 26)) == target,
            "adapter BL does not reach batch")
    return bind_words(raw, out)


def bind_words(raw, out):
    require(len(raw) == 77 * 4, "wrong wrapper extent")
    report = {}
    for module, decl, first, end in PARTS:
        text = (out / (module + ".lean")).read_text()
        [values] = re.findall(r"def " + decl + r" : List Nat := \[([^\]]+)\]", text)
        actual = [int(token.strip(), 0) for token in values.split(",") if token.strip()]
        data = raw[first * 4:end * 4]
        require(len(actual) == end - first, "wrong number of words in " + module)
        encoded = struct.pack("<" + "I" * len(actual), *actual)
        require(encoded == data, module + " linked words changed")
        report[decl] = {"first": first, "words": len(actual), "sha256": verify.digest(data)}
    return report


def generate(base, previous, current, out, objdump=None):
    raw = mixes.check_inputs(current, mixes.grouped_fixture(current))
    code, core = grouped_core.generate(current / "package", previous / "package")
    expect("baseline Core", core["baseline"], room_run.CORE)
    expect("projected sites", sum(core["sites"].values()), 450)
    expect("bounds checks", core["bounds_checks"], 16)
    entry = grouped_arm.generate(current / "measure", out, objdump)
    loop, iteration = grouped_iteration.generate(raw)
    expect("loop bytes", iteration["sha256"], entry["body_sha256"])
    expect("loop sites", iteration["sites"], 208)
    expect("function extent", entry["instructions"], 280)
    expect("Core controls", len(core["controls"]), 12)
    (out / "GroupedCore.lean").write_text(code)
    (out / "GroupedIteration.lean").write_text(loop)
    for name in MODULES:
        if name not in GENERATED:
            shutil.copyfile(HERE / (name + ".lean"), out / (name + ".lean"))
    adapter = check_adapter(current / "measure", out)
    for older in (previous, base):
        expect("shared adapter", check_adapter(older / "measure", out), adapter)
    report = {"manifest_sha256": mixes.digest(current / "manifest.json"), "core": core,
              "entry": entry, "iteration": iteration, "adapter": adapter}
    compare_batches.check_driver(current, report, out)
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("archive", "tools", "output", "lean-bin"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--objdump", type=Path)
    args = p.parse_args()
    b, out = args.archive, args.output.absolute()
    out.mkdir()
    with tempfile.TemporaryDirectory(prefix="grouped-qualification-") as tmp:
        work = Path(tmp)
        earlier = room_verify.freeze(b / "run", b / "carry", b / "pay-run", b / "room-run",
                                     args.tools, work)
        current = shutil.copytree(b / "grouped-run", work / "grouped", symlinks=True)
        verify.inputs(current, args.tools, expected_obligations=grouped_run.TOTAL)
        base, carry, payment, previous = earlier
        names, report = room_verify.prepare(*earlier, out, work, args.objdump)
        report["grouped_projection"] = grouped_run.check_source(
            current / "package", base, work / "expected-grouped", previous)
        report["grouped"] = generate(base, previous, current, out, args.objdump)
        for run in (carry, payment):
            expect("shared adapter", check_adapter(run / "measure", out), report["grouped"]["adapter"])
        report["source"] = verify.inventory(out)
    report["modules"] = compare_batches.build(names + MODULES, out, args.lean_bin.absolute(), prove=prove)
    for name, digest in report["source"].items():
        expect("generated file " + name, mixes.digest(out / name), digest)
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Checked", len(report["modules"]), "modules and",
          report["grouped"]["entry"]["instructions"], "grouped ARM64 words.", out / "report.json")


if __name__ == "__main__":
    main()
