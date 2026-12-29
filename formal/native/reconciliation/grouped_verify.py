#!/usr/bin/env python3
"""Check the grouped release from five archived source and machine-code pairs.

Only read data from the bundle. Rebuild every import from source in a new
directory, checking each module before using it in a downstream proof.
See carry_run.py --variant grouped for the separate native replay and locked rebuild.
"""
import argparse
import json
from pathlib import Path
import shutil
import struct
import sys
import tempfile

if __package__:
    from . import grouped_core, carry_run, room_verify
else:
    import grouped_core
    import carry_run
    import room_verify

import mixes

HERE = Path(__file__).resolve().parent
verify = room_verify.verify
expect, require = room_verify.source.expect, verify.require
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
CALL_PLAN = json.loads((HERE / "batch_adapter/call.json").read_bytes())


def dependencies(path, namespace, targets, *, standalone=False):
    mode = "call-axioms" if standalone else "axioms"
    names = ["NiuePay." + namespace + "." + key for key in targets]
    lines = verify.run_checker(verify.arm.ADAPTER, [mode], [verify.encoded(names), path.read_text().encode()])
    return json.loads(lines)


def checked(name, out):
    if name == "GroupedEntry":
        return verify.arm.entry_axioms("grouped", out / "GroupedEntry.log")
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
    elif name == "AdapterCall":
        report["theorems"] = dependencies(out / "AdapterCall.log", "A64.AdapterCall",
                                          CALL_PLAN["targets"], standalone=True)
    return report


def check_adapter(image, out):
    start, target, raw = verify.arm.adapter_link(image)
    plan = verify.arm.adapter_project(start, target, raw)
    require(plan["start"] == hex(start), "wrong adapter")
    bl, = struct.unpack_from("<I", raw, 71 * 4)
    require(bl >> 26 == 0b100101 and
            start + 4 * (71 + verify.arm.signed(bl & 0x3ffffff, 26)) == target,
            "adapter BL does not reach batch")
    return bind_words(raw, out)


def bind_words(raw, out):
    sources = [out / (name + ".lean") for name in ("AdapterGuard", "DescriptorMemory", "AdapterExit")]
    return json.loads(verify.run_checker(verify.arm.ADAPTER, ["spans"], [raw], trailing=sources))


def generate_call(image, out, entry):
    """Feed the image snapshot shared by the entry observer and adapter lifter."""
    data = image.read_bytes()
    start, dest, raw = verify.arm.adapter_bytes(data)
    payload = verify.run_checker(verify.arm.ADAPTER, ["call-entry", str(start), str(dest)],
                                 [raw, data, verify.encoded(entry)], trailing=[HERE / "AdapterCall.lean.in"])
    header, module = payload.split(b"\n", 1)
    (out / "AdapterCall.lean").write_bytes(module)
    return json.loads(header)


def adapter_only(args):
    """Rebuild the grouped adapter, its callee entry and Lean imports."""
    out = args.output.absolute()
    out.mkdir()
    for name in CALL_PLAN["imports"]:
        shutil.copyfile(HERE / (name + ".lean"), out / (name + ".lean"))
    with tempfile.TemporaryDirectory(prefix="adapter-call-") as tmp:
        for name, digest in CALL_PLAN["images"].items():
            data = (args.archive / name / "measure").read_bytes()
            verify.run_checker(verify.arm.ADAPTER, ["pinned", digest], [data])
            (Path(tmp) / name).write_bytes(data)
        base, image = Path(tmp) / "run", Path(tmp) / "grouped-run"
        linked, _ = verify.arm.module(verify.arm.linked(base))
        (out / "Linked.lean").write_text(linked)
        start, dest, raw = verify.arm.adapter_link(base)
        wrapper = verify.run_checker(verify.arm.ADAPTER, ["wrapper", str(start), str(dest)],
                                     [raw], trailing=[HERE / "Wrapper.lean.in"])
        (out / "Wrapper.lean").write_bytes(wrapper)
        entry = verify.arm.entry("grouped", image, out, args.objdump)
        call = generate_call(image, out, entry)
    sources = verify.inventory(out)
    names = [*CALL_PLAN["imports"], "Linked", "Wrapper", "GroupedEntry", "AdapterCall"]
    modules = verify.prove_modules(names, out, args.lean_bin.absolute(), prove=prove)
    verify.run_checker(verify.arm.ADAPTER, ["sources"], [verify.encoded(sources)], trailing=[out])
    report = dict(images=CALL_PLAN["images"], call=call, entry=entry, source=sources, modules=modules)
    (out / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Checked", len(modules), "Lean modules.", json.dumps(call))


def generate(base, previous, current, out, objdump=None):
    raw = mixes.check_inputs(current, mixes.grouped_fixture(current))
    code, core = grouped_core.generate(current / "package", previous / "package")
    expect("baseline Core", core["baseline"], carry_run.RELEASES["room"]["core"])
    expect("projected sites", sum(core["sites"].values()), 450)
    expect("bounds checks", core["bounds_checks"], 16)
    entry = verify.arm.entry("grouped", current / "measure", out, objdump)
    loop, iteration = verify.arm.generated("grouped", raw, "GroupedIteration.lean.in")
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
    verify.check_driver(current, report, out)
    return report


def main():
    adapter = sys.argv[1:2] == ["--adapter"]
    if adapter:
        del sys.argv[1]
    p = argparse.ArgumentParser(description=adapter_only.__doc__ if adapter else __doc__)
    for name in ("archive", "output", "lean-bin"):
        p.add_argument("--" + name, type=Path, required=True)
    if not adapter:
        p.add_argument("--tools", type=Path, required=True)
    p.add_argument("--objdump", type=Path)
    args = p.parse_args()
    if adapter:
        return adapter_only(args)
    b, out = args.archive, args.output.absolute()
    out.mkdir()
    with tempfile.TemporaryDirectory(prefix="grouped-qualification-") as tmp:
        work = Path(tmp)
        earlier = room_verify.freeze(b / "run", b / "carry", b / "pay-run", b / "room-run",
                                     args.tools, work)
        current = shutil.copytree(b / "grouped-run", work / "grouped", symlinks=True)
        verify.inputs(current, args.tools, expected_obligations=carry_run.RELEASES["grouped"]["total"])
        base, carry, payment, previous = earlier
        names, report = room_verify.prepare(*earlier, out, work, args.objdump)
        report["grouped_projection"] = carry_run.project("grouped",
            current / "package", base, work / "expected-grouped", previous)
        report["grouped"] = generate(base, previous, current, out, args.objdump)
        for run in (carry, payment):
            expect("shared adapter", check_adapter(run / "measure", out), report["grouped"]["adapter"])
        report["source"] = verify.inventory(out)
    report["modules"] = verify.prove_modules(names + MODULES, out, args.lean_bin.absolute(), prove=prove)
    for name, digest in report["source"].items():
        expect("generated file " + name, mixes.digest(out / name), digest)
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Checked", len(report["modules"]), "modules and",
          report["grouped"]["entry"]["instructions"], "grouped ARM64 words.", out / "report.json")


if __name__ == "__main__":
    main()
