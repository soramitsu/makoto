#!/usr/bin/env python3
"""Build the deferred caller and batch proofs from trusted local sources.

The argument --archive is the retained 7f2d9dfc-delta-arm directory.
No compiled object or tool in the archive is used as an executable input.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess

if __package__:
    from . import deferred_verify as arm, trajectory
else:
    import deferred_verify as arm
    import trajectory

HERE = Path(__file__).resolve().parent
require, expect, verify = arm.require, arm.expect, arm.verify
base, closure = arm.base, arm.closure_verify
D = "A64.Deferred."
PRINTS = {
    "Instructions": ("Batch", ""),
    "Decode": ("A64", ""),
    "Machine": ("A64", ""),
    "Wrapper": ("Batch", "wrapperGuard validRange.addresses"),
    "Timed": ("Batch", ""),
    "ColumnMemory": ("A64.ColumnMemory", "selectedRow indexedTransfer afterWrites afterStore"),
    "RecordMemory": ("A64.RecordMemory", "inputLoad orderedWriteback acceptedStore acceptedPair finishReadback"),
    "ByteBatch": ("A64.ColumnMemory", "byteMachine_eq byteMachine_afterWrites byteMachine_wrapper"),
    "DescriptorMemory": ("A64.DescriptorMemory", "Columns.read prepare outsideFrame readback Descriptors.decode "
                         "backingAfter stable stackArgument descriptorLoads adapterTransfer locations"),
    "AdapterExit": ("A64.AdapterExit", "restore adapterReturn"),
    "AdapterGuard": ("A64.AdapterGuard", "guardResult guardedTransfer guardedReturn"),
    "AdapterCall": ("A64.AdapterCall", "signedExact relocate endian binding linkedCall inputs singleBit"),
    "ClosureFrame": ("A64.ClosureFrame", "spBounds stableStep outsideFrame initial observe restore result"),
    "ClosureCalls": ("A64.ClosureCalls", "ranges linked arguments lowByte checked rejected firstFailure stop"),
    "ClosureMemory": ("A64.ClosureMemory", "splitStack separation backing Header.keep Header.store launch"),
}
SHARED = tuple(PRINTS)
PRINTS.update({
    "DeferredRecord": (D + "Record", "stored opening image"),
    "DeferredView": (D + "View480", "selected Private.prior splitStack launch"),
    "DeferredKeep": (D + "Keep", "header backing"),
    "DeferredSlots": (D + "Slots", "outside readback"),
    "DeferredPath": (D + "Path", "schedule bindings chunksEq counterEq tested"),
    "DeferredPreserve": (D + "Preserve", "adapter untouched restored returned reached"),
    "DeferredReturn": (D + "Returning", "returned restored"),
    "DeferredHandoff": (D + "Handoff", "one"),
    "DeferredSend": (D + "Send", "advance transfer"),
    "DeferredSequence": (D + "Sequence", "iterate start"),
    "DeferredPrefix": (D + "Prefix", "flatten refused"),
    "DeferredTrace": (D + "Trace", "stopped"),
    "DeferredVerdict": (D + "Verdict", "verdict iffValid"),
    "DeferredFailure": (D + "Failure", "firstInvalid"),
    "DeferredImage": (D + "Image", "endian bound counters outcome iffValid refused firstInvalid Controls.missedRow Controls.widths"),
})


CHECKER = "reconciliation/caller_checks"


def common(folder, details, raw):
    plan = verify.arm.adapter(folder / "measure")
    expect("adapter bytes", plan["sha256"], verify.digest(raw))
    expect("adapter target", [plan["start"], plan["target"]],
           [hex(details["adapter"]), hex(details["batch"])])
    data = dict(details, guard=plan["expression"], prints=PRINTS["AdapterCall"][1].split())
    templates = ["Wrapper.lean.in", "Chunks.lean", "Timed.lean.in", "AdapterCall.lean.in"]
    result = trajectory.run_checker(CHECKER, ["common"], [raw, trajectory.encoded(data)],
                                    trailing=[HERE / name for name in templates])
    return {name: text.encode() for name, text in json.loads(result).items()}


def inputs(root):
    folder = root / "validation/delta-run"
    raw, details = closure.extract(folder, base.MANIFESTS["delta-run"])
    _, target, adapter = verify.arm.adapter_link(folder / "measure")
    binary = closure.arm.Image(folder / "measure")
    address, body = binary.symbol(closure.arm.SYMBOL)
    expect("relocated destination", [target, details["batch"]], [address, address])
    expect("batch body", verify.digest(body), arm.BODY)
    expect("caller and callee extents", [len(x) for x in (raw, adapter, body)], [1124, 308, 1416])
    return common(folder, details, adapter), raw, details


def sources(names, emitted):
    return {name: emitted[name] if name in emitted else (HERE / (name + ".lean")).read_bytes()
            for name in names}


def compile_modules(modules, out, lean_bin):
    env = dict(os.environ, LEAN_PATH=str(out.resolve()),
               PATH=str(lean_bin.resolve()) + os.pathsep + os.environ["PATH"])
    lean = lean_bin.resolve() / "lean"
    checker = lean_bin.resolve() / "leanchecker"
    for name, text in modules.items():
        print("Checking", name, flush=True)
        (out / (name + ".lean")).write_bytes(text)
        with (out / (name + ".log")).open("wb") as log:
            for command in ([lean, "-j1", "-s65536", "-DautoImplicit=false", "-DwarningAsError=true",
                             "-o", name + ".olean", name + ".lean"], [checker, name]):
                subprocess.run(command, cwd=out, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        base.count_verify.checked(name, out, prints=PRINTS)


def generate(root):
    emitted, raw, meta = inputs(root)
    alt, controls = closure.arm.timing_reader("controls", raw, meta["start"], meta["adapter"], meta["panic"])
    expect("closure edits", [controls["rejected"], len(controls["movz_widths"]), len(controls["lean_edits"])],
           [8950, 42, 27])
    expect("x21 count literals", [pc <= 33 for pc, _, _ in meta["calls"]],
           [True, True] + [False] * 14)
    data = dict(meta, alternate=alt, lean_edits=controls["lean_edits"])
    emitted["DeferredImage"] = trajectory.run_checker(
        CHECKER, ["image"], [raw, trajectory.encoded(data)], trailing=[HERE / "DeferredImage.lean.in"])
    return sources(PRINTS, emitted), {"image": meta, "controls": controls}


def report(out, modules, caller, previous):
    expect("batch modules", sorted(previous["modules"]), sorted(arm.PRINTS))
    expect("bound caller", caller["image"], previous["machine"]["plan"]["closure"])
    expect("body digest", previous["machine"]["body_sha256"], arm.BODY)
    checked = {}
    for name, source in modules.items():
        require((out / (name + ".lean")).read_bytes() == source, name + " source differs")
        checked[name] = {
            "sha256": {ext: base.mixes.digest(out / (name + "." + ext))
                       for ext in ("lean", "olean", "log")},
            "theorems": base.count_verify.checked(name, out, prints=PRINTS),
        }
    return {
        "lean": previous["lean"], "batch_sha256": base.mixes.digest(out / "deferred-report.json"),
        "manifest_sha256": previous["manifest_sha256"], "core": previous["core"],
        "caller": caller, "modules": checked,
    }


def build(root, out, lean_bin, objdump=None):
    previous = arm.build(root / "validation", out, lean_bin, objdump)
    modules, caller = generate(root)
    compile_modules(modules, out, lean_bin)
    record = report(out, modules, caller, previous)
    (out / "caller-report.json").write_bytes(arm.encoded(record))
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("archive", "output", "lean-bin"):
        parser.add_argument("--" + option, type=Path, required=True)
    parser.add_argument("--objdump", type=Path, help="path to a trusted llvm-objdump")
    args = parser.parse_args()
    record = build(args.archive, args.output, args.lean_bin, args.objdump)
    print("Caller modules", len(record["modules"]))
    print("Caller dependency reports", sum(len(m["theorems"]) for m in record["modules"].values()))
