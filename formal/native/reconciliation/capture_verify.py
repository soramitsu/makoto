#!/usr/bin/env python3
"""Regenerate the receipt, vector and driver proofs from the measured release.

Use a trusted checkout, Lean 4.30.0, leanchecker and LLVM. --archive
is the extracted 7f2d9dfc-delta-stack directory. No archived object is
loaded by Lean. Every earlier proof file is compared after rebuilding.
"""
import argparse
from pathlib import Path

if __package__:
    from . import capture_code, stack_verify as base
else:
    import capture_code
    import stack_verify as base

HERE = Path(__file__).resolve().parent
NS = "A64.Deferred.Capture"
require, expect, verify = base.require, base.expect, base.verify
encoded = base.arm.encoded
digest = base.caller.base.mixes.digest
PRINTS = {
    "CaptureReceipt": (NS, "payloadEq liftedEq loaded"),
    "CaptureValidity": (NS, "validEq refusal fromZero"),
    "CaptureVector": (NS, "each room pushed advanced initial bounded"),
    "CaptureLoop": (NS, "countdown consumed iterations columns"),
    "CaptureCapacity": (NS, "capacity millionCap"),
    "CaptureHeap": (NS, "covers liveEq outside rowAddress backing"),
    "CaptureHeader": (NS, "moved untouched headerByte layout header"),
    "CaptureFrame": (NS, "below frames actualSize reserved separation privateSpace"),
    "CaptureTrait": (NS, "staged mapped entry keepHeader"),
    "CaptureControls": (NS + ".Controls", "missingKind missingHigh countdownFault missingPair missingMethod"),
    "CaptureCode": (NS + ".Code", "storeSites moveSites limits driver edits"),
    "CaptureInput": (NS, "stackOnly unchanged preserved assembled input"),
    "CaptureDriver": (NS, "launch outcome iffValid original firstInvalid"),
    "CaptureSafety": (NS, "confined intact"),
    "CaptureLayout": (NS + ".Example", "layout room aligned frame apart"),
    "CaptureRetail": (NS + ".Retail", "validReceipt count allValid allFixed prefix"),
    "CaptureEncoding": (NS + ".Encoding", "outside atOffset getSlot readable source"),
    "CaptureInitialized": (NS + ".Initialized", "placed preserved success seeded measured"),
    "CaptureDefects": (NS + ".Defects", "outcome invalid unchanged"),
    "CaptureFault": (NS + ".Initialized.Fault", "exactIndex replacement seeded"),
}


def run_path(root):
    return root / "caller/arm/validation/delta-run"


def report(previous, out, modules, machine):
    for path, sha in verify.inventory(previous / "proof").items():
        require(digest(out / path) == sha, "changed stack rebuild " + path)
    checked = {}
    for name, source in modules.items():
        require((out / (name + ".lean")).read_bytes() == source, "changed driver source " + name)
        checked[name] = {
            "sha256": {ext: digest(out / (name + "." + ext)) for ext in ("lean", "olean", "log")},
            "theorems": base.caller.base.count_verify.checked(name, out, prints=PRINTS),
        }
    return {"stack_sha256": digest(out / "stack-report.json"), "machine": machine, "modules": checked}


def projection(machine):
    def words(items):
        return "[" + ", ".join(hex(w) for w in items) + "]"

    main = machine["main"]
    return base.caller.project((HERE / "CaptureCode.lean.in").read_text(), {
        "BODY": words(machine["words"]),
        "GROW_BYTE": words(machine["growth"]["byte"]["words"]),
        "GROW_WORD": words(machine["growth"]["word"]["words"]),
        "SETUP": words(main["setup"]),
        "DISPATCH": words(main["dispatch"]),
        "VTABLE": words(machine["vtables"]["entries"][0]),
        "ADDRESS": hex(main["vtable"]),
        "NEXT": hex(main["return"]),
    })


def generate(previous):
    machine = capture_code.check(run_path(previous))
    return base.caller.sources(PRINTS, {"CaptureCode": projection(machine)}), machine


def build(previous, out, lean_bin, jobs, objdump=None):
    require(not out.exists(), "use a new proof output path")
    modules, machine = generate(previous)
    base.build(previous / "caller", out, lean_bin, jobs, objdump)
    base.compile_graph(modules, out, lean_bin, jobs, extra_prints=PRINTS)
    result = report(previous, out, modules, machine)
    (out / "capture-report.json").write_bytes(encoded(result))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("archive", "output", "lean-bin"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 17))
    parser.add_argument("--objdump", type=Path, help="trusted llvm-objdump")
    args = parser.parse_args()
    record = build(args.archive, args.output, args.lean_bin, args.jobs, args.objdump)
    print("Additional modules", len(record["modules"]))
    print("Additional dependency reports", sum(len(m["theorems"]) for m in record["modules"].values()))
