#!/usr/bin/env python3
"""Rebuild the deferred batch's typed and ARM64 proofs in a fresh directory.

Only trusted sources and local Lean and LLVM tools are used. All files
under --archive are read as data, including the measured Mach-O image.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import arm, closure_verify, delta_verify as base, trajectory
else:
    import closure_verify
    import arm
    import trajectory
    import delta_verify as base

HERE = Path(__file__).resolve().parent
verify, require, expect = base.verify, base.require, base.expect
NS = "A64.Deferred"
PRINTS = {
    "DeferredCode": (NS, "roundTrip endian llvmInventory codeEq"),
    "DeferredSpec": (NS, ""),
    "DeferredCPU": (NS, ""),
    "DeferredFrame": (NS, "recover fastRoundTrip slowRoundTrip"),
    "DeferredPublish": (NS, "bitEq incEq decrement successEq refusedEq"),
    "DeferredEntry": (NS, "entryEq"),
    "DeferredFast": (NS, "fastEq"),
    "DeferredSlow": (NS, "slowEq"),
    "DeferredLoop": (NS, "fastWalk slowWalk agreementRead agreement batch"),
    "DeferredBytes": (NS + ".Bytes", "littleEndian afterWrites descriptorEq adjustedExact located "
                      "cellEq indexedTransfer selectedRow lengthsEq pointersEq openingEq size "
                      "malformed empty agreement batch"),
    "DeferredStores": (NS + ".Stores", "sites bounded location writeEq storeStep preserve "
                       "initial atLoop result"),
    "DeferredStoreRun": (NS + ".StoreRun", "instruction returned"),
    "DeferredControls": (NS + ".Controls", "originals counterEdit successCarryEdit refusalCarryEdit "
                         "checkedOverflowEdit columnEdit descriptorEdit statusEdit restoreFault "
                         "stackFault frameFault"),
    "DeferredLinked": (NS + ".Linked", "start guarded checked agreement batch bytes chunks regroup retry"),
    "RoomComplete": ("Batch", "validBatch"),
    "DeferredPlan": (NS + ".Plan", "schedule tests returned valid million iffValid"),
    "DeferredOutput": (NS + ".Output", "reached stored batch"),
}


COUNT = 354
BODY = "61b09af387cde41e7e63abfae5aa5bdc12e86409abc4313c2f09a13fead815c2"
# Anchor LLVM operands as data too, even when no Lean process is run.
OPERANDS = "00f1ce4720848787880eae36f034225c54f7974ba5ee36d848ede6d28a7a174f"
CHECKER = "reconciliation/deferred_checks"
operation = arm.llvm_operation(5, COUNT)


def listing(image: Path, out: Path, objdump=None, *, saved=None):
    """Use local objdump for a fresh listing or validate a retained listing as data."""
    binary = arm.Image(image)
    base, raw = binary.symbol(arm.SYMBOL)
    require(raw == arm.linked(image) and len(raw) == COUNT * 4 and sha256(raw).hexdigest() == BODY,
            "different deferred batch")
    log = out / "deferred-llvm.txt"
    if saved is not None:
        text = saved.read_text(encoding="utf-8")
        ops = arm.llvm_listing(text, base, raw, count=COUNT, parse=operation)
        log.write_text(text, encoding="utf-8")
    else:
        objdump = objdump or shutil.which("llvm-objdump") or subprocess.check_output(
            ["xcrun", "--find", "llvm-objdump"], text=True).strip()
        ops = arm.disassemble(objdump, binary.data, base, raw, log, count=COUNT, parse=operation)
    require(sha256(("\n".join(ops) + "\n").encode()).hexdigest() == OPERANDS,
            "changed deferred LLVM operands")
    return raw, ops


def plan(folder):
    raw, closure = closure_verify.extract(folder, base.MANIFESTS["delta-run"])
    adapter = verify.arm.adapter(folder / "measure")
    expect("calling sequence", [len(closure["calls"]), adapter["instructions"], adapter["frame_bytes"],
                                adapter["target"]], [16, 77, 160, hex(closure["batch"])])
    count, gap = arm.timing_reader("changes", raw, closure["start"], closure["adapter"], closure["panic"])
    expect("caller edits", count, 17)
    controls = verify.arm.adapter(folder / "measure", controls=True)
    expect("adapter edits", controls, {"wrapper_bit_mutations": 2464, "wrapper_binding_mutations": 3})

    request = {"guard": adapter["expression"], "calls": closure["calls"], "gap": gap}
    source = trajectory.run_checker(CHECKER, ["plan"], [trajectory.encoded(request)],
                                    trailing=[HERE / "DeferredPlan.lean.in"])
    return source, {"closure": closure, "adapter": adapter, "controls": {
        **controls, "caller": count, "gap": 1}}


def generate(root, objdump=None, *, saved=None):
    with TemporaryDirectory(prefix="deferred-code-") as temp:
        out = Path(temp)
        raw, ops = listing(root / "delta-run/measure", out, objdump, saved=saved)
        log = (out / "deferred-llvm.txt").read_bytes()
    projected = json.loads(trajectory.run_checker(CHECKER, ["project"], [raw, trajectory.encoded(ops), log],
                                                  trailing=[HERE / "DeferredCode.lean.in"]))
    meta = projected["machine"]
    expect("batch body", meta["body_sha256"], BODY)
    expect("ARM64 inventory", [meta["instructions"], meta["branches"], meta["constructors"],
                               len(meta["changes"]), len(meta["invalid"])], [354, 67, 37, 32, 23])
    source, meta["plan"] = plan(root / "delta-run")
    generated = {"DeferredCode": projected["source"].encode(), "DeferredPlan": source}
    modules = {name: generated[name] if name in generated else (HERE / (name + ".lean")).read_bytes()
               for name in PRINTS}
    return modules, meta, log


def report(out, modules, machine, typed):
    expect("typed modules", sorted(typed["modules"]), sorted(base.PRINTS))
    checked = {}
    for name, source in modules.items():
        require((out / (name + ".lean")).read_bytes() == source, name + " source differs")
        checked[name] = {
            "sha256": {ext: base.mixes.digest(out / (name + "." + ext))
                       for ext in ("lean", "olean", "log")},
            "theorems": base.count_verify.checked(name, out, prints=PRINTS),
        }
    return {
        "lean": typed["lean"], "typed_sha256": base.mixes.digest(out / "report.json"),
        "manifest_sha256": typed["manifests"]["delta-run"], "core": typed["projection"]["core"],
        "machine": machine, "modules": checked,
    }


def encoded(record):
    return (json.dumps(record, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()


def build(root, out, lean_bin, objdump=None):
    require(not out.exists(), "use a fresh output directory")
    typed = base.build(root, out, lean_bin)
    modules, machine, listing = generate(root, objdump)
    (out / "deferred-llvm.txt").write_bytes(listing)
    for name, source in modules.items():
        (out / (name + ".lean")).write_bytes(source)
    result = verify.prove(modules, {}, out.resolve(), lean_bin.resolve())
    expect("Lean version", result["lean"], typed["lean"])
    record = report(out, modules, machine, typed)
    (out / "deferred-report.json").write_bytes(encoded(record))
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("archive", "output", "lean-bin"):
        parser.add_argument("--" + option, type=Path, required=True)
    parser.add_argument("--objdump", type=Path, help="path to a trusted llvm-objdump")
    args = parser.parse_args()
    record = build(args.archive, args.output, args.lean_bin, args.objdump)
    print("Linked instructions", record["machine"]["instructions"])
    print("Additional modules", len(record["modules"]))
    print("Additional dependency reports", sum(len(m["theorems"]) for m in record["modules"].values()))
