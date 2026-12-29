#!/usr/bin/env python3
"""Rebuild the grouped audit, then check the count-first release in Lean.

Run only trusted local tools. The archive supplies inputs as data. No
retained .olean or prebuilt benchmark executable is used as a tool.
"""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

if __package__:
    from . import adapter_call, count_core, carry_run, grouped_verify as audit
else:
    import adapter_call
    import count_core
    import carry_run
    import grouped_verify as audit

import mixes

HERE = Path(__file__).resolve().parent
expect, require, verify = audit.expect, audit.require, audit.verify
PRINTS = {
    "AdapterCall": ("A64.AdapterCall", " ".join(adapter_call.TARGETS)),
    "CountCore": ("Batch", "countRoomRecordEq countCoreFastEq countCoreMachineEq countCoreBatch"),
    "CountMachine": ("A64.Count", "endian llvmInventory fastRegisters headRoundTrip entryEq "
                     "liftedFast liftedSlow"),
    "CountExecution": ("A64.Count", "sameFast iterationEq machineEq execution dispatchEq byteCall sameCalls validMillion"),
    "CountStores": ("A64.Count.Writeback", "onlyCallerStores linkedBlock linkedTail relocated "
                    "completeBank exactWriteback returnedBytes liveReturn"),
    "CountTrace": ("A64.Count.Trace", "entryProjection rowProjection entryTrace rowTrace uniqueCut"),
    "CountReturns": ("A64.Count", "lastEdge everyCall"),
    "CountLedger": ("A64.Count", "storedMillion actualReturn malformed Stored.bytes "
                    "physicalCall physicalMillion"),
}


def checked(name, out, *, prints=PRINTS):
    ns, targets = prints[name]
    # Lean 4.30 splits the full list for long qualified theorem names.
    # Accept exactly that spelling, retaining the original log for hashing.
    wrapped = "depends on axioms: [propext,\n Classical.choice,\n Quot.sound]"
    report = (out / (name + ".log")).read_text()
    lines = report.replace(wrapped, wrapped.replace("\n", "")).splitlines()
    allowed = ("does not depend on any axioms", "depends on axioms: [propext]",
               "depends on axioms: [propext, Quot.sound]",
               "depends on axioms: [propext, Classical.choice, Quot.sound]")
    expect(name + " output count", len(lines), len(targets.split()))
    for target, line in zip(targets.split(), lines):
        prefix = f"'NiuePay.{ns}.{target}' "
        require(line.startswith(prefix) and line[len(prefix):] in allowed, "unexpected dependencies " + line)
    return lines


COUNT_BODY = "1e3ec42918302897c0de240cc068e0180907b79e66deb7f875d41d879dc0fee9"
COUNT_OPERATION = verify.arm.llvm_operation(3, 299)


def count_listing(text, base, raw):
    return verify.arm.llvm_listing(text, base, raw, count=299, parse=COUNT_OPERATION)


def count_machine(image, out, objdump=None, *, saved=None):
    """Observe LLVM separately from the Makoto lifter and the Lean word interpreter."""
    binary = verify.arm.Image(image)
    base, raw = binary.symbol(verify.arm.SYMBOL)
    require(raw == verify.arm.linked(image) and verify.digest(raw) == COUNT_BODY, "different count body")
    path = out / "count-llvm.txt"
    if saved is not None:
        text = saved.read_text(encoding="utf-8")
        ops = count_listing(text, base, raw)
        path.write_text(text, encoding="utf-8")
    else:
        if not objdump:
            objdump = shutil.which("llvm-objdump") or subprocess.check_output(
                ["xcrun", "--find", "llvm-objdump"], text=True).strip()
        ops = verify.arm.disassemble(objdump, binary.data, base, raw, path, count=299, parse=COUNT_OPERATION)
    code, report = verify.arm.generated("count", raw, "CountMachine.lean.in", verify.encoded(ops))
    (out / "CountMachine.lean").write_text(code, encoding="utf-8")
    return report


def generate(root, prev, out, objdump=None, *, saved=None):
    primary, previous = root / "count-run", root / "grouped-run"
    image = primary / "measure"
    meta = json.loads((prev / "report.json").read_bytes())
    expect("earlier manifest", mixes.digest(previous / "manifest.json"), meta["grouped"]["manifest_sha256"])
    mixes.check_inputs(primary, mixes.count_fixture(primary))
    code, core = count_core.generate(primary / "package", previous / "package")
    expect("Core pins", [core["core"], core["baseline"]], [carry_run.RELEASES["count"]["core"], carry_run.RELEASES["grouped"]["core"]])
    expect("count projection", [sum(core["sites"].values()), core["bounds_checks"],
                                len(core["controls"])], [450, 16, 31])
    (out / "CountCore.lean").write_text(code)
    for name in ("CountExecution.lean", "CountStores.lean", "CountTrace.lean",
                 "CountReturns.lean", "CountLedger.lean"):
        shutil.copyfile(HERE / name, out / name)
    machine = count_machine(image, out, objdump, saved=saved)
    expect("ARM64 paths", [machine["fast"]["paths"], machine["slow"]["paths"],
                           machine["loop_sites"]], [13, 20, 226])
    # Check the concrete call site, destination and entire adapter, not just
    # the shape of two independently generated guards. entryEq in CountMachine
    # relates the two different callees after decoding both sets of bytes.
    prior = previous / "measure"
    linked = verify.arm.adapter_link(image)
    require(linked == verify.arm.adapter_link(prior), "different adapter bytes or addresses")
    for name, digest in adapter_call.IMAGES.items():
        expect("prior image", mixes.digest(root / name / "measure"), digest)
    call = adapter_call.generate(image, out, {"address": hex(linked[1]),
                                              "image_sha256": mixes.digest(image)})
    expect("batch address", call["batch"], meta["grouped"]["entry"]["address"])
    expect("adapter", audit.check_adapter(image, prev), meta["grouped"]["adapter"])
    report = {"manifest_sha256": mixes.digest(primary / "manifest.json"), "core": core,
              "machine": machine, "call": call, "source": verify.inventory(out)}
    verify.check_driver(primary, report, prev)
    expect("entry from driver", report["wrapper"]["target"], call["batch"])
    expect("same ranges", report["driver"]["calls"], meta["grouped"]["driver"]["calls"])
    return report


def extend(bundle, tools, parent, lean_bin, objdump=None):
    """Extend only the private, freshly compiled dependency tree from this run."""
    prev, out = parent / "grouped-proof", parent / "count-proof"
    out.mkdir()
    prior = json.loads((prev / "report.json").read_bytes())
    expect("earlier proofs", len(prior["modules"]), 54)
    for name, digest in prior["source"].items():
        expect("earlier source " + name, mixes.digest(prev / name), digest)
    with tempfile.TemporaryDirectory(prefix="count-audit-") as tmp:
        work = Path(tmp)
        for name, total in (("run", 844), ("grouped-run", carry_run.RELEASES["grouped"]["total"]),
                            ("count-run", carry_run.RELEASES["count"]["total"])):
            copy = shutil.copytree(bundle / name, work / name, symlinks=True)
            verify.inputs(copy, tools, expected_obligations=total)
        projection = carry_run.project("count", work / "count-run/package", work / "run",
                                            work / "expected", work / "grouped-run")
        report = generate(work, prev, out, objdump)
        report["projection"] = projection
        # Only the new modules and their logs are published here. Pin the
        # already checked imports to this exact build of grouped-proof.
        build = work / "lean"
        build.mkdir()
        for module in prior["modules"]:
            shutil.copyfile(prev / (module + ".olean"), build / (module + ".olean"))
        report["prior_sha256"] = mixes.digest(prev / "report.json")
        modules = report["modules"] = {}
        for name in PRINTS:
            path = name + ".lean"
            shutil.copyfile(out / path, build / path)
            expect(path, mixes.digest(build / path), report["source"][path])
            try:
                info = verify.prove([name], {}, build, lean_bin)
            finally:
                if (build / (name + ".log")).exists():
                    shutil.copyfile(build / (name + ".log"), out / (name + ".log"))
            info["theorems"] = checked(name, out)
            expect("Lean version", info["lean"], prior["modules"]["GroupedEntry"]["lean"])
            modules[name] = info
            shutil.copyfile(build / (name + ".olean"), out / (name + ".olean"))
    for path, digest in report["source"].items():
        expect("proof input " + path, mixes.digest(out / path), digest)
    (out / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Verified 54 earlier modules and eight new modules covering 299 batch and 77 adapter words.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("archive", "tools", "output", "lean-bin"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--objdump", type=Path)
    args = p.parse_args()
    root, out = args.archive.absolute(), args.output.absolute()
    out.mkdir()
    cmd = [sys.executable, "-OB", HERE / "grouped_verify.py", "--archive", root,
           "--output", out / "grouped-proof", "--tools", args.tools, "--lean-bin", args.lean_bin]
    if args.objdump:
        cmd.extend(["--objdump", args.objdump])
    subprocess.run(cmd, check=True)
    extend(root, args.tools.absolute(), out, args.lean_bin.absolute(), args.objdump)


if __name__ == "__main__":
    main()
