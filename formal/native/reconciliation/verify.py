#!/usr/bin/env python3
"""Recheck an archived S0 NiuePay run, including the timed Darwin ARM64 loop."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

if __package__:
    from . import arm, core_row, driver, source, wrapper
else:
    import arm
    import core_row
    import driver
    import source
    import wrapper

HERE = Path(__file__).resolve().parent
DRIVER = HERE.parents[2] / "crates/makoto-cgen/benchmarks/reconciliation"
sys.path.insert(0, str(DRIVER))
from run import check_timing, compile_commands
from core_binding import encoded, run_checker

DRIVERS = {
    "main.rs": "efd58cf6c62a1c7958d48506e005e1a535462fc51cf2ba24a41792c6837ecd45",
    "oracles.rs": "9e5ed0892610d08f1a4675a9a7662d32065998cd4ee962cd79e9ad45e9aa5e96",
    "selfcheck.rs": "d680abf27302fcf9a551956eec471f1c59278869020dc8859eb4e7e37371c4df",
    "timing.rs": "b04d064a35269e89ef6a2b6c0290e2bfe4ef26ece08e13077ab42f2ea1c6681e",
}
NAME = source.PACKAGE
require = arm.require


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inventory(path):
    files = {}
    for p in path.rglob("*"):
        require(not p.is_symlink(), "archive contains a symlink")
        if not p.is_dir():
            require(p.is_file(), "archive contains a special file")
            files[p.relative_to(path).as_posix()] = digest(p.read_bytes())
    return files


def inputs(root, tools, *, expected_obligations=844):
    files = inventory(root)
    manifest = root / "manifest.json"
    info = json.loads(manifest.read_bytes())
    require(manifest.read_bytes() == (json.dumps(info, sort_keys=True, indent=2) + "\n").encode(),
            "noncanonical manifest")
    require(set(info) == {"format", "platform", "versions", "tools", "commands", "samples",
                          "thread_cpu", "exit", "files"} and type(info["format"]) is int
            and info["format"] == 1 and type(info["thread_cpu"]) is bool, "unknown manifest schema")
    files.pop("manifest.json")
    require(files == info["files"], "incomplete or changed archive")
    release = f"package/target/release/{NAME}"
    fixed = {*DRIVERS, "measure", "measurement.log", "trials.csv", "kernel.c", "kernel.o",
             "package/Kamotsu.lock", release, release + ".ofuda",
             *("package/" + p for p in source.SOURCES)}
    evidence = files.keys() - fixed
    require(fixed <= files.keys() and len(evidence) == expected_obligations and
            all(Path(p).parent.as_posix() == release + ".evidence" and len(p.split("/")[-1]) == 64
                and all(x in "0123456789abcdef" for x in p.split("/")[-1]) for p in evidence),
            "unexpected package layout")
    # A manifest can be regenerated after a substitution. Bind each blob to
    # its Ofuda address even in audits that do not replay the source proofs.
    proofs = json.loads((root / (release + ".ofuda")).read_bytes())["obligations"]
    require(len(proofs) == expected_obligations and
            {p["evidence"] for p in proofs} == {"sha256:" + Path(p).name for p in evidence},
            "Ofuda evidence inventory mismatch")
    for name in evidence:
        path = root / name
        require(source.digest("evidence", path.read_bytes()) == "sha256:" + path.name,
                "evidence digest mismatch " + path.name)
    require(all(files[name] == expected for name, expected in DRIVERS.items()),
            "benchmark driver changed")
    require(info["tools"] == {p: digest((tools / p).read_bytes()) for p in ("kamotsu", "makotoc")},
            "need the matching trusted tool pair")
    require(info["commands"] == compile_commands(info["thread_cpu"]), "unexpected compiler flags")
    return info


def replay(root, tools, work, report):
    """Only use the supplied local tools, never run programs or commands from the archive."""
    package = root / "package"
    env = dict(os.environ, PATH="/usr/bin:/bin", ELAN_HOME=str(work / "no-lean"),
               KAMOTSU_EVIDENCE_CACHE=str(work / "cache"), KAMOTSU_JOBS="4")
    release = package / "target/release" / NAME
    compiler = [tools / "kamotsu", "--package", package]
    subprocess.run([*compiler, "verify", "--unreviewed", release.with_suffix(".ofuda"), release],
                   env=env, cwd=work, check=True, stdout=sys.stderr)
    emitted = subprocess.check_output([tools / "makotoc", "emit-c", "--library", "--release", package],
                                      env=env, cwd=work)
    require(emitted == (root / "kernel.c").read_bytes(), "C regeneration mismatch")
    report["c_sha256"] = digest(emitted)
    report["locked_files"] = locked(package, tools, work, env)
    return report


def locked(package, tools, work, env):
    clean = work / "locked"
    shutil.copytree(package / "src", clean / "src")
    for name in ("Kamotsu.toml", "Kamotsu.lock"):
        shutil.copyfile(package / name, clean / name)
    subprocess.run([tools / "kamotsu", "--package", clean, "build", "--release",
                    "--unreviewed", "--locked"], env=env, cwd=work, check=True, stdout=sys.stderr)
    rebuilt = inventory((clean / "target/release").resolve())
    require(rebuilt == inventory(package / "target/release") and
            (clean / "Kamotsu.lock").read_bytes() == (package / "Kamotsu.lock").read_bytes(),
            "clean locked rebuild differs")
    return len(rebuilt) + 1


def compare_images(archived, rebuilt):
    # Temporary build paths affect the linker's symbol strings, UUID and signature.
    # Compare all actual section bytes, their mapping and the resolved call, not
    # just the archived symbol spelling or a detached disassembly.
    a, b = arm.Image(archived), arm.Image(rebuilt)
    require(a.sections == b.sections and a.starts == b.starts and a.dylibs == b.dylibs and
            a.rebases == b.rebases and a.bind_names == b.bind_names and
            a.bindings == b.bindings and a.data_in_code == b.data_in_code, "image layout changed")
    for s in a.sections:
        if s.backed:
            end = s.offset + s.size
            require(a.data[s.offset:end] == b.data[s.offset:end], f"changed section {s.name}")
    target, body = a.symbol(arm.SYMBOL)
    require((target, body) == b.symbol(arm.SYMBOL), "record_batch binding changed")
    calls = []
    for image in (a, b):
        wrappers = [name for name in image._symbols if name.endswith("_4main6corpus3ffi12record_batch")]
        require(len(wrappers) == 1, "missing Rust batch wrapper")
        start, instructions = image.symbol(wrappers[0])
        branch = [start + 4*i for i, (w,) in enumerate(struct.iter_unpack("<I", instructions))
                  if w & 0xfc000000 == 0x94000000
                  and start + 4*i + 4*arm.signed(w & 0x3ffffff, 26) == target]
        require(len(branch) == 1, "expected one direct wrapper call to the batch function")
        calls.append(branch[0])
    require(calls[0] == calls[1], "Rust batch call changed")
    return {"image_sha256": digest(a.data), "rebuild_sha256": digest(b.data),
            "whole_file_identical": a.data == b.data, "text_bytes": a.text.size,
            "sections": len(a.sections), "wrapper_call": hex(calls[0]), "entry": hex(target),
            "function_sha256": digest(body)}


def rebuild(root, info, work):
    build = work / "build"
    build.mkdir()
    for name in (*DRIVERS, "kernel.c"):
        shutil.copyfile(root / name, build / name)
    for command in compile_commands(info["thread_cpu"]):
        subprocess.run(command, cwd=build, check=True, stdout=sys.stderr)
    obj = (build / "kernel.o").read_bytes()
    require(obj == (root / "kernel.o").read_bytes(), "changed C object")
    return {"object_sha256": digest(obj), **compare_images(root / "measure", build / "measure")}


def generate(image, output, controls):
    raw = arm.linked(image)
    code, report = arm.module(raw)
    for module in ("Batch", "Spec", "Instructions", "Totals", "Chunks", "Decode", "Machine",
                   "Agreement"):
        shutil.copyfile(HERE / (module + ".lean"), output / (module + ".lean"))
    (output / "Linked.lean").write_text(code, encoding="utf-8")
    core, report["core_row"] = core_row.generate(image.parent / "package", controls)
    (output / "CoreRow.lean").write_text(core, encoding="utf-8")
    entry, iteration, _ = arm.lift(raw)
    machine, report["execution"] = arm.batch_module("image", raw, "Execution.lean.in", entry, iteration)
    (output / "Execution.lean").write_text(machine, encoding="utf-8")
    adapter = wrapper.lift(image)
    template = (HERE / "Wrapper.lean.in").read_text(encoding="utf-8")
    (output / "Wrapper.lean").write_text(template.replace("@GUARD@", adapter.pop("expression")),
                                         encoding="utf-8")
    harness, closure = driver.lift(image, controls)
    require(closure["wrapper"] == adapter["start"], "disconnected batch adapter")
    (output / "Timed.lean").write_text(harness, encoding="utf-8")
    report.update(wrapper=adapter, driver=closure)
    modules = ["Batch", "Spec", "Instructions", "Totals", "Linked", "Chunks", "Wrapper", "Timed",
               "CoreRow", "Decode", "Machine", "Execution", "Agreement"]
    if controls:
        if __package__:
            from . import arm_tests
        else:
            import arm_tests
        tests, report["controls"] = arm_tests.module(raw)
        (output / "Controls.lean").write_text(tests, encoding="utf-8")
        report["controls"].update(wrapper.check_mutations(image))
        modules.append("Controls")
    report["source"] = inventory(output)
    return modules, report


def prove(modules, report, output, lean_bin):
    # leanchecker asks an external "lean" for its sysroot. Expose the
    # maintainer toolchain only to these two proof-checking subprocesses.
    env = dict(os.environ, LEAN_PATH=str(output), PATH=str(lean_bin) + os.pathsep + os.environ["PATH"])
    lean = lean_bin / "lean"
    checker = lean_bin / "leanchecker"
    report["lean"] = subprocess.check_output([lean, "--version"], text=True, env=env).strip()
    report["theorems"] = []
    for name in modules:
        print(f"Checking {name}.lean", file=sys.stderr, flush=True)
        log = output / (name + ".log")
        with log.open("wb") as f:
            subprocess.run([lean, "-j1", "-s65536", "-o", name + ".olean", name + ".lean"],
                           check=True, cwd=output,
                           env=env, stdout=f, stderr=subprocess.STDOUT)
            subprocess.run([checker, name], check=True, cwd=output, env=env,
                           stdout=f, stderr=subprocess.STDOUT)
        text = log.read_text()
        require("sorry" not in text and "error:" not in text, f"incomplete proof in {name}")
        if name == "RoomEntry":
            if __package__:
                from . import room_arm
            else:
                import room_arm
            report["theorems"].extend(room_arm.checked_axioms(output))
        targets = {"Linked": ["linkedBatch"], "Chunks": ["linkedChunks", "millionReceipts"],
                   "Wrapper": ["linkedWrapper", "wrappedSuccess"], "Timed": ["timedSuccess"],
                   "CoreRow": ["coreLinked", "coreLinkedBatch"],
                   "Execution": ["entry", "stepResult", "executedBatch"],
                   "Agreement": ["coreExecution", "executedMillion"],
                   "CarryCore": ["carryAddCorrect", "carryCore"],
                   "CarryLinked": ["carryAdvanceEq"], "CarryExecution": ["carryExecution"],
                   "PayCore": ["payRecordEq", "payIterationEq", "payCore"],
                   "PayLinked": ["payAdvanceEq"], "PayExecution": ["payExecution"],
                   "ColumnMemory": ["ColumnMemory." + t for t in
                                    ("selectedRow", "indexedTransfer", "afterWrites", "afterStore")],
                   "ByteBatch": ["ColumnMemory." + t for t in
                                 ("byteMachine_eq", "byteMachine_afterWrites", "byteMachine_wrapper")],
                   "RecordMemory": ["RecordMemory." + t for t in
                                    ("inputLoad", "orderedWriteback", "acceptedStore",
                                     "acceptedPair", "finishReadback")],
                   "Headroom": ["hasRoom_iff", "roomStepEq", "roomRemaining",
                                "roomFast", "headroomBatch"],
                   "RoomCore": ["roomCoreHasEq", "roomCoreAddEq", "roomCoreRecordEq",
                                "roomCoreEntryEq", "roomCoreFastEq", "roomCoreSlowEq",
                                "roomReached", "roomCoreBatch"],
                   "RoomBridge": ["roomAgreement", "roomStored", "roomMillion"],
                   "RoomIteration": ["Room.headRoundTrip", "Room.liftedFast", "Room.liftedSlow"],
                   "RoomExecution": ["Room.sameTrees", "Room.slowCorrect", "Room.execution"],
                   "RoomMemory": ["Room.byteInputs", "Room.byteCall", "Room.preserveColumns",
                                  "Room.transferCalls", "Room.million"],
                   "RoomWriteback": ["Room.Writeback." + t for t in
                                     ("onlyCallerStores", "linkedBlock", "liveTransfers",
                                      "exactWriteback", "liveWriteback", "returnedBytes", "liveReturn")],
                   "RoomReturns": ["Room.lastEdge", "Room.everyCall"],
                   "RoomTrace": ["Room.Trace." + t for t in
                                 ("entryProjection", "rowProjection", "entryTrace", "rowTrace")],
                   "RoomStores": ["Room.actualReturn", "Room.malformed", "Room.Stored.bytes",
                                  "Room.physicalCall", "Room.physicalMillion"],
                   "RoomComplete": ["validBatch"],
                   "RoomLedger": ["Room.validMillion"],
                   "PayBridge": ["sixWay", "payFromBytes", "payMillion"],
                   "Bridge": ["sameTransitions", "fourWay", "bothMillion"]}
        namespace = "A64" if name in ("Execution", "Agreement", "CarryExecution", "Bridge",
                                      "PayExecution", "ColumnMemory", "ByteBatch", "RecordMemory",
                                      "PayBridge", "RoomBridge", "RoomIteration", "RoomExecution",
                                      "RoomMemory", "RoomWriteback", "RoomReturns", "RoomTrace",
                                      "RoomStores", "RoomLedger") else "Batch"
        for theorem in targets.get(name, []):
            axioms = {"entry": "[propext, Quot.sound]", "stepResult": "[propext, Quot.sound]",
                      "roomRemaining": "[propext, Quot.sound]",
                      "roomCoreHasEq": "[propext]", "roomCoreAddEq": "[propext, Quot.sound]",
                      "Room.headRoundTrip": "[propext]", "Room.liftedFast": "[propext, Quot.sound]",
                      "Room.liftedSlow": "[propext, Quot.sound]",
                      "Room.Writeback.onlyCallerStores": "[propext]",
                      "Room.Writeback.linkedBlock": "[propext]",
                      "Room.Writeback.liveTransfers": "[propext, Quot.sound]",
                      "Room.Writeback.liveReturn": "[propext, Quot.sound]",
                      "Room.lastEdge": "[propext, Quot.sound]",
                      "Room.Trace.entryProjection": "[propext, Quot.sound]",
                      "Room.Trace.rowProjection": "[propext, Quot.sound]",
                      "Room.Stored.bytes": "[propext, Quot.sound]",
                      "validBatch": "[propext, Quot.sound]",
                      "roomCoreSlowEq": None}.get(theorem, "[propext, Classical.choice, Quot.sound]")
            message = f"'NiuePay.{namespace}.{theorem}' " + (
                f"depends on axioms: {axioms}" if axioms else "does not depend on any axioms")
            require(message in text.splitlines(), f"unexpected proof dependencies in {theorem}")
            report["theorems"].append(message)
    return report


def schedule(mode, *inputs, paths=()):
    return run_checker("reconciliation/lean_schedule", [mode], inputs, trailing=paths)


def check_driver(new, report, out):
    """Bind the separately lifted adapter and driver to the shared proof sources."""
    image = new / "measure"
    adapter = wrapper.lift(image)
    guard = adapter.pop("expression")
    harness, closure = driver.lift(image)
    schedule("driver", closure["wrapper"].encode(), adapter["start"].encode(),
             (HERE / "Wrapper.lean.in").read_bytes(), guard.encode(), harness.encode(),
             (out / "Wrapper.lean").read_text().encode(), (out / "Timed.lean").read_text().encode())
    report.update(wrapper=adapter, driver=closure)


def prove_modules(names, out, lean_bin, *, prove=prove):
    """Feed completions back to the scheduler after Lean and leanchecker return."""
    labels = "\n".join(names).encode()
    require(all(name and "\n" not in name and "\r" not in name for name in names), "invalid module name")
    plan = schedule("graph", labels, paths=[out / (name + ".lean") for name in names])
    status = bytearray(len(names))
    results = {}
    jobs = {}
    with ThreadPoolExecutor(max_workers=3) as pool:
        while len(results) < len(names):
            for i in json.loads(schedule("select", plan, bytes(status))):
                require(0 <= i < len(names) and status[i] == 0 and len(jobs) < 3, "invalid Lean schedule")
                status[i] = 1
                jobs[pool.submit(prove, [names[i]], {}, out, lean_bin)] = i
            require(jobs, "stalled Lean schedule")
            finished, _ = wait(jobs, return_when=FIRST_COMPLETED)
            for job in finished:
                i = jobs.pop(job)
                results[names[i]] = job.result()
                status[i] = 2
    schedule("versions", encoded([r["lean"] for r in results.values()]))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--tools", type=Path, required=True, help="trusted kamotsu and makotoc directory")
    parser.add_argument("--output", type=Path, required=True, help="new directory for Lean and results")
    parser.add_argument("--lean-bin", type=Path, help="Lean 4.30 bin directory, separate from PATH")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    if not args.lean_bin and not shutil.which("lean"):
        parser.error("pass --lean-bin with the Lean 4.30 tool directory")
    lean_bin = (args.lean_bin or Path(shutil.which("lean")).parent).absolute()
    if not all(os.access(lean_bin / tool, os.X_OK) for tool in ("lean", "leanchecker")):
        parser.error("--lean-bin must contain both lean and leanchecker")
    out = args.output.absolute()
    out.mkdir()
    with tempfile.TemporaryDirectory(prefix="batch-replay-") as tmp:
        work = Path(tmp)
        tools = work / "tools"
        tools.mkdir()
        for name in ("kamotsu", "makotoc"):
            shutil.copy2(args.tools / name, tools / name)
        root = work / "archive"
        shutil.copytree(args.archive, root, symlinks=True)
        info = inputs(root, tools)
        report = {"manifest_sha256": digest((root / "manifest.json").read_bytes())}
        report["timing"] = check_timing(root, info)
        # Check the full Core pin and projection before generating Lean. Only
        # admit the result after independent verification and clean rebuilds.
        projection = source.check(root / "package")
        modules, lifted = generate(root / "measure", out, args.mutations)
        with ThreadPoolExecutor(max_workers=1) as pool:
            proof = pool.submit(prove, modules, lifted, out, lean_bin)
            report["source"] = replay(root, tools, work, projection)
            report["rebuild"] = rebuild(root, info, work)
            report["proof"] = proof.result()
        require(lifted["execution"]["sha256"] == report["rebuild"]["function_sha256"],
                "interpreted bytes differ from rebuilt function")
        if args.mutations:
            if __package__:
                from . import source_tests, archive_tests
            else:
                import source_tests
                import archive_tests
            report["controls"] = {**source_tests.check(root / "package"), **check_timing(root, info, mutations=True),
                                  **archive_tests.check(root, tools)}
        require(inputs(root, tools) == info, "archived inputs changed during replay")
        text = json.dumps(report, indent=2, sort_keys=True)
        (out / "report.json").write_text(text + "\n", encoding="utf-8")
        print(text)


if __name__ == "__main__":
    main()
