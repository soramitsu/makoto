#!/usr/bin/env python3
"""Recheck an archived S0 NiuePay run, including the timed Darwin ARM64 loop."""
import argparse
from contextlib import contextmanager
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
    from . import arm
else:
    import arm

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
NAME = "niue_fee_reconciliation"
TREE = "sha256:36471a8398efdba82735fe3975c389848454f4c59122de44cf6441c20a34d595"
CORE = "sha256:bdc78ba91d5510bbc145efbe2d310919f59f361be107365c20a22fe8093545cb"
SOURCES = {
    "Kamotsu.toml": "manifest",
    "src/reconciliation.mkt": "module",
    "src/reconciliation.proof.mkt": "proof",
    "src/reconciliation.spec.mkt": "spec",
}
ADD, ONE, BATCH = 13, 6, 7
require = arm.require


@contextmanager
def edited(path, data):
    original = path.read_bytes()
    require(data != original, "no-op control " + path.name)
    try:
        path.write_bytes(data)
        yield
    finally:
        path.write_bytes(original)


@contextmanager
def rejects(tested, label, reason):
    """Fail a control if the independent reader accepts it or fails for another reason."""
    try:
        yield
    except ValueError as error:
        require(reason in str(error), f"unexpected rejection for {label}: {error}")
        tested.append(label)
    else:
        raise ValueError("accepted " + label)


BASELINE = "reconciliation/baseline_checks"
SCALAR = "reconciliation/delta_rows"
PATTERNS = HERE / "delta_rows"
RELEASES = json.loads((HERE / "goal_transitions/releases.json").read_bytes())
DERIVATION_PLAN = (HERE / "proof_series/derivations.json").read_bytes()
DERIVATIONS = json.loads(DERIVATION_PLAN)
MANIFESTS = DERIVATIONS["manifests"]


def derivation(stage, out, modules, lean, **metadata):
    """Bind trusted source bytes and this run's Lean observations in Makoto."""
    sources = {name: text.decode() for name, text in modules.items()}
    inputs = [DERIVATION_PLAN, encoded(sources), encoded(dict(metadata, lean=lean))]
    return json.loads(run_checker("reconciliation/proof_series", ["derive", stage],
                                  inputs, trailing=[out]))


def proof_bytes(record):
    return (json.dumps(record, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()


def delta_projection(root):
    modules, core = json.loads(run_checker(SCALAR, ["delta-project", HERE, root], ()))
    return {name: text.encode() for name, text in modules.items()}, core


def delta_proof(root, out, lean_bin, *, induction=False):
    cmd = ["sh", HERE / "delta_verify.sh", "--archive", root, "--output", out, "--lean-bin", lean_bin]
    if induction:
        cmd.append("--induction")
    subprocess.run(cmd, env=dict(os.environ, PYTHON=sys.executable), stdout=sys.stderr, check=True)
    return json.loads((out / ("adaptive-induction.json" if induction else "report.json")).read_bytes())


def canonical(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def identifier(domain, data):
    return "sha256:" + hashlib.sha256(f"makoto.{domain}.v1\0".encode() + data).hexdigest()


def expect(label, actual, expected):
    # Python equality alone accepts True for 1, False for 0, and 1.0 for 1.
    if canonical(actual) != canonical(expected):
        raise ValueError(f"reconciliation {label} changed")


SYNTAX = HERE / "baseline_checks/syntax.json"


def check_source(package):
    return json.loads(run_checker(BASELINE, ["source", package, SYNTAX, TREE, CORE], []))


def check_syntax(program):
    run_checker(BASELINE, ["syntax"], [canonical(program)], trailing=[SYNTAX])


def read_core(package):
    raw = (package / "target/release" / NAME).read_bytes()
    return json.loads(raw), identifier("core", raw)


def baseline_module(package, controls):
    program, digest = read_core(package)
    doc = canonical(program)
    parts, sites, bounds = json.loads(run_checker(SCALAR, ["scalar", "baseline"], [doc]))
    report = {"core": digest, "sites": sites, "bounds_checks": len(bounds)}
    examples = b""
    if controls:
        # The edit plan and Lean witnesses remain independent of the interpreter.
        ids = [ADD, ONE, BATCH]
        plan = run_checker(BASELINE, ["translate"], [doc, encoded(ids)])
        trees, report["controls"] = json.loads(run_checker(
            SCALAR, ["baseline-controls"], [doc, encoded(parts), plan]))
        examples = run_checker(BASELINE, ["examples"], [encoded(trees)],
                               trailing=[HERE / "CoreControls.lean.in"])
    code = run_checker(SCALAR, ["baseline-module"], [
        encoded(parts), (HERE / "CoreRow.lean.in").read_bytes(), examples])
    return code.decode(), report


def check_headroom(program, previous, profile):
    for key in ("package", "types"):
        expect("headroom " + key, program[key], previous[key])
    return run_checker(SCALAR, ["typed-headroom", profile], [canonical(program)],
                       trailing=[PATTERNS / name for name in ("program.json", "headroom.json", "payment.json")])


def related_core(profile, package, baseline, controls=True):
    program, digest = read_core(package)
    previous, pinned = read_core(baseline)
    if profile in ("carry", "payment"):
        require(pinned == CORE, "unrecognized baseline Core")
        check_syntax(previous)
        functions = program["fns"].copy()
        if profile == "payment":
            run_checker(SCALAR, ["payment-check"], [canonical(functions[ONE])],
                        trailing=[PATTERNS / "payment.json"])
            functions[ONE] = previous["fns"][ONE]
        run_checker(SCALAR, ["carry-check"], [
            canonical(functions[ADD]), canonical(previous["fns"][ADD])],
            trailing=[PATTERNS / "program.json"])
        # Reuse the independent baseline grammar only for the unchanged functions.
        functions[ADD] = previous["fns"][ADD]
        check_syntax({**program, "fns": functions})
    else:
        if profile in ("grouped", "count"):
            require(digest == RELEASES[profile]["core"], "unexpected " + profile + " Core")
        if profile == "count":
            require(pinned == RELEASES["grouped"]["core"], "unexpected grouped baseline Core")
        if profile == "room":
            require(pinned == RELEASES["payment"]["core"], "unexpected payment Core")
        check_headroom(program, previous, profile)

    template = {"carry": "CarryCore", "payment": "PayCore", "room": "RoomCore",
                "grouped": "GroupedCore", "count": "CountCore"}[profile]
    mode = "related-controls" if controls else "related"
    (code, names), sites, bounds = json.loads(run_checker(
        SCALAR, [mode, profile], [canonical(program), canonical(previous)],
        trailing=[HERE / (template + ".lean.in")]))
    report = {"core": digest, "baseline": pinned, "sites": sites, "bounds_checks": len(bounds)}
    if controls or profile in ("room", "grouped", "count"):
        report["controls"] = names
    return code, report


def instruction_controls(raw):
    """Use the same symbolic lifter on each independent Makoto edit."""
    refused, trees = [], []
    for name, reason, data in json.loads(run_checker(BASELINE, ["machine"], [raw])):
        if reason:
            with rejects(refused, name, reason):
                arm.lift(bytes(data))
        else:
            entry, advance, _ = arm.lift(bytes(data))
            trees.append((entry, advance))
    header = (HERE / "Controls.lean.in").read_bytes()
    generated = json.loads(run_checker(BASELINE, ["render"], [encoded(trees), header]))
    report = generated["report"]
    require(refused == report["structural"] and len(refused) == 17 and
            len(report["machine_faults"]) == 13 and len(report["semantic"]) == len(trees) == 11,
            "incomplete instruction controls")
    return generated["source"], report


def source_controls(package):
    """Run the independent projection before testing the release pins."""
    check_source(package)
    relative = Path("target/release") / NAME
    program = (package / relative).read_bytes()
    report = json.loads(run_checker(BASELINE, ["syntax-controls"], [program], trailing=[SYNTAX]))

    released = []
    with tempfile.TemporaryDirectory(prefix="batch-source-") as tmp:
        root = Path(tmp)
        for path in [*SOURCES, relative, relative.with_suffix(".ofuda")]:
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(package / path, root / path)
        check_source(root)
        module, spec = root / "src/reconciliation.mkt", root / "src/reconciliation.spec.mkt"
        artifact, receipt = root / relative, root / relative.with_suffix(".ofuda")
        edits = json.loads(run_checker(BASELINE, ["release"],
                                       [p.read_bytes() for p in (module, spec, artifact, receipt)]))
        for path, key, reason in ((module, "module", "source tree"), (spec, "spec", "source tree"),
                                  (receipt, "open", edits["goal"])):
            with edited(path, edits[key].encode()), rejects(released, key, reason):
                check_source(root)
        check_syntax(json.loads(edits["artifact"]))
        with edited(artifact, edits["artifact"].encode()), edited(receipt, edits["ofuda"].encode()), \
                rejects(released, "contract and matching digests", "Core"):
            check_source(root)
    return {**report, "release_mutations": len(released)}


MUTATIONS = "reconciliation/archive_mutations"


def mutation(mode, *inputs, args=(), trailing=()):
    return run_checker(MUTATIONS, [mode, *args], inputs, trailing=trailing)


def source_rejections(root, variant):
    return int(mutation("source-" + variant, args=(root, HERE / "goal_transitions/releases.json")))


def edits(mode, *inputs, args=(), trailing=()):
    """Read length-delimited edits. Core, Ofuda and executable payloads are opaque."""
    result = mutation(mode, *inputs, args=args, trailing=trailing)
    offset = 0
    while offset < len(result):
        end = result.index(b"\n", offset)
        part, label, reason, size = json.loads(result[offset:end])
        offset = end + 1
        require(0 < size <= len(result) - offset, "invalid edit length")
        yield part, label, reason, result[offset:offset + size]
        offset += size


def project_controls(family, package, project, rejected):
    """Run the original source checker on each Makoto edit in isolation."""
    core = package / "target/release" / NAME
    paths = {"module": package / "src/reconciliation.mkt",
             "spec": package / "src/reconciliation.spec.mkt",
             "core": core, "ofuda": core.with_suffix(".ofuda")}
    for part, label, reason, data in edits("project", *(p.read_bytes() for p in paths.values()),
                                           args=[family]):
        with edited(paths[part], data), rejects(rejected, label, reason):
            project()
    return paths["ofuda"]


@contextmanager
def rehashed(directory, name, data, *, ordered=False):
    manifest = directory / "manifest.json"
    mode = "ordered" if ordered else "rehash"
    updated = mutation(mode, manifest.read_bytes(), data, trailing=[name])
    with edited(directory / name, data), edited(manifest, updated):
        yield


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
             *("package/" + p for p in SOURCES)}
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
        require(identifier("evidence", path.read_bytes()) == "sha256:" + path.name,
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
    core, report["core_row"] = baseline_module(image.parent / "package", controls)
    (output / "CoreRow.lean").write_text(core, encoding="utf-8")
    entry, iteration, _ = arm.lift(raw)
    machine, report["execution"] = arm.batch_module("image", raw, "Execution.lean.in", entry, iteration)
    (output / "Execution.lean").write_text(machine, encoding="utf-8")
    adapter = arm.adapter(image)
    template = (HERE / "Wrapper.lean.in").read_text(encoding="utf-8")
    (output / "Wrapper.lean").write_text(template.replace("@GUARD@", adapter.pop("expression")),
                                         encoding="utf-8")
    harness, closure = arm.timing_lift(image, controls)
    require(closure["wrapper"] == adapter["start"], "disconnected batch adapter")
    (output / "Timed.lean").write_text(harness, encoding="utf-8")
    report.update(wrapper=adapter, driver=closure)
    modules = ["Batch", "Spec", "Instructions", "Totals", "Linked", "Chunks", "Wrapper", "Timed",
               "CoreRow", "Decode", "Machine", "Execution", "Agreement"]
    if controls:
        tests, report["controls"] = instruction_controls(raw)
        (output / "Controls.lean").write_text(tests, encoding="utf-8")
        report["controls"].update(arm.adapter(image, controls=True))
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
            report["theorems"].extend(arm.entry_axioms("room", output / "RoomEntry.log"))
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
    adapter = arm.adapter(image)
    guard = adapter.pop("expression")
    harness, closure = arm.timing_lift(image)
    schedule("driver", closure["wrapper"].encode(), adapter["start"].encode(),
             (HERE / "Wrapper.lean.in").read_bytes(), guard.encode(), harness.encode(),
             (out / "Wrapper.lean").read_text().encode(), (out / "Timed.lean").read_text().encode())
    report.update(wrapper=adapter, driver=closure)


def prove_projection(sources, out, lean_bin, *, prints):
    """Compile the native reader's module list in the fresh output tree."""
    package = "reconciliation/projection"
    # The insertion order is the import order used by the compiler.
    payload = json.dumps({name: text.decode() for name, text in sources.items()},
                         separators=(",", ":"), ensure_ascii=False).encode()
    plan = run_checker(package, ["proof-stage"], [payload], trailing=[out])
    result = prove(plan.decode().splitlines(), {}, out.resolve(), lean_bin.resolve())
    evidence = run_checker(package, ["proof-check"], [payload, encoded(prints)], trailing=[out])
    return result["lean"], json.loads(evidence)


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


def archive_controls(archive, tools):
    """Validate the inventory and image bindings in an isolated snapshot."""
    info = inputs(archive, tools)
    rejected, changed = [], []
    with tempfile.TemporaryDirectory(prefix="batch-archive-") as tmp:
        root = Path(tmp) / "archive"
        shutil.copytree(archive, root, symlinks=True, copy_function=shutil.copyfile)
        inputs(root, tools)
        manifest = root / "manifest.json"
        original = manifest.read_bytes()
        for _, label, reason, data in edits("manifests", original):
            with edited(manifest, data), rejects(rejected, label, reason):
                inputs(root, tools)

        def reindex(label, reason="package layout"):
            files = inventory(root)
            del files["manifest.json"]
            updated = mutation("reindex", original, encoded(files))
            with edited(manifest, updated), rejects(rejected, label, reason):
                inputs(root, tools)

        for name in DRIVERS:
            path = root / name
            with edited(path, path.read_bytes() + b"\n"):
                reindex(name, "driver changed")

        stray = root / "additional.rs"
        stray.write_bytes(b"")
        with rejects(rejected, "unlisted file", "archive"):
            inputs(root, tools)
        reindex("additional file")
        stray.unlink()
        stray.symlink_to("main.rs")
        with rejects(rejected, "indirect path", "symlink"):
            inputs(root, tools)
        stray.unlink()
        obj = root / "kernel.o"
        removed = Path(tmp) / "kernel.o"
        obj.rename(removed)
        reindex("missing object")
        removed.rename(obj)

        evidence = next(root / k for k in info["files"] if ".evidence/" in k)
        nested = evidence.parent / "nested"
        nested.mkdir()
        for moved in (evidence.with_name("z" * 64), nested / evidence.name):
            evidence.rename(moved)
            reindex(moved.relative_to(root).as_posix())
            moved.rename(evidence)
        nested.rmdir()
        inputs(root, tools)

        image = root / "measure"
        other = archive / "measure"
        baseline = compare_images(image, other)
        require(baseline["whole_file_identical"], "image copy differs")
        layout = arm.Image(image)
        metadata = {
            "addr": layout.text.addr, "offset": layout.text.offset,
            "entry": int(baseline["entry"], 16), "call": int(baseline["wrapper_call"], 16),
            "constants": layout._section("__TEXT", "__const").offset,
            "symbols": max(s.offset + s.size for s in layout.sections if s.backed),
            "batch": arm.SYMBOL,
            "wrapper": next(n for n in layout._symbols if n.endswith("_4main6corpus3ffi12record_batch")),
        }
        for _, label, reason, data in edits("images", layout.data, encoded(metadata)):
            with rehashed(root, "measure", data):
                inputs(root, tools)
                with rejects(changed, label, reason):
                    compare_images(image, other)
                if label == "wrapper call":
                    with rejects(changed, "self comparison", "direct wrapper call"):
                        compare_images(image, image)
    return {"archive_mutations": len(rejected), "image_mutations": len(changed)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--tools", type=Path, help="trusted kamotsu and makotoc directory")
    parser.add_argument("--output", type=Path, help="new directory for Lean and results")
    parser.add_argument("--lean-bin", type=Path, help="Lean 4.30 bin directory, separate from PATH")
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--archive-controls", action="store_true", help="only test stored inventory and image checks")
    parser.add_argument("--source-controls", type=Path, metavar="PACKAGE",
                        help="test just the projection and release identities of a verified package")
    args = parser.parse_args()
    if args.source_controls:
        if args.archive or args.tools or args.output or args.lean_bin or args.mutations or args.archive_controls:
            parser.error("--source-controls takes only a verified package directory")
        print(json.dumps(source_controls(args.source_controls), sort_keys=True))
        return
    if not args.archive or not args.tools:
        parser.error("archive replay requires --archive and --tools")
    if args.archive_controls:
        if args.output or args.lean_bin or args.mutations:
            parser.error("--archive-controls takes only --archive and --tools")
        print(json.dumps(archive_controls(args.archive, args.tools), sort_keys=True))
        return
    if not args.output:
        parser.error("a full proof run requires --output")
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
        projection = check_source(root / "package")
        modules, lifted = generate(root / "measure", out, args.mutations)
        with ThreadPoolExecutor(max_workers=1) as pool:
            proof = pool.submit(prove, modules, lifted, out, lean_bin)
            report["source"] = replay(root, tools, work, projection)
            report["rebuild"] = rebuild(root, info, work)
            report["proof"] = proof.result()
        require(lifted["execution"]["sha256"] == report["rebuild"]["function_sha256"],
                "interpreted bytes differ from rebuilt function")
        if args.mutations:
            report["controls"] = {**source_controls(root / "package"), **check_timing(root, info, mutations=True),
                                  **archive_controls(root, tools)}
        require(inputs(root, tools) == info, "archived inputs changed during replay")
        text = json.dumps(report, indent=2, sort_keys=True)
        (out / "report.json").write_text(text + "\n", encoding="utf-8")
        print(text)


if __name__ == "__main__":
    main()
