"""Check linked Windows PE entries against fresh executions of their verified Core."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import approval
import core_link
import receipt


HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent))
from core_binding import encoded, run_checker

ROOT = HERE.parents[2]
FIXTURES = {"pair": 20, "octet": 11, "workspace": 80, "transfer": 28, "search": 53, "divrem": 42,
            "mask": 11, "codec": 52, "fill": 54, "ledger": 77}
MODEL = ("Windows", "Arm64", "X86", "Raw", "PE", "Prefix", "Entries")
READ_MODEL = ("Packed", "FieldRules", "Symbolic", "Blocks", "PairStreams", "ReadSchedules", "ReadExecution")
READ_CASES = ("PairAfterByte", "PairAfterEof", "PairAfterHandle", "PairAfterPipe",
              "PairFirstError", "OctetReads")
PRELUDE = """open Windows
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
"""
BLOCK_SIZE = 8
PAIR_COUNT = 1 + 256 + 256 * 256
PAIR_INPUTS = ("", "00", "ff", "0000", "ff00", "00ff", "ffff", "1122", "807f", "112233")
READ_ERROR = b"read_byte: stdin read failed\n"
ALLOC_ERROR = b"scratch_bytes allocation failed\n"


def entry_source(mode, **fields):
    templates = {"proof": "PairSuffix", "outputs": "OutputCases", "stream": "Stream", "reader": "ReaderInput"}
    inputs = [encoded(dict(mode=mode, prelude=PRELUDE, **fields))]
    if mode in templates:
        inputs.append((HERE / "entry_sources" / (templates[mode] + ".lean.in")).read_bytes())
    return run_checker("windows/entry_sources", [], inputs).decode()


def program(arch, binary, name="program"):
    # Lean starts at loadPE with the complete file, including trailing zeros.
    return entry_source("program", arch=arch, image=binary.hex(), name=name)


def parsed_image(arch, image):
    if image["arch"] != arch:
        raise ValueError("wrong proposed PE architecture")
    return run_checker("windows/pe_cases", [], [encoded(image)]).decode()


def observation(output, status, error=b"", live=()):
    return f"⟨{list(output)}, {status}, {list(error)}, {list(live)}⟩"


def pair_examples():
    for data, status, config in json.loads(entry_source("samples", pairs=PAIR_INPUTS)):
        yield bytes.fromhex(data), status, config


@lru_cache(maxsize=128)
def cases(name, output, status):
    # Multiple archives can use the same scenario set. Cache immutable rows.
    raw = entry_source("cases", name=name, output=output.hex(), status=status, pairs=PAIR_INPUTS,
                       read=READ_ERROR.hex(), alloc=ALLOC_ERROR.hex())
    return tuple(map(tuple, json.loads(raw)))


def proof(arch, binary, scenarios, name):
    return entry_source("proof", arch=arch, image=binary.hex(), scenarios=scenarios, name=name)


def entry_proof(arch, binary, name, output, status, mutations):
    """Render the same entry theorems for proof production and archive comparison."""
    image = receipt.parse_image(binary, arch)
    scenarios = list(cases(name, output, status))
    code = proof(arch, binary, scenarios, name)
    if name in ("pair", "octet"):
        code = "import Lean\n" + code + parsed_image(arch, image)
    if mutations and name == "transfer":
        code += controls(arch, binary, output, status)
    return scenarios, code


def module_path(module):
    if module == "CoreJson":
        return ROOT / "formal/lean/audit/NativeProof/CoreJson.lean"
    return HERE / f"{module}.lean"


def check_model(report):
    for module in MODEL:
        name = f"{module}.lean"
        digest = hashlib.sha256((HERE / name).read_bytes()).hexdigest()
        if report.get("source_sha256", {}).get(name) != digest:
            raise ValueError(f"{name} differs from the refinement report")


def prepare_toolchain(directory):
    pin = ROOT / "formal/lean/lean-toolchain"
    shutil.copyfile(pin, directory / "lean-toolchain")
    version = pin.read_text(encoding="utf-8").strip().removeprefix("leanprover/lean4:v")
    actual = subprocess.check_output(["lean", "--version"], cwd=directory, text=True)
    if not actual.startswith(f"Lean (version {version},"):
        raise ValueError(f"expected Lean {version}, found {actual.strip()}")


def write_module(directory, module, code):
    # The archive binds the exact UTF-8 source bytes on every audit host.
    (directory / f"{module}.lean").write_bytes(code.encode())


def compile_c_tool(directory, env, sources, name):
    if os.name == "nt":
        # The bundled Windows Clang can fail to rename its temporary objects
        # during a combined compile and link. Keep them in the fresh audit dir.
        subprocess.run(["leanc", "-O2", "-c", *sources], cwd=directory, env=env, check=True)
        sources = [Path(source).with_suffix(".o") for source in sources]
        name += ".exe"
    tool = directory / name
    subprocess.run(["leanc", "-O2", *sources, "-o", tool], cwd=directory, env=env, check=True)
    return tool


def compile_module(directory, module, code):
    write_module(directory, module, code)
    env = dict(os.environ, LEAN_PATH=str(directory))
    cmd = ["lean", "-s", "131072", "-j", "2", "-o", f"{module}.olean", f"{module}.lean"]
    result = subprocess.run(cmd, cwd=directory, env=env, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or "warning:" in result.stdout:
        raise ValueError(f"{module} failed Lean checking\n{result.stdout}")
    subprocess.run(["leanchecker", module], cwd=directory, env=env, check=True)
    return result.stdout.splitlines()


def axioms(title):
    return f"'{title}' depends on axioms: [propext, Classical.choice, Quot.sound]"


def check_entries(log, scenarios):
    counts = {}
    for title, _, _ in scenarios:
        if len(log) < 2 or not log[0].startswith("Except.ok ") or log[1] != axioms(title):
            raise ValueError(f"unexpected Windows dependencies or execution for {title}: {log}")
        counts[title] = int(log[0].removeprefix("Except.ok "))
        log = log[2:]
    if log != ([axioms("pair_suffix")] if "pair_1122" in counts else []):
        raise ValueError(f"unexpected Lean output: {log}")
    return counts


def byte_block(start):
    return entry_source("block", start=start, size=BLOCK_SIZE)


def stream_proof():
    return entry_source("stream", size=BLOCK_SIZE)


def all_inputs(directory, jobs):
    # Each block is checked and replayed separately. The final theorem
    # requires a gap-free cover of all 256 values in the kernel.
    def block(start):
        if compile_module(directory, f"Bytes{start}", byte_block(start)) != [axioms(f"bytes_{start}")]:
            raise ValueError(f"unexpected dependencies for byte block {start}")

    with ThreadPoolExecutor(max_workers=jobs) as workers:
        list(workers.map(block, range(0, 256, BLOCK_SIZE)))
    if compile_module(directory, "Stream", stream_proof()) != [axioms("stream_entry")]:
        raise ValueError("unexpected dependencies for stream theorem")


def read_inputs(directory, jobs):
    results = {"PairExecution": "pair_stream_entry", "PairReads": "pair_read_entry",
               "OctetReads": "octet_read_entry"}

    def check(module):
        source = (HERE / f"{module}.lean").read_text(encoding="utf-8")
        log = compile_module(directory, module, source)
        expected = [axioms(results[module])] if module in results else []
        if log != expected:
            raise ValueError(f"unexpected symbolic proof dependencies or output for {module}: {log}")

    for module in (*READ_MODEL, "PairExecution"):
        check(module)
    # Keep the large symbolic proof terms in separate modules so each
    # kernel replay can release its memory before starting another case.
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        list(workers.map(check, READ_CASES))
    check("PairReads")
    check("PairContract")
    check("OctetContract")


def binding_controls(arch, binary, raw, verdict):
    # Recompute the Ofuda identity for the open obligation, so a stale
    # digest alone cannot account for its rejection.
    edited = json.loads(raw)
    edited["obligations"][0]["status"] = "open"
    changed = json.dumps(edited, sort_keys=True, separators=(",", ":")).encode()
    other = "aarch64" if arch == "x86_64" else "x86_64"
    for target, image, cert, record in [
        (other, binary, raw, verdict),
        (arch, binary + b"!", raw, verdict),
        (arch, binary, raw + b"!", verdict),
        (arch, binary, raw, dict(verdict, policy=verdict["ofuda"])),
        (arch, binary, raw, dict(verdict, outcome="refused")),
        (arch, binary, changed, dict(verdict, ofuda=receipt.digest("ofuda", changed))),
    ]:
        try:
            receipt.bind("transfer", FIXTURES["transfer"], target, image, cert, record)
        except ValueError:
            continue
        raise ValueError("admitted a changed release or verifier record")


def controls(arch, binary, output, status):
    # Exercise the machine layer directly, past the receipt's digest check.
    image = receipt.parse_image(binary, arch)
    base, text = image["code"], bytes.fromhex(image["bytes"])
    if binary.count(text) != 1 or binary.count(b"true ") != 1:
        raise ValueError("ambiguous transfer control location")
    entry = binary.index(text) + image["entry"] - base
    trap = bytes.fromhex("000020d4" if arch == "aarch64" else "cc")
    stopped = binary[:entry] + trap + binary[entry + len(trap):]
    literal = binary.replace(b"true ", b"True ")
    changed = b"T" + output[1:]
    if changed == output or literal == binary:
        raise ValueError("ineffective transfer control")
    other = "x86_64" if arch == "aarch64" else "aarch64"
    return f"""
#guard (program.bind fun p => run p 1 (initial p)).isNone
#guard observe program {{}} != some {observation(output, status+1)}
#guard observe program {{}} != some {observation(changed, status)}
{program(other, binary, "wrongTarget")}
#guard wrongTarget.isNone
{program(arch, binary.replace(b"WriteFile", b"OtherFile"), "wrongAPI")}
#guard wrongAPI.isNone
{program(arch, binary[:-1], "truncated")}
#guard truncated.isNone
{program(arch, stopped, "trapped")}
#guard trapped.isSome && (observe trapped {{}}).isNone
{program(arch, literal, "edited")}
#guard observe edited {{}} == some {observation(changed, status)}
"""


def output_controls(arch, inputs, entries):
    # Cover every output prefix and uniform chunk cap in all seven writers.
    rows = [(name, inputs[name].hex(), entries[name]["stdout_hex"])
            for name in FIXTURES if entries[name]["stdout_hex"]]
    return entry_source("outputs", arch=arch, outputs=rows)


def reference(kamotsu, name, core):
    source = HERE / "fixtures" if name in ("octet", "workspace", "pair") else ROOT / "examples"
    package = source / name
    out, status = receipt.reference(kamotsu, package, core)
    if name == "octet":
        if (out, status) != (b"", 77):
            raise ValueError("wrong reference EOF behavior")
        for value in range(256):
            result = receipt.reference(kamotsu, package, core, bytes([value]))
            if result != (b"", (value + 1) % 256):
                raise ValueError(f"wrong reference behavior on byte {value}")
    elif name == "pair":
        for data, expected, _ in pair_examples():
            actual = receipt.reference(kamotsu, package, core, data) if data else (out, status)
            if actual != (b"", expected):
                raise ValueError(f"wrong reference behavior for pair input {data.hex()}")
    elif status != (36 if name == "workspace" else 0):
        raise ValueError("wrong reference exit status")
    return out, status


def check_inventory(inputs, unsigned):
    expected = {f"{name}.{suffix}" for name in FIXTURES for suffix in ("exe", "ofuda", "json")}
    if not unsigned:
        expected.add(receipt.MANIFEST)
    files = list(inputs.iterdir())
    if {p.name for p in files} != expected or any(p.is_symlink() or not p.is_file() for p in files):
        raise ValueError("unexpected Windows input inventory for the selected provenance mode")


def check_producer(args, inputs, arch):
    check_inventory(inputs, args.unsigned)
    return {"unsigned": True} if args.unsigned else receipt.verify_inputs(
        inputs, arch, args.run_id, args.attempt, args.commit)


def audit(args, directory, inputs):
    origin = check_producer(args, inputs, args.arch)
    prepare_toolchain(directory)
    for module in MODEL:
        compile_module(directory, module, (HERE / f"{module}.lean").read_text(encoding="utf-8"))

    def check_fixture(item):
        name, count = item
        raw = (inputs / f"{name}.ofuda").read_bytes()
        binary = (inputs / f"{name}.exe").read_bytes()
        verdict = json.loads((inputs / f"{name}.json").read_bytes())
        core, build = receipt.bind(name, count, args.arch, binary, raw, verdict)
        output, status = reference(args.kamotsu, name, core)
        scenarios, code = entry_proof(args.arch, binary, name, output, status, args.mutations)
        if args.mutations and name == "transfer":
            binding_controls(args.arch, binary, raw, verdict)
        steps = check_entries(compile_module(directory, name.capitalize(), code), scenarios)
        print(f"{args.arch} {name}: {steps}, {len(output)} bytes, exit {status}", flush=True)
        return name, dict(core=core, obligations=count, toolchain=build,
                          ofuda=verdict["ofuda"], artifact=verdict["artifact"],
                          exit_status=status, stdout_hex=output.hex(), steps=steps,
                          reference_cases={"octet": 257, "pair": len(PAIR_INPUTS)}.get(name, 1))

    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        entries = dict(workers.map(check_fixture, FIXTURES.items()))
    if len({entry["toolchain"] for entry in entries.values()}) != 1:
        raise ValueError("mixed toolchain builds in Windows release export")
    core_link.export(args.makotoc, directory, entries)
    core_link.programs(directory, entries)
    core_link.programs(directory, entries, writers=True)
    if args.mutations:
        binaries = {name: (inputs / f"{name}.exe").read_bytes() for name in FIXTURES}
        compile_module(directory, "OutputTests", output_controls(args.arch, binaries, entries))
    print(f"{args.arch} checking all 256 input bytes", flush=True)
    all_inputs(directory, args.jobs)
    print(f"{args.arch} proving input streams and all 32-bit read errors", flush=True)
    read_inputs(directory, args.jobs)
    sources = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(directory.glob("*.lean"))}
    return dict(architecture=args.arch, provenance=origin, entries=entries, mutations=args.mutations,
                stream_theorems={"octet": "stream_entry", "pair": "pair_stream_entry"},
                read_theorems={"octet": "octet_read_entry", "pair": "pair_read_entry"},
                source_sha256=sources)


def compile_sweep(directory, source):
    # Compile only local sources and the literal PE bytes. Never import code
    # from a downloaded proof bundle or execute the Windows binary here.
    prepare_toolchain(directory)
    modules = (*MODEL, "PairSweep")
    for module in modules:
        shutil.copyfile(HERE / f"{module}.lean", directory / f"{module}.lean")
    write_module(directory, "Main", source)
    env = dict(os.environ, LEAN_PATH=str(directory))
    sources = []
    for name in (*modules, "Main"):
        sources.append(f"{name}.c")
        subprocess.run(["lean", "-c", f"{name}.c", "-o", f"{name}.olean", f"{name}.lean"],
                       cwd=directory, env=env, check=True)
    return compile_c_tool(directory, env, sources, "sweep")


def pair_ranges(jobs):
    bounds = run_checker("windows/pair_checks", [], [b"ranges", str(jobs).encode()])
    return map(tuple, json.loads(bounds))


def compare_statuses(reference, actual):
    digest = run_checker("windows/pair_checks", [], [b"compare", reference, actual])
    return digest.decode("ascii")


def pair_sweep(argv):
    """Exercise the compiled Lean model on every input of length zero, one or two."""
    parser = argparse.ArgumentParser(prog="refine.py pair-sweep", description=pair_sweep.__doc__)
    parser.add_argument("arch", choices=receipt.MACHINES)
    parser.add_argument("binary", type=Path, help="pair.exe from the Windows gate")
    parser.add_argument("--report", type=Path, help="require the artifact digest in this refinement report")
    parser.add_argument("--core-runner", type=Path, help="check all ten entries with the local windows_pair_audit")
    parser.add_argument("--statuses", type=Path, help="new file for exit statuses agreed by both evaluators")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args(argv)
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.core_runner and not args.report:
        parser.error("--core-runner requires --report")
    if args.statuses and not args.core_runner:
        parser.error("--statuses requires --core-runner")
    binary = args.binary.read_bytes()
    receipt.parse_image(binary, args.arch)
    generated = run_checker("windows/pair_checks", [], [args.arch.encode(), binary, PRELUDE.encode()])
    artifact, source = generated.decode().split("\n", 1)
    reference = None
    if args.report is not None:
        report = json.loads(args.report.read_bytes())
        if report["architecture"] != args.arch or report["entries"]["pair"]["artifact"] != artifact:
            raise ValueError("pair executable differs from the refinement report")
        check_model(report)
        if args.core_runner:
            reference = subprocess.check_output([args.core_runner.resolve(), "--suite", args.report.resolve()],
                                                env=dict(os.environ, PATH="", KAMOTSU_EVIDENCE_CACHE="off"))
    with tempfile.TemporaryDirectory(prefix="windows-pair-") as tmp:
        tool = compile_sweep(Path(tmp), source)

        def run(bounds):
            data = subprocess.check_output([tool, *map(str, bounds)])
            if len(data) != bounds[1] - bounds[0]:
                raise ValueError(f"wrong number of exit statuses for {bounds}")
            return data

        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            statuses = b"".join(workers.map(run, pair_ranges(args.jobs)))
    if reference is not None:
        digest = compare_statuses(reference, statuses)
        if args.statuses:
            with args.statuses.open("xb") as output:
                output.write(statuses)
        print(f"{args.arch} pair Core and PE statuses agree, SHA-256 {digest}")
    print(f"{args.arch} pair {artifact} passed {PAIR_COUNT} compiled-model cases")


def contract_entries(args):
    check_producer(args, args.inputs, args.arch)
    entries = {}
    builds = set()
    for name, count in FIXTURES.items():
        image = (args.inputs / f"{name}.exe").read_bytes()
        raw = (args.inputs / f"{name}.ofuda").read_bytes()
        verdict = approval.parse((args.inputs / f"{name}.json").read_bytes())
        core, build = receipt.bind(name, count, args.arch, image, raw, verdict)
        entries[name] = dict(core=core)
        builds.add(build)
    if len(builds) != 1:
        raise ValueError("mixed Windows toolchains")
    return entries


def reject_contract(directory, label, code, expected):
    # Require the kernel to reject this particular equality. A bad import,
    # timeout, parser error or an ineffective mutation is a failed control.
    result = subprocess.run(["lean", "-s", "131072", "-j", "2", "--stdin"], input=code,
                            cwd=directory, env=dict(os.environ, LEAN_PATH=str(directory)),
                            capture_output=True, encoding="utf-8", timeout=300)
    if (result.returncode != 1 or result.stderr or result.stdout.count("error:") != 1
            or "error: (kernel) declaration type mismatch" not in result.stdout
            or expected not in result.stdout):
        raise ValueError(f"failed {label} control: {result.stdout[:800]} {result.stderr[:300]}")
    print(f"rejected {label}", flush=True)


def contract_controls(directory, proofs, entries, *, writers):
    # Construct from the archived bytes, after checking each Core digest.
    names = ("mask", "transfer") if writers else ("octet", "pair")
    request = dict(mode="mutations", writers=writers)
    if not writers:
        request["files"] = core_link.file_rows(receipt.specifications("octet"))
    inputs = [encoded(request), *(core_link.read_core(proofs, entries, name) for name in names)]
    rows = json.loads(run_checker("windows/core_sources", [], inputs))
    expected = ("projectCore",) * 2 if writers else ("read files", "projectCore", "projectCore")
    for (label, equality, code), required in zip(rows, expected, strict=True):
        if equality != required:
            raise ValueError(f"wrong contract control for {label}")
        reject_contract(directory, label, code, required)


def replay_contracts(directory, proofs, entries, *, mutations=False):
    prepare_toolchain(directory)
    # Never run Lean code or load object files supplied by the archive.
    generated = {"CorePrograms": core_link.programs(proofs, entries),
                 "WriterPrograms": core_link.programs(proofs, entries, writers=True)}
    checked = {"Lean", "Std"}

    def prepare(module):
        if module in checked:
            return
        code = generated.get(module) or module_path(module).read_text(encoding="utf-8")
        for dependency in re.findall(r"^import (\w+)$", code, re.MULTILINE):
            prepare(dependency)
        if compile_module(directory, module, code):
            raise ValueError(f"unexpected proof output from {module}")
        checked.add(module)

    for writers in (False, True):
        prepare("WriterCorrect" if writers else "SourceCorrect")
        for name in core_link.theorems(writers):
            raw = core_link.read_core(proofs, entries, name)
            proof = core_link.contract_proof(name, raw)
            log = compile_module(directory, name.capitalize() + "Public", proof)
            if log != [axioms(name + "_contract_checked")]:
                raise ValueError(f"unexpected contract proof dependencies for {name}")
            print(f"{name} public contracts checked", flush=True)
        if mutations:
            contract_controls(directory, proofs, entries, writers=writers)


def contracts(argv):
    parser = argparse.ArgumentParser(description="Replay public function proofs from the released Windows Core.")
    parser.add_argument("arch", choices=("x86_64", "aarch64"))
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--proofs", type=Path, required=True, help="refinement archive containing core/")
    parser.add_argument("--mutations", action="store_true", help="also check rejection of changed contracts")
    receipt.add_producer_arguments(parser)
    args = parser.parse_args(argv)
    receipt.check_producer_arguments(parser, args)
    entries = contract_entries(args)
    with tempfile.TemporaryDirectory(prefix="windows-contracts-") as tmp:
        replay_contracts(Path(tmp), args.proofs, entries, mutations=args.mutations)


READER = "windows/reader_plans"


def reader_input(arch, image, raw, bound):
    receipt.parse_image(image, arch)
    return entry_source("reader", arch=arch, image=image.hex(), core=raw.hex(), bound=bound,
                        term=core_link.source_program(raw), tree=core_link.tree(json.loads(raw)))


def reader_binding(inputs, arch, *, signed=False):
    run_checker(READER, ["signed" if signed else "inputs", inputs], [])
    image = (inputs / "escape.exe").read_bytes()
    ofuda = (inputs / "escape.ofuda").read_bytes()
    verdict = approval.parse((inputs / "escape.json").read_bytes())
    core, toolchain = receipt.bind("escape", 5, arch, image, ofuda, verdict)
    request = encoded(dict(core=core, toolchain=toolchain, verdict=verdict))
    return image, json.loads(run_checker(READER, ["entry"], [request, ofuda]))


def reader_archive(directory, arch, image, raw, entry, origin, *, toolchain=None, output=None):
    # Regenerate the input declaration from the verified bytes on both paths.
    request = encoded(dict(arch=arch, entry=entry, origin=origin, toolchain=toolchain))
    inputs = [request, raw, image, reader_input(arch, image, raw, 2).encode()]
    paths = [HERE, directory]
    if output is not None:
        return run_checker(READER, ["publish"], inputs, trailing=[*paths, output])
    return run_checker(READER, ["check"], inputs, trailing=paths)


def check_reader_archive(directory, inputs, arch, origin, toolchain):
    image, entry = reader_binding(inputs, arch, signed=origin != {"unsigned": True})
    raw = run_checker(READER, ["core", directory], [])
    digest = reader_archive(directory, arch, image, raw, entry, origin, toolchain=toolchain)
    return raw, entry["goals"], digest.decode()


def reader_proofs(paths, bound):
    request = encoded(dict(paths=paths, bound=bound))
    modules = json.loads(run_checker(READER, ["plan"], [request]))
    return modules["parts"], modules["proof"]


def replay_reader(directory, arch, image, raw, bound, jobs, controls=False):
    code = reader_input(arch, image, raw, bound)
    prepare_toolchain(directory)
    for module in json.loads(run_checker(READER, ["model"], [])):
        if compile_module(directory, module, module_path(module).read_text(encoding="utf-8")):
            raise ValueError(f"unexpected output from {module}")
    log = compile_module(directory, "ReaderInput", code)
    transcript = dict(log=log, bound=bound)
    plan = json.loads(run_checker(READER, ["discover"], [encoded(transcript)]))
    parts = plan["parts"]
    if controls:
        source = (HERE / "reader_plans/ReaderControls.lean.in").read_text(encoding="utf-8")
        if compile_module(directory, "ReaderControls", source):
            raise ValueError("unexpected reader controls output")

    def check(name):
        return compile_module(directory, name.capitalize(), parts[name])

    transcript["batches"] = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for i, lines in enumerate(pool.map(check, parts), 1):
            transcript["batches"].append(lines)
            if i % 8 == 0:
                print(f"{arch} checked {i}/{len(parts)} reader batches", flush=True)
    transcript["conclusion"] = compile_module(directory, "ReaderProof", plan["proof"])
    branches = int(run_checker(READER, ["verify"], [encoded(transcript)]))
    print(f"{arch} reader translation checked for all byte streams, at most {bound} reads, "
          f"{branches} branches, {len(parts)} batches", flush=True)


def reader(argv):
    parser = argparse.ArgumentParser(description="Check a Windows byte-reader translation against verified Core.")
    parser.add_argument("arch", choices=receipt.MACHINES)
    parser.add_argument("--bound", type=int, required=True, help="maximum number of read attempts, including EOF")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--inputs", type=Path, help="local escape regression export")
    parser.add_argument("--makotoc", type=Path, help="fresh compiler for the regression")
    parser.add_argument("--core", type=Path, help="canonical Core of a proof-admitted reader")
    parser.add_argument("--image", type=Path, help="complete PE to compare with --core")
    parser.add_argument("--output", type=Path, help="archive the checked two-read regression in a new directory")
    receipt.add_producer_arguments(parser)
    args = parser.parse_args(argv)
    receipt.check_producer_arguments(parser, args)
    if args.output and (not args.inputs or args.bound != 2 or args.output.exists()):
        parser.error("the regression archive requires --inputs, --bound 2 and a new output directory")
    if args.bound < 0 or args.jobs < 1:
        parser.error("require nonnegative --bound and positive --jobs")
    if args.inputs and args.makotoc and not (args.image or args.core):
        signed = args.run_id is not None
        origin = (receipt.verify_inputs(args.inputs, args.arch, args.run_id, args.attempt, args.commit)
                  if signed else {"unsigned": True})
        image, entry = reader_binding(args.inputs, args.arch, signed=signed)
        package = HERE / "fixtures/escape"
        raw = subprocess.check_output([args.makotoc.resolve(), "emit-core", package], cwd=package,
                                      env=dict(os.environ, PATH="", KAMOTSU_EVIDENCE_CACHE="off"),
                                      stdin=subprocess.DEVNULL).removesuffix(b"\n")
        run_checker(READER, ["regression"], [encoded(dict(entry=entry)), raw])
    elif args.image and args.core and not (args.inputs or args.makotoc):
        image, raw = args.image.read_bytes(), args.core.read_bytes().removesuffix(b"\n")
    else:
        parser.error("supply either --inputs and --makotoc or --image and --core")
    with tempfile.TemporaryDirectory(prefix="windows-reader-") as tmp:
        replay_reader(Path(tmp), args.arch, image, raw, args.bound, args.jobs, controls=bool(args.inputs))
        if args.output:
            reader_archive(Path(tmp), args.arch, image, raw, entry, origin, output=args.output)


def main():
    if sys.argv[1:2] == ["reader"]:
        return reader(sys.argv[2:])
    if sys.argv[1:2] == ["contracts"]:
        return contracts(sys.argv[2:])
    if sys.argv[1:2] == ["pair-sweep"]:
        return pair_sweep(sys.argv[2:])
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch", choices=receipt.MACHINES)
    parser.add_argument("--inputs", type=Path, required=True, help="Windows gate --proof-inputs directory")
    parser.add_argument("--kamotsu", type=Path, required=True, help="local interpreter for this checkout")
    parser.add_argument("--makotoc", type=Path, help="checked Core exporter (default: next to kamotsu)")
    parser.add_argument("--output", type=Path, required=True, help="new directory for checked Lean sources and report")
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--jobs", type=int, default=2, help="concurrent Lean proofs")
    receipt.add_producer_arguments(parser)
    args = parser.parse_args()
    receipt.check_producer_arguments(parser, args)
    if args.makotoc is None:
        args.makotoc = args.kamotsu.with_name("makotoc" + args.kamotsu.suffix)
    if args.jobs < 1 or args.output.exists():
        parser.error("use a positive --jobs and a new output directory")
    with tempfile.TemporaryDirectory(prefix="windows-proof-") as tmp:
        directory = Path(tmp)
        inputs = directory / "inputs"
        shutil.copytree(args.inputs, inputs, symlinks=True)
        report = audit(args, directory, inputs)
        args.output.mkdir(parents=True)
        shutil.copyfile(directory / "lean-toolchain", args.output / "lean-toolchain")
        shutil.copytree(directory / "core", args.output / "core")
        for path in directory.glob("*.lean"):
            shutil.copyfile(path, args.output / path.name)
        (args.output / "results.json").write_bytes((json.dumps(report, indent=2) + "\n").encode())


if __name__ == "__main__":
    main()
