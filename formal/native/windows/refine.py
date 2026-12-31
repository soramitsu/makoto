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
from subprocess import run as check_mutation
import sys
import tempfile

import approval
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
        code += entry_source("controls", arch=arch, image=binary.hex(), layout=image,
                             output=output.hex(), status=status)
    return scenarios, code


def module_path(module):
    if module == "CoreJson":
        return ROOT / "formal/lean/audit/NativeProof/CoreJson.lean"
    return HERE / f"{module}.lean"


REFINEMENT = "windows/refinement"


def check_model(report):
    run_checker(REFINEMENT, ["model"], [encoded(report)], trailing=[HERE])


def check_image(report, arch, name, binary, *, writer=False):
    run_checker(REFINEMENT, ["writer" if writer else "entry", arch, name], [encoded(report), binary])


def check_dependencies(label, log, *names):
    try:
        run_checker(REFINEMENT, ["transcript"], [encoded(dict(names=names, log=log))])
    except ValueError as error:
        raise ValueError(f"unexpected proof dependencies for {label}") from error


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
    return json.loads(entry_source("log", names=[row[0] for row in scenarios], log=log))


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
        expected = [results[module]] if module in results else []
        check_dependencies(module, log, *expected)

    for module in (*READ_MODEL, "PairExecution"):
        check(module)
    # Keep the large symbolic proof terms in separate modules so each
    # kernel replay can release its memory before starting another case.
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        list(workers.map(check, READ_CASES))
    check("PairReads")
    check("PairContract")
    check("OctetContract")


def output_controls(arch, inputs, entries):
    # Cover every output prefix and uniform chunk cap in all seven writers.
    rows = [(name, inputs[name].hex(), entries[name]["stdout_hex"])
            for name in FIXTURES if entries[name]["stdout_hex"]]
    return entry_source("outputs", arch=arch, outputs=rows)


def package_root(name):
    return (HERE / "fixtures" if name in ("octet", "workspace", "pair") else ROOT / "examples") / name


def reference(kamotsu, name, core):
    package = package_root(name)
    inputs = json.loads(entry_source("inputs", name=name, pairs=PAIR_INPUTS, runs=[]))
    runs = []
    for data in inputs:
        output, status = receipt.reference(kamotsu, package, core, bytes.fromhex(data))
        runs.append((data, output.hex(), status))
    entry_source("reference", name=name, pairs=PAIR_INPUTS, runs=runs)
    return bytes.fromhex(runs[0][1]), runs[0][2]


def export_core(makotoc, directory, entries):
    receipt.core_links("export", directory, entries, compiler=makotoc)


def check_inventory(inputs, unsigned):
    run_checker(REFINEMENT, ["local" if unsigned else "signed"], [], trailing=[inputs])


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
        core, build = receipt.bind(name, count, args.arch, binary, raw, verdict,
                                   controls=args.mutations and name == "transfer")
        output, status = reference(args.kamotsu, name, core)
        scenarios, code = entry_proof(args.arch, binary, name, output, status, args.mutations)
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
    export_core(args.makotoc, directory, entries)
    receipt.core_programs(directory, entries)
    receipt.core_programs(directory, entries, writers=True)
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


def core_statuses(runner, makotoc, report):
    """Run the interpreter audit on fresh Core of all ten entries."""
    compiler = shutil.which(makotoc)
    if compiler is None:
        raise ValueError(f"missing {makotoc}, see --makotoc")
    # makotoc prints Core only after it has proved the package or replayed
    # its stored proofs. The audit compares the digest with the report.
    env = dict(os.environ, PATH="", KAMOTSU_EVIDENCE_CACHE="off")
    with tempfile.TemporaryDirectory(prefix="windows-core-") as tmp:
        for name in FIXTURES:
            package = package_root(name)
            core = subprocess.check_output([os.path.abspath(compiler), "emit-core", package], cwd=package, env=env)
            (Path(tmp) / f"{name}.json").write_bytes(core)
        return subprocess.check_output([runner.resolve(), "--suite", report.resolve(), tmp], env=env)


def pair_sweep(argv):
    """Exercise the compiled Lean model on every input of length zero, one or two."""
    parser = argparse.ArgumentParser(prog="refine.py pair-sweep", description=pair_sweep.__doc__)
    parser.add_argument("arch", choices=receipt.MACHINES)
    parser.add_argument("binary", type=Path, help="pair.exe from the Windows gate")
    parser.add_argument("--report", type=Path, help="require the artifact digest in this refinement report")
    parser.add_argument("--core-runner", type=Path, help="check all ten entries with this build of pair_audit")
    parser.add_argument("--makotoc", default=os.environ.get("MAKOTOC") or "makotoc",
                        help="checked Core exporter for --core-runner (default: MAKOTOC, or makotoc on PATH)")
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
        check_image(report, args.arch, "pair", binary)
        if report["entries"]["pair"]["artifact"] != artifact:
            raise ValueError("pair projection differs from the refinement report")
        check_model(report)
        if args.core_runner:
            reference = core_statuses(args.core_runner, args.makotoc, args.report)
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
    result = check_mutation(["lean", "-s", "131072", "-j", "2", "--stdin"], input=code,
                            cwd=directory, env=dict(os.environ, LEAN_PATH=str(directory)),
                            capture_output=True, encoding="utf-8", timeout=300)
    request = encoded(dict(mode="rejection", status=result.returncode, stdout=result.stdout,
                           stderr=result.stderr, expected=expected))
    try:
        run_checker(receipt.CORE_SOURCES, [], [request])
    except ValueError as error:
        raise ValueError(f"failed {label} control: {result.stdout[:800]} {result.stderr[:300]}") from error
    print(f"rejected {label}", flush=True)


def contract_controls(directory, proofs, entries, *, writers):
    # Construct from the archived bytes, after checking each Core digest.
    names = ("mask", "transfer") if writers else ("octet", "pair")
    request = dict(mode="mutations", writers=writers)
    if not writers:
        request["files"] = receipt.spec_rows(receipt.specifications("octet"))
    inputs = [encoded(request), *(receipt.read_core(proofs, entries, name) for name in names)]
    rows = json.loads(run_checker("windows/core_sources", [], inputs))
    expected = ("projectCore",) * 2 if writers else ("read files", "projectCore", "projectCore")
    for (label, equality, code), required in zip(rows, expected, strict=True):
        if equality != required:
            raise ValueError(f"wrong contract control for {label}")
        reject_contract(directory, label, code, required)


def replay_contracts(directory, proofs, entries, *, mutations=False):
    prepare_toolchain(directory)
    # Never run Lean code or load object files supplied by the archive.
    generated = {"CorePrograms": receipt.core_programs(proofs, entries),
                 "WriterPrograms": receipt.core_programs(proofs, entries, writers=True)}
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
        for name in receipt.core_plan(writers)["theorems"]:
            raw = receipt.read_core(proofs, entries, name)
            proof = receipt.proof_source("contract", name, raw)
            log = compile_module(directory, name.capitalize() + "Public", proof)
            receipt.check_proof_log("contract", name, log)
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
                        term=run_checker(receipt.PROJECTION, [], [b"reader", raw]).decode(),
                        tree=run_checker(receipt.CORE_SOURCES, [], [encoded(dict(mode="tree")), raw]).decode())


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


# Makoto supplies ordered batches of source modules and expected Lean
# declarations. Only this host invokes the pinned process tools.
SCHEDULES = "windows/write_sources"


def schedule(mode, **fields):
    data = json.dumps(dict(mode=mode, **fields), separators=(",", ":")).encode()
    return json.loads(run_checker(SCHEDULES, [], [data]))


def schedule_controls(arch, inputs, graphs):
    run_checker("windows/comparison", ["graphs"], [encoded(graphs)])
    proposals = {n: parsed_image(arch, receipt.parse_image(inputs[n], arch)) for n in ("octet", "pair")}
    requests = schedule("requests", arch=arch, parsed=proposals, graphs=graphs)
    sources = {}
    for name, request in requests.items():
        if "kind" in request:
            template = (HERE / "comparison" / (request["kind"] + ".lean.in")).read_bytes()
            source = template if request["kind"] == "Octet" else run_checker(
                "windows/comparison", ["render"], [encoded(request), template])
            sources[name] = source.decode()
        else:
            source = run_checker("windows/pair_sources", [], [encoded(request)])
            sources[name] = source.decode() if request["task"] == "coverage" else json.loads(source)
    return schedule("waves", sources=sources)


def compile_enumerator(directory, plan, main):
    env = dict(os.environ, LEAN_PATH=str(directory))
    files = []
    entry = plan["generator"]
    for name in (*plan["model"], entry):
        text = main if name == entry else module_path(name).read_text(encoding="utf-8")
        write_module(directory, name, text)
        files.append(f"{name}.c")
        subprocess.run(["lean", "-j", "2", "-c", files[-1], "-o", f"{name}.olean", f"{name}.lean"],
                       cwd=directory, env=env, check=True)
        if name not in (entry, "WriteGenerator", "DiagnosticGenerator"):
            subprocess.run(["leanchecker", name], cwd=directory, env=env, check=True)
    return compile_c_tool(directory, env, files, "writer")


def schedule_replay(args, kind, directory):
    raw = args.report.read_bytes()
    report = json.loads(raw)
    writers = kind == "writes"
    plan = schedule("plan", kind=kind)
    check_model(report)
    inputs = {}
    for name in plan["inputs"]:
        binary = (args.inputs / f"{name}.exe").read_bytes()
        check_image(report, args.arch, name, binary, writer=writers)
        receipt.parse_image(binary, args.arch)
        inputs[name] = binary
    parent = report["entries"]
    programs = receipt.core_programs(args.report.parent, parent, writers=writers)
    prepared = schedule("prepare", arch=args.arch, kind=kind, entries=parent,
                        images={n: data.hex() for n, data in inputs.items()})
    prepare_toolchain(directory)
    tool = compile_enumerator(directory, plan, prepared["main"])

    def compile_job(job):
        module, source, expected = job
        if source is None:
            source = module_path(module).read_text(encoding="utf-8")
        log = compile_module(directory, module, source)
        if isinstance(expected, dict):
            receipt.check_proof_log(expected["stage"], expected["name"], log)
        elif log or expected:
            check_dependencies(module, log, *expected)

    entries, graphs = {}, {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        def replay(waves):
            for wave in waves:
                list(pool.map(compile_job, wave))

        for name in plan["before"]:
            compile_job((name, None, []))
        for case, table in prepared["tables"].items():
            lines = subprocess.check_output([tool, case, *plan["argv"]], cwd=directory, encoding="utf-8")
            frames, links = schedule("parse", lines=lines.splitlines())
            checked = schedule("table", **table, frames=frames, links=links)
            entry = checked["entry"]
            print(f"{args.arch} {case}: {entry['frames']} frames, {entry['responses']} responses", flush=True)
            replay(checked["waves"])
            entries[case] = entry
            if not writers:
                graphs[case] = frames, links
            print(f"{args.arch} {case} replayed in kernel", flush=True)
        if writers:
            for name in plan["after"]:
                compile_job((name, None, []))
            for job in prepared["outputs"]:
                compile_job(job)
            replay([prepared["mixed"]])
        else:
            replay(schedule_controls(args.arch, inputs, graphs))
    core = receipt.core_plan(writers)
    releases = {name: receipt.proof_source("release", name, receipt.read_core(args.report.parent, parent, name))
                for name in core["release"]}
    for job in schedule("proofs", kind=kind, core=core, programs=programs, releases=releases):
        compile_job(job)
    contract_controls(directory, args.report.parent, parent, writers=writers)
    request = dict(mode="report", kind=kind, arch=args.arch, entries=entries, core=core,
                   directory=directory.as_posix())
    return run_checker(SCHEDULES, [], [json.dumps(request, separators=(",", ":")).encode(), raw])


def run_schedules(args, kind):
    with tempfile.TemporaryDirectory(prefix="windows-writers-") as tmp:
        directory = Path(tmp)
        results = schedule_replay(args, kind, directory)
        args.output.mkdir(parents=True)
        shutil.copyfile(directory / "lean-toolchain", args.output / "lean-toolchain")
        for path in directory.glob("*.lean"):
            shutil.copyfile(path, args.output / path.name)
        (args.output / "results.json").write_bytes(results)


def schedules(kind, argv):
    parser = argparse.ArgumentParser(description="Check linked Windows write schedules against Lean.")
    parser.add_argument("arch", choices=receipt.MACHINES)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args(argv)
    if args.jobs < 1 or args.output.exists():
        parser.error("use a positive --jobs and a new output directory")
    run_schedules(args, kind)


def main():
    if sys.argv[1:2] in (["writes"], ["diagnostics"]):
        return schedules(sys.argv[1], sys.argv[2:])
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
