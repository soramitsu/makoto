"""Check linked Windows PE entries against fresh executions of their verified Core."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import core_link
import pe
import provenance
import receipt
import symbolic


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FIXTURES = {"pair": 20, "octet": 11, "workspace": 62, "transfer": 28, "search": 53, "divrem": 42,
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
PAIR_INPUTS = ("", "00", "ff", "0000", "ff00", "00ff", "ffff", "1122", "807f", "112233")
READ_ERROR = b"read_byte: stdin read failed\n"
ALLOC_ERROR = b"scratch_bytes allocation failed\n"


def program(arch, binary, name="program"):
    # The theorem starts with the entire file. Lean parses it and decodes
    # instructions at reached PCs. No Python-supplied instruction boundaries.
    arm = str(arch == "aarch64").lower()
    return f"def {name} := loadPE {arm} {len(binary)} 0x{binary[::-1].hex()}\n"


def observation(output, status, error=b"", live=()):
    return f"⟨{list(output)}, {status}, {list(error)}, {list(live)}⟩"


def pair_examples():
    for value in PAIR_INPUTS:
        data = bytes.fromhex(value)
        first = data[0] if data else 23
        second = data[1] if len(data) > 1 else 7
        events = [f".byte {b}" for b in data] + [".eof"] * max(0, 2 - len(data))
        yield data, (first - second) % 256, f"input := [{', '.join(events)}]"


def cases(name, output, status):
    if name == "pair":
        for data, result, inputs in pair_examples():
            yield f"pair_{data.hex()}" if data else "entry", inputs, observation(b"", result)
        yield "second_read_error", "input := [.byte 12, .error 5]", observation(b"", 1, READ_ERROR)
        yield "second_pipe_eof", "input := [.byte 0, .error 109]", observation(b"", 249)
        yield "second_allocation_error", "input := [.eof, .eof], failAllocationAt := some 1", observation(
            b"", 1, ALLOC_ERROR, [4])
        return
    yield "entry", "input := [.eof]" if name == "octet" else "", observation(output, status)
    if name == "octet":
        for code in (38, 109):
            yield f"eof_{code}", f"input := [.error {code}]", observation(output, status)
        yield "read_error", "input := [.error 5]", observation(b"", 1, READ_ERROR)
    elif name == "workspace":
        yield "allocation_error", "allocationFails := true", observation(b"", 1, ALLOC_ERROR)
    elif name == "mask":
        yield "short_writes", "writeLimit := 1", observation(output, status)
        yield "no_progress", "writeLimit := 0", observation(b"", status)
        for limit in (0, 1):
            yield f"write_error_{limit}", f"failAfter := some {limit}", observation(output[:limit], status)
        yield "varying_writes", "writes := [.limit 2, .limit 1, .limit 1]", observation(output, status)
        # The failed first line leaves a prefix. The second line still succeeds.
        _, newline, second = output.partition(b"\n")
        if not newline or not second:
            raise ValueError("mask no longer has two lines")
        yield "transient_error", "writes := [.limit 1, .failure]", observation(output[:1] + second, status)


def proof(arch, binary, scenarios, name):
    code = "import PE\nimport Entries\n" + PRELUDE + program(arch, binary)
    for title, config, goal in scenarios:
        code += f"""
#eval steps program {{ {config} }}
theorem {title} : Checks program {{ {config} }} {goal} := by
  apply checks_of_observe
  decide +kernel
#print axioms {title}
"""
    if name == "pair":
        code += """
#guard (observe program {input := [.byte 0]}).isNone
#guard (observe program {input := [.eof, .eof], failAllocationAt := some 1}).any
  (fun o => o.live == [4])
theorem pair_suffix (tail : List Input) :
    Checks program {input := [.byte 17, .byte 34] ++ tail} ⟨[], 239, [], []⟩ :=
  pair_1122.append tail
#print axioms pair_suffix
"""
    return code


def entry_proof(arch, binary, name, output, status, mutations):
    """Render the same entry theorems for proof production and archive comparison."""
    image = pe.parse(binary, arch)
    scenarios = list(cases(name, output, status))
    code = proof(arch, binary, scenarios, name)
    if name in ("pair", "octet"):
        code = "import Lean\n" + code + symbolic.parsed(arch, image)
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
    return "import Octet\n" + PRELUDE + f"""
theorem bytes_{start} : Covers program {start} {BLOCK_SIZE} := by
  apply covers_block
  decide +kernel
#print axioms bytes_{start}
"""


def stream_proof():
    starts = range(0, 256, BLOCK_SIZE)
    terms = [f"bytes_{start}" for start in starts]
    while len(terms) > 1:
        terms = [f"(Windows.join {a} {b})" for a, b in zip(terms[::2], terms[1::2], strict=True)]
    return "".join(f"import Bytes{i}\n" for i in starts) + PRELUDE + f"""
theorem octet_byte (x : Nat) :
    Checks program {{ input := [.byte (x % 256)] }} (nextByte (x % 256)) := by
  have cover : Covers program 0 256 := {terms[0]}
  exact cover _ (Nat.zero_le _) (Nat.mod_lt _ (by decide))

theorem stream_entry (input : List (Fin 256)) :
    Checks program (fromStream input) (expectedStream input) := by
  refine all_streams entry ?_ input
  intro b h
  simpa only [Nat.mod_eq_of_lt h] using octet_byte b
#print axioms stream_entry
"""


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
    image = pe.parse(binary, arch)
    base, text = image.code
    if binary.count(text) != 1 or binary.count(b"true ") != 1:
        raise ValueError("ambiguous transfer control location")
    entry = binary.index(text) + image.entry - base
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
    # Supplement the kernel proofs for mask with executable regressions for
    # every possible output prefix and uniform chunk cap in all seven writers.
    code = "import PE\nimport Entries\n" + PRELUDE + """
def outputCases (file : Option Image) (out : List Nat) : Bool :=
  observe file {writeLimit := 0} == some ⟨[], 0, [], []⟩ &&
  (List.range out.length).all fun i =>
    observe file {writeLimit := i + 1} == some ⟨out, 0, [], []⟩ &&
    observe file {failAfter := some i} == some ⟨out.take i, 0, [], []⟩
"""
    for name in FIXTURES:
        output = bytes.fromhex(entries[name]["stdout_hex"])
        if output:
            code += program(arch, inputs[name], f"image_{name}")
            code += f"#guard outputCases image_{name} {list(output)}\n"
    return code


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
        expected.add(provenance.MANIFEST)
    files = list(inputs.iterdir())
    if {p.name for p in files} != expected or any(p.is_symlink() or not p.is_file() for p in files):
        raise ValueError("unexpected Windows input inventory for the selected provenance mode")


def check_producer(args, inputs, arch):
    check_inventory(inputs, args.unsigned)
    return {"unsigned": True} if args.unsigned else provenance.verify(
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch", choices=pe.MACHINES)
    parser.add_argument("--inputs", type=Path, required=True, help="Windows gate --proof-inputs directory")
    parser.add_argument("--kamotsu", type=Path, required=True, help="local interpreter for this checkout")
    parser.add_argument("--makotoc", type=Path, help="checked Core exporter (default: next to kamotsu)")
    parser.add_argument("--output", type=Path, required=True, help="new directory for checked Lean sources and report")
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--jobs", type=int, default=2, help="concurrent Lean proofs")
    provenance.add_arguments(parser)
    args = parser.parse_args()
    provenance.check_arguments(parser, args)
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
