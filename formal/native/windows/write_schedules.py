"""Check linked Windows writers against every synchronous WriteFile schedule."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import contract_check
import core_link
import pe
import receipt
import refine


# One length per linked fwrite. The emitter may combine adjacent prints.
# The Core comparison supplies the concatenated bytes. Each WriteFile must
# request the corresponding chunk or its remaining suffix after a short write.
CHUNKS = {
    "mask": [6, 6],
    "codec": [6, 3, 3],
    "ledger": [5, 3, 3, 3, 6],
    "fill": [2, 2, 2, 2, 1] * 3,
    "search": [1, 1, 4, 1, 1, 1, 1, 1, 4, 1, 9, 2],
    "divrem": [2, 1, 2, 1, 2, 1, 1, 1, 9, 1, 9, 1, 9, 1],
    "transfer": [5, 3, 3, 6, 3, 3, 6, 3, 21],
}
# Small equalities bound the reduction cache. Separate modules let independent
# workers check disjoint ranges before the kernel verifies their union.
BATCH = 6
PART = 6 * BATCH
MODEL = (*refine.MODEL, "WriteTrace", "WriteGraph", "WriteGenerator")
PROOF = ("WriteInstructions", "WriteCalls", "WriteSeek", "WritePlan", "WriteProof", "WriteSuccess")


def split_output(name, output):
    lengths = CHUNKS[name]
    if sum(lengths) != len(output):
        raise ValueError(f"unexpected output length for {name}")
    rows = []
    offset = 0
    for length in lengths:
        rows.append(list(output[offset:offset + length]))
        offset += length
    return rows


def parse_graph(lines):
    """Check the enumerator's framing before submitting any hints to Lean."""
    if not lines:
        raise ValueError("missing writer graph")
    size, edges = map(int, lines[0].split())
    if size <= 0 or edges <= 0 or len(lines) != size + 1:
        raise ValueError("bad writer graph size")
    frames, links = [], []
    for line in lines[1:]:
        children, literal = line.split("\t", 1)
        indices = list(map(int, children.split()))
        if not literal or any(not 0 <= i < size for i in indices):
            raise ValueError("bad writer graph index or frame")
        frames.append(literal)
        links.append(indices)
    if sum(map(len, links)) != edges:
        raise ValueError("bad writer response count")
    return frames, links


def tree(start, end):
    """Generate logarithmic lookup without a linear scan of packed states."""
    if end == start + 1:
        return f"frame{start}"
    mid = (start + end) // 2
    return f"(if i < {mid} then {tree(start, mid)} else {tree(mid, end)})"


def graph_data(arch, binary, rows, frames):
    code = "import PE\nimport WriteIndexed\n" + refine.PRELUDE + refine.program(arch, binary)
    code += f"def chunks : List (List Nat) := {rows}\n"
    return code + lookup_source(frames) + f"def frames := frameRange lookupFrame 0 {len(frames)}\n"


def lookup_source(frames):
    code = "".join(f"def frame{i} := {literal}\n" for i, literal in enumerate(frames))
    return code + f"def lookupFrame (i : Nat) : WriteFrame := {tree(0, len(frames))}\n"


def graph_part(module, size, start, links):
    code = f"import {module}Data\n" + refine.PRELUDE
    names = []
    for offset in range(0, len(links), BATCH):
        first = start + offset
        batch = links[offset:offset+BATCH]
        names.append(f"range{first}")
        code += f"""
theorem range{first} : framePart (program.map normalized) frames
    (frameRange lookupFrame {first} {len(batch)}) = true :=
  checkedRange (file := program.map normalized) (get := lookupFrame)
    (size := {size}) (start := {first}) (rows := {batch}) (by decide +kernel)
"""
    return code, names


def join_ranges(names, theorem):
    while len(names) > 1:
        names = [f"({theorem} {a} {b})" for a, b in zip(names[::2], names[1::2])] + (
            names[-1:] if len(names) % 2 else [])
    return names[0]


def graph_join(modules, names):
    imports = "".join(f"import {name}\n" for name in modules)
    return imports + refine.PRELUDE + f"""
theorem closed_graph : graphOk program chunks frames = true := by
  rw [graphOk, Bool.and_eq_true]
  refine ⟨by decide +kernel, ?_⟩
  have checked := {join_ranges(names, "joinRange")}
  rw [normalizeFile] at checked
  exact checked

#print axioms closed_graph
"""


def prove_graph(directory, arch, name, binary, rows, frames, links, pool):
    module = name.capitalize()
    if refine.compile_module(directory, module + "Data", graph_data(arch, binary, rows, frames)):
        raise ValueError(f"unexpected table output for {name}")
    modules, names = replay_parts(directory, pool, module, links, graph_part)
    code = graph_join(modules, names)
    if refine.compile_module(directory, module + "Graph", code) != [refine.axioms("closed_graph")]:
        raise ValueError(f"unexpected graph proof dependencies for {name}")
    print(f"{arch} {name} graph replayed in kernel", flush=True)


def replay_parts(directory, pool, module, links, render):
    def replay(start):
        code, names = render(module, len(links), start, links[start:start+PART])
        part = f"{module}Part{start}"
        if refine.compile_module(directory, part, code):
            raise ValueError(f"unexpected proof output for {part}")
        return part, names

    pieces = list(pool.map(replay, range(0, len(links), PART)))
    return [m for m, _ in pieces], [n for _, names in pieces for n in names]


def source(name):
    return refine.module_path(name).read_text(encoding="utf-8")


def mixed_proof(arch, name, binary, rows):
    # Independently of table closure, replay a complete execution
    # with varying limits, a transient failure, a stall and recovery.
    title = f"{name}_mixed_writes"
    code = "import PE\nimport Entries\nimport WritePlan\n" + refine.PRELUDE + refine.program(arch, binary)
    code += f"""
def chunks : List (List Nat) := {rows}
def schedule : Scenario := {{writes := [.limit 1, .failure, .limit 0, .limit 2]}}

theorem {title} : Checks program schedule ⟨writeOutput schedule [] 0 chunks, 0, [], []⟩ := by
  apply checks_of_observe
  decide +kernel

#print axioms {title}
"""
    return title, code


def check_mixed(directory, arch, name, binary, rows):
    title, code = mixed_proof(arch, name, binary, rows)
    if refine.compile_module(directory, name.capitalize() + "Mixed", code) != [refine.axioms(title)]:
        raise ValueError(f"unexpected mixed write dependencies for {name}")
    return title


def generator_source(inputs, arch):
    main = "import WriteGenerator\n" + refine.PRELUDE
    arms = []
    for name, (binary, rows) in inputs.items():
        main += refine.program(arch, binary, f"pe_{name}")
        arms.append(f'  | "{name}" => generateWrites pe_{name} {rows} (emit == "1")')
    main += """
def main (args : List String) : IO Unit := do
  let [name, emit] := args | throw (IO.userError "expected writer and mode")
  match name with
""" + "\n".join(arms) + '\n  | _ => throw (IO.userError "unknown writer")\n'
    return main


def compile_generator(directory, inputs, arch):
    return compile_tool(directory, MODEL, "WriterMain", generator_source(inputs, arch))


def compile_tool(directory, modules, entry, main):
    env = dict(os.environ, LEAN_PATH=str(directory))
    files = []
    for name in (*modules, entry):
        text = main if name == entry else source(name)
        refine.write_module(directory, name, text)
        files.append(f"{name}.c")
        subprocess.run(["lean", "-j", "2", "-c", files[-1], "-o", f"{name}.olean", f"{name}.lean"],
                       cwd=directory, env=env, check=True)
        if name not in (entry, "WriteGenerator", "DiagnosticGenerator"):
            subprocess.run(["leanchecker", name], cwd=directory, env=env, check=True)
    return refine.compile_c_tool(directory, env, files, "writer")


def load_inputs(directory, arch, report):
    if report["architecture"] != arch:
        raise ValueError("wrong Windows architecture for writer replay")
    refine.check_model(report)
    inputs = {}
    for name in CHUNKS:
        entry = report["entries"][name]
        binary = (directory / f"{name}.exe").read_bytes()
        if receipt.digest("artifact", binary) != entry["artifact"] or entry["exit_status"] != 0:
            raise ValueError(f"{name} does not match the writer release report")
        pe.parse(binary, arch)
        inputs[name] = binary, split_output(name, bytes.fromhex(entry["stdout_hex"]))
    return inputs


def core_theorem(name):
    return f"""import WriterPrograms
import {name.capitalize()}Writes
open Windows
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem {name}_core : Writer.Agrees {name}Source program chunks :=
  ⟨0, by decide +kernel, {name}_writes, {name}_successful_writes⟩

#print axioms {name}_core
"""


def prove_core(directory, programs):
    for module, code in (("CoreWriter", source("CoreWriter")), ("WriterPrograms", programs)):
        if refine.compile_module(directory, module, code):
            raise ValueError(f"unexpected Core proof output for {module}")
    results = core_link.theorems(True)
    for name, title in results.items():
        log = refine.compile_module(directory, name.capitalize() + "Source", core_theorem(name))
        if log != [refine.axioms(title)]:
            raise ValueError(f"unexpected Core proof dependencies for {name}")
    return results


def prove_releases(directory, archive, entries, *, writers):
    for module in core_link.release_modules(writers):
        if refine.compile_module(directory, module, source(module)):
            raise ValueError(f"unexpected release module output for {module}")
    results = core_link.release_theorems(writers)
    for name, title in results.items():
        raw = core_link.read_core(archive, entries, name)
        proof = core_link.release_proof(name, raw)
        log = refine.compile_module(directory, name.capitalize() + "Release", proof)
        expected = [name + "_contract_checked", title, name + "_validated", name + "_certified"]
        if log != list(map(refine.axioms, expected)):
            raise ValueError(f"unexpected release proof dependencies for {name}")
    contract_check.controls(directory, archive, entries, writers=writers)
    return results


def run(args, directory):
    raw_report = args.report.read_bytes()
    report = json.loads(raw_report)
    inputs = load_inputs(args.inputs, args.arch, report)
    programs = core_link.programs(args.report.parent, report["entries"], writers=True)
    refine.prepare_toolchain(directory)
    tool = compile_generator(directory, inputs, args.arch)

    if refine.compile_module(directory, "WriteIndexed", source("WriteIndexed")):
        raise ValueError("unexpected proof output from WriteIndexed")
    entries = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for name, (binary, rows) in inputs.items():
            lines = subprocess.check_output([tool, name, "1"], cwd=directory, encoding="utf-8").splitlines()
            frames, links = parse_graph(lines)
            edges = sum(map(len, links))
            print(f"{args.arch} {name}: {len(frames)} frames, {edges} responses", flush=True)
            prove_graph(directory, args.arch, name, binary, rows, frames, links, pool)
            entries[name] = dict(artifact=report["entries"][name]["artifact"], chunks=rows,
                                 frames=len(frames), responses=edges)
    prove_outputs(directory, entries)

    def mixed(name):
        entries[name]["mixed_theorem"] = check_mixed(directory, args.arch, name, *inputs[name])
        print(f"{args.arch} {name} mixed schedule replayed in kernel", flush=True)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(mixed, inputs))
    core_theorems = prove_core(directory, programs)
    releases = prove_releases(directory, args.report.parent, report["entries"], writers=True)
    return dict(architecture=args.arch, entries=entries, core_theorems=core_theorems,
                release_theorems=releases, contract_theorems=core_link.contract_theorems(True),
                report_sha256=hashlib.sha256(raw_report).hexdigest(),
                source_sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                               for p in sorted(directory.glob("*.lean"))})


def output_proof(name, chunks):
    title = f"{name}_writes"
    full = f"{name}_successful_writes"
    output = [b for chunk in chunks for b in chunk]
    code = f"""import {name.capitalize()}Graph
import WriteSuccess
open Windows

theorem {title} (cfg : Scenario) :
    Checks program cfg ⟨writeOutput cfg [] 0 chunks, 0, [], []⟩ :=
  writes_of_graph closed_graph cfg

#print axioms {title}

theorem {full} (cfg : Scenario) (good : SuccessfulWrites cfg) :
    Checks program cfg ⟨{output}, 0, [], []⟩ :=
  successful_writes_of_graph closed_graph cfg good

#print axioms {full}
"""
    return title, full, code


def prove_outputs(directory, entries):
    for module in PROOF:
        if refine.compile_module(directory, module, source(module)):
            raise ValueError(f"unexpected proof output from {module}")
    for name in CHUNKS:
        title, full, code = output_proof(name, entries[name]["chunks"])
        expected = [refine.axioms(title), refine.axioms(full)]
        if refine.compile_module(directory, name.capitalize() + "Writes", code) != expected:
            raise ValueError(f"unexpected writer proof dependencies for {name}")
        entries[name]["theorem"] = title
        entries[name]["success_theorem"] = full


def run_driver(description, audit):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("arch", choices=pe.MACHINES)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1 or args.output.exists():
        parser.error("use a positive --jobs and a new output directory")
    with tempfile.TemporaryDirectory(prefix="windows-writers-") as tmp:
        directory = Path(tmp)
        results = audit(args, directory)
        args.output.mkdir(parents=True)
        shutil.copyfile(directory / "lean-toolchain", args.output / "lean-toolchain")
        for path in directory.glob("*.lean"):
            shutil.copyfile(path, args.output / path.name)
        (args.output / "results.json").write_bytes((json.dumps(results, indent=2) + "\n").encode())


if __name__ == "__main__":
    run_driver(__doc__, run)
