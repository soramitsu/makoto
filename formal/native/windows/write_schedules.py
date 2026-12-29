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

import core_link
import receipt
import refine
from core_binding import encoded, run_checker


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


def render(mode, **fields):
    request = dict(mode=mode, prelude=refine.PRELUDE, batch=BATCH, **fields)
    return json.loads(run_checker("windows/write_sources", [], [encoded(request)]))


def split_output(name, output):
    return render("split", name=name, lengths=CHUNKS[name], data=output.hex())


def parse_graph(lines):
    """Check enumerator framing before submitting any hints to Lean."""
    return tuple(render("parse", lines=lines))


def graph_data(arch, binary, rows, frames):
    return render("data", diagnostic=False, scope=refine.PRELUDE, arch=arch,
                  binary=binary.hex(), chunks=rows, frames=frames)


def graph_part(module, size, start, links):
    return tuple(render("part", diagnostic=False, scope=refine.PRELUDE, module=module,
                        size=size, start=start, links=links))


def graph_join(modules, names):
    return render("join", diagnostic=False, scope=refine.PRELUDE, modules=modules, names=names)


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
    return tuple(render("mixed", arch=arch, name=name, binary=binary.hex(), chunks=rows))


def check_mixed(directory, arch, name, binary, rows):
    title, code = mixed_proof(arch, name, binary, rows)
    if refine.compile_module(directory, name.capitalize() + "Mixed", code) != [refine.axioms(title)]:
        raise ValueError(f"unexpected mixed write dependencies for {name}")
    return title


def generator_source(inputs, arch):
    images = [[name, binary.hex(), rows] for name, (binary, rows) in inputs.items()]
    return render("generator", arch=arch, images=images)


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
        receipt.parse_image(binary, arch)
        inputs[name] = binary, split_output(name, bytes.fromhex(entry["stdout_hex"]))
    return inputs


def core_theorem(name):
    return render("core", name=name)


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
    refine.contract_controls(directory, archive, entries, writers=writers)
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
    return tuple(render("output", name=name, chunks=chunks))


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
    parser.add_argument("arch", choices=receipt.MACHINES)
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
