"""Recheck the direct C productions without running or importing the C simulator.

The history contributes process.c and earlier Lean sources. The only live
inputs to the source theorems are the files read by cSource% in Lean.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from linked_goals import prove_module
from local_memory_sites import prepare_sources
import local_stream

HERE = Path(__file__).resolve().parent
RULES = HERE / "direct_controls"
CC = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
      "-DCAPTURE_PAYLOADS", "-DCAPTURE_ARENA", "-DCAPTURE_ARENA_FIELDS", "-fsyntax-only"]
STRICT = ["lean", "-DwarningAsError=true", "-DautoImplicit=false",
          "-Dlinter.unusedVariables=false", "-DmaxRecDepth=4096"]


def native(mode, *inputs):
    return local_stream.native("direct_controls", mode, *inputs)


def template(name):
    return (HERE / (name + ".lean.inc")).read_text(encoding="utf-8")


def build(directory, history, env, jobs):
    """Build the transitive dependencies from source, ignoring installed project objects."""
    sources = {}
    order = TopologicalSorter()
    modules = native("direct", HERE / "capture_proofs/direct.txt").decode("ascii").splitlines()

    def stage(name):
        if name in sources:
            return
        if name in modules:
            text = template(name)
            deps = {"Makoto.V2", "Makoto.Proof.Seq", "audit.NativeProof.AxiomCheck"}
        else:
            path = (HERE.parents[1] if "." in name else history) / (name.replace(".", "/") + ".lean")
            text = path.read_text(encoding="utf-8")
            deps = set()
        sources[name] = text
        deps.update(native("imports", text.encode()).decode("ascii").splitlines())
        order.add(name, *sorted(deps))
        for dep in sorted(deps):
            stage(dep)

    for module in modules:
        stage(module)

    def check(name):
        if name in modules:
            prove_module(directory, name, "", sources[name], env)
        else:
            path = Path(name.replace(".", "/") + ".lean")
            (directory / path).parent.mkdir(parents=True, exist_ok=True)
            (directory / path).write_text(sources[name], encoding="utf-8")
            flags = STRICT[:2] if name.startswith("Makoto.") else STRICT
            subprocess.run([*flags, "-o", path.with_suffix(".olean"), path],
                           cwd=directory, env=env, check=True)
            subprocess.run(["leanchecker", name], cwd=directory, env=env, check=True)
        print("Checked", name, flush=True)

    order.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = {}
        while order.is_active():
            for name in order.get_ready():
                pending[pool.submit(check, name)] = name
            ready, _ = wait(pending, return_when=FIRST_COMPLETED)
            for task in ready:
                task.result()
                order.done(pending.pop(task))
    print(f"Rebuilt {len(sources)} modules from source.", flush=True)


def stage_c(directory, history):
    plain, observed = prepare_sources(directory, history, readback=True)
    plain = plain.rename(directory / "plain")
    for path in (plain, observed):
        subprocess.run([*CC, "table_cases.c"], cwd=path, check=True)
    (directory / "layouts").mkdir()


def prepend(directory, env):
    return dict(env, LEAN_PATH=os.pathsep.join([str(directory), env["LEAN_PATH"]]))


def check(history, env, controls=False):
    with tempfile.TemporaryDirectory(prefix="direct-c-") as tmp:
        directory = Path(tmp)
        stage_c(directory, history)
        local = prepend(directory, env)
        for name in native("live", RULES / "live.txt").decode("ascii").splitlines():
            prove_module(directory, name, "", template(name), local)
            print(name, "passed Lean and leanchecker.", flush=True)
        subprocess.run([*CC, "-Iobserved", "layouts/table_cases.c"], cwd=directory, check=True)
        print("Checked 42 sample types and sizes, lookup offsets, and input and allocation layouts.", flush=True)
        if controls:
            layout_control(directory)
            source_controls(local)
            mutations(directory, local)


def verdict(mode, outcome, *details, source=None):
    """Match a refusal at the expected theorem or input and preserve the compiler excerpt."""
    info = [outcome.returncode, *details] if details else outcome.returncode
    files = () if source is None else (source,)
    try:
        native(mode, local_stream.compact(info), outcome.stdout.encode(), *files)
    except ValueError as error:
        separator = "\\n" if mode == "assert" else "\n"
        raise ValueError(str(error) + separator + outcome.stdout[:600]) from error


def rejected(folder, env, module, theorem):
    file = module + ".lean"
    result = subprocess.run([*STRICT, file], cwd=folder, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    verdict("mismatch", result, module, theorem, source=folder / file)


def layout_control(directory):
    """The swap compiles in the harness and must fail the independent ABI check."""
    unit = native("layout", directory / "layouts/table_cases.c")
    result = subprocess.run([*CC, "-Iobserved", "-x", "c", "-"], cwd=directory,
                            input=unit.decode("ascii"), text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    verdict("assert", result)
    print("Rejected swapped Block size and ID at the registry field assertion.", flush=True)


def source_controls(env):
    """Check input framing, including an empty line across a 64-line chunk boundary."""
    with tempfile.TemporaryDirectory(prefix="c-source-") as tmp:
        directory = Path(tmp)
        local = prepend(directory, env)
        for name, text in json.loads(native("cases")).items():
            (directory / name).write_bytes(text.encode("utf-8"))
        result = subprocess.run([*STRICT, "Invalid.lean"], cwd=directory, env=local,
                                capture_output=True, text=True)
        verdict("framing", result)
        prove_module(directory, "Lines", "", (RULES / "Lines.lean.inc").read_text(encoding="ascii"), local)
        print("Rejected five malformed C inputs and preserved whitespace across line 64.", flush=True)


def mutations(directory, env):
    """Compile each altered translation unit before checking the target theorem."""
    edits = native("changes", RULES / "edits.jsonl", directory)
    for path, replacement, module, theorem, refresh, changed in json.loads(edits):
        with tempfile.TemporaryDirectory(prefix="changed-c-") as tmp:
            folder = Path(tmp)
            for tree in ("plain", "observed"):
                shutil.copytree(directory / tree, folder / tree)
            unit = folder / path
            unit.write_text(changed, encoding="ascii")
            subprocess.run([*CC, "table_cases.c"], cwd=unit.parent, check=True)
            current = prepend(folder, env)
            if refresh:
                # Re-elaborate the source constants in the changed folder.
                prove_module(folder, "LocalCDirect", "", template("LocalCDirect"), current)
            file = module + ".lean"
            shutil.copyfile(directory / file, folder / file)
            rejected(folder, current, module, theorem)
            print("Rejected", path, repr(replacement), "at", theorem, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path, help="complete exported Lean history")
    parser.add_argument("--stage-c", type=Path, metavar="DIR",
                        help="prepare the plain and observed sources in a new directory for a live C audit")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.stage_c is not None:
        if args.controls:
            parser.error("--stage-c cannot be combined with --controls")
        args.stage_c.mkdir()
        stage_c(args.stage_c, args.history)
        raise SystemExit(0)
    with tempfile.TemporaryDirectory(prefix="direct-imports-") as temp:
        base = Path(temp)
        isolated = dict(os.environ, LEAN_PATH=temp, LEAN_SRC_PATH=temp,
                        ELAN_TOOLCHAIN=(HERE.parents[1] / "lean-toolchain").read_text().strip())
        build(base, args.history, isolated, args.jobs)
        check(args.history, isolated, args.controls)
