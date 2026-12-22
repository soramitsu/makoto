#!/usr/bin/env python3
"""Replay the pinned retail and allocator Lean sources in fresh directories.

This checks the kernel proofs, including their hypotheses. Use step_replay.py
and the capture-specific audits to establish the relation to external bytes.
The source JSON contains no compiled objects, executables or tool paths.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from .path_evidence import check, digest, read_regular
else:
    from path_evidence import check, digest, read_regular

# Qualify changes against fresh inputs before updating either value. Never
# accept a digest supplied with the bundle or elaborate unauthenticated text.
SOURCES = "fd3f1dc1c66d1b9e78b9d2f092abcb8e0c69861298815e92f0203690be9f8fe2"
REPORTS = "c2cdb9f00d5ac161aa17d83eb710e9773bfcc0cb702ecc169042160ea8cb02e7"
SUITES = {"retail": 123, "transient": 15, "gmp": 2}


def canonical(table):
    return (json.dumps(table, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def collect(folders):
    sources = {}
    for key, count in SUITES.items():
        files = sorted(folders[key].glob("*.lean"))
        check(len(files) == count, f"wrong {key} module count")
        sources[key] = {path.stem: read_regular(path, 1 << 20, "bad Lean file").decode()
                        for path in files}
    return canonical(sources)


def checked(raw):
    check(digest(raw) == SOURCES, "unrecognized kernel source bundle")
    return json.loads(raw)


def replay(files, directory, lean_bin, jobs, *, stack=65536, progress=None):
    directory.mkdir()
    graph = TopologicalSorter()
    for name, source in files.items():
        deps = re.findall(r"^import (\w+)$", source, re.M)
        graph.add(name, *(d for d in deps if d != "Std"))
        (directory/(name+".lean")).write_text(source, encoding="utf-8")
    graph.prepare()
    env = dict(os.environ, LEAN_PATH=str(directory), PATH=str(lean_bin)+os.pathsep+os.environ["PATH"])

    def compile_module(name):
        result = []
        for command in ([lean_bin/"lean", "-j1", f"-s{stack}", "-o", name+".olean", name+".lean"],
                        [lean_bin/"leanchecker", name]):
            proc = subprocess.run(command, cwd=directory, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            check(proc.returncode == 0, f"kernel replay failed for {name}\n{proc.stdout[-2000:]}")
            result.append(proc.stdout)
        return "".join(result)

    reports, running = {}, {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            for name in graph.get_ready():
                running[pool.submit(compile_module, name)] = name
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                name = running.pop(future)
                reports[name] = future.result()
                graph.done(name)
                if progress:
                    progress(name, len(reports), len(files))
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--lean-bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 6))
    for key in SUITES:
        parser.add_argument("--"+key, type=Path, help="source directory for a fresh export")
    args = parser.parse_args()
    folders = {key: getattr(args, key) for key in SUITES}
    export = any(folders.values())
    if export and not all(folders.values()):
        parser.error("export requires --retail, --transient and --gmp")
    raw = collect(folders) if export else read_regular(args.bundle, 12 << 20, "bad kernel bundle")
    sources = checked(raw)
    lean_bin = args.lean_bin.resolve(strict=True)
    version = subprocess.check_output([lean_bin/"lean", "--version"], text=True)
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    reports = {}
    with TemporaryDirectory(prefix="retail-kernel-") as tmp:
        for key in SUITES:
            reports[key] = replay(sources[key], Path(tmp)/key, lean_bin, args.jobs)
            print(f"Replayed {len(reports[key])} {key} modules.", flush=True)
    check(digest(canonical(reports)) == REPORTS, "changed dependency reports")
    if export:
        with args.bundle.open("xb") as dest:
            dest.write(raw)
    print(f"All dependency reports matched. Kernel source SHA-256 {SOURCES}")


if __name__ == "__main__":
    main()
