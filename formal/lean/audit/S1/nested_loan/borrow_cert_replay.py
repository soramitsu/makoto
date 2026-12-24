"""Rebuild the Lean proof tree from reviewed sources in a private directory."""
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

import borrow_chain as chain
import borrow_gate as gate

LEAN = chain.check.LEAN
IMPORTS = ("BorrowIndexLinks", "AxiomCheck", "audit.NativeProof.FieldSliceReceipt",
           "audit.NativeProof.EvidenceRoundtrip", "audit.NativeProof.RuntimeTrace")


def deps(text):
    return [n for n in re.findall(r"^import (\S+)", text, re.M)
            if not n.startswith(("Lean", "Init", "Std"))]


def file(name):
    return name.replace(".", "/") + ".lean"


def closure(inputs):
    generated = gate.generate(inputs)
    sources = {}
    support = {n: chain.check.SUPPORT[n] for n in chain.SUPPORT}

    def collect(name):
        if name in sources:
            return
        if name.startswith(("Makoto.", "audit.NativeProof.")):
            source = (LEAN / file(name)).read_text()
        elif name in support:
            source = support[name].read_text()
        elif name in chain.BASE:
            source = (chain.nested.HERE / file(name)).read_text()
        elif name in generated:
            source = generated[name]
        elif name in gate.MODULES:
            source = (chain.HERE / file(name)).read_text()
        else:
            raise ValueError(f"unreviewed import {name}")
        sources[name] = source
        for dependency in deps(source):
            collect(dependency)

    for top in IMPORTS:
        collect(top)
    return sources


def digest(text):
    return sha256(text.encode()).hexdigest()


def check(directory, sources, jobs):
    if jobs not in (1, 2):
        raise ValueError("use one or two single-threaded Lean jobs")
    env = dict(os.environ, LEAN_PATH=str(directory.resolve()), LEAN_NUM_THREADS="1")
    graph = TopologicalSorter()
    for name, source in sources.items():
        graph.add(name, *(n for n in deps(source) if n in sources))
        dest = directory / file(name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("x", encoding="utf-8") as stream:
            stream.write(source)
    graph.prepare()

    def replay(name):
        path = file(name)
        flags = ["-DwarningAsError=true", "-s", "131072", "-j", "1"]
        if name not in chain.SUPPORT and not name.startswith(("Makoto.", "audit.NativeProof.")):
            flags.append("-DautoImplicit=false")
        print("Checking", name, flush=True)
        subprocess.run(["lean", *flags, "-o", path[:-5] + ".olean", path],
                       cwd=directory, env=env, check=True)
        subprocess.run(["leanchecker", name], cwd=directory, env=env, check=True)
        if (directory / path).read_text() != sources[name]:
            raise ValueError(f"Lean source changed during elaboration of {name}")

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            ready = graph.get_ready()
            list(pool.map(replay, ready))
            graph.done(*ready)
    print("Replayed", len(sources), "Lean modules.", flush=True)
