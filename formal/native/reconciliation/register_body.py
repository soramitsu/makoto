#!/usr/bin/env python3
"""Rebuild and replay the Sail and generated C register helper checks."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

if __package__:
    from . import carry_body, trajectory, vector_sail
    from .path_evidence import check, read_regular
else:
    import carry_body
    import trajectory
    import vector_sail
    from path_evidence import check, read_regular

HERE = Path(__file__).resolve().parent
STUBS = "8398ea2afc1a73d3b30c6a4106475986c65482eaa2b362c41027b2ae936cc494"


def extract(sail, snapshot):
    return carry_body.sections(sail, snapshot, STUBS)


def read_model(mode, packet):
    inputs = [packet]
    for name in ("wrappers.json", "procedures.json"):
        inputs.append(read_regular(HERE/"register_programs"/name, 1 << 20, "bad register grammar"))
    return json.loads(trajectory.run_checker("reconciliation/register_programs", [mode], inputs))


def project(parts):
    return read_model("project", trajectory.canonical(parts))


def render(bodies):
    return carry_body.reader("register-module", trajectory.canonical(bodies)).decode()


def controls(parts, bodies):
    edits = carry_body.specification("register-edits.json")
    changes = carry_body.reader("changes", trajectory.canonical(parts), edits)
    models = read_model("controls", changes)
    packet = trajectory.canonical([bodies, models])
    return json.loads(carry_body.reader("register-controls", packet, edits))


def extension(bodies):
    local = {m: read_regular(HERE/(m+".lean"), 1 << 20, "bad register module").decode()
             for m in ("RegisterBody", "RegisterBodyChecked")}
    return local | {"RegisterBodyObserved": render(bodies)}


def modules(sail, snapshot):
    """Source extension for a replay already containing RetailDecode."""
    return extension(project(extract(sail, snapshot))[0])


THEOREMS = ("dispatch xRead xSet putXEq readBack vRead vPart vSet putVEq preservedZ "
            "differentZ fromLimbs importedZ stable sequence").split()


def verify(text, names):
    carry_body.reader("axioms", trajectory.canonical(["RegisterBody", text, names]))


def adapters():
    """Locate the two-limb input convention. Semantics of GMP is assumed."""
    out = {}
    for name in ("vector_sail.c", "vector_continuous.h"):
        data = read_regular(HERE/name, 1 << 20, "bad vector adapter")
        carry_body.reader("adapter", data)
        out[name] = sha256(data).hexdigest()
    return out


def probe(snapshot, runtime, gmp, work):
    """Build the independent C oracle with the authenticated runtime."""
    work.mkdir()
    vector_sail.prepare(snapshot, runtime, work)
    gmp = gmp.resolve(strict=True)
    flags = ["clang", "-I", str(gmp/"include"), "-DHAVE_SETCONFIG"]
    subprocess.run(flags + ["-O0", "-w", "-Dmain=armv9main", "-c", "armv9.c"],
                   cwd=work, check=True)
    return link_probe(work, gmp)


def link_probe(work, gmp):
    data = read_regular(HERE/"register_body_probe.c", 1 << 20, "bad register probe")
    (work/"probe.c").write_bytes(data)
    subprocess.run(["clang", "-I", str(gmp/"include"), "-DHAVE_SETCONFIG", "-O2",
                    "-o", "probe", "probe.c", "armv9.o", *(k for k in vector_sail.LIB if k.endswith(".c")),
                    "-L", str(gmp/"lib"), "-lgmp", "-lz"], cwd=work, check=True)
    observations = subprocess.check_output([work.resolve()/"probe"], cwd=work)
    return json.loads(trajectory.run_checker("reconciliation/register_programs",
                                              ["probe"], [observations]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sail", type=Path, required=True, help="path to instrs64.sail")
    parser.add_argument("--snapshot", type=Path, required=True, help="pinned armv9.c.gz")
    parser.add_argument("--lean-bin", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True, help="new output directory")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--runtime", type=Path, help="optional matching Sail runtime lib directory")
    parser.add_argument("--gmp", type=Path, help="GMP prefix for the optional direct C probe")
    args = parser.parse_args()
    if (args.runtime is None) != (args.gmp is None):
        parser.error("pass --runtime and --gmp together")
    lean = args.lean_bin.resolve(strict=True)
    out = args.out.resolve()
    version = subprocess.check_output([lean/"lean", "--version"], text=True).strip()
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    os.environ["LEAN_NUM_THREADS"] = "1"
    out.mkdir()
    parts = extract(args.sail, args.snapshot)
    context = adapters()
    bodies, owned = project(parts)
    files = extension(bodies)
    files["RetailDecode"] = read_regular(HERE/"RetailDecode.lean", 1 << 20, "bad decoder").decode()
    changed, rejected, same = [], [], []
    if args.controls:
        files["RegisterBodyControls"], changed, rejected, same = controls(parts, bodies)
    print(f"Rechecking {len(files)} modules in {out}", flush=True)
    reports = trajectory.replay(files, out/"lean", lean, 1, stack=131072, progress=None)
    for name, log in reports.items():
        (out/"lean"/(name+".log")).write_text(log)
    verify(reports["RegisterBodyChecked"], THEOREMS)
    if changed:
        verify(reports["RegisterBodyControls"], changed)
    result = None
    if args.runtime:
        print("Compiling and probing the pinned C snapshot.", flush=True)
        result = probe(args.snapshot, args.runtime, args.gmp, out/"probe")
        print("Checked all 704 register, width and part combinations in C.", flush=True)
    report = {
        "lean": version, "leanchecker": True,
        "model_sha256": vector_sail.MODEL,
        "base_sha256": carry_body.sail_correspondence.BASE,
        "prelude_sha256": carry_body.PRELUDE,
        "stubs_sha256": STUBS,
        "adapter_sha256": context,
        "sections_sha256": {k: sha256(v.encode()).hexdigest() for k, v in parts.items()},
        "files_sha256": sha256(trajectory.canonical(files)).hexdigest(),
        "modules": len(files), "theorems": THEOREMS,
        "cells": {k: len(v) for k, v in owned.items()},
        "controls": {"rejected": rejected, "semantic": changed, "renamed": same},
        "probe": result,
    }
    (out/"report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Verified 5 helper pairs, {len(THEOREMS)} facts and "
          f"{len(rejected)+len(changed)+len(same)} controls.")


if __name__ == "__main__":
    main()
