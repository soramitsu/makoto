#!/usr/bin/env python3
"""Rebuild and replay the Sail and generated C register helper checks."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

if __package__:
    from . import register_body_sources as source, trajectory
    from .register_body_c import c_body
    from .path_evidence import check, read_regular
else:
    import register_body_sources as source
    import trajectory
    from register_body_c import c_body
    from path_evidence import check, read_regular

HERE = Path(__file__).resolve().parent


def project(parts):
    source.wrappers(parts)
    bodies = {}
    owned = {}
    for c, label in ((False, "sail"), (True, "generated")):
        fields = {}
        for write in (False, True):
            k = "write" if write else "read"
            rows = source.cases(parts[("z" if c else "")+k+"_gpr"], write, c)
            values = []
            for i, reg in rows:
                check((i == "_" or str(int(i)) == i) and str(int(reg)) == reg, "bad case")
                case = "none" if i == "_" else f"some {int(i)}"
                values.append(f"({case},{int(reg)})")
            fields[k] = "[" + ",".join(values) + "]"
        for name, k in zip(source.PROCS, ("xRead", "xSet", "vRead", "vPart", "vSet"), strict=True):
            if c:
                value, owned[name] = c_body(name, parts["z"+name])
            else:
                value = source.sail_body(name, parts[name])
            fields[k] = value
        bodies[label] = fields
    all_cells = [n for names in owned.values() for n in names]
    check(len(set(all_cells)) == len(all_cells), "overlapping scratch cells")
    return bodies, owned


def render(bodies):
    lines = ["import RegisterBody", "namespace NiuePay.RegisterBody.Observed"]
    for label, fields in bodies.items():
        lines.append(f"def {label} : Model where")
        lines.extend(f"  {k} := {v}" for k, v in fields.items())
    return "\n".join(lines + ["end NiuePay.RegisterBody.Observed", ""])


def extension(bodies):
    local = {m: read_regular(HERE/(m+".lean"), 1 << 20, "bad register module").decode()
             for m in ("RegisterBody", "RegisterBodyChecked")}
    return local | {"RegisterBodyObserved": render(bodies)}


def modules(sail, snapshot):
    """Source extension for a replay already containing RetailDecode."""
    return extension(project(source.extract(sail, snapshot))[0])


THEOREMS = ("dispatch xRead xSet putXEq readBack vRead vPart vSet putVEq preservedZ "
            "differentZ fromLimbs importedZ stable sequence").split()


def verify(text, names):
    for name in names:
        head = f"'NiuePay.RegisterBody.{name}' "
        found = [s for s in text.splitlines() if s.startswith(head)]
        check(len(found) == 1, f"missing theorem report {name}")
        if found[0] == head + "does not depend on any axioms":
            continue
        m = re.fullmatch(re.escape(head) + r"depends on axioms: \[([^]]+)\]", found[0])
        check(m and set(m[1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"},
              "unexpected axioms for " + name)


def adapters():
    """Locate the two-limb input convention. Semantics of GMP is assumed."""
    out = {}
    loop = ("for (size_t r=0; r<32; r++)\n"
            "        mpz_import(*z_Z.data[r].bits, 2, -1, 8, 0, 0, regs+V+2*r);")
    for name in ("vector_sail.c", "vector_continuous.h"):
        data = read_regular(HERE/name, 1 << 20, "bad vector adapter")
        check(data.decode().count(loop) == 1, "changed import in " + name)
        out[name] = sha256(data).hexdigest()
    return out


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
    parts = source.extract(args.sail, args.snapshot)
    context = adapters()
    bodies, owned = project(parts)
    files = extension(bodies)
    files["RetailDecode"] = read_regular(HERE/"RetailDecode.lean", 1 << 20, "bad decoder").decode()
    changed, rejected, same = [], [], []
    if args.controls:
        if __package__:
            from . import register_body_controls
        else:
            import register_body_controls
        files["RegisterBodyControls"], changed, rejected, same = register_body_controls.render(
            project, parts, bodies)
    print(f"Rechecking {len(files)} modules in {out}", flush=True)
    reports = trajectory.replay(files, out/"lean", lean, 1, stack=131072, progress=None)
    for name, log in reports.items():
        (out/"lean"/(name+".log")).write_text(log)
    verify(reports["RegisterBodyChecked"], THEOREMS)
    if changed:
        verify(reports["RegisterBodyControls"], changed)
    result = None
    if args.runtime:
        if __package__:
            from . import register_body_probe
        else:
            import register_body_probe
        print("Compiling and probing the pinned C snapshot.", flush=True)
        result = register_body_probe.probe(args.snapshot, args.runtime, args.gmp, out/"probe")
        check(result == {"max_vl": 2048, "current_vl": 128, "enabled": 0, "sve": 1, "sme": 1,
                         "X_read": 128, "X_set": 64, "V_read": 160, "Vpart_read": 192, "V_set": 160,
                         "synthetic_bit128": 1}, "changed C observations " + str(result))
        print("Checked all 704 register, width and part combinations in C.", flush=True)
    report = {
        "lean": version, "leanchecker": True,
        "model_sha256": source.hidden_dispatch.hidden.vector_sail.MODEL,
        "base_sha256": source.sail_correspondence.BASE,
        "prelude_sha256": source.PRELUDE,
        "stubs_sha256": source.STUBS,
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
