"""Replay the closed mixed S1 checker, or compare its archived evidence."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import counter_goals as goals
import counter_matrices as matrices
from counter_matrix_syntax import parse, require, slice_claim

HERE = Path(__file__).resolve().parent
DEFAULT = HERE.parents[3] / "target/services-02"
MODULES = ["CounterMatrices", "CounterMatrixSource", "CounterMatrixPacket"]
VMS = [m + "VM.lean" for m in MODULES]
TARGETS = ["Makoto.S1.Counter.Matrices." + k for k in (
    "evaluated", "serialized", "sound", "receipt", "selected", "prepared",
    "Source.checked", "Packet.concludes", "Packet.sound")]
AUDIT = goals.scalar.verified.theorem_audit(MODULES, TARGETS, ["CounterMatrixPacket"])
PIN = "1076dbc2e19801adb11640a78c5ff746a373b4bf3f8b875f7b2e78c9242b3dc8"


def digest(data):
    return sha256(data).hexdigest()


def canonical(data):
    return json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def frozen(path, pin):
    data = path.read_bytes()
    require(digest(data) == pin, f"unexpected input {path}")
    return data


def sources():
    names = [m + ".lean" for m in MODULES] + VMS + [
        "counter_matrices.py", "counter_matrix_syntax.py", "counter_matrix_check.py"]
    out = {name: (HERE / name).read_bytes() for name in names}
    key = "counter_matrix_check.py"
    out[key] = re.sub(rb'(?m)^PIN = "[0-9a-f]*"$', b'PIN = ""', out[key], count=1)
    out["audit"] = AUDIT.encode()
    return out


def controls(goals_in, rows):
    edits = Counter()
    for g, result in zip(goals_in, rows, strict=True):
        src, cls, route = g["statement"], g["class"], g["selector"]
        for k, args in (
            ("omittedBinder", (src.replace("∀ (", "∀ ", 1), cls, route)),
            ("unknownSelector", (src, cls, "unrecognized")),
            ("unsupportedClaim", (src.rsplit("\n", 1)[0] + "\n  missing = missing", cls, route)),
        ):
            try:
                matrices.derive(*args)
            except ValueError:
                edits[k] += 1
            else:
                raise ValueError(f"accepted {k} for {g['id']}")
        if route != "direct":
            changed = src.splitlines()[0] + "\n" + src.splitlines()[-1]
            try:
                matrices.derive(changed, cls, route)
            except ValueError:
                edits["removedLengthFacts"] += 1
            else:
                raise ValueError("unjustified bound")
        width, bs = matrices.derive(src, cls, route)
        for branch in bs:
            before = branch[0][0]
            branch[0][0] = str(int(before) + 1)
            require(result[3:] != [width, bs], "unnoticed coefficient edit")
            branch[0][0] = before
            edits["constantEdits"] += 1
    return dict(edits)


def project(args):
    e = args.services.resolve()
    old = e / "qualification-concrete-20261222/core-counters"
    parent = e / "qualification-closure-20261222/core-goals"
    generated = args.generated.resolve() if args.generated else parent / "generated"
    dispatch = e / "qualification-dispatch-20261221/s1"
    prelude = e / "qualification-sail-20261221/s1/mixed/Count/Prelude.lean"
    earlier = json.loads(frozen(old / "report.json", goals.prior.PIN))
    report = json.loads(frozen(parent / "report.json", goals.PIN))
    files = {}
    inputs = dict(goals=goals.PIN, counters=goals.prior.PIN, prelude=digest(prelude.read_bytes()),
                  sources={k: digest(v) for k, v in sources().items()})
    data = {}
    for key in goals.cases.PACKAGES:
        pkg = dispatch / key
        name = pkg.name
        observed = earlier["inputs"]["cases"][key]
        prev = report["generated"]["data"][name]
        for f, label in (("arith.ofuda", "ofuda"), ("core.json", "core"), ("inventory.json", "inventory")):
            frozen(pkg / f, observed[label])
        evidence = {p.name: digest(p.read_bytes()) for p in (pkg / "arith.evidence").iterdir()}
        require(evidence == prev["evidence"], f"changed evidence {name}")
        raw = frozen(generated / name / "inventory.json", prev["inventory"])
        gs = json.loads(raw)["goals"]
        problems, rows, terms = [], [], []
        for i, g in enumerate(gs):
            statement, cls, sel = g["statement"], g["class"], g["selector"]
            require(digest(statement.encode()) == observed["generated"][f"{i}.txt"], "statement drift")
            _, hyps, claim = parse(statement)
            require(g["prepared"] == (slice_claim(hyps, claim) != claim), "preparation mismatch")
            w, branches, prob = matrices.lower(statement, cls, sel)
            rows.append([g["id"], cls, sel, w, branches])
            problems.append(prob)
            terms.append({k: g[k] for k in ("prepared", "carriers", "hyps", "claim")})
        # No observed matrix is read by the derivation above.
        require(digest(canonical(rows)) == observed["generated"]["rows.json"], f"production rows {name}")
        for filename, value in (("rows", rows), ("problems", problems), ("trees", terms)):
            files[f"{name}/{filename}.json"] = canonical(value)
        branches = [b for r in rows for b in r[4]]
        row_list = [r for b in branches for r in b]
        data[name] = dict(goals=len(gs), branches=len(branches), rows=len(row_list),
                          coefficients=sum(map(len, row_list)), controls=controls(gs, rows),
                          selectors=dict(Counter(g["selector"] for g in gs)),
                          prepared=sum(g["prepared"] for g in gs),
                          cycles=sum(len(p[3]) for p in problems if len(p) == 4))
    inputs["files"] = {f: digest(v) for f, v in files.items()}
    return files, inputs, data, report["inputs"], prelude, dispatch


def write(tree, files):
    for name, raw in files.items():
        dest = tree / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)


def replay(args, files, deps, prelude, dispatch):
    require(args.checked, "supply --checked from a fresh counter_goals.py --work")
    parent = args.checked.resolve()
    for mod, expected in (deps["imports"] | deps["proof"]).items():
        stem = mod.replace(".", "/")
        frozen(parent / (stem + ".lean"), expected)
        require((parent / (stem + ".olean")).is_file(), f"missing {mod}")
    binary = args.lean_bin.resolve() / "lean" if args.lean_bin else Path(shutil.which("lean") or "")
    with tempfile.TemporaryDirectory(prefix="mixed-matrices-") as td:
        tree = Path(td)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(tree), str(parent)]), LEAN_NUM_THREADS="1")

        def execute(*commands, inp=None):
            proc = subprocess.run([str(binary), "-j1", "-s131072", "-M6500",
                                   "-DwarningAsError=true", *map(str, commands)], cwd=tree,
                                  env=env, text=True, input=inp, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(proc.returncode == 0, proc.stdout[-2048:])
            return proc.stdout.strip().splitlines()

        write(tree, files)
        code = sources()
        logs = {}
        for mod in MODULES:
            (tree / (mod + ".lean")).write_bytes(code[mod + ".lean"])
            logs[mod] = execute("-o", mod + ".olean", mod + ".lean")
        audit = execute("--stdin", inp=AUDIT)
        require(len(audit) == 1 and audit[0].startswith("Audited "), "theorem audit")
        print(*audit, flush=True)
        for vm in VMS:
            (tree / vm).write_bytes(code[vm])
        paths = [dispatch / key for key in goals.cases.PACKAGES]
        for vm, params in zip(VMS, ([tree / p.name for p in paths], [tree, dispatch],
                                    [prelude, tree, *paths]), strict=True):
            logs[vm] = execute("--run", vm, *params)
            require(len(logs[vm]) == len(paths), "VM coverage")
            print(*logs[vm], sep="\n", flush=True)
        return dict(audit=audit, replay=logs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--services", type=Path, default=DEFAULT)
    parser.add_argument("--generated", type=Path)
    parser.add_argument("--checked", type=Path)
    parser.add_argument("--lean-bin", type=Path)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--archive", type=Path)
    choice.add_argument("--out", type=Path)
    args = parser.parse_args()
    files, inputs, data, deps, prelude, dispatch = project(args)
    if args.archive:
        raw = frozen(args.archive / "report.json", PIN)
        archived = json.loads(raw)
        require(archived["inputs"] == inputs and archived["packages"] == data, "changed archive inputs")
        for name, expected in files.items():
            require((args.archive / name).read_bytes() == expected, f"changed {name}")
        require({str(f.relative_to(args.archive)) for f in args.archive.rglob("*") if f.is_file()} ==
                set(files) | {"report.json"}, "archive paths")
        print("Recomputed all mixed matrices and controls. No Lean execution.")
    else:
        require(not args.out.exists(), "output directory already exists")
        results = replay(args, files, deps, prelude, dispatch)
        require(project(args)[1] == inputs, "input changed during replay")
        raw = canonical(dict(inputs=inputs, packages=data, **results))
        print("Report", digest(raw), flush=True)
        require(not PIN or digest(raw) == PIN, "changed replay report")
        args.out.mkdir(parents=True)
        write(args.out, files | {"report.json": raw})
    for name, v in data.items():
        print(name, v["goals"], "goals,", v["branches"], "branches,", v["rows"], "signed rows")


if __name__ == "__main__":
    main()
