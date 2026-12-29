"""Compare graph, linearity and Copy models with the Rust validator.

The checked directory is the trusted output of call_obligations.py. It
supplies replayed Lean modules and the corresponding Windows Core files.
Run with the same pinned Lean and an offline Cargo cache. The new work
directory will contain an isolated copy of the Rust workspace.
"""

import argparse
import json
import os
import shutil
import subprocess
from pathlib import Path

import call_obligations
import data_subset as subset

machine, real = subset.machine, subset.real
EXPORT = "ValidatorBridgeEdges"
OTHERS = "ValidatorBridgeSpecProbe"
LINEAR = "ValidatorBridgeLinearityProbe"
COPY = "ValidatorBridgeCopyProbe"
PROBES = (EXPORT, OTHERS, LINEAR, COPY)
HARNESS = "validator_bridge"
EXPECTED = [
    "Rust E0901: 1257 local and return types, 1144 Copy, 1154 with flags flipped",
    "Rust E0925: 1257 local and return types, 5 linear, 31 with structs marked",
    "Rust E0910: 15 programs, 202 functions, 3798 pairs, 161 reverse edges refused",
    "Verified 5 lemmas, 7 lemma pairs, 16 specification rows and 5 predicate rows",
    "Rejected 3 missing decreases and 1 predicate self-dependency",
]
# Remove or add one reference entry, including the slot whose
# classification changes when the struct flags change.
EDITS = [
    ("function", "mask", 5, 7, True),
    ("function", "mask", 7, 5, False),
    ("function", "workspace", 6, 6, True),
    ("lemma", "ledger", 0, 0, True),
    ("spec", "divrem", 3, 2, True),
    ("predicate", "echo", 2, 2, False),
    ("linear", "echo", 10, 39, True),
    ("linear", "echo", 10, 38, False),
    ("marked", "echo", 10, 38, True),
    ("marked", "echo", 10, 33, False),
    ("copy", "echo", 10, 38, True),
    ("copy", "echo", 5, 3, False),
    ("flipped", "echo", 10, 38, False),
    ("flipped", "echo", 5, 3, True),
]


def rust_source(root):
    files = [root / "Cargo.toml", root / "Cargo.lock"]
    for crate in ("makoto-base", "makoto-core", "makoto-validate"):
        folder = root / "crates" / crate
        files.append(folder / "Cargo.toml")
        if (folder / "build.rs").is_file():
            files.append(folder / "build.rs")
        files.extend(p for p in (folder / "src").rglob("*") if p.is_file())
    return {path.relative_to(root): path.read_bytes() for path in files}


def build(tree, harness):
    src = tree / "source"
    src.mkdir()
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(real.ROOT / name, src / name)
    shutil.copytree(real.ROOT / "crates", src / "crates", ignore=shutil.ignore_patterns(".git", "target"))
    example = src / "crates" / "makoto-validate" / "examples" / (HARNESS + ".rs")
    example.parent.mkdir(exist_ok=True)
    real.require(not example.exists(), "unexpected Rust example")
    example.write_bytes(harness)
    target = tree / "target"
    env = dict(os.environ, CARGO_TARGET_DIR=str(target))
    subprocess.run(
        [
            "cargo", "build", "--locked", "--offline", "-j2",
            "-p", "makoto-validate", "--example", HARNESS,
        ],
        cwd=src, env=env, check=True,
    )
    real.require(example.read_bytes() == harness, "changed Rust example")
    return target / "debug" / "examples" / (HARNESS + (".exe" if os.name == "nt" else ""))


def rows_for(inputs, edges, declarations):
    rows = {}
    for path, data in inputs.items():
        core = json.loads(data)
        real.require(core["package"] == path.stem, "mismatched package name")
        for i in range(len(core["fns"])):
            rows["function", path.stem, i] = []
    for line in edges:
        package, i, j = line.split()
        rows["function", package, int(i)].append(int(j))
    for line in declarations:
        family, name, i, *targets = line.split()
        key = (family, name, int(i))
        real.require(
            family in ("lemma", "spec", "predicate", "linear", "marked", "copy", "flipped")
            and key not in rows,
            "invalid declaration",
        )
        rows[key] = [int(j) for j in targets]
    real.require(len(rows) == 1036, "unexpected number of declaration rows")
    for targets in rows.values():
        real.require(sorted(set(targets), reverse=True) == targets, "repeated or unordered targets")
    return rows


def compare(binary, paths, rows, mismatch=None):
    edges = [
        " ".join(map(str, [family, package, i, *targets]))
        for (family, package, i), targets in rows.items()
    ]
    result = subprocess.run(
        [binary, *paths], input="\n".join(edges) + "\n",
        capture_output=True, encoding="utf-8", check=False,
    )
    if mismatch is None:
        real.require(
            result.returncode == 0 and not result.stderr and result.stdout.splitlines() == EXPECTED,
            f"failed validator comparison {result.stdout!r} {result.stderr!r}",
        )
        print(*EXPECTED, sep="\n")
    else:
        real.require(
            result.returncode == 2 and not result.stdout
            and result.stderr.splitlines() == [mismatch],
            f"did not detect changed row {mismatch}: {result.stdout!r} {result.stderr!r}",
        )


def check(args):
    tree, checked = args.work.resolve(), args.checked.resolve()
    real.require(not tree.is_relative_to((real.ROOT / "crates").resolve()), "work inside Rust sources")
    tree.mkdir()
    modules = (*subset.MODULES, *call_obligations.MODULES, *PROBES)
    known = {**subset.data_package.sources(), **subset.sources(modules)}
    sources = machine.closure(known, PROBES)
    probes = {name: sources.pop(name) for name in PROBES}
    for name, source in probes.items():
        (tree / (name + ".lean")).write_text(source, encoding="utf-8")
    machine.load_dependencies(tree, [checked], sources)

    inputs = {}
    for name in real.SUITES["windows-release"]:
        path = tree / (name + ".json")
        inputs[path] = (checked / path.name).read_bytes()
        path.write_bytes(inputs[path])
    edges = machine.execute(tree, ["--run", tree / (EXPORT + ".lean"), *inputs])
    declarations = machine.execute(tree, ["--run", tree / (OTHERS + ".lean"), "--edges", *inputs])
    for probe in (LINEAR, COPY):
        declarations += machine.execute(tree, ["--run", tree / (probe + ".lean"), "--rows", *inputs])
    rows = rows_for(inputs, edges, declarations)
    (tree / "declarations.txt").write_text("\n".join(declarations) + "\n", encoding="utf-8")
    real.require(len(set(edges)) == len(edges) == 162, "unexpected function targets")
    (tree / "edges.txt").write_text("\n".join(edges) + "\n", encoding="utf-8")
    harness = real.HERE / (HARNESS + ".rs")
    saved, original = harness.read_bytes(), rust_source(real.ROOT)
    binary = build(tree, saved)
    compare(binary, inputs, rows)
    for family, name, i, j, present in EDITS:
        key = (family, name, i)
        edited = {k: v for k, v in rows.items() if k[1] == name}
        targets = set(edited[key])
        real.require((j in targets) == present, "unexpected original edge")
        edited[key] = sorted(targets ^ {j}, reverse=True)
        compare(
            binary, [tree / (name + ".json")], edited,
            f"{family} row mismatch {name} {i} {j}",
        )

    real.require(
        original == rust_source(tree / "source") == rust_source(real.ROOT)
        and saved == harness.read_bytes(), "changed Rust validator or harness",
    )
    real.require(subset.sources(probes) == probes, "changed probes")
    for name, text in probes.items():
        real.require((tree / (name + ".lean")).read_text(encoding="utf-8") == text, "changed " + name)
    for name, text in sources.items():
        rel = machine.loans.proof.file(name)
        real.require(
            text == (tree / rel).read_text(encoding="utf-8") == (checked / rel).read_text(encoding="utf-8"),
            "changed dependency " + name,
        )
    for path, data in inputs.items():
        real.require(data == path.read_bytes() == (checked / path.name).read_bytes(), "changed " + path.name)
    print("Rejected six changed edges and eight changed type verdicts at their exact positions.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checked", type=Path, required=True, help="trusted call_obligations.py directory")
    parser.add_argument("--work", type=Path, required=True, help="new comparison directory")
    check(parser.parse_args())
