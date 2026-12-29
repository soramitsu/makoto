"""Compare graph, linearity and Copy models with the Rust validator.

The checked directory is the trusted output of host_call_audit.sh call-obligations. It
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

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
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


def require(ok, message):
    if not ok:
        raise ValueError(message)


def driver(name, tree):
    return os.environ.get(name.upper()) or subprocess.check_output(
        ["sh", HERE / "service_build.sh", name, tree], encoding="utf-8"
    ).strip()


def sources(package, roots, directory):
    modules = subprocess.check_output(
        [package, "collect", roots, HERE, directory], encoding="utf-8"
    )
    return {
        path: (directory / path).read_bytes()
        for _, path in (line.split() for line in modules.splitlines())
    }


def execute(tree, args):
    env = dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1")
    result = subprocess.run(
        ["lean", "-j1", "-s131072", "-M6800", "-DwarningAsError=true", *args],
        cwd=tree, env=env, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    require(result.returncode == 0, f"failed {args}\n{result.stdout[-3500:]}")
    return result.stdout.splitlines()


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
        shutil.copyfile(ROOT / name, src / name)
    shutil.copytree(ROOT / "crates", src / "crates", ignore=shutil.ignore_patterns(".git", "target"))
    example = src / "crates" / "makoto-validate" / "examples" / (HARNESS + ".rs")
    example.parent.mkdir(exist_ok=True)
    require(not example.exists(), "unexpected Rust example")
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
    require(example.read_bytes() == harness, "changed Rust example")
    return target / "debug" / "examples" / (HARNESS + (".exe" if os.name == "nt" else ""))


def rows_for(inputs, edges, declarations):
    rows = {}
    for path, data in inputs.items():
        core = json.loads(data)
        require(core["package"] == path.stem, "mismatched package name")
        for i in range(len(core["fns"])):
            rows["function", path.stem, i] = []
    for line in edges:
        package, i, j = line.split()
        rows["function", package, int(i)].append(int(j))
    for line in declarations:
        family, name, i, *targets = line.split()
        key = (family, name, int(i))
        require(
            family in ("lemma", "spec", "predicate", "linear", "marked", "copy", "flipped")
            and key not in rows,
            "invalid declaration",
        )
        rows[key] = [int(j) for j in targets]
    require(len(rows) == 1036, "unexpected number of declaration rows")
    for targets in rows.values():
        require(sorted(set(targets), reverse=True) == targets, "repeated or unordered targets")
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
        require(
            result.returncode == 0 and not result.stderr and result.stdout.splitlines() == EXPECTED,
            f"failed validator comparison {result.stdout!r} {result.stderr!r}",
        )
        print(*EXPECTED, sep="\n")
    else:
        require(
            result.returncode == 2 and not result.stdout
            and result.stderr.splitlines() == [mismatch],
            f"did not detect changed row {mismatch}: {result.stdout!r} {result.stderr!r}",
        )


def check(args):
    tree, checked = args.work.resolve(), args.checked.resolve()
    require(not tree.is_relative_to((ROOT / "crates").resolve()), "work inside Rust sources")
    tree.mkdir()
    package = driver("s1_package", tree)
    comparison = driver("s1_comparison", tree)
    roots = tree / "probes"
    roots.write_text("".join(name + "\n" for name in PROBES), encoding="utf-8")
    original_sources = sources(package, roots, tree)
    probes = {name + ".lean" for name in PROBES}
    for rel, source in original_sources.items():
        if rel in probes:
            continue
        parent = checked / rel
        require(parent.read_bytes() == source, "changed checked parent " + rel)
        obj = parent.with_suffix(".olean")
        require(obj.is_file(), "missing parent object " + rel)
        (tree / rel).with_suffix(".olean").symlink_to(obj.resolve())

    inputs = {}
    packages = subprocess.check_output([comparison, "packages", "windows-release"], encoding="utf-8")
    for name in packages.split():
        path = tree / (name + ".json")
        inputs[path] = (checked / path.name).read_bytes()
        path.write_bytes(inputs[path])
    edges = execute(tree, ["--run", tree / (EXPORT + ".lean"), *inputs])
    declarations = execute(tree, ["--run", tree / (OTHERS + ".lean"), "--edges", *inputs])
    for probe in (LINEAR, COPY):
        declarations += execute(tree, ["--run", tree / (probe + ".lean"), "--rows", *inputs])
    rows = rows_for(inputs, edges, declarations)
    (tree / "declarations.txt").write_text("\n".join(declarations) + "\n", encoding="utf-8")
    require(len(set(edges)) == len(edges) == 162, "unexpected function targets")
    (tree / "edges.txt").write_text("\n".join(edges) + "\n", encoding="utf-8")
    harness = HERE / (HARNESS + ".rs")
    saved, original = harness.read_bytes(), rust_source(ROOT)
    binary = build(tree, saved)
    compare(binary, inputs, rows)
    for family, name, i, j, present in EDITS:
        key = (family, name, i)
        edited = {k: v for k, v in rows.items() if k[1] == name}
        targets = set(edited[key])
        require((j in targets) == present, "unexpected original edge")
        edited[key] = sorted(targets ^ {j}, reverse=True)
        compare(
            binary, [tree / (name + ".json")], edited,
            f"{family} row mismatch {name} {i} {j}",
        )

    require(
        original == rust_source(tree / "source") == rust_source(ROOT)
        and saved == harness.read_bytes(), "changed Rust validator or harness",
    )
    after = tree / "after"
    after.mkdir()
    require(original_sources == sources(package, roots, after), "changed proof inputs")
    for rel, source in original_sources.items():
        require(source == (tree / rel).read_bytes(), "changed source " + rel)
        if rel not in probes:
            require(source == (checked / rel).read_bytes(), "changed dependency " + rel)
    for path, data in inputs.items():
        require(data == path.read_bytes() == (checked / path.name).read_bytes(), "changed " + path.name)
    print("Rejected six changed edges and eight changed type verdicts at their exact positions.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checked", type=Path, required=True, help="trusted host_call_audit.sh call-obligations directory")
    parser.add_argument("--work", type=Path, required=True, help="new comparison directory")
    check(parser.parse_args())
