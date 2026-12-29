"""Compare the E0910 function-graph model with the unmodified Rust validator.

The checked directory is the trusted output of call_obligations.py. It
supplies replayed Lean modules and the corresponding Windows Core files.
Run with the same pinned Lean and an offline Cargo cache. The new work
directory will contain an isolated copy of the Rust workspace.
"""

import argparse
import os
import shutil
import subprocess
from pathlib import Path

import data_subset as subset

machine, real = subset.machine, subset.real
EXPORT = "ValidatorBridgeEdges"
HARNESS = "validator_bridge"
EXPECTED = "Rust E0910: 15 programs, 202 functions, 3596 ordered pairs, 161 reverse edges refused"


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


def compare(binary, paths, edges, mismatch=None):
    result = subprocess.run(
        [binary, *paths], input="\n".join(edges) + "\n",
        capture_output=True, encoding="utf-8", check=False,
    )
    if mismatch is None:
        real.require(
            result.returncode == 0 and not result.stderr and result.stdout.splitlines() == [EXPECTED],
            f"failed validator comparison {result.stdout!r} {result.stderr!r}",
        )
        print(EXPECTED)
    else:
        real.require(
            result.returncode == 2 and not result.stdout
            and result.stderr.splitlines() == ["function graph mismatch " + mismatch],
            f"did not detect changed edge {mismatch}: {result.stdout!r} {result.stderr!r}",
        )


def check(args):
    tree, checked = args.work.resolve(), args.checked.resolve()
    real.require(not tree.is_relative_to((real.ROOT / "crates").resolve()), "work inside Rust sources")
    tree.mkdir()
    modules = (*subset.MODULES, "ValidatorBridgeDFS", "ValidatorBridge", EXPORT)
    known = {**subset.data_package.sources(), **subset.sources(modules)}
    sources = machine.closure(known, [EXPORT])
    probe = tree / (EXPORT + ".lean")
    probe_source = sources.pop(EXPORT)
    probe.write_text(probe_source, encoding="utf-8")
    machine.load_dependencies(tree, [checked], sources)

    inputs = {}
    for name in real.SUITES["windows-release"]:
        path = tree / (name + ".json")
        inputs[path] = (checked / path.name).read_bytes()
        path.write_bytes(inputs[path])
    edges = machine.execute(tree, ["--run", probe, *inputs])
    real.require(len(set(edges)) == len(edges) == 162, "unexpected function targets")
    (tree / "edges.txt").write_text("\n".join(edges) + "\n", encoding="utf-8")
    harness = real.HERE / (HARNESS + ".rs")
    saved, original = harness.read_bytes(), rust_source(real.ROOT)
    binary = build(tree, saved)
    compare(binary, inputs, edges)

    # The first nonself edge is present, and its reverse is absent on
    # these acyclic graphs. Require a mismatch at precisely the edited pair.
    first = next(line for line in edges if line.split()[1] != line.split()[2])
    package, source, target = first.split()
    reverse = f"{package} {target} {source}"
    real.require(reverse not in edges, "unexpected two-edge cycle")
    compare(binary, inputs, [e for e in edges if e != first], first)
    compare(binary, inputs, [*edges, reverse], reverse)

    real.require(
        original == rust_source(tree / "source") == rust_source(real.ROOT)
        and saved == harness.read_bytes(), "changed Rust validator or harness",
    )
    real.require(
        probe_source == probe.read_text(encoding="utf-8") == subset.sources([EXPORT])[EXPORT],
        "changed probe",
    )
    for name, text in sources.items():
        rel = machine.loans.proof.file(name)
        real.require(
            text == (tree / rel).read_text(encoding="utf-8") == (checked / rel).read_text(encoding="utf-8"),
            "changed dependency " + name,
        )
    for path, data in inputs.items():
        real.require(data == path.read_bytes() == (checked / path.name).read_bytes(), "changed " + path.name)
    print("Rejected one missing and one invented reference edge at their exact endpoints.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checked", type=Path, required=True, help="trusted call_obligations.py directory")
    parser.add_argument("--work", type=Path, required=True, help="new comparison directory")
    check(parser.parse_args())
