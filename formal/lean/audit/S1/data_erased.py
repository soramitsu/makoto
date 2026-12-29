"""Check ghost blocks, execution erasure and ordered Ukehi rows on compiled Core."""

import argparse
import os
import shutil
import subprocess
from pathlib import Path

import data_goal
import host_box
import host_reserve
import real_goals as real

machine = host_reserve.machine
ROOT = "DataErasedControl"
TARGETS = (
    "joined",
    "checked",
    "valid",
    "erased",
    "staticStep",
    "erasedStep",
    "every",
    "runs",
    "wireEq",
    "exactRead",
    "fromBytes",
    "proved",
    "discharged",
    "skip",
    "histories",
    "refusal",
)


def replay(tree, proof, jobs):
    sources = host_reserve.sources(ROOT)
    prior = machine.closure(sources, ["DataBytes"])
    machine.load_dependencies(tree, [proof], prior)
    pending = {key: text for key, text in sources.items() if key not in prior}
    machine.replay(tree, pending, jobs)
    targets = ["Makoto.S1.Raw.Full.Goal.Erased." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, [ROOT])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    printer = (
        "import DataGoalGen\n"
        + "open Makoto.S1.Schema Makoto.S1.Raw Makoto.S1.Raw.Full Makoto.S1.Raw.Full.Goal\n"
        + real.fragment(
            "DataGoalVM.lean", "private def spelled ", "private def functions "
        )
        + "def erasedRows := shown\n"
    )
    machine.replay(tree, {"ErasedPrinter": printer}, 1)


def compile_package(tree, compiler, folder):
    root = real.ROOT / folder
    package = tree / root.name
    files = {}
    for path in [root / "Kamotsu.toml", *(root / "src").rglob("*.mkt")]:
        target = package / path.relative_to(root)
        target.parent.mkdir(parents=True, exist_ok=True)
        files[target] = path.read_text(encoding="utf-8").encode("utf-8")
        target.write_bytes(files[target])
    raw = subprocess.check_output([compiler, "emit-core", package], cwd=tree)
    real.require(
        all(path.read_bytes() == data for path, data in files.items()),
        f"source changed during compilation of {folder}",
    )
    core = tree / (root.name + ".json")
    core.write_bytes(raw.removesuffix(b"\r\n").removesuffix(b"\n"))
    return core


def production(tree, jobs, prost, echo, fixture):
    source = tree / "source"
    data_goal.prepare(source)
    examples = source / "crates/ukehi/examples"
    shutil.copyfile(real.HERE / "data_erased.rs", examples / "data_erased.rs")
    (examples / "erased_printer.inc").write_text(
        real.fragment("data_goal.rs", "fn carrier(", "fn check("), encoding="utf-8"
    )
    env = dict(os.environ, CARGO_TARGET_DIR=str(source / "target"))
    cmd = [
        "cargo",
        "run",
        "-q",
        "--locked",
        "--offline",
        "-j",
        str(jobs),
        "-p",
        "ukehi",
        "--example",
        "data_erased",
        "--",
    ]
    rows = []
    for path, slots in [(prost, ["41", "42", "44"]), (echo, ["17"]), (fixture, ["5"])]:
        rows.extend(
            subprocess.check_output(
                [*cmd, path, *slots], cwd=source, env=env, text=True
            ).splitlines()
        )
    return rows


def check(args):
    tree = args.work.resolve()
    tree.mkdir()
    replay(tree, args.proof.resolve(strict=True), args.jobs)
    host_box.prepare_core_stack()
    compiler = args.compiler.resolve(strict=True)
    prost = compile_package(tree, compiler, "libraries/prost")
    amount = compile_package(tree, compiler, "examples/0.2/amount")
    echo = args.echo.resolve(strict=True)
    fixture = host_box.sample(tree, compiler, "DataErased", "ghostarms")
    files = {p: p.read_bytes() for p in (prost, amount, echo, fixture)}
    expected = production(tree, args.jobs, prost, echo, fixture)
    rows = machine.execute(tree, ["--run", real.HERE / "DataErasedProbe.lean", *files])
    real.require(
        rows == expected and len(rows) == 82, "ordered Ukehi obligations changed"
    )
    real.require(
        all(p.read_bytes() == data for p, data in files.items()), "changed Core bytes"
    )
    print(
        "77 Ukehi rows matched, 7 additional nested sites, 9 scalar goals proved, "
        "4 executions and 22 rejected edits"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--work", type=Path, required=True, help="new disposable directory"
    )
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument(
        "--compiler", type=Path, required=True, help="makotoc executable"
    )
    parser.add_argument(
        "--proof", type=Path, required=True, help="trusted data_package.py output"
    )
    parser.add_argument(
        "--echo", type=Path, required=True, help="Windows echo canonical Core"
    )
    check(parser.parse_args())
