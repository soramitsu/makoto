"""Check ghost blocks, execution erasure and ordered Ukehi rows on compiled Core."""

import argparse
import copy
import json
import os
import shutil
import subprocess
from pathlib import Path

import data_goal
import host_box
import host_reserve
import real_goals as real

machine = host_reserve.machine
ROOT = "DataErasedMatchCalls"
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
    "learn",
    "reduced",
    "startReady",
    "suffix",
    "charge",
    "safePrefix",
    "haltsPrefix",
    "prepared",
    "safeEntry",
    "totalEntry",
    "inputOK",
    "returnsTrue",
    "verified",
    "Interleaved.stable",
    "Interleaved.mapped",
    "Interleaved.jump",
    "Interleaved.ranked",
    "Interleaved.actions",
    "Interleaved.phases",
    "Interleaved.present",
    "Interleaved.next",
    "Interleaved.full",
    "Interleaved.calls",
    "Interleaved.reply",
    "Interleaved.timing",
    "Interleaved.paired",
    "Interleaved.token",
    "Interleaved.every",
    "Interleaved.runs",
    "Interleaved.prepared",
    "Interleaved.safeEntry",
    "Interleaved.totalEntry",
    "Interleaved.verified",
    "Interleaved.entry",
    "Interleaved.fromBytes",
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


def edits(tree, arms):
    original = json.loads(arms.read_bytes())
    for i in range(14):
        program = copy.deepcopy(original)
        f = program["fns"][5]
        head, proof, last = f["body"]
        sides = head["kind"]["Ghost"]["If"]
        by = proof["kind"]["Ghost"]["AssertBy"]
        if i == 0:
            last["kind"]["Return"]["value"]["Const"]["Bool"] = False
        elif i == 1:
            f["ensures"] = []
        elif i == 2:
            f["requires"] = [dict(f["ensures"][0], prop=sides["cond"])]
        elif i == 3:
            f["params"][0]["mode"] = "Ref"
        elif i == 4:
            f["locals"][0]["ghost"] = True
        elif i == 5:
            f["ret"] = {"Int": "U32"}
        elif i == 6:
            f["body"].pop()
        elif i == 7:
            f["body"] = [head, last, proof]
        elif i == 8:
            sides["cond"]["kind"]["Binary"][0] = "Lt"
        elif i == 9:
            by["prop"]["kind"]["Binary"][0] = "And"
        elif i == 10:
            core = program["lemmas"][0]["requires"][0]["prop"]
            core["kind"]["Binary"][2]["kind"]["Int"] = "2"
        elif i == 11:
            program["lemmas"][0]["ensures"][0]["prop"]["kind"]["Binary"][0] = "Lt"
        elif i == 12:
            sides["then_steps"][0]["kind"]["LemmaCall"]["lemma"] = 1
        else:
            by["steps"][0]["kind"]["If"]["else_steps"] = [sides["else_steps"][0]]
        path = tree / f"invalid_{i}.json"
        path.write_bytes(
            json.dumps(program, separators=(",", ":"), sort_keys=True).encode()
        )
        yield path


def interleaved_edits(tree, compiled):
    original = json.loads(compiled.read_bytes())
    for i in range(8):
        program = copy.deepcopy(original)
        body = program["fns"][5]["body"]
        sides = body[1]["kind"]["Ghost"]["If"]
        by = body[3]["kind"]["Ghost"]["AssertBy"]
        if i == 0:
            sides["cond"]["kind"]["Binary"][0] = "Lt"
        elif i == 1:
            sides["then_steps"][0]["kind"]["LemmaCall"]["lemma"] = 9
        elif i == 2:
            by["prop"]["kind"]["Binary"][0] = "And"
        elif i == 3:
            body[2]["kind"]["If"]["then_block"][0]["kind"]["Ghost"]["Assert"]["prop"][
                "kind"
            ] = {"Bool": False}
        elif i == 4:
            program["lemmas"][0]["ensures"][0]["prop"]["kind"]["Binary"][0] = "Lt"
        elif i == 5:
            program["fns"][5]["ensures"] = []
        elif i == 6:
            body[6]["kind"]["Return"]["value"]["Const"]["Bool"] = False
        else:
            body[5]["kind"]["If"]["then_block"][0]["kind"]["Return"]["value"]["Const"][
                "Bool"
            ] = False
        path = tree / f"changed_{i}.json"
        path.write_bytes(
            json.dumps(program, separators=(",", ":"), sort_keys=True).encode()
        )
        yield path


def production(tree, jobs, prost, echo, fixture, branch, amount, mixed):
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
    for path, slots in [
        (prost, ["41", "42", "44"]),
        (echo, ["17"]),
        (fixture, ["5"]),
        (branch, ["5"]),
        (amount, ["15"]),
        (mixed, ["5"]),
    ]:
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
    branch = host_box.sample(tree, compiler, "DataErasedRuntime", "ghostruntime")
    mixed = host_box.sample(tree, compiler, "DataErasedMatch", "ghostmatch")
    original = (prost, amount, echo, fixture)
    changes = list(edits(tree, fixture))
    mixed_changes = list(interleaved_edits(tree, mixed))
    files = {
        p: p.read_bytes() for p in (*original, branch, mixed, *changes, *mixed_changes)
    }
    expected = production(tree, args.jobs, prost, echo, fixture, branch, amount, mixed)
    rows = machine.execute(
        tree, ["--run", real.HERE / "DataErasedProbe.lean", *original]
    )
    runtime = machine.execute(
        tree,
        [
            "--run",
            real.HERE / "DataErasedRuntimeProbe.lean",
            fixture,
            branch,
            amount,
            *changes,
        ],
    )
    summary = (
        "196 returns, 1316 budget limits, 75 digit counts and 14 decoded edits rejected"
    )
    real.require(runtime and runtime[-1] == summary, "runtime results changed")
    interleaved = machine.execute(
        tree,
        [
            "--run",
            real.HERE / "DataErasedMatchProbe.lean",
            mixed,
            prost,
            *mixed_changes,
        ],
    )
    paired = (
        "27 matched returns, 81 matched limits, 8 rejected edits and 16 edited runs"
    )
    real.require(
        interleaved and interleaved[-1] == paired, "projected execution changed"
    )
    real.require(
        rows + runtime[:-1] + interleaved[:-1] == expected and len(expected) == 108,
        "ordered Ukehi obligations changed",
    )
    real.require(
        all(p.read_bytes() == data for p, data in files.items()), "changed Core bytes"
    )
    print(
        "100 Ukehi rows matched, 7 additional nested sites, 24 scalar goals proved, "
        "4 executions and 22 rejected edits"
    )
    print(summary)
    print(paired)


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
