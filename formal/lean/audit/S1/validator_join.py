"""Check flow joins against the private Init methods in a disposable validator test build."""

import argparse
import json
import os
import shutil
import subprocess
from pathlib import Path

import host_reserve
import validator_bridge

machine, real = validator_bridge.machine, validator_bridge.real
ROOT = "ValidatorBridgeJoin"
PROBE = ROOT + "Probe"
TESTS = Path("crates/makoto-validate/src/validate/tests.rs")
HARNESS = real.HERE / "validator_join.rs"
RESULT = "Checked 4225 Rust joins on 65 optional states."


def replay(tree, checked):
    source = host_reserve.sources(ROOT + "Cases")
    parents = machine.closure(source, ["ValidatorBridgePlaceStore"])
    machine.load_dependencies(tree, [checked], parents)
    modules = {k: v for k, v in source.items() if k not in parents}
    machine.replay(tree, modules, 1)
    names = (
        "present",
        "definite",
        "supports",
        "checked",
        "branch",
        "projects",
        "combined",
        "folded",
        "exitPath",
        "result",
        "atExit",
        "loaded",
        "assigned",
        "Cases.duplicate",
        "Cases.retained",
        "Cases.endpoints",
        "Cases.absent",
    )
    targets = ["Makoto.S1.ValidatorBridge.Flow." + name for name in names]
    audit = machine.scalar.verified.theorem_audit(
        list(modules), targets, [ROOT + "Cases"]
    )
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    probe = real.HERE / (PROBE + ".lean")
    original = probe.read_bytes()
    (tree / probe.name).write_bytes(original)
    rows = machine.execute(tree, ["--run", probe.name])
    real.require(len(rows) == 65 + 65**2, "incomplete join table")
    real.require(
        original == probe.read_bytes() == (tree / probe.name).read_bytes(),
        "changed probe",
    )
    real.require(source == host_reserve.sources(ROOT + "Cases"), "changed join sources")
    return rows


def compare(tree, rows):
    src = tree / "source"
    src.mkdir()
    before = validator_bridge.rust_source(real.ROOT)
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(real.ROOT / name, src / name)
    shutil.copytree(
        real.ROOT / "crates",
        src / "crates",
        ignore=shutil.ignore_patterns(".git", "target"),
    )
    harness = HARNESS.read_bytes()
    with (src / TESTS).open("ab") as stream:
        stream.write(b"\n" + harness)
    frozen = dict(before)
    frozen[TESTS] += b"\n" + harness
    real.require(
        frozen == validator_bridge.rust_source(src), "unexpected validator edits"
    )
    table = tree / "rows.jsonl"
    env = dict(
        os.environ, CARGO_TARGET_DIR=str(tree / "target"), MAKOTO_JOIN_ROWS=str(table)
    )
    cmd = [
        "cargo",
        "test",
        "-q",
        "--locked",
        "--offline",
        "-j2",
        "-p",
        "makoto-validate",
        "--lib",
        "validate::tests::s1_join_rows",
        "--",
        "--exact",
        "--nocapture",
    ]

    def check(expected, mismatch=None):
        table.write_text("\n".join(expected) + "\n", encoding="utf-8")
        run = subprocess.run(
            cmd,
            check=False,
            cwd=src,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if mismatch is None:
            real.require(
                run.returncode == 0 and RESULT in run.stdout.splitlines(),
                run.stdout[-2500:],
            )
        else:
            real.require(
                run.returncode != 0 and "join mismatch at " + mismatch in run.stdout,
                run.stdout[-2500:],
            )

    check(rows)
    print(RESULT)
    check([*rows[:65], rows[1], *rows[66:]], "0/0")
    for field in range(5):
        changed = json.loads(rows[-1])
        changed[field].pop()
        check([*rows[:-1], json.dumps(changed)], "64/64")
    changed = json.loads(rows[-1])
    changed[2][0][1] = False
    check([*rows[:-1], json.dumps(changed)], "64/64")
    check(rows)
    real.require(
        frozen == validator_bridge.rust_source(src)
        and before == validator_bridge.rust_source(real.ROOT)
        and harness == HARNESS.read_bytes(),
        "changed validator or test",
    )
    print(
        "Rejected an invented exit, five shortened state fields and a changed hole mark."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--work", type=Path, required=True, help="new disposable directory"
    )
    parser.add_argument(
        "--checked", type=Path, required=True, help="trusted call_obligations.py output"
    )
    args = parser.parse_args()
    tree = args.work.resolve()
    tree.mkdir()
    compare(tree, replay(tree, args.checked.resolve(strict=True)))
