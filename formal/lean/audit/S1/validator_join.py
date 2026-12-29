"""Compare Lean flow joins with the private Init methods in a disposable Rust build.

Use the checked directory from host_call_audit.sh call-obligations.
The native package and theorem drivers use the same setup as validator_bridge.py.
"""

import argparse
import json
import os
import shutil
import subprocess
from pathlib import Path

from validator_bridge import HERE, ROOT, driver, execute, require, rust_source, sources

MODULES = (
    "ValidatorBridgeJoin",
    "ValidatorBridgeJoinCases",
    "ValidatorBridgeJoinRun",
    "ValidatorBridgeJoinRunCases",
)
PROBE = "ValidatorBridgeJoinProbe"
TESTS = Path("crates/makoto-validate/src/validate/tests.rs")
HARNESS = HERE / "validator_join.rs"
RESULT = "Checked 4225 Rust joins on 65 optional states."


def check(tree, checked):
    package = driver("s1_package", tree)
    calls = driver("s1_calls", tree)
    roots = tree / "roots"
    roots.write_text(PROBE + "\nValidatorBridgeJoinRunCases\n", encoding="utf-8")
    original = sources(package, roots, tree)
    local = {name + ".lean" for name in (*MODULES, PROBE)}
    require(local <= original.keys(), "missing join module")
    for rel, source in original.items():
        if rel in local:
            continue
        parent = checked / rel
        require(parent.read_bytes() == source, "changed checked parent " + rel)
        obj = parent.with_suffix(".olean")
        require(obj.is_file(), "missing parent object " + rel)
        (tree / rel).with_suffix(".olean").symlink_to(obj.resolve())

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
        "resumed",
        "continuation",
        "faults",
        "Cases.bothReady",
        "Cases.missing",
        "Cases.noIncoming",
        "Cases.incomplete",
    )
    targets = ["Makoto.S1.ValidatorBridge.Flow." + name for name in names]
    selected = tree / "layers"
    conclusions = tree / "targets"
    selected.write_text("\n".join(MODULES) + "\n", encoding="utf-8")
    conclusions.write_text("\n".join(targets) + "\n", encoding="utf-8")
    audit = tree / "check.lean"
    audit.write_bytes(
        subprocess.check_output([calls, "theorems", selected, selected, conclusions])
    )
    script = ROOT / "formal/native/s1_package/replay.sh"
    subprocess.run(["sh", script, tree, tree, "1"], check=True)
    print((tree / "audit").read_text(encoding="utf-8"), end="")
    rows = execute(tree, ["--run", PROBE + ".lean"])
    require(len(rows) == 65 + 65**2, "incomplete join table")

    compare(tree, rows)
    after = tree / "after"
    after.mkdir()
    require(original == sources(package, roots, after), "changed proof inputs")
    for rel, source in original.items():
        require(source == (tree / rel).read_bytes(), "changed source " + rel)
        if rel not in local:
            require(source == (checked / rel).read_bytes(), "changed dependency " + rel)


def compare(tree, rows):
    src = tree / "source"
    src.mkdir()
    before = rust_source(ROOT)
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(ROOT / name, src / name)
    shutil.copytree(
        ROOT / "crates",
        src / "crates",
        ignore=shutil.ignore_patterns(".git", "target"),
    )
    harness = HARNESS.read_bytes()
    with (src / TESTS).open("ab") as stream:
        stream.write(b"\n" + harness)
    frozen = dict(before)
    frozen[TESTS] += b"\n" + harness
    require(frozen == rust_source(src), "unexpected validator edits")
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
            require(
                run.returncode == 0 and RESULT in run.stdout.splitlines(),
                run.stdout[-2500:],
            )
        else:
            require(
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
    require(
        frozen == rust_source(src)
        and before == rust_source(ROOT)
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
        "--checked",
        type=Path,
        required=True,
        help="trusted host_call_audit.sh call-obligations output",
    )
    args = parser.parse_args()
    tree = args.work.resolve()
    require(
        not tree.is_relative_to((ROOT / "crates").resolve()), "work inside Rust sources"
    )
    tree.mkdir()
    check(tree, args.checked.resolve(strict=True))
