"""Compare Lean flow joins with the private Init methods in a disposable Rust build.

Use the checked directory from host_call_audit.sh call-obligations.
Set KAMOTSU to build the native drivers or supply S1_PACKAGE, S1_CALLS and S1_VALIDATOR.
"""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
MODULES = (
    "ValidatorBridgeJoin",
    "ValidatorBridgeJoinCases",
    "ValidatorBridgeJoinRun",
    "ValidatorBridgeJoinRunCases",
    "ValidatorBridgeJoinEntry",
    "ValidatorBridgeJoinBranch",
    "ValidatorBridgeJoinBranchCases",
)
PROBE = "ValidatorBridgeJoinProbe"
BRANCH = "ValidatorBridgeJoinBranchProbe"
VALIDATOR = "crates/makoto-validate/src"
TESTS = "validate/tests.rs"
HARNESS = HERE / "validator_join.rs"
RESULT = "Checked 4225 Rust joins on 65 optional states."
TRACES = "Checked 48 Rust If traces and function verdicts (21 accepted, 27 refused)."


def require(ok, message):
    if not ok:
        raise ValueError(message)


def driver(name, tree):
    return os.environ.get(name.upper()) or subprocess.check_output(
        ["sh", HERE / "service_build.sh", name, tree / "tools"], encoding="utf-8"
    ).strip()


def sources(package, roots, directory):
    listing = subprocess.check_output(
        [package, "collect", roots, HERE, directory], encoding="utf-8"
    )
    return {
        path: (directory / path).read_bytes()
        for _, path in (line.split() for line in listing.splitlines())
    }


def probe(tree, module):
    args = ["--run", module + ".lean"]
    result = subprocess.run(
        ["lean", "-j1", "-s131072", "-M6800", "-DwarningAsError=true", *args],
        cwd=tree,
        env=dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1"),
        encoding="utf-8",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    require(result.returncode == 0, f"failed {module}\n{result.stdout[-3500:]}")
    return result.stdout.splitlines()


def check(tree, checked):
    package = driver("s1_package", tree)
    calls = driver("s1_calls", tree)
    roots = tree / "roots"
    roots.write_text(
        f"{PROBE}\nValidatorBridgeJoinRunCases\n{BRANCH}\n", encoding="utf-8"
    )
    original = sources(package, roots, tree)
    local = {name + ".lean" for name in (*MODULES, PROBE, BRANCH)}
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
        "Entry.initial",
        "Entry.recorded",
        "Entry.projected",
        "Entry.arm",
        "Entry.first",
        "Entry.progress",
        "Entry.faults",
        "Entry.outcome",
        "Entry.Cases.assigned",
        "Entry.Cases.returns",
        "Entry.Cases.refused",
        "Entry.Cases.safe",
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
    rows = probe(tree, PROBE)
    require(len(rows) == 65 + 65**2, "incomplete join table")

    traces = probe(tree, BRANCH)
    require(len(traces) == 48, "incomplete branch table")
    compare(tree, rows, traces)
    after = tree / "after"
    after.mkdir()
    require(original == sources(package, roots, after), "changed proof inputs")
    for rel, source in original.items():
        require(source == (tree / rel).read_bytes(), "changed source " + rel)
        if rel not in local:
            require(source == (checked / rel).read_bytes(), "changed dependency " + rel)


def compare(tree, rows, traces):
    validator = driver("s1_validator", tree)

    def rust_source(root):
        return json.loads(subprocess.check_output([validator, "sources", root]))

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
    tests = src / VALIDATOR / TESTS
    original = tests.read_bytes()
    require(hashlib.sha256(original).hexdigest() == before[VALIDATOR][TESTS], "changed tests")
    harness = HARNESS.read_bytes()
    instrumented = original + b"\n" + harness
    tests.write_bytes(instrumented)
    frozen = dict(before)
    frozen[VALIDATOR] = {**before[VALIDATOR], TESTS: hashlib.sha256(instrumented).hexdigest()}
    require(frozen == rust_source(src), "unexpected validator edits")
    table = tree / "rows.jsonl"
    branches = tree / "branches.jsonl"
    env = dict(
        os.environ,
        CARGO_TARGET_DIR=str(tree / "target"),
        MAKOTO_JOIN_ROWS=str(table),
        MAKOTO_BRANCH_ROWS=str(branches),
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

    def check(expected, mismatch=None, records=traces):
        branches.write_text("\n".join(records) + "\n", encoding="utf-8")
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
                run.returncode == 0
                and {RESULT, TRACES} <= set(run.stdout.splitlines()),
                run.stdout[-2500:],
            )
        else:
            require(
                run.returncode != 0 and "join mismatch at " + mismatch in run.stdout,
                run.stdout[-2500:],
            )

    check(rows)
    print(RESULT)
    print(TRACES)
    check([*rows[:65], rows[1], *rows[66:]], "0/0")
    for field in range(5):
        changed = json.loads(rows[-1])
        changed[field].pop()
        check([*rows[:-1], json.dumps(changed)], "64/64")
    changed = json.loads(rows[-1])
    changed[2][0][1] = False
    check([*rows[:-1], json.dumps(changed)], "64/64")
    for field, name in enumerate(("yes", "no", "joined", "verdict"), start=1):
        changed = json.loads(traces[0])
        changed[field] = not changed[field] if name == "verdict" else None
        check(rows, f"branch 0/{name}", [json.dumps(changed), *traces[1:]])
    check(rows)
    require(
        frozen == rust_source(src)
        and before == rust_source(ROOT)
        and harness == HARNESS.read_bytes(),
        "changed validator or test",
    )
    print("Rejected changes to both arm exits, the joined exit and the verdict.")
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
