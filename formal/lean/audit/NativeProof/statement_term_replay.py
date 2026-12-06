"""Replay released statements through the generated model of Ukehi's Rust term printer.

Each observer inventory gives a goal's original binders, premises and claim together with its
released statement and binder names. `StatementTermRun.lean.in` decodes every goal into the
Lean model of the Rust syntax and checks the encoding round trip and the fuel hypothesis of
`StatementTerms.goal_agrees`. It runs the extracted statement frame with the generated term and
carrier printers and requires agreement with the independent printer and final printer counters
below 2 ^ 32, which with `StatementTermCounters.goal_mono` excludes a `u32` counter overflow in
the modeled run. This script then requires
the released statement and names. With `--package` and `--ofuda` it first exports the inventory
with the statement observer and binds it to the release through `statement_syntax.audit`.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

import statement_syntax as syntax

HERE = Path(__file__).resolve().parent
FORMAL = syntax.FORMAL


def replay(inventory, lean, lean_path, work):
    goals = inventory["goals"]
    source = work / "terms.jsonl"
    with source.open("w", encoding="utf-8") as out:
        for _, binders, premises, claim, _, _ in goals:
            out.write(json.dumps([binders, premises, claim], separators=(",", ":"), ensure_ascii=False) + "\n")
    driver = work / "TermRun.lean"
    driver.write_text((HERE / "StatementTermRun.lean.in").read_text())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lean_path), str(FORMAL / ".lake/build/lib/lean")]))
    run = subprocess.run([lean, "-DwarningAsError=true", "--run", driver, source], cwd=work, env=env,
                         encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode:
        raise RuntimeError(f"generated Rust printer replay failed with exit {run.returncode}: {run.stdout[-1500:]}")
    # Canonical statements can contain Unicode line separators inside strings.
    results = [json.loads(line) for line in run.stdout.rstrip("\n").split("\n")] if run.stdout else []
    for (goal, _, _, _, printed, names), result in zip(goals, results, strict=True):
        if result != [printed, names]:
            raise ValueError(f"generated Rust printer disagrees on {goal}: {result!r} vs {[printed, names]!r}")
    print(f"Reproduced {len(results)} released statements with the generated Rust term printer.", flush=True)
    return len(results)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--package", type=Path)
    p.add_argument("--ofuda", type=Path)
    p.add_argument("--harness", type=Path)
    p.add_argument("--inventory", type=Path, action="append", default=[],
                   help="a stored statement observer inventory; repeatable")
    p.add_argument("--lean", type=Path, help="the Lean executable (default: lake env which lean)")
    p.add_argument("--lean-path", type=Path, default=FORMAL / ".lake/build/lib/lean")
    args = p.parse_args()
    if bool(args.package) != bool(args.ofuda) or not (args.package or args.inventory):
        p.error("supply --inventory or both --package and --ofuda")
    lean = args.lean or Path(subprocess.check_output(["lake", "env", "which", "lean"], cwd=FORMAL, text=True).strip())
    modules = args.lean_path.resolve()
    total = 0
    with tempfile.TemporaryDirectory(prefix="makoto-statement-terms-") as tmp:
        work = Path(tmp)
        for path in args.inventory:
            total += replay(json.loads(path.read_bytes()), lean, modules, work)
        if args.package:
            exported = work / "syntax.json"
            harness = (args.harness or syntax.identity.dag.lib_test_harness()).resolve(strict=True)
            env = dict(os.environ, MAKOTO_AUDIT_PACKAGE=str(args.package.resolve(strict=True)),
                       MAKOTO_AUDIT_TRACE=str(exported))
            subprocess.run([harness, "--exact", syntax.OBSERVER, "--ignored"], env=env, check=True)
            inventory = json.loads(exported.read_bytes())
            syntax.audit(inventory, args.ofuda.resolve(strict=True), modules, work)
            total += replay(inventory, lean, modules, work)
    print(f"Total {total} statements.")


if __name__ == "__main__":
    main()
