"""Check the projected caller with table state and the observed failure schedule."""
import hashlib
import json
from pathlib import Path

import demo_execution
import wide_reserve
from linked_goals import prove_module


def natural(n):
    if type(n) is not int or n < 0:
        raise ValueError("invalid store observation")
    return str(n)


def render(program, runs):
    display, _ = demo_execution.project(program)
    entry = demo_execution.main(program, stateful=True)
    proof = Path(__file__).with_name("DemoTable.lean.inc").read_text(encoding="utf-8")
    rows = []
    if [r["fail_at"] for r in runs] != [None, *range(1, 29)]:
        raise ValueError("changed store failure schedule")
    for i, run in enumerate(runs):
        if run["stderr"] or (i and type(run["fail_at"]) is not int):
            raise ValueError("unexpected store error stream or failure index")
        text = "[" + ", ".join(map(natural, run["stdout"])) + "]"
        result = f"({natural(run['status'])}, sizes.take {natural(run['allocations'])}, {text})"
        rows.extend([f"theorem observed{i} : run {i} = some {result} := by decide +kernel",
                     f"run_cmd checkNativeProofAxioms ``observed{i}"])
    for key, body in dict(display=display, entry=entry, runs="\n".join(rows)).items():
        if proof.count(f"@{key}@") != 1:
            raise ValueError(f"missing or ambiguous {key} projection")
        proof = proof.replace(f"@{key}@", body)
    return proof


def check(work, env):
    # Revisit the upper-level copy, box and history operations on an emission change.
    if hashlib.sha256((work / "process.c").read_bytes()).hexdigest() != wide_reserve.PROCESS:
        raise ValueError("review the changed demo operations against DemoTable")
    demo_execution.validate_traces(work)
    program = json.loads((work / "core.json").read_bytes())
    runs = json.loads((work / "traces.json").read_bytes())["runs"]
    prove_module(work, "DemoTable", "", render(program, runs), env)
    print("Reproduced all 29 Core traces from the empty table, writes, saved values and growth decisions.",
          flush=True)
