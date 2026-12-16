"""Reconcile direct Core observations with C requests and the projected table bodies."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess

from get_allocation import require
from linked_goals import observer, prove_module
from retry_execution import four, number, octets, sequence
import erase_move
import replace_c
import table_cases_c

HERE = Path(__file__).resolve().parent


def optional(data):
    return "none" if data is None else "some " + octets(data)


def report(row, sizes):
    def entry(pair):
        key, data = pair
        return f"({octets(key)}, {octets(data)})"

    require(row["reply"] in ("ok", "error"), "unknown table reply")
    error = "true" if row["reply"] == "error" else "false"
    calls = sequence(sizes, number)
    require(number(row["attempts"]) == str(len(sizes)), "inconsistent request count")
    buckets = four(row["buckets"], lambda chain: sequence(chain, entry))
    return f"⟨{error}, {optional(row['previous'])}, {calls}, {buckets}, {four(row['capacity'], number)}⟩"


def render(rows, requests):
    table_cases_c.inputs(rows)
    require(type(requests) is list, "missing request stream")
    lines = []
    for i, (row, sizes) in enumerate(zip(rows, requests, strict=True), 1):
        key, value, fail = octets(row["key"]), optional(row["value"]), number(row["fail_at"])
        before = f"(decode r{i-1})" if i > 1 else "initial"
        lines.extend([
            f"def x{i} : Input := ⟨{key}, {value}, {fail}⟩",
            f"def r{i} : Report := {report(row, sizes)}",
            f"theorem call{i} : observe {before} x{i} = some r{i} := by decide +kernel",
            f"run_cmd checkNativeProofAxioms ``call{i}",
        ])

    # Keep all other observations fixed, including the final lookup result.
    # Detect a lost present-empty payload, a changed capacity, a permutation
    # of the collision chain and a request of the wrong size.
    for i, label in [(4, "missingEmpty"), (14, "prematureGrowth"), (22, "reordered"), (15, "shortRequest")]:
        changed, sizes = deepcopy(rows[i-1]), requests[i-1]
        if i == 4:
            changed["previous"] = None
        elif i == 14:
            changed["capacity"][1] = 8
        elif i == 22:
            chain = changed["buckets"][1]
            chain[0], chain[1] = chain[1], chain[0]
        else:
            sizes = [192]
        wrong = report(changed, sizes)
        require(wrong != report(rows[i-1], requests[i-1]), f"ineffective table control {label}")
        lines.extend([f"theorem {label} : observe (decode r{i-1}) x{i} ≠",
                      f"    some {wrong} := by decide +kernel",
                      f"run_cmd checkNativeProofAxioms ``{label}"])

    for name, ty, prefix in (("inputs", "Input", "x"), ("reports", "Report", "r")):
        items = ", ".join(f"{prefix}{i}" for i in range(1, len(rows)+1))
        lines.append(f"def {name} : List {ty} := [{items}]")
    lines.append("theorem confirmed : replay initial inputs = some reports := by")
    lines.extend(f"  refine follow call{i} ?_" for i in range(1, len(rows)+1))
    lines.append("  rfl")
    template = (HERE / "TableReplay.lean.inc").read_text(encoding="utf-8")
    require(template.count("@steps@") == 1, "missing table replay site")
    return template.replace("@steps@", "\n".join(lines))


def check(work, release, env, sanitize):
    directory = work / "table_cases"
    directory.mkdir()
    exe = observer(directory, HERE / "table_cases.rs", release, execution=True)
    raw = subprocess.check_output([exe, work / "core.json"])
    rows = json.loads(raw)
    requests = table_cases_c.check(work / "process.c", rows, sanitize)
    (work / "table_cases.json").write_bytes(raw)
    (work / "table_requests.json").write_text(json.dumps(requests, separators=(",", ":")) + "\n",
                                               encoding="utf-8")
    prove_module(work, "TableReplay", "", render(rows, requests), env)
    print("Checked 35 direct public table calls, 12 allocation requests, five refusals and four "
          "changed observations against the projected Core bodies.", flush=True)
    erase_move.check(work, env)
    replace_c.check(work, env)
    prove_module(work, "SelectedCalls", "", (HERE / "SelectedCalls.lean.inc").read_text(encoding="utf-8"), env)
    print("Checked both selected C operations in direct table calls and store histories.", flush=True)
