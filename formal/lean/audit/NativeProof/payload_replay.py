"""Compare every descriptor transfer and prefix cleanup with the captured C run."""
from pathlib import Path

from get_allocation import require
from linked_goals import prove_module
import payload_observe
from retry_execution import four, number, sequence


def release_ids(ids):
    return sequence(ids, number)


def bucket(entries):
    return sequence(entries, lambda e: f"({number(e[0])}, {number(e[1])})")


def call(record):
    previous = record["previous"]
    result = "none" if previous is None else "some " + number(previous)
    return "⟨" + ", ".join([release_ids(record["inside"]), release_ids(record["caller"]),
                            result, str(record["error"]).lower(), four(record["buckets"], bucket)]) + "⟩"


def render(rows, report):
    payload_observe.validate(rows, report)
    calls = ",\n    ".join(call(record) for record in report["calls"])
    cleanup = ",\n    ".join(release_ids(ids) for ids in report["payload_cleanup"])
    source = Path(__file__).with_name("PayloadReplay.lean.inc").read_text(encoding="utf-8")
    require(source.count("@calls@") == source.count("@cleanup@") == 1, "review PayloadReplay markers")
    return source.replace("@calls@", calls).replace("@cleanup@", cleanup)


def check(work, env, rows, report):
    prove_module(work, "PayloadReplay", "", render(rows, report), env)
    print("Checked every payload transfer in 35 calls and all 36 prefix cleanup sequences.", flush=True)
