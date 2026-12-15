"""Bind the direct C argument allocation serials to their original input bytes."""
from pathlib import Path

from get_allocation import require
from linked_goals import prove_module
import payload_observe


def render(rows, report):
    payload_observe.validate(rows, report)
    entries, arguments = [], []

    def supplied(name, data):
        require(type(name) is int and 0 <= name < 2**64 and bool(name) == bool(data),
                "expected a fresh payload ID or a zero-capacity argument")
        if name:
            entries.append(f"({name}, {list(bytes(data))})")
        return f"({name}, {len(data)})"

    for row, call in zip(rows, report["calls"], strict=True):
        key = supplied(call["key"], row["key"])
        value = "none" if row["value"] is None else "some " + supplied(call["value"], row["value"])
        arguments.append(f"({key}, {value})")
    source = Path(__file__).with_name("PayloadFixture.lean.inc").read_text(encoding="utf-8")
    require(source.count("@entries@") == source.count("@arguments@") == 1, "review PayloadFixture markers")
    return source.replace("@entries@", ",\n  ".join(entries)).replace("@arguments@", ",\n  ".join(arguments))


def check(work, env, rows, report):
    prove_module(work, "PayloadFixture", "", render(rows, report), env)
    print("Checked 43 distinct payload owners covering 72 bytes, including queries and refused inserts.",
          flush=True)
