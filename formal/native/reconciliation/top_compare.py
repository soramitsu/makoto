#!/usr/bin/env python3
"""Compare the two completed wrapper probes and test the expected differences."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from decode_syntax import require
from top_control import MODEL
from top_correction import DERIVED


def digest(data):
    return sha256(data).hexdigest()


def read(folder, corrected):
    meta = json.loads((folder / "report.json").read_bytes())
    require(meta["model"] == MODEL and ("corrected" in meta) == corrected, "wrong model")
    if corrected:
        require(meta["corrected"]["sha256"] == DERIVED, "wrong correction")
    for name, expected in meta["files"].items():
        require(Path(name).name == name and digest((folder / name).read_bytes()) == expected,
                "packet member mismatch " + name)
    data = (folder / "native.txt").read_bytes()
    require(meta["native"]["trace"] == digest(data), "observation digest")
    return meta, data


def split(data, count):
    require(data.startswith(b"begin "), "missing trial start")
    rows = [b"begin " + x for x in data[6:].split(b"begin ")]
    require(len(rows) == count, "wrong trial count")
    for i, row in enumerate(rows):
        require(row.startswith(f"begin {i} ".encode()), "trial order")
    return rows


def expected(raw):
    rows = split(raw, 10)
    # The T16 trial has no branch. The entire event stream stays the same.
    require(b"event __DecodeT16 4096 4660\n" in rows[7] and rows[7].endswith(b"end 4100 -1\n"),
            "missing T16 baseline")
    rows[7] = rows[7].replace(b"end 4100 -1\n", b"end 4098 -1\n")
    # For the additional injected SError, take the first A64 attempt at the
    # same PC, followed by the observed interrupt handler, including cycle end.
    before, marker, _ = rows[1].partition(b"event PMUEvent 8\n")
    require(marker and before.endswith(b"attempt -1 0 3735928559 14 10\n"), "missing decode")
    _, marker, after = rows[4].partition(b"event TakePendingInterrupts 0 1 1 1 1 1 1\n")
    require(marker and after.startswith(b"event UsingAArch32\nevent AArch64_TakePhysicalSErrorException 1\n"),
            "missing handler")
    rows.append(before.replace(b"begin 1 ", b"begin 10 ", 1) + after)
    return b"".join(rows)


def compare(raw, corrected):
    require(expected(raw) == corrected, "unexpected trial difference")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw", required=True, type=Path)
    parser.add_argument("--corrected", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    first, raw = read(args.raw, False)
    second, fixed = read(args.corrected, True)
    for key in ("sources", "instructions", "model", "controls", "predicates"):
        require(first[key] == second[key], "different input " + key)
    for key in ("trees.json", "bindings.json", "spans.json", "TopWrappers.lean", "TopControl.lean",
                "TopPaths.lean", "top_probe.h", "top_native.py", "controls.json"):
        require(first["files"][key] == second["files"][key], "different comparison context " + key)
    compare(raw, fixed)
    last = split(fixed, 11)[10]
    controls = {
        "wrong PC": fixed.replace(b"end 4098 -1", b"end 4100 -1"),
        "wrong payload": fixed[:-len(last)] + last.replace(b"Exception 1", b"Exception 0"),
        "extra post hook": fixed[:-len(last)] + last.replace(
            b"event UsingAArch32", b"event SPEPostExecution\nevent UsingAArch32", 1),
        "missing cycle": fixed.replace(b"event __EndCycle\n", b"", 1),
        "different retry": fixed.replace(b"attempt 221 ", b"attempt 222 ", 1),
    }
    for label, altered in controls.items():
        try:
            compare(raw, altered)
        except ValueError:
            continue
        raise ValueError("surviving trace change " + label)
    result = {"raw": digest(raw), "corrected": digest(fixed), "common_cases": 10,
              "unchanged_cases": 9, "trial_7_final_pc": [4100, 4098],
              "trial_10": "pending SError routed directly to physical handler",
              "rejected": list(controls)}
    with args.output.open("x") as out:
        json.dump(result, out, indent=2)
        out.write("\n")
    print("Nine trials unchanged, T16 advance corrected, SError trial matched, five controls rejected.")


if __name__ == "__main__":
    main()

