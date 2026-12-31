#!/usr/bin/env python3
"""Replay the bounded NiuePay caller study for the pinned deferred kernel.

Use a trusted local checkout. --run points to delta-run. The replay never
imports archived source or launches retained programs. driver/test.sh runs
the bounded caller itself, and driver/study.sh times it.
"""
import argparse
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import mixes
import projection_stats as stats

INPUTS = "reconciliation/projection_inputs"
OBSERVATION = "b3ded634681ce67d3aae28efd165e9c9cacaad2fbd6cd753f6251979ac4da49a"
WIDTH = 65535
COUNTS = [27, 56, 72, 80, 6, 15, 0, 6]
RESULTS = {"elapsed.csv", "cpu.csv", "observation.json", "timings.json"}
require = mixes.require
CAPTURE = "reconciliation/capture_rows"
ROWS = 1_000_000
SEED = 0x0123456789ABCDEF


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(data):
    return (json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("ascii")


@lru_cache(maxsize=1)
def toolchain():
    return json.loads(mixes.arm.run_checker(CAPTURE, ["metadata"], []))


def sources(run):
    """Identify the five measured inputs and the archived control sources."""
    with TemporaryDirectory(prefix="measured-sources-") as tmp:
        mixes.arm.run_checker(CAPTURE, ["snapshot", run, tmp], [])
        return json.loads(mixes.arm.run_checker(INPUTS, ["sources", "boundary", tmp], []))


def columns():
    record = json.loads(mixes.arm.run_checker(CAPTURE, ["chunks"], []))
    require(record["sums"] == list(stats.SUMS), "different seven totals")
    return record


def observation(files, report):
    pins = toolchain()
    return {"source_sha256": files, "rustc": pins["rustc"],
            "host": pins["host"], "object_sha256": pins["kernel_object_sha256"],
            "checks": {"outcomes_by_code": COUNTS, "retry_cases": sum(COUNTS[1:6]),
                       "huge_length_reads": 7, "reservation_failures": 8},
            "width": WIDTH, "old_payload_capacity": 212428800, "new_payload_capacity": WIDTH*50,
            **report}


def clocks(out, pairs):
    wall = stats.analyze(out/"elapsed.csv", pairs)
    cpu = stats.analyze(out/"cpu.csv", pairs)
    require(wall["sha256"] != cpu["sha256"], "reused clock")
    def times(name):
        rows = (out/name).read_text().splitlines()[1:]
        return [int(line.split(",")[4]) for line in rows]
    delays = sum(w > 2*c for w,c in zip(times("elapsed.csv"), times("cpu.csv"), strict=True))
    return {"elapsed": wall, "thread_cpu": cpu, "over_twice_cpu": delays}


def replay(run, out, pairs, independent=False):
    files = sources(run)
    require({p.name for p in out.iterdir()} == RESULTS, "wrong projection study inventory")
    for name in RESULTS:
        p = out/name
        require(p.is_file() and not p.is_symlink(), "indirect projection result " + name)
    raw = (out/"observation.json").read_bytes()
    require(digest(raw) == OBSERVATION, "changed projection observation")
    record = json.loads(raw)
    report = columns() if independent else {k: record[k] for k in ("chunks","live_bytes","sums","column_sha256")}
    require(raw == encode(observation(files, report)), "changed projection evidence")
    require(report["sums"] == list(stats.SUMS) and report["live_bytes"] == 50000000, "wrong projection totals")
    require(len(report["chunks"]) == 16 and all(
        block[:2] == [i*WIDTH, min(ROWS, (i+1)*WIDTH)]
        for i,block in enumerate(report["chunks"])), "wrong projection schedule")
    analysis = clocks(out,pairs)
    require((out/"timings.json").read_bytes() == encode(analysis), "different clock report")
    return record, analysis


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run", type=Path, required=True)
    p.add_argument("--replay", type=Path, required=True, help="study directory to read as data")
    p.add_argument("--pairs", type=int, default=40)
    args = p.parse_args()
    data, result = replay(args.run, args.replay, args.pairs, True)
    print("Checked", data["live_bytes"], "bytes and", sum(COUNTS), "cases")
    print(json.dumps(result, indent=2, sort_keys=True))
