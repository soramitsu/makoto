#!/usr/bin/env python3
"""Build or replay the bounded NiuePay caller for the pinned deferred kernel.

Use a trusted local checkout. --run points to delta-run. An offline
replay never imports archived source or launches retained programs.
"""
import argparse
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import mixes
import projection_stats as stats

AUDIT = HERE.parents[3] / "formal/native/reconciliation"
INPUTS = "reconciliation/projection_inputs"
OBSERVATION = "b3ded634681ce67d3aae28efd165e9c9cacaad2fbd6cd753f6251979ac4da49a"
WIDTH = 65535
CHECK = b"212428800 [27, 56, 72, 80, 6, 15, 0, 6]\n"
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
    with TemporaryDirectory(prefix="measured-sources-") as tmp:
        base, dest = Path(tmp) / "snapshot", Path(tmp) / "comparison"
        base.mkdir()
        dest.mkdir()
        mixes.arm.run_checker(CAPTURE, ["snapshot", run, base], [])
        hashes = json.loads(mixes.arm.run_checker(
            INPUTS, ["sources", "boundary", base, HERE, AUDIT, dest], []))
        return {name: (dest / name).read_bytes() for name in hashes}


def compile_in(work, files):
    pins = toolchain()
    mixes.arm.run_checker(CAPTURE, ["compiler"], [subprocess.check_output(["rustc", "-vV"])])
    for name, data in files.items():
        (work / name).write_bytes(data)
    subprocess.run(["clang", *pins["cc_flags"], "-c", "kernel.c", "-o", "kernel.o"], cwd=work, check=True)
    mixes.arm.run_checker(CAPTURE, ["input", "kernel.o"], [(work / "kernel.o").read_bytes()])
    subprocess.run(["rustc", *pins["flags"], "-D", "warnings", "projection_run.rs", "-o", "project"],
                   cwd=work, check=True)
    return work / "project"


def columns(stream=None):
    if stream is None:
        data = mixes.arm.run_checker(CAPTURE, ["chunks"], [])
    else:
        data = mixes.arm.run_checker(CAPTURE, ["check-chunks"], [stream.read(50_001_153)])
    record = json.loads(data)
    require(record["sums"] == list(stats.SUMS), "different seven totals")
    return record


def observation(files, report):
    pins = toolchain()
    return {"source_sha256": {k: digest(b) for k,b in files.items()}, "rustc": pins["rustc"],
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


def reserve_controls(work):
    mixes.arm.run_checker(INPUTS, ["reserve", work, AUDIT / "projection_inputs"], [])
    subprocess.run(["rustc","--edition=2021","-C","link-arg=kernel.o","failure.rs","-o","failures"],
                   cwd=work,check=True)
    subprocess.run([work/"failures"], check=True)


def exercise(work, files, program):
    require(subprocess.check_output([program, "check"]) == CHECK, "different projection cases")
    reserve_controls(work)
    print("Checked prefixes, retries and allocation failures", flush=True)
    with (work / "columns").open("w+b") as stream:
        subprocess.run([program, "columns"], stdout=stream, check=True)
        stream.seek(0)
        record = observation(files, columns(stream))
    require(digest(encode(record)) == OBSERVATION, "different fresh observation")
    print("Compared every live column byte", flush=True)
    return record


def build(run, out, pairs=None):
    require(pairs is None or 8 <= pairs <= 120 and pairs % 4 == 0,
            "choose a multiple of four from 8 through 120")
    require(not out.exists(), "choose a new output path")
    files = sources(run)
    with TemporaryDirectory(prefix="bounded-caller-") as tmp:
        work = Path(tmp)
        program = compile_in(work, files)
        print("Compiled pinned object and matched Rust", flush=True)
        report = exercise(work, files, program)
        if pairs is None:
            with out.open("xb") as dest:
                dest.write(encode(report))
            return report, None
        print("Load before", os.getloadavg(), platform.machine(), flush=True)
        timed = subprocess.run([program, "time", str(pairs)], capture_output=True, check=True)
        print("Load after", os.getloadavg(), flush=True)
        out.mkdir()
        (out / "elapsed.csv").write_bytes(timed.stdout)
        (out / "cpu.csv").write_bytes(timed.stderr)
        (out / "observation.json").write_bytes(encode(report))
        (out / "timings.json").write_bytes(encode(clocks(out, pairs)))
    return replay(run, out, pairs)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run", type=Path, required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path, help="new study directory with both clocks")
    mode.add_argument("--observe", type=Path, help="fresh correctness report without timing")
    mode.add_argument("--replay", type=Path, help="existing study directory to read as data")
    p.add_argument("--pairs", type=int, default=40)
    args = p.parse_args()
    if args.replay:
        data, result = replay(args.run, args.replay, args.pairs, True)
    elif args.observe:
        data, result = build(args.run, args.observe)
    else:
        data, result = build(args.run, args.out, args.pairs)
    print("Checked", data["live_bytes"], "bytes and", sum(COUNTS), "cases")
    if result is not None:
        print(json.dumps(result, indent=2, sort_keys=True))
