#!/usr/bin/env python3
"""Build or replay the bounded NiuePay caller for the pinned deferred kernel.

Use a trusted local checkout. --run points to delta-run. An offline
replay never imports archived source or launches retained programs.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import local_ref
import mixes
import projection_stats as stats
import capture_probe as oracle

CALLER = {
    "projection.rs": "1a08152f18b79eb9deb1898c81c20925ee2e7af04a3e0113f1d60a40ee2be06b",
    "projection_run.rs": "e02198e697f51dce3f18809687f54bd0171724b72156169ba0fd36c77e8fabb7",
}
OBSERVATION = "b3ded634681ce67d3aae28efd165e9c9cacaad2fbd6cd753f6251979ac4da49a"
WIDTH = 65535
CHECK = b"212428800 [27, 56, 72, 80, 6, 15, 0, 6]\n"
COUNTS = [27, 56, 72, 80, 6, 15, 0, 6]
RESULTS = {"elapsed.csv", "cpu.csv", "observation.json", "timings.json"}
require = mixes.require
digest, encode = oracle._digest, oracle._encode


def sources(run):
    files = oracle._sources(run)
    original = files["selfcheck.rs"]
    start = original.index(b"fn ref_code(")
    stop = original.index(b"/// Totals of a prefix", start)
    # Keep the original checked u128 loop, including its own validation,
    # separate from the matched shortcut and the fast path under test.
    files["checked.rs"] = original[start:stop].replace(
        b"ref_record(", b"checked_record(").replace(b"ref_code(", b"checked_code(")
    files["selfcheck.rs"] = mixes.matching_reference(run, local_ref.DELTA)
    for name, sha in CALLER.items():
        files[name] = (HERE / name).read_bytes()
        require(digest(files[name]) == sha, "changed projection source " + name)
    return files


def compile_in(work, files):
    version = subprocess.check_output(["rustc", "-vV"], text=True).splitlines()
    require(version[0] == oracle.RUSTC and "host: " + oracle.HOST in version, "wrong compiler or host")
    for name, data in files.items():
        (work / name).write_bytes(data)
    subprocess.run(["clang", *oracle.CC_FLAGS, "-c", "kernel.c", "-o", "kernel.o"], cwd=work, check=True)
    require(digest((work / "kernel.o").read_bytes()) == oracle.OBJECT, "changed Makoto object")
    subprocess.run(["rustc", *oracle.FLAGS, "-D", "warnings", "projection_run.rs", "-o", "project"],
                   cwd=work, check=True)
    return work / "project"


def columns(stream=None):
    expected, retail, _ = oracle._retail()
    require(digest(encode(retail)) == oracle.RETAIL_SHA256, "changed retail oracle")
    require(retail["sums"] == list(stats.SUMS), "different seven totals")
    chunks = []
    for lo in range(0, oracle.ROWS, WIDTH):
        hi = min(oracle.ROWS, lo+WIDTH)
        header = struct.pack("<9Q", hi-lo, *([WIDTH]*8))
        if stream is not None:
            require(stream.read(len(header)) == header, f"wrong live length or capacity at {lo}")
        block = hashlib.sha256()
        for name, col, w in zip(oracle.NAMES, expected, oracle.WIDTHS, strict=True):
            live = memoryview(col)[lo*w:hi*w]
            if stream is not None:
                require(stream.read(len(live)) == live, f"wrong {name} bytes at {lo}")
            block.update(live)
        chunks.append([lo, hi, block.hexdigest()])
    if stream is not None:
        require(stream.read(1) == b"", "trailing column bytes")
    return {"chunks": chunks, "live_bytes": retail["bytes"], "sums": retail["sums"],
            "column_sha256": retail["sha256"]}


def observation(files, report):
    return {"source_sha256": {k: digest(b) for k,b in files.items()}, "rustc": oracle.RUSTC,
            "host": oracle.HOST, "object_sha256": oracle.OBJECT,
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
        block[:2] == [i*WIDTH, min(oracle.ROWS, (i+1)*WIDTH)]
        for i,block in enumerate(report["chunks"])), "wrong projection schedule")
    analysis = clocks(out,pairs)
    require((out/"timings.json").read_bytes() == encode(analysis), "different clock report")
    return record, analysis


def reserve_controls(work):
    # Force capacity overflow at each individual reservation in a disposable
    # build, before any producer call. Use no custom allocator or unsafe code.
    src = (work/"projection.rs").read_text()
    marker = ".try_reserve_exact(n)?"
    require(src.count(marker) == 8, "unexpected reservation order")
    for i in range(8):
        src = src.replace(marker,
            f".try_reserve_exact(if super::FAIL.load(std::sync::atomic::Ordering::SeqCst) == {i} {{usize::MAX}} else {{n}})?",1)
    (work/"reserve.rs").write_text(src)
    (work/"failure.rs").write_text('''#![allow(dead_code)]
#[path = "."]
mod checks {
    include!("selfcheck.rs");
    #[path = "reserve.rs"]
    mod reserve;
    use std::sync::atomic::{AtomicUsize,Ordering};
    static FAIL: AtomicUsize = AtomicUsize::new(0);
    pub fn verify() {
        let mut t = mk_totals(&(1,2,3,4,5,6,7));
        for lane in 0..8 {
            FAIL.store(lane,Ordering::SeqCst);
            let before = t;
            assert!(reserve::record(&mut t,8,7,|_| -> Receipt { panic!("unexpected read") }).is_err());
            assert_eq!(before,t);
        }
        FAIL.store(8,Ordering::SeqCst);
        let mut r = Rng(1);
        assert_eq!(reserve::record(&mut t,8,7,|_| r.retail_receipt()).unwrap(), (8,0));
    }
}
fn main() { checks::verify(); }
''')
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
