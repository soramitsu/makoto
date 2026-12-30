#!/usr/bin/env python3
"""Time the fifteen successful holdout ledgers against matched Rust.

Each seed uses fresh input rows and a full rotation of both arm orders.
Use --replay for a data-only check. --independent additionally recomputes
all 240 expected snapshots from the source distributions in Python.
"""
import argparse
import csv
from dataclasses import replace
from hashlib import sha256
from itertools import islice
import json
from math import isfinite
import os
import sys
from pathlib import Path
import platform
from statistics import median
import struct
import subprocess

import local_ref
import mixes
import paired_stats
import seed_checks

require, digest = mixes.require, mixes.digest
ROWS, BLOCKS = seed_checks.ROWS, 16
VALID = ("retail", "balanced", "payment95", "maintenance95", "carry")
TRIALS = paired_stats.MIX_HEADER.replace("mix,", "mix,seed,")
PREFIXES = "mix,seed,lo,hi,accepted,code,initial_fees,maintenance,scheduled,collected,waived,payments,qualifying,fees"
EXPECTED = "af25e452034b735d61a353eaf3a868a2ef50ab8d261ca732a7cd62c8eb271900"
# The complete matched Rust body up to and including RET. Eight out-of-line
# slice panic stubs after RET have link-dependent source-location addresses.
RUST = {
    local_ref.DIFFERENCE: (335, 279, "0a6941c260f513fa598a3863af6eb10d007a02083aded2bce17c9dfc721a8c5a"),
    local_ref.DELTA: (372, 300, "ba6018b4ce23d61b1bc5548b1d08de1fb2e273649f7b9cc039790c0b60831db1"),
}


def reference(fixture):
    if fixture.reference == mixes.SOURCES["selfcheck.rs"]:
        return local_ref.DIFFERENCE
    require(fixture.reference in RUST, "unsupported seed comparison")
    return fixture.reference


def cases():
    """Rotate the mix order between seed rounds. Each mix uses each seed once."""
    seeds = {(name, i): seed for name, i, seed in seed_checks.cases()}
    for i in range(3):
        start = 2 * i
        for name in VALID[start:] + VALID[:start]:
            yield name, i + 1, seeds[name, i]


def expected(lines):
    """Project the independent full-ledger oracle onto the timed successes."""
    snapshots = {}
    for row in csv.DictReader(lines):
        if row["mix"] in VALID and row["part"] == "whole":
            key = row["mix"], int(row["seed"])
            fields = [row[name] for name in PREFIXES.split(",")]
            snapshots.setdefault(key, []).append(",".join(fields))
    result = [PREFIXES]
    for name, _, seed in cases():
        part = snapshots.pop((name, seed))
        require(len(part) == BLOCKS, "wrong independent slice count")
        result.extend(part)
    require(not snapshots, "unexpected independent input")
    return ("\n".join(result) + "\n").encode("ascii")


def independent():
    # The five valid distributions precede both refusal cases in the oracle.
    data = expected(islice(seed_checks.independent(), 1 + 15 * BLOCKS))
    require(sha256(data).hexdigest() == EXPECTED, "independent prefix disagreement")
    return data


def source():
    """Keep the original slice functions, timers, order and snapshot assertions."""
    path = mixes.HERE / "mixes.rs"
    require(digest(path) == seed_checks.MIX_SOURCE, "different mix harness")
    text = path.read_text()
    begin = text.index("        for (name, mix) in [")
    end = text.index("            sums.flush()", begin)
    table = "".join(f'            ("{name}", Mix::{name.title()}, {seed}u64),\n'
                    for name, _, seed in cases())
    text = (text[:begin] + "        for (name, mix, seed) in [\n" + table
            + "        ] {\n            exercise(name, mix, seed, samples, &mut sums, &mut times);\n"
            + text[end:])
    for old, new in (
        ("        mix: Mix,\n", "        mix: Mix,\n        seed: u64,\n"),
        ("Rng(0x0123_4567_89ab_cdef)", "Rng(seed)"),
        ("mix,lo,hi,", "mix,seed,lo,hi,"),
        ("mix,trial,order,", "mix,seed,trial,order,"),
        ("{name},{lo},", "{name},{seed},{lo},"),
        ("{name},{},{order},", "{name},{seed},{},{order},"),
        ("{name} {samples} pairs", "{name} {seed} {samples} pairs"),
    ):
        require(text.count(old) == 1, "unexpected mix source shape")
        text = text.replace(old, new)
    return text.encode()


def inputs(base, fixture):
    body = mixes.check_inputs(base, replace(fixture, reference=reference(fixture)))
    programs = {
        "main.rs": source(),
        "selfcheck.rs": mixes.matching_reference(base, reference(fixture)),
        **{name: (base / name).read_bytes() for name in ("kernel.c", "timing.rs", "oracles.rs")},
    }
    return body, programs, json.loads((base / "manifest.json").read_bytes())


def linked(path, body, control):
    """Identify the exact two recorded arms and both references from each loop."""
    require(mixes.arm.linked(path) == body, "different linked batch")
    image = mixes.arm.Image(path)
    entry, target, raw = mixes.arm.adapter_link(path)
    mixes.arm.adapter_project(entry, target, raw)
    rust, code = mixes.arm.unique(image, "_4main6corpus10ref_record")
    size, end, pin = RUST[control]
    require(len(code) == size * 4 and sha256(code[:end * 4]).hexdigest() == pin,
            "different matched Rust loop")
    require(not any(rust - 8 < p < rust + len(code) for p in image.patches),
            "relocation in Rust reference")
    result = {"reference": sha256(code).hexdigest(), "adapter": sha256(raw).hexdigest()}
    for flag, destination in ((0, rust), (1, entry)):
        start, data = mixes.arm.unique(image, f"_4main6corpus5batchKb{flag}_EB4_")
        require(not any(start - 8 < p < start + len(data) for p in image.patches),
                "relocation in timing loop")
        calls = [start + 4 * (i + mixes.arm.signed(word & 0x3ffffff, 26))
                 for i, (word,) in enumerate(struct.iter_unpack("<I", data)) if word >> 26 == 0x25]
        require(len(calls) == 3 and calls[:2] == [destination, destination],
                "wrong calls in timed arm")
        result["makoto" if flag else "rust"] = sha256(data).hexdigest()
    return result


def validate_samples(samples):
    require(type(samples) is int and samples > 0 and samples % 4 == 0,
            "need complete cycles of four samples")


def clock(makoto, rust):
    """Report the scale and paired difference separately from the ratio."""
    n = len(makoto)
    p95 = (95 * n + 99) // 100 - 1
    return {
        "makoto_ns_per_row": median(makoto) / ROWS,
        "rust_ns_per_row": median(rust) / ROWS,
        "saved_ns_per_row": median(r - m for m, r in zip(makoto, rust)) / ROWS,
        "makoto_p95_ns_per_row": sorted(makoto)[p95] / ROWS,
        "rust_p95_ns_per_row": sorted(rust)[p95] / ROWS,
        "wins": sum(m < r for m, r in zip(makoto, rust)),
        "ties": sum(m == r for m, r in zip(makoto, rust)),
    }


def log(samples):
    return "".join(f"{name} {seed} {samples} pairs, {BLOCKS} batches per arm, all snapshots agree\n"
                   for name, _, seed in cases()).encode("ascii")


def summarize(out, samples):
    validate_samples(samples)
    require(digest(out / "prefixes.csv") == EXPECTED, "wrong expected totals")
    require((out / "measurement.log").read_bytes() == log(samples), "wrong run transcript")
    seen, runs, missed = set(), [], []
    with (out / "trials.csv").open(encoding="ascii", newline="") as f:
        reader = paired_stats.trial_rows(f)
        require(next(reader, None) == TRIALS.split(","), "wrong timing header")
        for name, trial, seed in cases():
            rows = []
            for _ in range(samples):
                row = next(reader, [])
                require(len(row) == 8 and row[:2] == [name, str(seed)], "wrong input or missing trial")
                require(all(s.isdecimal() and not s.startswith("0") and len(s) <= 16
                            and int(s) < 1 << 53 for s in row[4:]), "invalid duration")
                rows.append([name, *row[2:]])
            # Check the schedule and both clocks using the same reader as count_runs.
            record = paired_stats.summarize(rows, name, samples)
            clocks = tuple(tuple(map(int, r[3:])) for r in rows)
            require(clocks not in seen, "repeated timing stream")
            seen.add(clocks)
            mw, rw, mc, rc = zip(*clocks)
            record["wall"].update(clock(mw, rw))
            record["cpu"].update(clock(mc, rc))
            wall = record["wall"]
            faster = wall["pooled"] > 1 and 2 * wall["wins"] > samples
            if not faster:
                missed.append(f"{name}/{trial}")
            runs.append({"mix": name, "round": trial, "seed": seed, "faster": faster, **record})
        require(next(reader, None) is None, "surplus trial")
    return {"samples": samples, "pairs": samples * len(runs), "snapshots": BLOCKS * len(runs),
            "runs": runs, "missed": missed, "faster": not missed}


def manifest(base, fixture, out, prepared, samples, cpu, loads):
    body, programs, meta = prepared
    names = set(programs) | {"kernel.o", "measure", "measurement.log", "prefixes.csv", "trials.csv"}
    for name in names:
        path = out / name
        require(path.is_file() and not path.is_symlink(), "missing or indirect " + name)
    for name, data in programs.items():
        require((out / name).read_bytes() == data, "different source " + name)
    require(digest(out / "kernel.o") == fixture.obj, "different object")
    require(isinstance(cpu, str) and cpu.strip() == cpu and cpu.isprintable() and cpu,
            "invalid processor label")
    require(len(loads) == 2 and all(len(load) == 3 and all(
        type(value) in (int, float) and isfinite(value) and value >= 0 for value in load)
        for load in loads), "invalid host load")
    return {
        "format": 1, "samples": samples, "cpu": cpu, "loads": loads,
        "platform": meta["platform"], "versions": meta["versions"],
        "primary": digest(base / "manifest.json"), "linked_sha256": fixture.body,
        "matched_rust": reference(fixture), "program": linked(out / "measure", body, reference(fixture)),
        "commands": mixes.compile_commands(True), "cases": [list(case) for case in cases()],
        "files": {name: digest(out / name) for name in sorted(names)},
    }


def replay(base, fixture, out):
    """Recheck the archived sources, measured image, snapshots and raw clock rows."""
    path = out / "manifest.json"
    require(path.is_file() and not path.is_symlink(), "missing or indirect manifest")
    saved = json.loads(path.read_bytes())
    samples = saved["samples"]
    validate_samples(samples)
    index = manifest(base, fixture, out, inputs(base, fixture), samples, saved["cpu"], saved["loads"])
    require({p.name for p in out.iterdir()} == set(index["files"]) | {"manifest.json"},
            "unexpected measurement file")
    require(path.read_bytes() == (json.dumps(index, indent=2) + "\n").encode(),
            "different seed timing manifest")
    results = summarize(out, samples)
    return {**results, "manifest_sha256": digest(path), "trials_sha256": index["files"]["trials.csv"],
            "prefixes_sha256": EXPECTED, "batch_sha256": fixture.body, "cpu": index["cpu"],
            "loads": index["loads"], "reference": reference(fixture),
            "linked_rust": index["program"]["reference"]}


def run(base, fixture, out, samples=120):
    """Compile from verified fixture inputs into a new directory and measure once."""
    validate_samples(samples)
    prepared = inputs(base, fixture)
    body, programs, meta = prepared
    require(platform.system() == "Darwin" and platform.machine() == "arm64"
            and platform.platform() == meta["platform"], "need matching Apple ARM64 host")
    commands = mixes.compile_commands(True)
    versions = {cmd[0]: subprocess.check_output([cmd[0], "--version"], text=True).strip()
                for cmd in commands}
    require(versions == meta["versions"], "different build tools")
    cpu = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    out.mkdir()
    for name, data in programs.items():
        (out / name).write_bytes(data)
    for cmd in commands:
        subprocess.run(cmd, cwd=out, check=True)
    require(digest(out / "kernel.o") == fixture.obj, "different object")
    linked(out / "measure", body, reference(fixture))
    binary = digest(out / "measure")
    before = os.getloadavg()
    with (out / "measurement.log").open("xb") as stream:
        subprocess.run(["./measure", str(samples)], cwd=out, check=True, stdout=stream)
    after = os.getloadavg()
    require(digest(out / "measure") == binary, "timing binary changed during measurement")
    index = manifest(base, fixture, out, prepared, samples, cpu, [before, after])
    mixes.write(out / "manifest.json", index)
    return replay(base, fixture, out)



def markdown(report):
    """Display per-input estimates. No pooling of repeated rows across seeds."""
    samples = report["samples"]
    lines = [
        "# Additional reconciliation inputs", "",
        "Rust uses " + ("deferred maintenance totals." if report["reference"] == local_ref.DELTA
                         else "per-row maintenance totals."), "",
        f'{report["cpu"]} · {report["pairs"]:,} pairs · {samples} pairs per ledger · '
        f'{report["snapshots"]} verified snapshots', "",
        "Both arms receive the same million synthetic rows in 16 independent batches. "
        "A speedup above 1 favors Makoto. An elapsed pass requires a paired median "
        "above 1 and a strict majority of Makoto wins.", "",
        "| Input | Seed round | Elapsed speedup | Wins | Order-adjusted [95%] | Thread CPU speedup | >2× CPU | Pass |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
    ]
    for r in report["runs"]:
        wall, cpu = r["wall"], r["cpu"]
        interval = wall["interval95"]
        bounds = "unavailable" if interval is None else f"{interval[0]:.4f}, {interval[1]:.4f}"
        lines.append(f'| {r["mix"]} | {r["round"]} | {wall["pooled"]:.4f} | {wall["wins"]} | '
                     f'{wall["balanced"]:.4f} [{bounds}] | {cpu["pooled"]:.4f} | '
                     f'{r["over_twice_cpu"]} | {"yes" if r["faster"] else "no"} |')
    lines.extend([
        "", "The intervals assume independent, stationary samples within each order position. "
        "They apply to each row individually. The delay column counts pairs in which either "
        "elapsed time exceeded twice its thread CPU time. All pairs are retained.", "",
        "## Elapsed time per input row", "",
        "Each sample records the elapsed time for a million rows. The p95 columns give the "
        "nearest-rank 95th percentile of those sample averages. Savings use the median "
        "paired difference in nanoseconds per row.", "",
        "| Input | Seed | Makoto median | Rust median | Saved | Makoto p95 | Rust p95 |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    for r in report["runs"]:
        w = r["wall"]
        lines.append(f'| {r["mix"]} | {r["seed"]} | {w["makoto_ns_per_row"]:.4f} | '
                     f'{w["rust_ns_per_row"]:.4f} | {w["saved_ns_per_row"]:.4f} | '
                     f'{w["makoto_p95_ns_per_row"]:.4f} | {w["rust_p95_ns_per_row"]:.4f} |')
    first, last = report["loads"]
    lines.extend(["", f'**{len(report["runs"]) - len(report["missed"])}/{len(report["runs"])}** '
                  f'elapsed comparisons passed. The one-minute load average went from '
                  f'{first[0]:.1f} to {last[0]:.1f}.'])
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--prefixes":
        snapshots = Path(sys.argv[2]).read_bytes()
        sys.stdout.buffer.write(expected(snapshots.decode("ascii").splitlines()))
        raise SystemExit(0)
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("base", type=Path, help="primary measurement archive")
    p.add_argument("--delta", action="store_true", help="use the maintenance delta Makoto release")
    p.add_argument("--rust-delta", action="store_true", help="defer maintenance fields in Rust too")
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--out", type=Path)
    group.add_argument("--replay", type=Path)
    p.add_argument("--samples", type=int, help="pairs per ledger for a new run, default 120")
    p.add_argument("--independent", action="store_true")
    p.add_argument("--markdown", action="store_true")
    p.add_argument("--require-faster", action="store_true")
    args = p.parse_args()
    if args.replay and args.samples is not None:
        p.error("--samples is for new measurements only")
    if args.delta:
        import delta
        fixture = delta.fixture(args.base)
    else:
        fixture = mixes.count_fixture(args.base)
    if args.rust_delta:
        fixture = replace(fixture, reference=local_ref.DELTA)
    if args.out:
        report = run(args.base, fixture, args.out, 120 if args.samples is None else args.samples)
    else:
        report = replay(args.base, fixture, args.replay)
    if args.independent:
        require(independent() == ((args.out or args.replay) / "prefixes.csv").read_bytes(),
                "changed independent snapshots")
    print(markdown(report) if args.markdown else json.dumps(
        report, indent=2, sort_keys=True, allow_nan=False) + "\n", end="")
    if args.require_faster and not report["faster"]:
        raise SystemExit(2)
