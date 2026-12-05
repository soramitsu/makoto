"""Check the prevalidated String sweep for the exact native executable presented."""

import argparse
import hashlib
import json
import math
from pathlib import Path
import re
from statistics import median

from macho import require

SIZES = (64, 127, 128, 255, 256, 511, 1023, 4095, 4096, 4097, 16383, 16384, 65492)


def sweep_cases(sweep):
    if sweep == "standard":
        sizes = SIZES
    elif sweep == "short":
        sizes = (0, 1, 2, 7, 8, 15, 16, 31, 32, 63)
    else:
        raise ValueError("unknown prevalidated string sweep")
    return {(label, size) for label in ("ASCII", "multilingual") for size in sizes
            if label == "ASCII" or size >= 2}


def check(image, log, sweep="standard", *, require_all_faster=True):
    cases = sweep_cases(sweep)
    content = log.read_bytes()
    lines = content.decode().splitlines()
    digest = hashlib.sha256(image.read_bytes()).hexdigest()
    hashes = [line.split()[-1] for line in lines if line.startswith("Benchmark executable SHA-256 ")]
    require(hashes == [digest], "benchmark log does not name the presented binary")
    processes = 1
    process = 1
    headers = []
    mibs = set()
    workloads = {}
    checksums = {}
    case = None
    sample_count = 0
    observed = {}
    ratios = {}
    slower = []
    wins = {"thread": 0, "elapsed": 0}
    for line in lines:
        if match := re.fullmatch(r"Benchmark process (\d+) of (\d+)", line):
            process, processes = map(int, match.groups())
            headers.append((process, processes))
            case = None
        elif match := re.match(r"(\d+) alternating samples, (\d+) MiB", line):
            count = int(match[1])
            mib = int(match[2])
            require(process not in workloads and mib > 0, "duplicate or empty process workload")
            workloads[process] = mib
            mibs.add(mib)
            require(count > 0 and sample_count in (0, count), "inconsistent benchmark sample counts")
            sample_count = count
        elif match := re.fullmatch(
            r"encode prevalidated on both sides: (ASCII|multilingual), (\d+) wire bytes", line
        ):
            case = match.group(1), int(match[2])
        elif re.match(r"^\s*\d+\s+\d+\s+(thread|elapsed)\s", line):
            fields = line.split()
            n = int(fields[0])
            clock = fields[2]
            require(case is not None and (case[0], n) in cases and len(fields) == 11, "unexpected timing result")
            label, wire = case
            require(wire == 40 + n + max(1, (n.bit_length() + 6) // 7), "unexpected frame size")
            iterations = int(fields[1])
            require(process in workloads and iterations == workloads[process] * 1024**2 // max(n, 1),
                    "iteration count differs from the advertised byte workload")
            # Each timed frame contributes one unsigned checksum byte. Both
            # clocks and fresh processes observe the same rotating corpus.
            checksum = int(fields[-1])
            require(0 <= checksum <= 255 * iterations and
                    checksum == checksums.setdefault((label, n), checksum),
                    "inconsistent timed output checksum")
            mk, rust = map(float, fields[3:5])
            positive, total = map(int, fields[8].split("/"))
            require(
                mk > 0 and rust > 0 and math.isfinite(mk) and math.isfinite(rust)
                and 0 <= positive <= total == sample_count,
                f"prevalidated {label} {n} {clock}: Makoto {mk} ns, Rust {rust} ns",
            )
            key = process, label, n, clock
            require(key not in observed, "duplicate process measurement")
            observed[key] = mk < rust
            if mk >= rust:
                slower.append({"process": process, "text": label, "bytes": n, "clock": clock,
                               "makoto_ns_per_frame": mk, "rust_ns_per_frame": rust})
            wins[clock] += positive
            ratios.setdefault((label, n, clock), []).append(rust / mk)
    require(
        not headers or headers == [(i, processes) for i in range(1, processes + 1)],
        "missing or inconsistent process headers",
    )
    require(len(mibs) == 1 and min(mibs) > 0, "inconsistent or empty sample workloads")
    expected = {
        (p, t, n, c)
        for p in range(1, processes + 1)
        for t, n in cases
        for c in ("thread", "elapsed")
    }
    require(expected == observed.keys() and sample_count > 0, "incomplete size, clock, or process sweep")
    by_case = {clock: [median(xs) for (_, _, c), xs in ratios.items() if c == clock]
               for clock in ("thread", "elapsed")}
    if require_all_faster:
        require(not slower, f"Makoto did not win every prevalidated process median: {slower}")
    both = sum(observed[p, t, n, "thread"] and observed[p, t, n, "elapsed"]
               for p in range(1, processes + 1) for t, n in cases)
    return {
        "image_sha256": digest,
        "log_sha256": hashlib.sha256(content).hexdigest(),
        "processes": processes,
        "sweep": sweep,
        "cases": len(cases),
        "mib_per_sample": min(mibs),
        "samples_per_case": sample_count,
        "case_process_medians_faster_on_both_clocks": both,
        "case_process_medians_faster_by_clock": {
            clock: sum(won for key, won in observed.items() if key[3] == clock)
            for clock in ("thread", "elapsed")
        },
        "medians_tied_or_faster_in_rust": slower,
        "paired_samples_per_clock": sample_count * len(expected) // 2,
        "paired_wins": wins,
        "cases_faster_by_median_process_speedup": {
            clock: sum(speedup > 1 for speedup in values) for clock, values in by_case.items()
        },
        "cpu_speedup_range": [min(by_case["thread"]), max(by_case["thread"])],
        "elapsed_speedup_range": [min(by_case["elapsed"]), max(by_case["elapsed"])],
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("image", type=Path)
    p.add_argument("log", type=Path)
    p.add_argument("--sweep", choices=("standard", "short"), default="standard")
    p.add_argument("--record-all", action="store_true", help="record every measured outcome, including ties and losses")
    a = p.parse_args()
    print(json.dumps(check(a.image, a.log, a.sweep, require_all_faster=not a.record_all), indent=2))
