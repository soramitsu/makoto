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


def check(image, log):
    content = log.read_bytes()
    lines = content.decode().splitlines()
    digest = hashlib.sha256(image.read_bytes()).hexdigest()
    hashes = [line.split()[-1] for line in lines if line.startswith("Benchmark executable SHA-256 ")]
    require(hashes == [digest], "benchmark log does not name the presented binary")
    processes = 1
    process = 1
    headers = []
    mibs = set()
    case = None
    sample_count = 0
    observed = {}
    ratios = {}
    wins = {"thread": 0, "elapsed": 0}
    for line in lines:
        if match := re.fullmatch(r"Benchmark process (\d+) of (\d+)", line):
            process, processes = map(int, match.groups())
            headers.append((process, processes))
            case = None
        elif match := re.match(r"(\d+) alternating samples, (\d+) MiB", line):
            count = int(match[1])
            mibs.add(int(match[2]))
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
            require(case is not None and n in SIZES and len(fields) == 11, "unexpected timing result")
            label, wire = case
            require(wire == 40 + n + max(1, (n.bit_length() + 6) // 7), "unexpected frame size")
            mk, rust = map(float, fields[3:5])
            positive, total = map(int, fields[8].split("/"))
            require(
                0 < mk < rust and math.isfinite(rust) and 0 <= positive <= total == sample_count,
                f"prevalidated {label} {n} {clock}: Makoto {mk} ns, Rust {rust} ns",
            )
            key = process, label, n, clock
            require(key not in observed, "duplicate process measurement")
            observed[key] = True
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
        for t in ("ASCII", "multilingual")
        for n in SIZES
        for c in ("thread", "elapsed")
    }
    require(expected == observed.keys() and sample_count > 0, "incomplete size, clock, or process sweep")
    per_case = [median(xs) for (_, _, clock), xs in ratios.items() if clock == "thread"]
    return {
        "image_sha256": digest,
        "log_sha256": hashlib.sha256(content).hexdigest(),
        "processes": processes,
        "cases": 2 * len(SIZES),
        "mib_per_sample": min(mibs),
        "samples_per_case": sample_count,
        "case_process_medians_faster_on_both_clocks": len(expected) // 2,
        "paired_samples_per_clock": sample_count * len(expected) // 2,
        "paired_wins": wins,
        "cpu_speedup_range": [min(per_case), max(per_case)],
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("image", type=Path)
    p.add_argument("log", type=Path)
    a = p.parse_args()
    print(json.dumps(check(a.image, a.log), indent=2))
