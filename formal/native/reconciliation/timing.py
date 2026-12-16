"""Check the internal consistency of an archived reconciliation benchmark.

The surrounding qualification pins the driver sources and checks the build.
This reader never runs the measured program. It can detect an inconsistent
transcript but cannot authenticate the machine or its clock.
"""

import argparse
import hashlib
import json
from functools import lru_cache
from pathlib import Path
from statistics import median


ROWS = 1_000_000
CHUNK = 65_535
ORDERS = ("MCR", "CRM", "RMC", "MRC", "RCM", "CMR")
ARMS = ("Makoto", "Rust columns", "Rust receipts")
HEADER = "trial,order,receipts,makoto_ns,rust_columns_ns,rust_receipts_ns"
CPU_HEADER = ",makoto_cpu_ns,rust_columns_cpu_ns,rust_receipts_cpu_ns"
# Exact ten-line output of check(600, 200_000) in the pinned driver.
# This includes every boundary count and 17,867,493 checks with zero mismatches.
SELF_CHECK = "d00755966600da97607167c42ab2f991fc0032acaf1ac1c2e61c88d20ce2fa7a"


@lru_cache(maxsize=1)
def totals():
    """Generate the seven sums directly from the fixture's xorshift64* stream."""
    state = 0x0123456789ABCDEF
    mask = (1 << 64) - 1

    def draw():
        nonlocal state
        state ^= state >> 12
        state ^= (state << 25) & mask
        state ^= state >> 27
        return (state * 0x2545F4914F6CDD1D) & mask

    maintenance = scheduled = collected = payments = qualifying = fees = 0
    for _ in range(ROWS):
        if draw() % 5 == 0:
            maintenance += 1
            amount = (100, 200, 300, 500, 1000)[draw() % 5]
            scheduled += amount
            collected += draw() % amount if draw() % 10 == 0 else amount
        else:
            payments += 1
            count = 1 + draw() % 3
            qualifying += count
            fees += 0 if draw() % 3 == 0 else count * 10
    return maintenance, scheduled, collected, scheduled - collected, payments, qualifying, fees


def trials(raw, samples, cpu):
    lines = raw.decode("ascii").split("\n")
    if len(lines) != samples + 2 or lines[-1] != "":
        raise ValueError("trials.csv sample count or final newline")
    if lines[0] != HEADER + (CPU_HEADER if cpu else ""):
        raise ValueError("trials.csv clock columns")
    wall_times, cpu_times = [], []
    for i, line in enumerate(lines[1:-1]):
        fields = line.split(",")
        if fields[:3] != [str(i + 1), ORDERS[i % len(ORDERS)], str(ROWS)]:
            raise ValueError(f"trial {i + 1} number, execution order or receipt count")
        if len(fields) != (9 if cpu else 6):
            raise ValueError(f"trial {i + 1} column count")
        # The driver stores durations as f64. Require exact positive integer
        # nanoseconds so that parsing cannot silently change a time or tie.
        times = []
        for value in fields[3:]:
            if (not value.isdecimal() or value.startswith("0") or
                    len(value) > 16 or int(value) >= 1 << 53):
                raise ValueError(f"trial {i + 1} invalid nanoseconds")
            times.append(float(value))
        wall_times.append(times[:3])
        if cpu:
            cpu_times.append(times[3:])
    return wall_times, cpu_times


def summarize(clock, times, lines):
    """Reproduce the driver's binary64 comparisons before rounding for display."""
    durations = list(zip(*times))
    results = {}
    for arm, values in zip(ARMS, durations):
        per_receipt = median(values) / ROWS
        lines.append(f"{arm}: median {per_receipt:.3f} {clock} ns/receipt")
        key = arm.lower().replace(" ", "_")
        results[key] = {
            "median_ns_per_receipt": per_receipt,
            "min_ns_per_receipt": min(values) / ROWS,
            "max_ns_per_receipt": max(values) / ROWS,
        }
    size = len(ORDERS)
    for arm, baseline in zip(ARMS[1:], durations[1:]):
        ratios = [rust / makoto for rust, makoto in zip(baseline, durations[0])]
        speedup = median(ratios)
        wins = sum(r > 1.0 for r in ratios)
        cycles_won = sum(median(ratios[i:i + size]) > 1.0
                         for i in range(0, len(times), size))
        lines.append(f"Makoto vs {arm}: median paired speedup {speedup:.6f}x, "
                     f"faster {wins}/{len(times)}")
        lines.append(f"  median above 1.0 in {cycles_won}/{len(times) // size} balanced cycles")
        results[arm.lower().replace(" ", "_")].update(
            median_paired_speedup=speedup, wins=wins, cycles_won=cycles_won)
    return results


def check(path: Path, manifest: dict) -> dict:
    def read(name):
        file = path / name
        if not file.is_file() or file.is_symlink():
            raise ValueError(f"missing or indirect {name}")
        data = file.read_bytes()
        files = manifest.get("files")
        if not isinstance(files, dict) or files.get(name) != hashlib.sha256(data).hexdigest():
            raise ValueError(f"{name} digest differs from manifest")
        return data

    if not isinstance(manifest, dict) or type(manifest.get("format")) is not int or manifest["format"] != 1:
        raise ValueError("expected reconciliation archive format 1")
    samples = manifest.get("samples")
    cpu = manifest.get("thread_cpu")
    if type(samples) is not int or samples <= 0 or samples % len(ORDERS):
        raise ValueError("samples must count complete cycles of six")
    if type(cpu) is not bool:
        raise ValueError("thread_cpu must be a boolean")
    wall, thread = trials(read("trials.csv"), samples, cpu)
    log = read("measurement.log").splitlines(keepends=True)
    if hashlib.sha256(b"".join(log[:10])).hexdigest() != SELF_CHECK:
        raise ValueError("measurement.log self-check transcript")
    expected = [
        f"{samples} samples x {ROWS} receipts, {CHUNK} rows per full chunk",
        f"all seven totals agree: {totals()}",
    ]
    result = {
        "samples": samples, "receipts": ROWS, "chunk": CHUNK,
        "cycles": samples // len(ORDERS), "totals": totals(), "checks": 17_867_493,
        "wall": summarize("wall", wall, expected),
    }
    if cpu:
        expected.append("Thread CPU time (diagnostic only)")
        result["thread_cpu"] = summarize("thread CPU", thread, expected)
    if len(log) != 10 + len(expected):
        raise ValueError("measurement.log line count")
    for line, text in enumerate(expected, 11):
        if log[line - 1] != (text + "\n").encode("ascii"):
            raise ValueError(f"measurement.log line {line} expected {text!r}")
    # Only the wall-clock comparison against Rust columns controls the exit.
    columns = result["wall"]["rust_columns"]
    faster = columns["median_paired_speedup"] > 1.0 and columns["wins"] > samples // 2
    if type(manifest.get("exit")) is not int or manifest["exit"] != (0 if faster else 2):
        raise ValueError("manifest exit disagrees with the Rust columns wall comparison")
    result["faster"] = faster
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    archive = parser.parse_args().archive
    index = json.loads((archive / "manifest.json").read_bytes())
    print(json.dumps(check(archive, index), sort_keys=True))
