#!/usr/bin/env python3
"""Read two-arm slice and three-arm chain trials without executing the bundle.

Use alongside grouped_runs.py for the full provenance and accuracy checks.
Each estimate weights every position in the scheduled rotation equally.
The limits assume independent, stationary observations within each position.
They describe a single clock in one run, without correcting for searching
across different inputs, runs or implementations. Serial load can violate
the assumptions. No comparison gate uses these diagnostics.
"""
import argparse
from hashlib import file_digest, sha256
from itertools import groupby
import json
from math import exp, log
from pathlib import Path
from statistics import geometric_mean, median


MIXES = "retail balanced payment95 maintenance95 carry mismatch overflow".split()
SLICE = "MR RM RM MR".split()
CHAIN = "MCR CRM RMC MRC RCM CMR".split()
MIX_HEADER = "mix,trial,order,makoto_ns,rust_ns,makoto_cpu_ns,rust_cpu_ns"
CHAIN_HEADER = ("trial,order,receipts,makoto_ns,rust_columns_ns,rust_receipts_ns,"
                "makoto_cpu_ns,rust_columns_cpu_ns,rust_receipts_cpu_ns")
# The Makoto driver writes the same schedules. Its control arm is the
# independent reference, so the columns carry that name.
NATIVE_MIX, NATIVE_CHAIN = (h.replace("rust_", "reference_") for h in (MIX_HEADER, CHAIN_HEADER))
NATIVE_SEED = NATIVE_MIX.replace("mix,", "mix,seed,")


def central_rank(n, positions):
    """Zero-based lower endpoint for a simultaneous two-sided sign interval.

    For each slot, P(X <= rank) <= .05 / (2 * positions) for X ~ Bin(n, .5).
    A union bound covers all medians in this row even if different positions
    in one cycle are dependent. Very short traces have no finite interval.
    """
    term, total = 1, 0
    scale = 1 << n
    for i in range(n):
        total += term
        if 40 * positions * total > scale:
            return i - 1 if i else None
        term = term * (n - i) // (i + 1)


def estimate(ratios, orders):
    """Geometric mean of within-slot medians on a log speedup scale."""
    width = len(orders)
    slots = [sorted(ratios[i::width]) for i in range(width)]
    rank = central_rank(len(slots[0]), width)
    values = [exp(median(map(log, col))) for col in slots]
    rust = "C" if orders == CHAIN else "R"
    before = [o.index("M") < o.index(rust) for o in orders]
    return {
        "pooled": median(ratios),
        "balanced": geometric_mean(values),
        "interval95": None if rank is None else
            [geometric_mean(col[i] for col in slots) for i in (rank, -rank - 1)],
        "makoto_first": geometric_mean(v for v, b in zip(values, before) if b),
        "rust_first": geometric_mean(v for v, b in zip(values, before) if not b),
        "positions": values,
    }


def _clocks(rows, mix, samples):
    orders = CHAIN if mix == "chain" else SLICE
    # The archived chain recorded nanoseconds through f64. Match the exact-integer
    # range in the independent chain reader, including the receipts arm.
    limit = 1 << (53 if mix == "chain" else 64)
    if samples is not None and (type(samples) is not int or samples <= 0 or samples % len(orders)):
        raise ValueError(f"incomplete {mix} trial set")
    block = []
    for i, row in enumerate(rows):
        if samples is not None and i >= samples:
            raise ValueError(f"extra trials for {mix}")
        order, trial = orders[i % len(orders)], str(i + 1)
        prefix = [trial, order, "1000000"] if mix == "chain" else [mix, trial, order]
        if row[:3] != prefix or len(row) != 3 + 2 * len(order):
            raise ValueError(f"unexpected trial {mix} {trial}")
        if any(not s.isascii() or not s.isdecimal() or s.startswith("0")
               or len(s) > 20 or int(s) >= limit for s in row[3:]):
            raise ValueError(f"bad clock in {mix} at trial {trial}")
        # The third arm is the separate receipts port. Compare columns.
        clocks = list(map(int, row[3:]))
        mw, rw = clocks[:2]
        mc, rc = clocks[len(order):len(order) + 2]
        block.append((mw, rw, mc, rc))
    if not block or len(block) % len(orders) or (samples is not None and len(block) != samples):
        raise ValueError(f"incomplete {mix} trial set")
    return tuple(block)


def _stats(block, mix):
    orders = CHAIN if mix == "chain" else SLICE
    wall = [rw / mw for mw, rw, _, _ in block]
    cpu = [rc / mc for _, _, mc, rc in block]
    delayed = sum(mw > 2 * mc or rw > 2 * rc for mw, rw, mc, rc in block)
    return {"pairs": len(block), "over_twice_cpu": delayed, "orders": orders,
            "wall": estimate(wall, orders), "cpu": estimate(cpu, orders)}


def summarize(rows, mix, samples):
    return _stats(_clocks(rows, mix, samples), mix)


def trial_rows(source, *, digest=None):
    """Read the unquoted ASCII format written by the timing drivers."""
    # Even the six-clock rows fit in 160 bytes with twenty digits per
    # timestamp and trial number. Bound a line before splitting it.
    while line := source.readline(161):
        if len(line) > 160:
            raise ValueError("oversized trial row")
        if not line.endswith("\n") or line.endswith("\r\n"):
            raise ValueError("unexpected trial line ending")
        if digest is not None:
            # read_blocks opens ASCII with untranslated newlines. Hash the
            # same bytes whose values and rotation the reader consumes.
            digest.update(line.encode("ascii"))
        yield line[:-1].split(",")


def read_blocks(path, samples=None, *, seen=None, expected_sha256=None):
    """Read paired clocks, optionally checking for reuse across a study.

    Compare complete ordered blocks of both clocks for both competing arms.
    Individual times, ratios and even short sequences can recur legitimately.
    Distribution labels and the independent receipts arm are irrelevant to
    whether the measured pair was reused.
    """
    result = {}
    digest = sha256() if expected_sha256 is not None else None
    with path.open(encoding="ascii", newline="") as f:
        reader = trial_rows(f, digest=digest)
        header = next(reader, [])
        if ",".join(header) in (CHAIN_HEADER, NATIVE_CHAIN):
            result["chain"] = _clocks(reader, "chain", samples)
        elif ",".join(header) == NATIVE_SEED:
            for (mix, seed), rows in groupby(reader, key=lambda row: tuple(row[:2])):
                if mix not in MIXES or not seed.isdecimal() or f"{mix}/{seed}" in result:
                    raise ValueError("unexpected or repeated seed")
                block = _clocks([[row[0], *row[2:]] for row in rows], mix, samples)
                result[f"{mix}/{seed}"] = block
                samples = len(block)
            if not result:
                raise ValueError("missing seed trials")
        elif ",".join(header) in (MIX_HEADER, NATIVE_MIX):
            groups = groupby(reader, key=lambda row: row[0])
            for mix in MIXES:
                label, rows = next(groups, (None, ()))
                if label != mix:
                    raise ValueError(f"expected {mix} trials")
                result[mix] = _clocks(rows, mix, samples)
                samples = len(result[mix])
            if next(groups, None) is not None:
                raise ValueError("extra trials")
        else:
            raise ValueError("unexpected trial fields")
    if digest is not None and digest.hexdigest() != expected_sha256:
        raise ValueError("parsed trials differ from manifest")
    pending = set()
    for mix, block in result.items():
        if block in pending or (seen is not None and block in seen):
            raise ValueError(f"repeated timing block for {mix} in {path}")
        pending.add(block)
    if seen is not None:
        seen.update(pending)
    return result


def analyze(path, samples=None, *, seen=None):
    blocks = read_blocks(path, samples, seen=seen)
    return {mix: _stats(block, mix.partition("/")[0]) for mix, block in blocks.items()}


def archive(root, primary="grouped-run"):
    result, seen = {}, set()
    blocks = set()
    paths = {"original/primary": root / primary}
    for control in ("headroom", "local", "difference"):
        base = root / "comparisons" / control
        for run in ("first", "repeat"):
            paths[f"{control}/{run}/chain"] = base / "chain" / run
            paths[f"{control}/{run}/slices"] = base / run
    samples = None
    for key, folder in paths.items():
        manifest = json.loads((folder / "manifest.json").read_text())
        path = folder / "trials.csv"
        with path.open("rb") as f:
            digest = file_digest(f, "sha256").hexdigest()
        if digest != manifest["files"]["trials.csv"] or digest in seen:
            raise ValueError(f"changed or repeated trials in {key}")
        seen.add(digest)
        n = manifest["samples"]
        if type(n) is not int or n <= 0 or (samples is not None and n != samples):
            raise ValueError(f"unexpected sample count in {key}")
        samples = n
        data = analyze(path, n, seen=blocks)
        expected = MIXES if key.endswith("/slices") else ["chain"]
        if list(data) != expected:
            raise ValueError(f"wrong trial format in {key}")
        result[key] = data
    return result


def markdown(results, control="Rust columns"):
    lines = [
        "# Paired timing diagnostics",
        "",
        f"Speedups are {control} time divided by Makoto time. Above one favors Makoto.",
        "Each scheduled position contributes its median log speedup with equal weight.",
        "M and R first indicate which column implementation ran earlier in the pair.",
        "The last column counts pairs where either elapsed time exceeded twice its",
        "thread CPU time. All pairs are included.",
        "",
        "The 95% intervals use sign limits adjusted across positions for each clock",
        "and row. They assume independent, stable samples within each position.",
        "Serial load can violate this assumption. A dash indicates too few cycles.",
        "",
        "| Trial | Input | Elapsed [95%] | M first | R first | CPU [95%] | >2× CPU |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: |",
    ]

    def limits(stats):
        interval = stats["interval95"]
        bounds = "[{:.4f}, {:.4f}]".format(*interval) if interval else "—"
        return f"{stats['balanced']:.4f} {bounds}"

    for trial, data in results.items():
        for name, record in data.items():
            wall = record["wall"]
            lines.append(f"| {trial} | {name} | {limits(wall)} | {wall['makoto_first']:.4f} "
                         f"| {wall['rust_first']:.4f} | {limits(record['cpu'])} "
                         f"| {record['over_twice_cpu']}/{record['pairs']} |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path, help="root containing the primary and comparisons")
    mode.add_argument("--csv", type=Path, help="one trial file without manifest checks")
    parser.add_argument("--primary", default="grouped-run", help="primary directory under archive")
    parser.add_argument("--markdown", action="store_true")
    args = parser.parse_args()
    report = archive(args.archive, args.primary) if args.archive else {"csv": analyze(args.csv)}
    if args.markdown:
        native = args.csv and "reference_" in args.csv.read_text(encoding="ascii").partition("\n")[0]
        print(markdown(report, "independent reference" if native else "Rust columns"), end="")
    else:
        print(json.dumps(report, indent=2, allow_nan=False))
