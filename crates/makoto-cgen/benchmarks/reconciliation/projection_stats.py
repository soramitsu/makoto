#!/usr/bin/env python3
"""Replay the fixed retail projection experiment from canonical CSV bytes.

Each block contributes four elapsed times. Ratios divide the baseline
by the candidate inside each block, so a value above one favors the
candidate. All blocks count. Sequence medians expose order effects.

The pooled sign interval assumes independent ratios with a common median.
The cycle interval allows dependence inside a complete four-block rotation.
It assumes independent, stationary rotations. Both are two-sided, at least
95% for one comparison under those assumptions. Neither covers multiple
searches or addresses serial drift between cycles. The CSV digest must be
checked against trusted evidence separately to authenticate the clocks.
"""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import prod, sqrt
from pathlib import Path
from statistics import median

if __package__:
    from .paired_stats import central_rank
else:
    from paired_stats import central_rank


HEADER = "pair,case,order,arm,ns,rows,m,scheduled,collected,waived,p,qualifying,fees"
ARMS = ("old-makoto", "old-rust", "stream-makoto", "stream-rust")
# The Makoto driver keeps the schedule and compares its own reference.
NATIVE = tuple(arm.replace("rust", "reference") for arm in ARMS)
# Every arm occupies each position once. Each distinct directed adjacency
# occurs exactly once within the four scheduled blocks.
ORDERS = ((0, 1, 3, 2), (1, 2, 0, 3), (2, 3, 1, 0), (3, 0, 2, 1))
COMPARISONS = {
    "stream_vs_old_makoto": ("old-makoto", "stream-makoto"),
    "stream_vs_old_rust": ("old-rust", "stream-rust"),
    "old_makoto_vs_rust": ("old-rust", "old-makoto"),
    "stream_makoto_vs_rust": ("stream-rust", "stream-makoto"),
}
# The independently regenerated delta-seeded probe for 0x0123456789abcdef.
ROWS = 1_000_000
SUMS = (199782, 83800600, 79651843, 4148757, 800218, 1599865, 10690050)
MAX_NS = 2**64 - 1


def _read(path, pairs):
    if type(pairs) is not int or not 8 <= pairs <= 120 or pairs % 4:
        raise ValueError("expected 8 through 120 blocks in complete rotations of four")
    # The longest canonical row, including the largest u64 clock, fits
    # in 128 bytes. Bound input before splitting it into individual cells.
    limit = len(HEADER) + 1 + 128 * pairs * 4
    with Path(path).open("rb") as source:
        raw = source.read(limit + 1)
    if len(raw) > limit:
        raise ValueError("oversized timing file")
    lines = raw.decode("ascii").split("\n")
    if lines[0] != HEADER or lines[-1] != "" or len(lines) != 4 * pairs + 2:
        raise ValueError("expected exact timing header, block count and final LF")
    suffix = list(map(str, (ROWS, *SUMS)))
    # The second scheduled arm names the control. Every row must agree.
    arms = NATIVE if ",old-reference," in lines[2] else ARMS
    clocks = {arm: [] for arm in arms}
    positions = {arm: [[] for _ in arms] for arm in arms}
    for index, line in enumerate(lines[1:-1]):
        pair, order = divmod(index, 4)
        arm = arms[ORDERS[pair % 4][order]]
        cells = line.split(",")
        if len(cells) != 13 or cells[:4] != [str(pair), "retail", str(order), arm]:
            raise ValueError(f"wrong timing schedule at block {pair}, position {order}")
        if cells[5:] != suffix:
            raise ValueError(f"incorrect retail output at block {pair}, arm {arm}")
        ns = cells[4]
        if not ns.isdecimal() or ns.startswith("0") or len(ns) > 20 or int(ns) > MAX_NS:
            raise ValueError(f"invalid elapsed nanoseconds at block {pair}, arm {arm}")
        clocks[arm].append(int(ns))
        positions[arm][order].append(int(ns))
    return sha256(raw).hexdigest(), clocks, positions


def _interval(observations):
    rank = central_rank(len(observations), 1)
    if rank is None:
        return None
    ordered = sorted(observations)
    return [float(ordered[rank]), float(ordered[-rank - 1])]


def _comparison(clocks, baseline, candidate):
    ratios = [Fraction(a, b) for a, b in zip(clocks[baseline], clocks[candidate], strict=True)]
    # Form exact rational products before rounding the fourth root. A
    # multiplicative effect common to a position cancels in each cycle.
    cycles = [sqrt(sqrt(prod(ratios[i:i + 4]))) for i in range(0, len(ratios), 4)]
    return {
        "baseline": baseline,
        "candidate": candidate,
        "median_ratio": float(median(ratios)),
        "wins": sum(r > 1 for r in ratios),
        "ties": ratios.count(1),
        "interval95": _interval(ratios),
        "by_sequence": [float(median(ratios[i::4])) for i in range(4)],
        "cycle_median_ratio": median(cycles),
        "cycle_interval95": _interval(cycles),
    }


def _comparisons(clocks):
    if "old-rust" in clocks:
        return {name: _comparison(clocks, *duo) for name, duo in COMPARISONS.items()}
    return {name.replace("rust", "reference"):
            _comparison(clocks, *(arm.replace("rust", "reference") for arm in duo))
            for name, duo in COMPARISONS.items()}


def analyze(path, pairs):
    """Validate the entire schedule and each answer before reporting timings."""
    digest, clocks, positions = _read(path, pairs)
    arms = {
        arm: {
            "median_ns": median(times),
            "min_ns": min(times),
            "max_ns": max(times),
            "by_position_ns": [median(slot) for slot in positions[arm]],
        }
        for arm, times in clocks.items()
    }
    return {
        "case": "retail", "rows": ROWS, "pairs": pairs, "sums": list(SUMS),
        "sha256": digest, "arms": arms,
        "comparisons": _comparisons(clocks),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path, required=True)
    parser.add_argument("--pairs", type=int, required=True)
    args = parser.parse_args()
    try:
        report = analyze(args.csv, args.pairs)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2, allow_nan=False, sort_keys=True))
