#!/usr/bin/env python3
"""Check the interval restrictions and compare selected singleton executions."""
import argparse
from operator import add, mul, sub
from pathlib import Path

if __package__:
    from . import reservation_replay as replay
else:
    import reservation_replay as replay

r = replay.machine
require = r.require


def reject(diagnostic, fn, *args):
    try:
        fn(*args)
    except ValueError as exc:
        require(str(exc) == diagnostic, "different rejection " + str(exc))
        return
    raise ValueError("accepted " + diagnostic)


def arithmetic():
    # Exercise both directions of each affine difference, including
    # opposite signs with a zero *between* two nonzero endpoints.
    checked = rejected = 0
    for start in range(-4, 5):
        for stop in range(-4, 5):
            for code in (0, 1, 2, 3, 8, 9):
                flags = start, stop
                results = set()
                for d in range(min(flags), max(flags)+1):
                    results.add({0: d == 0, 1: d != 0, 2: d >= 0,
                                 3: d < 0, 8: d > 0, 9: d <= 0}[code])
                if len(results) == 1:
                    require(r.condition(flags, code) in results, "wrong comparison")
                    checked += 1
                else:
                    reject("ambiguous equality" if code in (0, 1) else "nonuniform comparison",
                           r.condition, flags, code)
                    rejected += 1

    w = r.Word(1, r.MAX)
    reject("nonconstant operand", w.fixed)
    reject("read clobbered register", r.known, None)
    reject("nonlinear product", r.arithmetic, mul, w, r.Word(r.MAX, 1))
    reject("nonuniform wrap", r.arithmetic, add, w, r.const(1))
    reject("nonuniform wrap", r.arithmetic, sub, r.const(7), w)
    reject("nonuniform wrap", r.arithmetic, mul, r.const(8), w)
    require(r.arithmetic(add, r.Word(r.MAX, r.MAX-1), r.const(2)) == (r.Word(1, 0), 1),
            "uniform carry")
    require(r.arithmetic(sub, r.const(0), w) == (r.Word(r.MAX, 1), -1), "uniform borrow")
    require(r.arithmetic(mul, r.const(8), r.Word(65535, 1)) == (r.Word(524280, 8), 0),
            "decreasing product")
    return checked, rejected


def singletons(image):
    reject("split length at capacity boundaries", r.simulate, image, 0, 1, None)
    reject("split length at capacity boundaries", r.simulate, image, 65534, 65535, None)
    reject("failure lane", r.simulate, image, 0, 0, 0)
    reject("failure lane", r.simulate, image, 1, 1, 8)
    reject("length bounds", r.simulate, image, 1, 1 << 64, None)
    samples = (0, 1, 2, 3, 7, 32767, 65533, 65534, 65535, 65536, 1000000,
               (1 << 63)-1, 1 << 63, (1 << 64)-2, (1 << 64)-1)
    count = 0
    for lo, hi in replay.RANGES:
        for k in ([*range(8), None] if lo else [None]):
            interval = r.simulate(image, lo, hi, k)
            left, right = interval.pop("bytes")
            for n in samples:
                if not lo <= n <= hi:
                    continue
                single = r.simulate(image, n, n, k)
                sizes = single.pop("bytes")
                require(single == interval, "different concrete control flow")
                require(sizes[0] == sizes[1] and
                        (sizes[0]-left)*max(1, hi-lo) == (right-left)*(n-lo),
                        "different concrete allocation size")
                count += 1
    require(count == 127, "singleton case count")
    return count


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--observed", type=Path, required=True)
    args = p.parse_args()
    print("Uniform and rejected comparisons", *arithmetic())
    print("Concrete paths", singletons(replay.source.load(args.observed / "project")))
