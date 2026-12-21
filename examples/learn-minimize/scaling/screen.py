"""Compare early 640D Weierstrass proposals and fully replay changes. No timings."""

import argparse
import csv
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import benchmark
import numpy as np
import paired
from diagnose import Trace


def trial(instance, version, budget):
    runner, library = paired.libraries[version]
    runner.library = library
    problem = runner.suite.get_problem_by_function_dimension_instance(16, 640, instance)
    recorder = Trace(problem, budget)
    runner.solve("Makoto", recorder, 640, 64001600 + instance)
    if len(recorder.values) != budget:
        raise ValueError("unexpected early termination")
    return np.asarray(recorder.points), np.asarray(recorder.values), float(problem._best_value)


def screen(instance):
    # Keep the suite small even for a large interval of instance numbers.
    benchmark.suite = benchmark.cocoex.Suite("bbob-largescale", f"instances:{instance}", "")
    for budget in (269, 2048):
        x, a, fa = trial(instance, "previous", budget)
        y, b, fb = trial(instance, "current", budget)
        changed = np.flatnonzero(np.any(x != y, axis=1))
        if fa != fb or a[0] != b[0] or not np.isfinite([a, b]).all():
            raise ValueError(f"unmatched objectives on {instance}")
        if budget == 269:
            first = changed[0] + 1 if changed.size else None
            if first:
                if first not in (268, 269):
                    raise ValueError(f"unexpected first change on {instance}")
                saved = x, a, y, b
                continue
        elif not all(np.array_equal(u, v[:269]) for u, v in zip(saved, (x, a, y, b))):
            raise ValueError(f"proposal prefix changed on {instance}")
        old, new = map(np.minimum.accumulate, (a, b))
        result = dict(instance=instance, cap=budget, first_change=first,
                      better_prefixes=np.count_nonzero(new < old),
                      worse_prefixes=np.count_nonzero(new > old))
        for version, values in (("previous", old), ("current", new)):
            gaps = (values - fa) / (values[0] - fa)
            for target in benchmark.TARGETS:
                hit = np.flatnonzero(gaps <= (100 - target) / 100)
                result[f"{version}_n{target}"] = hit[0] + 1 if hit.size else None
            result[f"{version}_gap"] = gaps[-1]
        return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--previous", type=Path, required=True)
    parser.add_argument("--candidate", type=Path, default=benchmark.SOURCE.parent,
                        help="Candidate optimizer source, defaults to the working tree")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        paths = {v: paired.build(Path(tmp), v, src) for v, src in
                 (("previous", args.previous), ("current", args.candidate))}
        with args.out.open("x", newline="") as stream, ProcessPoolExecutor(
            args.workers, initializer=paired.initialize, initargs=(paths, [1])
        ) as workers:
            for i, row in enumerate(workers.map(screen, (385, 388, 400, 416, *range(486, 1001)))):
                if not i:
                    writer = csv.DictWriter(stream, fieldnames=row.keys(), lineterminator="\n")
                    writer.writeheader()
                writer.writerow(row)
                stream.flush()
                if row["first_change"] or i % 50 == 0:
                    print(row, flush=True)
