"""Pair previous and current Makoto searches on each selected COCO case."""

import argparse
import csv
import hashlib
import importlib.util
import itertools
import random
import subprocess
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import benchmark

# These come from COCO's bbob suite, which has the same 24 functions.
SMALL = 3, 5, 10


def build(root, version, source, legacy=False):
    """Mirror the source layout so both versions compile the unmodified bridge."""
    tree = root / version
    bridge = tree / "examples/learn-minimize/scaling/bridge.rs"
    bridge.parent.mkdir(parents=True)
    folder = benchmark.HERE / "recovery" if legacy else benchmark.HERE
    bridge.write_bytes((folder / "bridge.rs").read_bytes())
    for name in benchmark.sources(source):
        data = (source / name).read_bytes()
        dest = tree / "crates/makoto-learn/src" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        print(version, name, "SHA-256", hashlib.sha256(data).hexdigest(), flush=True)
    path = tree / "learn.so"
    subprocess.run(["rustc", "--edition=2021", "--crate-type=cdylib", "-O",
                    str(bridge), "-o", str(path)], check=True)
    return path


class InstanceSuites:
    """Serve one instance selection across COCO's 1,000-instance limit."""

    def __init__(self, instances, options, name="bbob-largescale"):
        self.by_instance = {}
        ids = sorted(set(instances))
        # COCO also rejects a range of exactly 1,000 in a single suite.
        for group in itertools.batched(ids, 500):
            if len(group) > 1 and group[-1] - group[0] + 1 == len(group):
                selection = f"{group[0]}-{group[-1]}"
            else:
                selection = ",".join(map(str, group))
            # Long comma-separated lists can abort the COCO process even
            # below its instance count limit. Keep compact ranges intact.
            if len(selection) > 160 and len(group) > 1:
                half = len(group) // 2
                for part in (group[:half], group[half:]):
                    self.by_instance.update(InstanceSuites(part, options, name).by_instance)
            else:
                suite = benchmark.cocoex.Suite(name, f"instances:{selection}", options)
                self.by_instance.update(dict.fromkeys(group, suite))

    def get_problem_by_function_dimension_instance(self, f, d, instance):
        suite = self.by_instance[instance]
        return suite.get_problem_by_function_dimension_instance(f, d, instance)


def initialize(paths, instances, previous_runtime=False, dimensions=(), functions=()):
    global libraries
    libraries = {}
    for version, path in paths.items():
        runner = benchmark
        if previous_runtime and version == "previous":
            # Compare the complete prior timing path, including its own
            # callback, grid rounding and library loader.
            file = benchmark.HERE / "retraced/benchmark.py"
            spec = importlib.util.spec_from_file_location("previous_benchmark", file)
            runner = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(runner)
        runner.SOLVERS = ("Makoto",)
        runner.initialize(path)
        libraries[version] = runner, runner.library
    small = bool(dimensions) and max(dimensions) < benchmark.DIMS[0]
    if small or max(instances) > 15:
        # COCO enumerates the suite at construction. Avoid initializing
        # thousands of unrelated problems in long single-function studies.
        options = ""
        if dimensions and functions:
            dims = ",".join(map(str, sorted(set(dimensions))))
            funcs = ",".join(map(str, sorted(set(functions))))
            options = f"dimensions: {dims} function_indices: {funcs}"
        suite = InstanceSuites(instances, options, "bbob" if small else "bbob-largescale")
        for runner, _ in libraries.values():
            runner.suite = suite


def run_pair(case):
    d, f, instance, repeats, scaled, budget = case
    order = list(libraries)
    random.Random(d * 100000 + f * 100 + instance).shuffle(order)
    rows = []
    for repeat in range(1, repeats + 1):
        traces = {}
        for version in order:
            runner, library = libraries[version]
            runner.library = library
            # Reuse the main runner's Trial, solve, timing and call-count checks.
            traces[version] = []
            row, = runner.run_case(d, f, instance, scaled, budget, traces[version])
            rows.append(dict(row, version=version, repeat=repeat))
        # Compare every best-so-far cost outside the measured interval.
        before, after = (list(itertools.accumulate(traces[v], min)) for v in ("previous", "current"))
        better = sum(y < x for x, y in zip(before, after, strict=True))
        worse = sum(y > x for x, y in zip(before, after, strict=True))
        for r in rows[-2:]:
            r.update(better_prefixes=better, worse_prefixes=worse)
        order.reverse()
    if len({(row["f0"], row["fopt"]) for row in rows}) != 1:
        raise RuntimeError(f"unmatched objective for {case}")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--previous", required=True, type=Path,
                        help="Directory containing minimize.rs and its minimize modules")
    parser.add_argument("--out", required=True, type=Path)
    runtime = parser.add_mutually_exclusive_group()
    runtime.add_argument("--previous-runtime", action="store_true",
                         help="Use the prior Python recorder and loader with the previous solver")
    runtime.add_argument("--legacy-previous", action="store_true",
                         help="Use the archived callback adapter for the previous solver")
    cap = parser.add_mutually_exclusive_group()
    cap.add_argument("--scaled", action="store_true", help="Use 3.2 calls per dimension")
    cap.add_argument("--budget", type=int, default=1024, help="Fixed call cap per case")
    parser.add_argument("--instances", type=int, nargs="+",
                        default=range(11, 16))
    parser.add_argument("--dimensions", type=int, nargs="+", choices=(*SMALL, *benchmark.DIMS),
                        default=benchmark.DIMS)
    parser.add_argument("--functions", type=int, nargs="+", choices=range(1, 25),
                        default=range(1, 25))
    parser.add_argument("--repeats", type=int, default=1)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if min(args.instances) < 1 or args.budget < 1:
        parser.error("instances and budget must be positive")
    if min(args.repeats, args.workers) < 1:
        parser.error("--repeats and --workers must be positive")
    if min(args.dimensions) < benchmark.DIMS[0] <= max(args.dimensions):
        parser.error("run dimensions below 20 separately")
    cases = sorted(set(itertools.product(args.dimensions, args.functions,
                                         args.instances, [args.repeats], [args.scaled], [args.budget])),
                   reverse=True)
    with tempfile.TemporaryDirectory() as tmp:
        paths = {
            "previous": build(Path(tmp), "previous", args.previous, legacy=args.legacy_previous),
            "current": build(Path(tmp), "current", benchmark.SOURCE.parent),
        }
        with args.out.open("x", newline="") as output, ProcessPoolExecutor(
            args.workers, initializer=initialize,
            initargs=(paths, args.instances, args.previous_runtime, args.dimensions, args.functions)
        ) as pool:
            for i, rows in enumerate(pool.map(run_pair, cases), 1):
                if i == 1:
                    writer = csv.DictWriter(output, fieldnames=list(rows[0]), lineterminator="\n")
                    writer.writeheader()
                writer.writerows(rows)
                output.flush()
                if i % 10 == 0 or i == len(cases):
                    print(f"{i}/{len(cases)} cases", flush=True)


if __name__ == "__main__":
    main()
