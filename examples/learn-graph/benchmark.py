"""Fit two-hop message passing and check native throughput on unseen graphs."""
import argparse
import ctypes as c
import json
import platform
import subprocess
import sys
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
helpers = run_path(str(HERE.parent / "learn-shapes" / "benchmark.py"))
learn, timed = helpers["learn"], helpers["timed"]
U8, U32 = c.c_uint8, c.c_uint32


class Nodes(c.Structure):
    _fields_ = [("data", c.POINTER(U8)), ("len", c.c_uint64)]


class Indices(c.Structure):
    _fields_ = [("data", c.POINTER(U32)), ("len", c.c_uint64)]


class Graph(c.Structure):
    _fields_ = [("nodes", Nodes), ("src", Indices), ("dst", Indices), ("root", U32)]


def case(nodes, src, dst, root):
    # Retain the arrays through the pointer fields of the ctypes structure.
    return Graph(Nodes((U8 * len(nodes))(*nodes), len(nodes)),
                 Indices((U32 * len(src))(*src), len(src)),
                 Indices((U32 * len(dst))(*dst), len(dst)), root)


def functions(makotoc, package, prefix="makoto_5paths_5paths"):
    unit = subprocess.check_output([makotoc, "emit-c", "--release", "--library", package])
    darwin = sys.platform == "darwin"
    output = package.parent / ("graph.dylib" if darwin else "graph.so")
    subprocess.run(["clang", "-O3", "-std=c11", "-fPIC", "-dynamiclib" if darwin else "-shared",
                    f"-DBENCH_REFERENCE={prefix}_signal", f"-DBENCH_PREVIEW={prefix}_preview",
                    "-x", "c", "-", "-o", output],
                   input=unit + b"\n" + (HERE / "bench.c").read_bytes(), check=True)
    lib = c.CDLL(str(output))
    pair = [lib.reference, lib.learned]
    for fn in pair:
        fn.restype = None
        fn.argtypes = [c.POINTER(Graph), c.c_size_t, c.POINTER(U8), c.c_size_t]
    return pair


def fallback_checks(pair):
    cases = [case([], [], [], 0), case([255], [0], [], 0), case([255], [1], [0], 0),
             case([255], [0], [1], 0), case([255], [0], [0], 1),
             case([255] * 4097, [0], [0], 0), case([255], [0] * 4097, [0] * 4097, 0)]
    for fn in pair:
        results = (U8 * len(cases))(*[1] * len(cases))
        fn((Graph * len(cases))(*cases), len(cases), results, len(cases))
        if any(results):
            raise ValueError("expected zero on invalid or oversized graphs")


def workload(pair, trials, n, m, fan_in):
    rng = Random(79 + n + m + fan_in)
    graphs, labels = [], []
    for _ in range(32):
        root = rng.randrange(n)
        nodes = [rng.randrange(80) for _ in range(n)]
        src = [rng.randrange(n) for _ in range(m)]
        others = [v for v in range(n) if v != root]
        dst = [root] * fan_in + rng.choices(others, k=m - fan_in)
        rng.shuffle(dst)
        graphs.append(case(nodes, src, dst, root))
        # Independent two-hop oracle. Keep edge multiplicity on both passes.
        level = nodes.copy()
        for u, v in zip(src, dst):
            level[v] += nodes[u]
        labels.append(min(255, sum(max(0, level[u] - 32)
                                   for u, v in zip(src, dst) if v == root)))
    cases = (Graph * len(graphs))(*graphs)
    repeats = max(1, 32768 // (m * (fan_in + 1)))
    expected = (U8 * (len(labels) * repeats))(*(labels * repeats))
    result = timed(f"{n} nodes, {m} edges, {fan_in} in", len(expected), pair,
                   (cases, len(cases)), [expected, expected], trials)
    return dict(result, nodes=n, edges=m, root_in_degree=fan_in, graphs=len(graphs))


def compare_architectures(kamotsu, out):
    # The first two graphs have equal one-hop features, with answers 55 and 0.
    # The smallest possible worst-case integer error for that pair is 28.
    fit, _ = learn(kamotsu, HERE, out, "paths::signal", "paths::preview",
                   "--inputs", HERE / "graphs.json", "--architecture", "auto",
                   "--max-error", "28", "--hops", "2", "--selection", "native")
    helpers["check_selection"](fit, "paths::signal", "auto", 28)
    trials = {t["rank"]: t for t in fit["model"]["trials"] if t["rank"] is not None}
    verified = [trials[a["ranks"][0]] for a in fit["attempts"] if a["accepted"]]
    if not (any(t["family"] == "gnn" and t["score"]["max_error"] == 0 for t in verified)
            and any(t["family"] != "gnn" and t["score"]["max_error"] == 28 for t in verified)):
        raise ValueError("expected both an exact network and a verified one-hop approximation")
    return fit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--trials", type=int, default=16)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("--trials must be positive and even")
    with TemporaryDirectory() as temp:
        out = Path(temp) / "learned"
        flags = ["--inputs", HERE / "graphs.json", "--architecture", "gnn",
                 "--max-error", "0", "--selection", "native"]
        failed = Path(temp) / "one-hop"
        attempt = subprocess.run(
            [args.kamotsu, "--package", HERE, "learn", "--item", "paths::signal",
             "--as", "paths::preview", *flags, "--hops", "1", "--out", failed],
            capture_output=True, text=True,
        )
        if attempt.returncode != 1 or "K0603" not in attempt.stdout + attempt.stderr or failed.exists():
            raise ValueError("expected the one-hop fit to fail the zero-error budget")
        fit, elapsed = learn(args.kamotsu, HERE, out, "paths::signal", "paths::preview",
                             *flags, "--hops", "2")
        variants = helpers["check_selection"](fit, "paths::signal", "gnn", 0)
        if fit["model"]["hops"] != 2 or fit["validation"]["exact"] != 25:
            raise ValueError("expected a two-layer exact sample fit")
        subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
        pair = functions(args.makotoc, out)
        fallback_checks(pair)
        workloads = [workload(pair, args.trials, *shape) for shape in [
            (8, 12, 2), (16, 24, 6), (64, 128, 2), (65, 128, 32),
            (256, 512, 128), (1024, 1024, 0), (4096, 4096, 32),
        ]]
        comparison = compare_architectures(args.kamotsu, Path(temp) / "comparison")
        if args.report:
            report = dict(host=platform.platform(), learn_command_ns=elapsed, fit=fit,
                          architecture_comparison=comparison, optimization_comparison=variants,
                          workloads=workloads)
            args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
