"""Fit two node and two edge channels. Check native outputs against a separate oracle."""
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


class Bytes(c.Structure):
    _fields_ = [("data", c.POINTER(U8)), ("len", c.c_uint64)]


class Indices(c.Structure):
    _fields_ = [("data", c.POINTER(U32)), ("len", c.c_uint64)]


class Graph(c.Structure):
    _fields_ = [("base", Bytes), ("extra", Bytes), ("src", Indices), ("dst", Indices),
                ("gain", Bytes), ("loss", Bytes), ("root", U32)]


def case(base, extra, src, dst, gain, loss, root):
    def column(values):
        return Bytes((U8 * len(values))(*values), len(values))

    def indices(values):
        return Indices((U32 * len(values))(*values), len(values))

    return Graph(column(base), column(extra), indices(src), indices(dst),
                 column(gain), column(loss), root)


def functions(makotoc, package, prefix="makoto_8features_8features"):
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
    cases = [case([], [], [], [], [], [], 0),
             case([5], [4], [0], [0], [7], [1], 1),
             case([5], [4], [0], [1], [7], [1], 0),
             case([5], [4], [1], [0], [7], [1], 0),
             case([5] * 4097, [4] * 4097, [0], [0], [7], [1], 0),
             case([5], [4], [0] * 4097, [0] * 4097, [7] * 4097, [1] * 4097, 0)]
    for i in range(6):
        cols = [[5], [4], [0], [0], [7], [1]]
        cols[i] = []
        cases.append(case(*cols, 0))
    for fn in pair:
        result = (U8 * len(cases))(*[1] * len(cases))
        fn((Graph * len(cases))(*cases), len(cases), result, len(cases))
        if any(result):
            raise ValueError("expected zero for every malformed input")
    return len(cases)


def oracle(base, extra, src, dst, gain, loss, root, rounds=2):
    def clip(value):
        return min(255, max(0, value))

    state = [clip(a + 2 * b) for a, b in zip(base, extra)]
    for _ in range(rounds):
        sums = [0] * len(state)
        for u, v, g, l in zip(src, dst, gain, loss):
            sums[v] += clip(state[u] + 2 * g - l)
        state = list(map(clip, sums))
    return state[root]


SHAPES = [(8, 12, 2), (8, 16, 2), (8, 17, 2), (64, 128, 6), (65, 128, 6), (256, 512, 32),
          (1024, 1024, 0), (4096, 4096, 32)]


def workload(pair, trials, n, m, fan_in):
    rng = Random(813 + n + m + fan_in)
    graphs, labels = [], []
    for j in range(32):
        root = rng.randrange(n)
        src = [rng.randrange(n) for _ in range(m)]
        dst = [root] * fan_in + rng.choices([i for i in range(n) if i != root], k=m - fan_in)
        rng.shuffle(dst)
        # Cover both clipping and scores far from saturation on dense graphs.
        scale = (2, 9, 43, 256)[j % 4]
        base = [rng.randrange(scale) for _ in range(n)]
        extra = [rng.randrange(scale) for _ in range(n)]
        gain = [rng.randrange(scale) for _ in range(m)]
        loss = [rng.randrange(min(256, scale * 4)) for _ in range(m)]
        graphs.append(case(base, extra, src, dst, gain, loss, root))
        labels.append(oracle(base, extra, src, dst, gain, loss, root))
    if fan_in and len(set(labels)) < 3:
        raise ValueError("need varied expected outputs")
    cases = (Graph * len(graphs))(*graphs)
    repeats = max(1, 32768 // (m * (fan_in + 1)))
    expected = (U8 * (len(labels) * repeats))(*(labels * repeats))
    result = timed(f"{n} nodes, {m} edges, {fan_in} in", len(expected), pair,
                   (cases, len(cases)), [expected, expected], trials)
    return dict(result, nodes=n, edges=m, root_in_degree=fan_in, graphs=len(graphs))


def small_graph_profile(args, directory):
    # Each root has a single sender and competing messages one hop earlier.
    # The selection batch and the timed holdout use distinct random streams.
    rng = Random(8201)
    rows = []
    for _ in range(64):
        root = rng.randrange(8)
        others = [i for i in range(8) if i != root]
        edges = [[rng.choice(others), root]]
        edges.extend([rng.randrange(8), rng.choice(others)] for _ in range(11))
        rng.shuffle(edges)
        rows.append(dict(nodes=[[rng.randrange(45), rng.randrange(22)] for _ in range(8)],
                         edges=edges, root=root,
                         edge_features=[[rng.randrange(20), rng.randrange(40)] for _ in edges]))
    directory.mkdir()
    samples, out = directory / "graphs.json", directory / "fit"
    samples.write_text(json.dumps(rows))
    fit, elapsed = learn(args.kamotsu, HERE, out, "features::signal", "features::preview",
                         "--inputs", samples, "--architecture", "gnn", "--hops", "2",
                         "--max-error", "0", "--selection", "native")
    variants = helpers["check_selection"](fit, "features::signal", "gnn", 0)
    pair = functions(args.makotoc, out)
    return dict(learn_command_ns=elapsed, fit=fit, optimization_comparison=variants,
                workload=workload(pair, args.trials, 8, 12, 1))


def fit_graph(args, source, out, module, hops, count, examples, predictions):
    item, target = f"{module}::signal", f"{module}::preview"
    flags = ["--inputs", source / "graphs.json", "--architecture", "gnn",
             "--max-error", "0", "--selection", "native"]
    failed = out.parent / "too-shallow"
    attempt = subprocess.run(
        [args.kamotsu, "--package", source, "learn", "--item", item, "--as", target,
         *flags, "--hops", str(hops - 1), "--out", failed],
        capture_output=True, text=True,
    )
    if attempt.returncode != 1 or "K0603" not in attempt.stdout + attempt.stderr or failed.exists():
        raise ValueError(f"expected the {hops - 1}-hop fit to fail the zero-error budget")
    fit, elapsed = learn(args.kamotsu, source, out, item, target, *flags, "--hops", str(hops))
    variants = helpers["check_selection"](fit, item, "gnn", 0)
    model = fit["model"]
    if (model["hops"] != hops or model["node_weights"] != [1, 2]
            or model["edge_weights"] != [2, -1] or fit["validation"]["exact"] != count):
        raise ValueError(f"expected a {hops}-hop fit using all four features")
    # A contract may admit several outputs. Check that the preview
    # actually returned each stated answer and the native run agreed.
    lines = subprocess.check_output([args.kamotsu, "--message-format", "json",
                                     "--package", out, "test", "--native"], text=True)
    cases = [r for r in map(json.loads, lines.splitlines()) if r["kind"] == "example"]
    actual = {r["name"] for r in cases if r.get("stated_outcome_matches") is True}
    native = {r["name"] for r in cases if r["mode"] == "native" and r["passed"] and not r["skipped"]}
    if len(actual & native) != predictions or len(native) != examples:
        raise ValueError("a native example or a stated prediction differed")
    print(f"All {examples} native examples passed, including {predictions - 1} unseen preview outputs.")
    return fit, elapsed, variants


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
        fit, elapsed, variants = fit_graph(args, HERE, out, "features", 2, 32, 8, 6)
        pair = functions(args.makotoc, out)
        invalid = fallback_checks(pair)
        workloads = [workload(pair, args.trials, *shape) for shape in SHAPES]
        small = small_graph_profile(args, Path(temp) / "small")
        if args.report:
            report = dict(host=platform.platform(), learn_command_ns=elapsed, fit=fit,
                          optimization_comparison=variants, fallback_checks=invalid,
                          workloads=workloads, small_graph_profile=small)
            args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
