"""Fit a three-channel sequence, replay its proof and time native rollouts."""
import argparse
import ctypes as c
import json
import platform
import subprocess
import sys
from itertools import product
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
bridge = run_path(str(HERE.parent / "learn-length-graph" / "benchmark.py"))
helpers = run_path(str(HERE.parent / "learn-shapes" / "benchmark.py"))
U8, U32, Bytes, Indices = (bridge[k] for k in ["U8", "U32", "Bytes", "Indices"])


class Graph(c.Structure):
    _fields_ = [("x", Bytes), ("src", Indices), ("dst", Indices),
                ("bonus", Bytes), ("rows", c.c_uint64)]


def functions(makotoc, package):
    core = json.loads(subprocess.check_output([makotoc, "emit-core", package]))
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"])
           if f["name"]["module"] == "handoff"}
    unit = subprocess.check_output([makotoc, "emit-c", "--release", package])
    lib = package.parent / ("batch.dylib" if sys.platform == "darwin" else "batch.so")
    subprocess.run(["clang", *bridge["FLAGS"], f"-DTEACHER=mk_fn{ids['play']}",
                    f"-DPREVIEW=mk_fn{ids['preview']}", "-x", "c", "-", "-o", lib],
                   input=unit + b"\n" + (HERE / "bench.c").read_bytes(), check=True)
    loaded = c.CDLL(str(lib))
    pair = [loaded.reference, loaded.fitted]
    for fn in pair:
        fn.restype = c.c_int
        fn.argtypes = [c.POINTER(Graph), c.c_size_t, c.POINTER(U8), c.c_size_t]
        fn.errcheck = bridge["check_length"]
    return pair


def domain_cases(domain):
    for n in range(1, domain["max_nodes"] + 1):
        edges = list(product(range(n), range(n), domain["values"]))
        for values in product(domain["values"], repeat=n):
            for m in range(domain["max_edges"] + 1):
                for es in product(edges, repeat=m):
                    yield dict(nodes=[[v] for v in values], edges=[[i, j] for i, j, _ in es],
                               edge_features=[[v] for _, _, v in es])


def length(row):
    return min(255, sum(row["nodes"][i][0] + b for (i, _), (b,) in
                        zip(row["edges"], row["edge_features"], strict=True)))


def oracle(n):
    # Independent closed form. No previous-row state or learned coefficients.
    return bytes(v for k in range(n) for v in
                 ((0, n, min(255, n + k)) if k % 2 else (n, 0, k)))


def batch(rows):
    cases, outputs = [], []
    for row in rows:
        n = length(row)
        x = [v for v, in row["nodes"]]
        bonus = [v for v, in row["edge_features"]]
        src, dst = ([edge[i] for edge in row["edges"]] for i in range(2))
        base = bridge["case"](x, src, dst, n)
        features = Bytes((U8 * len(bonus))(*bonus), len(bonus))
        cases.append(Graph(base.x, base.src, base.dst, features, n))
        outputs.append(oracle(n))
    return (Graph * len(cases))(*cases), b"".join(outputs)


def single(x, bonus):
    return dict(nodes=[[x]], edges=[[0, 0]], edge_features=[[bonus]])


def measure(pair, name, cases, trials):
    inputs, expected = batch(cases)
    repeats = max(1, 1024 // len(inputs))
    answer = (U8 * (len(expected) * repeats)).from_buffer_copy(expected * repeats)
    result = bridge["harness"]["timed"](name, repeats * len(inputs), pair,
                                        (inputs, len(inputs)), [answer, answer], trials)
    return dict(result, graphs=len(inputs), output_rows=len(expected) // 3)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        cases = list(domain_cases(json.loads((HERE / "domain.json").read_text())))
        training = json.loads((HERE / "inputs.json").read_text())
        fit, elapsed = helpers["learn"](
            args.kamotsu, HERE, out, "handoff::play", "handoff::preview",
            "--architecture", "gnn", "--hops", "1", "--hidden-width", "1",
            "--inputs", HERE / "inputs.json", "--output-length", "sequence",
            "--max-error", "0", "--selection", "native", "--prove-equivalent", HERE / "domain.json")
        helpers["check_selection"](fit, "handoff::play", "gnn", 0)
        proof, check = fit["equivalence"], fit["validation"]
        if (proof["method"] != "exhaustive-interpreter-v1" or proof["status"] != "proved"
                or proof["inputs"] != len(cases) or proof["output_rows"] != sum(map(length, cases))
                or check["exact_lengths"] != len(training) or check["exact"] != len(training)
                or check["exact_coordinates"] != 3 * sum(map(length, training))
                or fit["proof"]["assumptions"] != 0):
            raise ValueError("unexpected fit or proof")
        start = perf_counter_ns()
        subprocess.run([args.kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
        replay = perf_counter_ns() - start
        subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
        pair = functions(args.makotoc, out)
        for x in range(256):
            inputs, expected = batch(single(x, b) for b in range(256))
            for fn in pair:
                actual = (U8 * len(expected))()
                fn(inputs, len(inputs), actual, len(inputs))
                if bytes(actual) != expected:
                    raise ValueError(f"incorrect handoff on {fn.__name__} with node {x}")
        workloads = [measure(pair, "finite graph domain", cases, args.trials)]
        for n in [0, 8, 128, 255]:
            rows = [single(n - b, b) for b in range(n + 1)]
            workloads.append(measure(pair, f"{n} rows", rows, args.trials))
        if args.report:
            compiler = subprocess.check_output(["clang", "--version"], text=True).splitlines()[0]
            data = dict(host=platform.platform(), compiler=compiler, flags=bridge["FLAGS"],
                        fit=fit, learn_command_ns=elapsed, equivalence_replay_ns=replay,
                        finite_domain=dict(inputs=len(cases), unseen=sum(r not in training for r in cases),
                                           output_rows=proof["output_rows"]),
                        vertex_bonus_pairs=65536, workloads=workloads)
            args.report.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
