"""Learn a graph filter, replay its finite proof and time variable-size native results."""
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
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
harness = run_path(str(HERE.parent / "learn-features" / "benchmark.py"))
U8, U32 = harness["U8"], harness["U32"]
Bytes, Indices = harness["Bytes"], harness["Indices"]
FLAGS = ["-O3", "-std=c11", "-fPIC", "-dynamiclib" if sys.platform == "darwin" else "-shared"]
SHAPES = [(1, 0), (8, 12), (63, 128), (64, 128), (64, 4096), (65, 128),
          (4096, 0), (4096, 4096)]


class Graph(c.Structure):
    _fields_ = [("x", Bytes), ("src", Indices), ("dst", Indices), ("expected_rows", c.c_uint64)]


def case(x, src, dst, rows):
    return Graph(Bytes((U8 * len(x))(*x), len(x)),
                 Indices((U32 * len(src))(*src), len(src)),
                 Indices((U32 * len(dst))(*dst), len(dst)), rows)


def check_length(status, fn, _args):
    if status:
        raise ValueError(f"{fn.__name__} returned an invalid graph result length or allocation")


def functions(makotoc, package):
    core = json.loads(subprocess.check_output([makotoc, "emit-core", package]))
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"])
           if f["name"]["module"] == "flow"}
    names = ["incoming", "amounts"]
    if any(core["fns"][ids[name]]["ret"] != {"Vec": {"Int": "U8"}} for name in names):
        raise ValueError("unexpected result type")
    unit = subprocess.check_output([makotoc, "emit-c", "--release", package])
    library = package.parent / ("graph.dylib" if sys.platform == "darwin" else "graph.so")
    subprocess.run(["clang", *FLAGS, f"-DTEACHER=mk_fn{ids['incoming']}",
                    f"-DPREVIEW=mk_fn{ids['amounts']}", "-x", "c", "-", "-o", library],
                   input=unit + b"\n" + (HERE / "bench.c").read_bytes(), check=True)
    lib = c.CDLL(str(library))
    pair = [lib.reference, lib.fitted]
    for fn in pair:
        fn.restype = c.c_int
        fn.argtypes = [c.POINTER(Graph), c.c_size_t, c.POINTER(U8), c.c_size_t]
        fn.errcheck = check_length
    return pair


def oracle(x, src, dst):
    # Use full-precision totals, clipping only once at readout.
    totals = [0] * len(x)
    for u, v in zip(src, dst):
        totals[v] += x[u]
    return bytes(min(255, total) for total, value in zip(totals, x) if value >= 5)


def workload(pair, trials, n=None, m=None):
    mixed = n is None
    rng = Random(1729 if mixed else n * 173 + m)
    graphs, labels = [], []
    for i in range(32):
        nodes, edges = SHAPES[i % len(SHAPES)] if mixed else (n, m)
        # Include all omitted, all emitted and two intermediate densities.
        lo, hi = [(0, 5), (5, 256), (0, 8), (0, 30)][(i + i // 8) % 4]
        x = [rng.randrange(lo, hi) for _ in range(nodes)]
        src = [rng.randrange(nodes) for _ in range(edges)]
        dst = [rng.randrange(nodes) for _ in range(edges)]
        if edges >= 4:
            src[:4], dst[:4] = [0, 0, 1, 1], [1, 1, 0, 1]
        answer = oracle(x, src, dst)
        labels.append(answer)
        graphs.append(case(x, src, dst, len(answer)))
    cases = (Graph * len(graphs))(*graphs)
    repeats = 1 if mixed else max(1, 4096 // (n + m))
    expected = b"".join(labels) * repeats
    answers = (U8 * len(expected)).from_buffer_copy(expected)
    name = "mixed lengths" if mixed else f"{n} nodes, {m} edges"
    result = harness["timed"](name, repeats * len(cases), pair, (cases, len(cases)),
                              [answers, answers], trials)
    return dict(result, graphs=len(graphs), nodes=n, edges=m,
                output_rows=sum(map(len, labels)), empty_outputs=labels.count(b""))


def fallback(pair):
    malformed = [([], [], []), ([5], [1], [0]), ([5], [0], [1]),
                 ([5], [0], []), ([5], [], [0]), ([5] * 4097, [], []),
                 ([5], [0] * 4097, [0] * 4097)]
    cases = (Graph * len(malformed))(*(case(*row, 0) for row in malformed))
    for fn in pair:
        fn(cases, len(cases), (U8 * 1)(), len(cases))
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16, help="even number of timing pairs")
    parser.add_argument("--all-inputs", action="store_true",
                        help="require full executable Core identity instead of a finite domain")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        fit, elapsed = harness["learn"](
            args.kamotsu, HERE, out, "flow::incoming", "flow::amounts", "--architecture", "gnn",
            "--hops", "1", "--hidden-width", "1", "--inputs", HERE / "inputs.json",
            "--output-length", "learned", "--max-error", "0", "--selection", "native",
            "--prove-equivalent", "all" if args.all_inputs else HERE / "domain.json")
        harness["helpers"]["check_selection"](fit, "flow::incoming", "gnn", 0)
        model, check, proof = fit["model"], fit["validation"], fit["equivalence"]
        if (model["output_length"] != "learned" or model["output_channels"] != 1
                or model["emission"] != dict(feature=0, threshold=5, below=0, above=1)
                or check["exact"] != 16 or check["exact_coordinates"] != 32
                or check["exact_lengths"] != 16 or proof["status"] != "proved"
                or fit["proof"]["assumptions"]):
            raise ValueError("unexpected graph emissions, fit or proof")
        if args.all_inputs:
            if (proof["domain"] != "all" or proof["method"] != "core-identity-v1"
                    or proof["teacher_digest"] != proof["candidate_digest"]
                    or proof["canonical_bytes"] <= 0):
                raise ValueError("missing all-input proof")
        elif (proof["method"] != "exhaustive-interpreter-v1" or proof["inputs"] != 728
              or proof["output_rows"] != 1044 or proof["coordinates"] != 1044
              or proof["domain"] != json.loads((HERE / "domain.json").read_text())):
            raise ValueError("unexpected finite domain proof")
        start = perf_counter_ns()
        subprocess.run([args.kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
        replay = perf_counter_ns() - start
        subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
        pair = functions(args.makotoc, out)
        invalid = fallback(pair)
        workloads = [workload(pair, args.trials, *shape) for shape in [*SHAPES, ()]]
    if args.report:
        compiler = subprocess.check_output(["clang", "--version"], text=True).splitlines()[0]
        data = dict(host=platform.platform(), compiler=compiler, flags=FLAGS, fit=fit,
                    learn_command_ns=elapsed, equivalence_replay_ns=replay,
                    fallback_checks=invalid, workloads=workloads)
        args.report.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
