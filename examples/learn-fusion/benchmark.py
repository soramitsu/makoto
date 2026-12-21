"""Check loop fusion and time native pooling against the two-loop teacher."""
import argparse
import ctypes as c
import json
import shutil
import subprocess
import sys
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
predicate = run_path(str(HERE.parent / "learn-predicate-graph" / "predicate.py"))
helpers = predicate["helpers"]
bridge = run_path(str(HERE.parent / "learn-stream-graph" / "benchmark.py"))
Bytes, Indices, U8, U32, FLAGS = (bridge[key] for key in ["Bytes", "Indices", "U8", "U32", "FLAGS"])
# Vertex count, directed edge count, maximum rows per graph.
SHAPES = [(1, 1, 0), (8, 12, 1), (8, 12, 257), (64, 128, 3),
          (64, 4096, 257), (4096, 0, 17), (4096, 64, 17), (4096, 4096, 131073)]


def reserve_variant(root):
    # Add a reservation only in this disposable teacher. The caller's
    # package and the specification remain unchanged in every mode.
    root.mkdir()
    shutil.copy(HERE / "Kamotsu.toml", root)
    shutil.copytree(HERE / "src", root / "src")
    path = root / "src" / "flow.mkt"
    text = path.read_text()
    binding = "    let mut out: Vec<[u8; 2]> = vec_new();"
    if text.count(binding) != 1:
        raise ValueError("expected one output vector in the teacher")
    path.write_text(text.replace(binding, binding + """
    let initialized = vec_try_reserve(&mut out, 8);
    if !initialized {
        return vec_new();
    }"""))
    return root


def answer(x, y, src, limit):
    # Nonnegative messages allow a single final clip. Compute each
    # distance to the stopping boundary directly, without recurrent steps.
    a = min(255, sum(x[i] for i in src))
    b = min(255, sum(y[i] for i in src))
    n = max(0, min(limit, a - 2, 9 - b))
    result = bytearray(2 * n)
    result[::2] = bytes(range(a, a - n, -1))
    result[1::2] = bytes(range(b, b + n))
    return result


def length(row):
    x, y = zip(*row["nodes"])
    src = [u for u, _ in row["edges"]]
    return len(answer(x, y, src, row["steps"])) // 2


def enumerate_domain(domain):
    readings = list(product(domain["values"], repeat=2))
    for n in range(1, domain["max_nodes"] + 1):
        endpoints = list(product(range(n), repeat=2))
        for nodes in product(readings, repeat=n):
            for m in range(domain["max_edges"] + 1):
                for edges in product(endpoints, repeat=m):
                    for steps in domain["steps"]:
                        yield dict(nodes=list(map(list, nodes)), edges=list(map(list, edges)),
                                   steps=steps)


def prepare(args, root):
    source = reserve_variant(root / "source") if args.all_success else HERE
    scope = "all-success" if args.all_success else "all"
    domain_file = HERE / "domain.json"
    train_file = HERE / "inputs.json"
    domain = json.loads(domain_file.read_text())
    training = json.loads(train_file.read_text())
    lengths = list(map(length, training))
    covered = list(enumerate_domain(domain))
    rows = sum(map(length, covered))
    unseen = sum(row not in training for row in covered)
    out = root / "fitted"
    fit, elapsed = helpers["learn"](
        args.kamotsu, source, out, "flow::incoming", "flow::amounts",
        "--architecture", "gnn", "--hops", "1", "--hidden-width", "2",
        "--inputs", train_file, "--output-length", "predicate", "--max-error", "0",
        "--selection", "native", "--prove-equivalent", domain_file if args.finite else scope)
    helpers["check_selection"](fit, "flow::incoming", "gnn", 0)
    model, check, proof = fit["model"], fit["validation"], fit["equivalence"]
    if (model["output_length"] != "predicate" or model["pooling"] != "clipped-sum"
            or model["node_channels"] != 2 or model["output_channels"] != 2
            or model["hops"] != 1 or model["hidden_width"] != 2):
        raise ValueError("expected a two-channel, single-hop graph predicate")
    predicate["check_predicate"](model["predicate"], graph=False)
    if (check["exact"] != len(training) or check["exact_lengths"] != len(training)
            or check["exact_coordinates"] != 2 * sum(lengths)
            or check["empty_outputs"] != lengths.count(0)
            or proof["status"] != "proved" or fit["proof"]["assumptions"]):
        raise ValueError("incorrect training results or unchecked candidate")
    if args.finite:
        if (proof["method"] != "exhaustive-interpreter-v1" or proof["domain"] != domain
                or proof["inputs"] != len(covered) or proof["output_rows"] != rows
                or proof["coordinates"] != 2 * rows):
            raise ValueError("incorrect finite-domain comparison")
    else:
        if (proof["domain"] != scope or proof["method"] != "core-fusion-v1"
                or len(proof["teacher_fusions"]) != 1 or proof["teacher_fusions"][0]["loops"] != 2
                or proof["candidate_fusions"] or proof["teacher_digest"] == proof["candidate_digest"]):
            raise ValueError("expected two independent teacher reductions and one learned loop")
        if args.all_success and (proof["allocation"] != "successful"
                                 or proof["observations"] != "return-values"
                                 or proof["teacher_reservations"] != 2
                                 or proof["candidate_reservations"] != 1):
            raise ValueError("missing successful-allocation precondition or reserve checks")
    start = perf_counter_ns()
    subprocess.run([args.kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
    replay = perf_counter_ns() - start
    subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
    return out, dict(fit=fit, learn_command_ns=elapsed, equivalence_replay_ns=replay,
                     predicate_rows_checked=65536,
                     finite_domain=dict(inputs=len(covered), unseen=unseen, output_rows=rows))


class Graph(c.Structure):
    _fields_ = [("x", Bytes), ("y", Bytes), ("src", Indices), ("dst", Indices),
                ("steps", c.c_uint64), ("expected", c.c_uint64)]


def case(x, y, src, dst, limit, expected):
    return Graph(Bytes((U8 * len(x))(*x), len(x)),
                 Bytes((U8 * len(y))(*y), len(y)),
                 Indices((U32 * len(src))(*src), len(src)),
                 Indices((U32 * len(dst))(*dst), len(dst)), limit, expected)


def functions(makotoc, package):
    core = json.loads(subprocess.check_output([makotoc, "emit-core", package]))
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"])
           if f["name"]["module"] == "flow"}
    result = {"Vec": {"Array": [{"Int": "U8"}, 2]}}
    if any(core["fns"][ids[name]]["ret"] != result for name in ["incoming", "amounts"]):
        raise ValueError("unexpected graph result type")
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
        fn.errcheck = bridge["bridge"]["check_length"]
    return pair


def check_loops(pair):
    for a in range(256):
        labels = [answer([a], [b], [0], 257) for b in range(256)]
        graphs = (Graph * 256)(*(case([a], [b], [0], [0], 257, len(expected) // 2)
                                for b, expected in enumerate(labels)))
        expected = b"".join(labels)
        for fn in pair:
            out = (U8 * len(expected))()
            fn(graphs, len(graphs), out, len(graphs))
            if bytes(out) != expected:
                raise ValueError(f"incorrect self-loop for supply {a} on {fn.__name__}")
    return 256 * 256


def fallback(pair):
    malformed = [([], [], [], []), ([6], [], [0], [0]), ([6], [0, 1], [0], [0]),
                 ([6], [0], [1], [0]), ([6], [0], [0], [1]), ([6], [0], [0], []),
                 ([6], [0], [], [0]), ([6] * 4097, [0] * 4097, [], []),
                 ([6], [0], [0] * 4097, [0] * 4097), ([255], [0], [0, 0], [0, 1])]
    graphs = (Graph * len(malformed))(*(case(*row, 5, 0) for row in malformed))
    for fn in pair:
        fn(graphs, len(graphs), (U8 * 1)(), len(graphs))
    return len(graphs)


def workload(pair, trials, n, m, limit):
    rng = Random(n * 173 + m)
    graphs, labels = [], []
    for i in range(16):
        src = [rng.randrange(n) for _ in range(m)]
        dst = [rng.randrange(n) for _ in range(m)]
        if m >= 4:
            src[:4], dst[:4] = [0, 0, 1, 1], [1, 1, 0, 1]
        x = [rng.randrange(12) for _ in range(n)]
        y = [0] * n
        if src:
            if i % 4 == 0:
                y[src[0]] = 9
            elif i % 4 == 1:
                x[src[0]] = 255
            elif i % 4 == 2:
                # A single sender adds demand exactly once.
                src[1:] = [1 if u == 0 else u for u in src[1:]]
                src[0], y[0] = 0, 7
            else:
                x = [rng.randrange(2) for _ in range(n)]
        expected = answer(x, y, src, limit)
        labels.append(expected)
        graphs.append(case(x, y, src, dst, limit, len(expected) // 2))
    cases = (Graph * len(graphs))(*graphs)
    lengths = [len(row) // 2 for row in labels]
    repeats = max(1, (1 << 16) // (len(graphs) * (n + m) + sum(lengths)))
    expected = b"".join(labels) * repeats
    answers = (U8 * len(expected)).from_buffer_copy(expected)
    name = f"{n} vertices, {m} edges, limit {limit}"
    result = helpers["timed"](name, repeats * len(cases), pair, (cases, len(cases)),
                              [answers, answers], trials)
    return dict(result, graphs=len(graphs), nodes=n, edges=m, steps=limit,
                output_rows=sum(lengths), max_output_rows=max(lengths),
                empty_outputs=lengths.count(0))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16, help="even number of timing pairs")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--all-success", action="store_true",
                       help="add an initial teacher reservation and assume allocation succeeds")
    scope.add_argument("--finite", action="store_true", help="use the finite example domain")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    with TemporaryDirectory() as tmp:
        out, report = prepare(args, Path(tmp))
        pair = functions(args.makotoc, out)
        loops, invalid = check_loops(pair), fallback(pair)
        workloads = [workload(pair, args.trials, *shape) for shape in SHAPES]
    predicate["save"](args, FLAGS, report, workloads, self_loops=loops, fallback_checks=invalid)


if __name__ == "__main__":
    main()
