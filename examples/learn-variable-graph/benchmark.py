"""Compare variable-length byte and two-channel graph outputs with a separate oracle."""
import argparse
import ctypes as c
import json
import platform
import struct
import subprocess
import sys
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
harness = run_path(str(HERE.parent / "learn-features" / "benchmark.py"))
Graph, U8 = harness["Graph"], harness["U8"]
SHAPES = [(1, 0), (8, 12), (8, 17), (63, 128), (64, 128),
          (64, 4096), (65, 128), (4096, 0), (4096, 4096)]


def functions(makotoc, package, item, target, output):
    core = json.loads(subprocess.check_output([makotoc, "emit-core", package]))
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"]) if f["name"]["module"] == "flow"}
    unit = subprocess.check_output([makotoc, "emit-c", "--release", package])
    library = output / (target + (".dylib" if sys.platform == "darwin" else ".so"))
    flags = ["-DTWO_CHANNELS"] if target == "all" else []
    subprocess.run(["clang", "-O3", "-std=c11", "-fPIC",
                    "-dynamiclib" if sys.platform == "darwin" else "-shared", *flags,
                    f"-DTEACHER=mk_fn{ids[item]}", f"-DPREVIEW=mk_fn{ids[target]}",
                    "-x", "c", "-", "-o", library], check=True,
                   input=unit + b"\n" + (HERE / "bench.c").read_bytes())
    lib = c.CDLL(str(library))
    pair = [lib.reference, lib.fitted]
    for fn in pair:
        fn.restype = None
        fn.argtypes = [c.POINTER(Graph), c.c_size_t, c.c_int, c.POINTER(U8), c.c_size_t]
    return pair


def oracle(target, a, b, src, dst, gain, loss, root):
    def propagate(state, offsets):
        totals = [0] * len(state)
        for u, v, delta in zip(src, dst, offsets):
            totals[v] += min(255, state[u] + delta)
        return [min(255, x) for x in totals]

    # Match bench.c's length prefix. Vector capacity is deliberately ignored.
    length = struct.pack("=Q", len(a))
    if target == "amounts":
        return length + bytes(propagate(a, [0] * len(src)))
    for _ in range(2):
        a, b = propagate(a, gain), propagate(b, loss)
    return length + bytes(x for row in zip(a, b) for x in row)


def workload(target, pair, trials, n=None, m=None):
    # The fixed-size batches share seeds with learn-outputs. The last
    # workload changes the size on each call, including isolated vertices.
    mixed = n is None
    rng = Random(314159 if mixed else 11 + n * 173 + m)
    graphs, labels = [], []
    shapes = [SHAPES[i % len(SHAPES)] if mixed else (n, m) for i in range(32)]
    for i, (nodes, edges) in enumerate(shapes):
        scale = [4, 12, 80, 256][i % 4]

        def values(count):
            return [rng.randrange(scale) for _ in range(count)]

        root = rng.randrange(nodes)
        src = [rng.randrange(nodes) for _ in range(edges)]
        dst = [rng.randrange(nodes) for _ in range(edges)]
        if edges >= 4:
            src[:4], dst[:4] = [0, 1, 1, root], [1, root, root, root]
        args = (values(nodes), values(nodes), src, dst, values(edges), values(edges), root)
        graphs.append(harness["case"](*args))
        labels.append(oracle(target, *args))
    cases = (Graph * len(graphs))(*graphs)
    repeats = 1 if mixed else max(1, 4096 // (n + m))
    expected = b"".join(labels) * repeats
    answers = (U8 * len(expected)).from_buffer_copy(expected)
    name = f"{target}, mixed lengths" if mixed else f"{target}, {n} nodes, {m} edges"
    result = harness["timed"](name, repeats * len(cases), pair, (cases, len(cases), 0),
                              [answers, answers], trials)
    return dict(result, graphs=len(graphs), nodes=n, edges=m, output_rows=sum(x for x, _ in shapes))


def fallback(target, pair):
    rows = [([], [], [], [], [], [], 0),
            ([9], [2], [1], [0], [4], [7], 0),
            ([9], [2], [0], [1], [4], [7], 0),
            ([9], [2], [0, 0], [0, 1], [4, 5], [7, 8], 0),
            ([9], [2], [0], [], [4], [7], 0),
            ([9], [2], [], [0], [], [], 0),
            ([9] * 4097, [2] * 4097, [0], [0], [4], [7], 0),
            ([9], [2], [0] * 4097, [0] * 4097, [4] * 4097, [7] * 4097, 0)]
    if target == "all":
        rows.extend([([9], [], [0], [0], [4], [7], 0),
                     ([9], [2], [0], [0], [], [7], 0),
                     ([9], [2], [0], [0], [4], [], 0)])
    cases = (Graph * len(rows))(*(harness["case"](*r) for r in rows))
    for fn in pair:
        lengths = (c.c_uint64 * len(rows))(*[1] * len(rows))
        fn(cases, len(cases), 1, c.cast(lengths, c.POINTER(U8)), len(cases))
        if any(lengths):
            raise ValueError(f"{target} returned a nonempty result for a malformed graph")
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("use an even positive number of pairs")
    report = dict(host=platform.platform(), fits=[], workloads=[], fallback_checks={}, learn_command_ns={})
    with TemporaryDirectory() as tmp:
        for item, target, width, inputs in [
            ("nodes", "all", 2, ["--inputs", HERE.parent / "learn-outputs" / "nodes.json"]),
            ("incoming", "amounts", 1, ["--samples", "32"]),
        ]:
            package = Path(tmp) / target
            fit, elapsed = harness["learn"](args.kamotsu, HERE, package, "flow::" + item,
                                            "flow::" + target, *inputs, "--architecture", "gnn",
                                            "--hops", str(width), "--max-error", "0", "--selection", "native")
            harness["helpers"]["check_selection"](fit, "flow::" + item, "gnn", 0)
            model, check = fit["model"], fit["validation"]
            if (model["output_channels"] != width or model["output_scope"] != "nodes"
                    or not model["variable_length"] or model["node_capacity"] is not None
                    or check["exact_coordinates"] != check["coordinates"]
                    or check["exact"] != check["inputs"] or fit["proof"]["assumptions"]):
                raise ValueError("unexpected vector layout or validation failure")
            subprocess.run([args.kamotsu, "--package", package, "test", "--native"], check=True)
            pair = functions(args.makotoc, package, item, target, Path(tmp))
            report["fits"].append(fit)
            report["learn_command_ns"][target] = elapsed
            report["fallback_checks"][target] = fallback(target, pair)
            report["workloads"].extend(workload(target, pair, args.trials, *shape)
                                       for shape in [*SHAPES, ()])
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
