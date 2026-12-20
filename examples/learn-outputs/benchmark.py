"""Fit three graph output layouts and check every native output byte."""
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
harness = run_path(str(HERE.parent / "learn-features" / "benchmark.py"))
Graph, U8 = harness["Graph"], harness["U8"]
SIZE = {"preview": 2, "all": 128, "amounts": 64}


def functions(makotoc, package, item, target):
    core = json.loads(subprocess.check_output([makotoc, "emit-core", package]))
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"]) if f["name"]["module"] == "flow"}
    record, = [i for i, t in enumerate(core["types"])
               if t.get("Struct", {}).get("name") == {"module": "flow", "name": "Totals"}]
    unit = subprocess.check_output([makotoc, "emit-c", "--release", package])
    output = package.parent / (target + (".dylib" if sys.platform == "darwin" else ".so"))
    mode = {"preview": "ROOT", "all": "ALL_NODES", "amounts": "SINGLE"}[target]
    subprocess.run(["clang", "-O3", "-std=c11", "-fPIC",
                    "-dynamiclib" if sys.platform == "darwin" else "-shared",
                    f"-D{mode}", f"-DTOTALS=mk_s{record}",
                    f"-DTEACHER=mk_fn{ids[item]}", f"-DPREVIEW=mk_fn{ids[target]}",
                    "-x", "c", "-", "-o", output], check=True,
                   input=unit + b"\n" + (HERE / "bench.c").read_bytes())
    lib = c.CDLL(str(output))
    pair = [lib.reference, lib.fitted]
    for fn in pair:
        fn.restype = None
        fn.argtypes = [c.POINTER(Graph), c.c_size_t, c.POINTER(U8), c.c_size_t]
    return pair


def oracle(target, a, b, src, dst, gain, loss, root):
    def propagate(state, offsets):
        totals = [0] * len(state)
        for u, v, delta in zip(src, dst, offsets):
            totals[v] += min(255, state[u] + delta)
        return [min(255, x) for x in totals]

    if target == "amounts":
        return bytes(propagate(a, [0] * len(src))).ljust(64, b"\0")
    for _ in range(2):
        a, b = propagate(a, gain), propagate(b, loss)
    if target == "preview":
        return bytes([a[root], b[root]])
    return bytes(a).ljust(64, b"\0") + bytes(b).ljust(64, b"\0")


def workload(target, pair, trials, n, m):
    rng = Random(11 + n * 173 + m)
    graphs, labels = [], []
    for i in range(32):
        scale = [4, 12, 80, 256][i % 4]

        def values(count):
            return [rng.randrange(scale) for _ in range(count)]

        root = rng.randrange(n)
        src = [rng.randrange(n) for _ in range(m)]
        dst = [rng.randrange(n) for _ in range(m)]
        if m >= 4:
            src[:4], dst[:4] = [0, 1, 1, root], [1, root, root, root]
        args = (values(n), values(n), src, dst, values(m), values(m), root)
        labels.append(oracle(target, *args))
        graphs.append(harness["case"](*args))
    cases = (Graph * len(graphs))(*graphs)
    repeats = max(1, 4096 // (n + m))
    expected = b"".join(labels) * repeats
    answers = (U8 * len(expected)).from_buffer_copy(expected)
    result = harness["timed"](f"{target}, {n} nodes, {m} edges", repeats * len(graphs),
                              pair, (cases, len(cases)), [answers, answers], trials)
    return dict(result, graphs=len(graphs), nodes=n, edges=m)


def fallback(target, pair):
    over = 4097 if target == "preview" else 65
    rows = [([], [], [], [], [], [], 0),
            ([9], [2], [1], [0], [4], [7], 0),
            ([9], [2], [0], [1], [4], [7], 0),
            ([9], [2], [0], [], [4], [7], 0),
            ([9] * over, [2] * over, [0], [0], [4], [7], 0),
            ([9], [2], [0] * 4097, [0] * 4097, [4] * 4097, [7] * 4097, 0)]
    if target != "amounts":
        rows.extend([([9], [], [0], [0], [4], [7], 0),
                     ([9], [2], [0], [0], [4], [], 0)])
    if target == "preview":
        rows.append(([9], [2], [0], [0], [4], [7], 1))
    cases = (Graph * len(rows))(*(harness["case"](*r) for r in rows))
    for fn in pair:
        size = SIZE[target] * len(rows)
        answers = (U8 * size)(*[1] * size)
        fn(cases, len(rows), answers, len(rows))
        if any(answers):
            raise ValueError("malformed graph did not produce the expected zero output")
    return len(rows)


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
        for item, target, inputs in [
            ("at", "preview", ["--inputs", HERE.parent / "learn-hidden" / "graphs.json"]),
            ("nodes", "all", ["--inputs", HERE / "nodes.json"]),
            ("incoming", "amounts", ["--samples", "32"]),
        ]:
            package = Path(tmp) / target
            fit, elapsed = harness["learn"](args.kamotsu, HERE, package, "flow::" + item,
                                            "flow::" + target, *inputs, "--architecture", "gnn",
                                            "--hops", "1" if target == "amounts" else "2",
                                            "--max-error", "0", "--selection", "native")
            harness["helpers"]["check_selection"](fit, "flow::" + item, "gnn", 0)
            model, check = fit["model"], fit["validation"]
            if (model["output_channels"] != (1 if target == "amounts" else 2)
                    or model["output_scope"] != ("root" if target == "preview" else "nodes")
                    or check["exact_coordinates"] != check["coordinates"]
                    or fit["proof"]["assumptions"] or sum(a["accepted"] for a in fit["attempts"]) != 2):
                raise ValueError("unexpected result layout or verification failure")
            subprocess.run([args.kamotsu, "--package", package, "test", "--native"], check=True)
            pair = functions(args.makotoc, package, item, target)
            report["fits"].append(fit)
            report["learn_command_ns"][target] = elapsed
            report["fallback_checks"][target] = fallback(target, pair)
            shapes = [(1, 0), (8, 12), (8, 17), (63, 128), (64, 128), (64, 4096)]
            if target == "preview":
                shapes += [(65, 128), (4096, 4096)]
            report["workloads"].extend(workload(target, pair, args.trials, n, m) for n, m in shapes)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
