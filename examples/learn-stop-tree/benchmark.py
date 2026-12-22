"""Learn when to stop emitting tree totals and check on a 64 KiB stack."""
import ctypes as c
import json
import subprocess
import sys
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
stop = run_path(str(HERE.parent / "learn-stop-graph" / "stop.py"))
sequence = run_path(str(HERE.parent / "learn-sequence-tree" / "benchmark.py"))
bridge = sequence["bridge"]
U8, SIZE, PTR, STACK, FLAGS = (bridge[key] for key in ["U8", "SIZE", "PTR", "STACK", "FLAGS"])
# Nodes, balanced shape, trees per batch, step limit per tree.
SHAPES = [(1, True, 32, 0), (1, True, 16, 131073), (31, True, 32, 1),
          (31, True, 32, 257), (2047, True, 12, 65537), (64, False, 32, 3),
          (2048, False, 12, 256), (262144, False, 4, 65536)]


def compile_library(makotoc, package):
    core = json.loads(subprocess.check_output([makotoc, "emit-core", package]))
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"])
           if f["name"]["module"] == "tree"}
    node, = [i for i, t in enumerate(core["types"])
             if t.get("Struct", {}).get("name") == {"module": "tree", "name": "Tree"}]
    fields = core["types"][node]["Struct"]["fields"]
    link = {"Option": {"Box": {"Struct": node}}}
    byte = {"Int": "U8"}
    layout = [("supply", byte), ("demand", byte), ("left", link), ("right", link)]
    if [(f["name"], f["ty"]) for f in fields] != layout:
        raise ValueError("unexpected tree layout")
    result = {"Vec": {"Array": [byte, 2]}}
    if any(core["fns"][ids[name]]["ret"] != result for name in ["labels", "both"]):
        raise ValueError("unexpected result type")
    unit = subprocess.check_output([makotoc, "emit-c", "--release", package])
    if unit.count(b"mk_descend:") != 2:
        raise ValueError("expected stack-safe lowering for both folds")
    defines = (f"\n#define TREE mk_s{node}\n#define STOP_REFERENCE mk_fn{ids['labels']}\n"
               f"#define STOP_FITTED mk_fn{ids['both']}\n").encode()
    output = package.parent / ("tree.dylib" if sys.platform == "darwin" else "tree.so")
    subprocess.run(["clang", *FLAGS, "-iquote", HERE, "-x", "c", "-", "-o", output],
                   input=unit + defines + (HERE / "bench.c").read_bytes(), check=True)
    dll = c.CDLL(str(output))
    dll.make_trees.argtypes = [c.POINTER(U8), SIZE, SIZE, c.c_int]
    dll.make_trees.restype = PTR
    dll.release_trees.argtypes = [PTR]
    dll.release_trees.restype = None
    for fn in [dll.reference, dll.fitted, dll.small_stack_check]:
        fn.argtypes = [PTR, SIZE, SIZE, c.POINTER(SIZE), c.POINTER(U8), SIZE]
        fn.restype = c.c_int
    for fn in [dll.reference, dll.fitted]:
        fn.errcheck = bridge["trees"]["check_length"]
    return dll


def count(row):
    pending = [row["tree"]]
    supply = demand = 0
    while pending:
        node = pending.pop()
        if node is not None:
            supply += node["supply"]
            demand += node["demand"]
            pending.extend([node["left"], node["right"]])
    gap = min(255, supply) - min(255, demand)
    return min(row["steps"], max(0, gap + 1) // 2)


def result(supply, demand, limit):
    # The gap drops by two per row. Evaluate by index without feedback.
    a, b = min(255, supply), min(255, demand)
    n = min(limit, max(0, a - b + 1) // 2)
    answer = bytearray(n * 2)
    answer[::2] = bytes(range(a, a - n, -1))
    answer[1::2] = bytes(range(b, b + n))
    return answer


def limits(lengths, limit):
    n = len(lengths)
    return (SIZE * (2 * n))(*lengths, *([limit] * n))


def check_leaves(dll):
    for s in range(256):
        values = bytearray(b"".join(bytes([s, d]) for d in range(256)))
        answers = [result(s, d, 257) for d in range(256)]
        expected = b"".join(answers)
        counts = limits([len(row) // 2 for row in answers], 257)
        forest = dll.make_trees((U8 * len(values)).from_buffer(values), 1, 256, True)
        if not forest:
            raise MemoryError("could not allocate leaves")
        try:
            for fn in [dll.reference, dll.fitted]:
                out = (U8 * len(expected))()
                fn(forest, 1, 256, counts, out, 256)
                if bytes(out) != expected:
                    raise ValueError(f"incorrect result for supply {s} on {fn.__name__}")
        finally:
            dll.release_trees(forest)
    return 256 * 256


def measure(dll, trials, width, balanced, cases, limit):
    rng = Random(width)
    values, expected, lengths = bytearray(), bytearray(), []
    for k in range(cases):
        supply, demand = bytearray(width), bytearray(width)
        if k % 4 == 0:
            demand[-1] = 47
        elif k % 4 == 1:
            # A small positive gap occurs only at the deepest node.
            supply[-1], demand[-1] = 253, 242
        elif k % 4 == 2:
            supply[0], supply[-1] = 150, 255
        else:
            for j in rng.sample(range(width), min(48, width)):
                supply[j], demand[j] = rng.randrange(12), rng.randrange(8)
        values.extend(supply)
        values.extend(demand)
        answer = result(sum(supply), sum(demand), limit)
        expected.extend(answer)
        lengths.append(len(answer) // 2)

    forest = dll.make_trees((U8 * len(values)).from_buffer(values), width, cases, balanced)
    if not forest:
        raise MemoryError("could not allocate tree arena")
    depth = width.bit_length() if balanced else width
    label = f"{'balanced' if balanced else 'zigzag'} depth {depth}, limit {limit}"
    try:
        repeats = max(1, (1 << 16) // (cases * width + sum(lengths)))
        answers = (U8 * (len(expected) * repeats)).from_buffer_copy(expected * repeats)
        inputs = (forest, width, cases, limits(lengths, limit))
        status = dll.small_stack_check(*inputs, answers, STACK)
        if status:
            raise ValueError(f"{label} failed the 64 KiB stack check with status {status}")
        timing = stop["helpers"]["timed"](label, cases * repeats, [dll.reference, dll.fitted],
                                          inputs, [answers, answers], trials)
        return dict(timing, depth=depth, nodes_per_tree=width, trees=cases, steps=limit,
                    output_rows=sum(lengths), max_output_rows=max(lengths),
                    empty_outputs=lengths.count(0), checked_stack_bytes=STACK)
    finally:
        dll.release_trees(forest)


def main():
    args = stop["options"](__doc__)
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        report = stop["prepare"](args, HERE, out, "tree::labels", "tree::both",
                                 2, sequence["enumerate_domain"], count)
        dll = compile_library(args.makotoc, out)
        leaves = check_leaves(dll)
        workloads = [measure(dll, args.trials, *shape) for shape in SHAPES]
    stop["save"](args, FLAGS, report, workloads, leaves=leaves,
                 small_stack=dict(depth=262144, stack_bytes=STACK))


if __name__ == "__main__":
    main()
