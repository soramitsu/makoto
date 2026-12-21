"""Fit the tree swap recurrence and verify native generation on a 64 KiB stack."""
import ctypes as c
import json
import subprocess
import sys
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
stream = run_path(str(HERE.parent / "learn-stream-graph" / "stream.py"))
sequence = run_path(str(HERE.parent / "learn-sequence-tree" / "benchmark.py"))
bridge = sequence["bridge"]
U8, SIZE, PTR, STACK, FLAGS = (bridge[key] for key in ["U8", "SIZE", "PTR", "STACK", "FLAGS"])
# Nodes, balanced shape, trees per batch, requested steps per tree.
SHAPES = [(1, True, 32, 0), (1, True, 16, 131073), (31, True, 32, 1),
          (31, True, 32, 257), (2047, True, 12, 65537), (64, False, 32, 255),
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
    defines = (f"\n#define TREE mk_s{node}\n#define STREAM_REFERENCE mk_fn{ids['labels']}\n"
               f"#define STREAM_FITTED mk_fn{ids['both']}\n").encode()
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


def check_leaves(dll):
    for s in range(256):
        values = bytearray(b"".join(bytes([s, d]) for d in range(256)))
        expected = b"".join(bytes([s, d, d, s, s, d]) for d in range(256))
        forest = dll.make_trees((U8 * len(values)).from_buffer(values), 1, 256, True)
        if not forest:
            raise MemoryError("could not allocate leaves")
        try:
            for fn in [dll.reference, dll.fitted]:
                out = (U8 * len(expected))()
                fn(forest, 1, 256, (SIZE * 256)(*([3] * 256)), out, 256)
                if bytes(out) != expected:
                    raise ValueError(f"incorrect leaf stream for supply {s} on {fn.__name__}")
        finally:
            dll.release_trees(forest)
    return 256 * 256


def measure(dll, trials, width, balanced, cases, steps):
    rng = Random(width)
    values, expected = bytearray(), bytearray()
    for k in range(cases):
        supply, demand = bytearray(width), bytearray(width)
        if k % 4 == 0:
            demand[-1] = 47
        elif k % 4 == 1:
            # The deepest node contributes both channels even at depth 262,144.
            supply[-1], demand[-1] = 7, 253
        elif k % 4 == 2:
            supply[0], supply[-1] = 150, 255
            demand[-1] = 11
        else:
            for j in rng.sample(range(width), min(48, width)):
                supply[j], demand[j] = rng.randrange(8), rng.randrange(12)
        values.extend(supply)
        values.extend(demand)
        # Evaluate by parity, independently of the fitted transition matrix.
        a, b = min(255, sum(supply)), min(255, sum(demand))
        expected.extend((bytes([a, b, b, a]) * ((steps + 1) // 2))[:2 * steps])

    forest = dll.make_trees((U8 * len(values)).from_buffer(values), width, cases, balanced)
    if not forest:
        raise MemoryError("could not allocate tree arena")
    depth = width.bit_length() if balanced else width
    label = f"{'balanced' if balanced else 'zigzag'} depth {depth}, {steps} steps"
    try:
        repeats = max(1, (1 << 16) // (cases * (width + steps)))
        answers = (U8 * (len(expected) * repeats)).from_buffer_copy(expected * repeats)
        inputs = (forest, width, cases, (SIZE * cases)(*([steps] * cases)))
        status = dll.small_stack_check(*inputs, answers, STACK)
        if status:
            raise ValueError(f"{label} failed the 64 KiB stack check with status {status}")
        result = bridge["harness"]["timed"](label, cases * repeats, [dll.reference, dll.fitted],
                                            inputs, [answers, answers], trials)
        return dict(result, depth=depth, nodes_per_tree=width, trees=cases, steps=steps,
                    output_rows=cases * steps, max_output_rows=steps,
                    empty_outputs=cases if not steps else 0, checked_stack_bytes=STACK)
    finally:
        dll.release_trees(forest)


def main():
    args = stream["options"](__doc__)
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        report = stream["prepare"](args, HERE, out, "tree::labels", "tree::both",
                                   2, sequence["enumerate_domain"])
        dll = compile_library(args.makotoc, out)
        leaves = check_leaves(dll)
        workloads = [measure(dll, args.trials, *shape) for shape in SHAPES]
    stream["save"](args, FLAGS, report, workloads, leaves=leaves,
                   small_stack=dict(depth=262144, stack_bytes=STACK))


if __name__ == "__main__":
    main()
