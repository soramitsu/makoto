"""Compare slice learners on identical examples and time independent native batches."""

import argparse
import ctypes as c
import json
import os
import platform
import subprocess
import sys
from collections import Counter, defaultdict
from itertools import groupby, product
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
timed = run_path(str(HERE.parent / "learn-general" / "batch_abi.py"))["timed"]
U8, U32 = c.c_uint8, c.c_uint32

# A pair of different positive values distinguishes changes from transitions
# between zero and nonzero. Keep every timed row out of training.
TRAIN = [x for n in range(6) for x in product((0, 1), repeat=n)]
TRAIN += [(2, 3, 0, 2), (3, 2, 2, 0), (0, 2, 0, 3), (3, 0, 2, 3)]
TASKS = {
    "rises": lambda x: sum(a < b for a, b in zip(x, x[1:])),
    "drops": lambda x: sum(a > b for a, b in zip(x, x[1:])),
    "changes": lambda x: sum(a != b for a, b in zip(x, x[1:])),
    "equal_pairs": lambda x: sum(a == b for a, b in zip(x, x[1:])),
    "nondecreasing_pairs": lambda x: sum(a <= b for a, b in zip(x, x[1:])),
    "nonincreasing_pairs": lambda x: sum(a >= b for a, b in zip(x, x[1:])),
    "nonzero_runs": lambda x: sum(v != 0 and (i == 0 or x[i - 1] == 0) for i, v in enumerate(x)),
    "longest_nonzero": lambda x: max((len(list(g)) for v, g in groupby(x, bool) if v), default=0),
    "longest_equal": lambda x: max((len(list(g)) for _, g in groupby(x)), default=0),
    "nonzero": lambda x: sum(v != 0 for v in x),
    # Negative control. [0,0,1,0] and [0,1,0,0] agree on all 16 features.
    "second_nonzero": lambda x: int(len(x) > 1 and x[1] != 0),
}


def summary_ceiling(task, rows):
    # Even an oracle trained on the test labels must return the same answer
    # whenever all seven original features coincide. Count each row once.
    groups = defaultdict(Counter)
    for x in rows:
        key = (len(x), x[0] if x else 0, x[-1] if x else 0,
               min(x, default=0), max(x, default=0), TASKS["nonzero"](x), sum(x))
        groups[key][TASKS[task](x)] += 1
    return sum(max(counts.values()) for counts in groups.values())


def fixture(path, task):
    src = path / "src"
    src.mkdir(parents=True)
    (path / "Kamotsu.toml").write_text(
        """[package]
name = "ordered"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"
proof_profile = "makoto-linear/3"

[library]
modules = ["signal"]
"""
    )
    init = invariant = ""
    if task.startswith("longest_"):
        init = "let mut current: u32 = 0;"
        invariant = "invariant current <= i"
        condition, restart = ("data[i] != 0", 0) if task == "longest_nonzero" else (
            "i > 0 && data[i - 1] == data[i]", 1
        )
        update = f"""if {condition} {{
            current = current + 1;
        }} else {{ current = {restart}; }}
        if current > count {{ count = current; }}"""
    else:
        condition = {
            "rises": "i > 0 && data[i - 1] < data[i]",
            "drops": "i > 0 && data[i - 1] > data[i]",
            "changes": "i > 0 && data[i - 1] != data[i]",
            "equal_pairs": "i > 0 && data[i - 1] == data[i]",
            "nondecreasing_pairs": "i > 0 && data[i - 1] <= data[i]",
            "nonincreasing_pairs": "i > 0 && data[i - 1] >= data[i]",
            "nonzero_runs": "data[i] != 0 && (i == 0 || data[i - 1] == 0)",
            "nonzero": "data[i] != 0",
            "second_nonzero": "i == 1 && data[i] != 0",
        }[task]
        update = f"if {condition} {{ count = count + 1; }}"
    (src / "signal.mkt").write_text(
        f"""pub fn measure(data: &[u8]) -> u32 {{
    if data.len() > 4096 {{ return 0; }}
    let mut i: usize = 0;
    let mut count: u32 = 0;
    {init}
    while i < data.len()
        invariant i <= data.len()
        invariant count <= i
        {invariant}
        decreases data.len() - i
    {{
        {update}
        i = i + 1;
    }}
    count
}}

pub fn preview(data: &[u8]) -> u32 {{
    measure(&data)
}}
"""
    )
    expected = TASKS[task]((1, 0, 1))
    (src / "signal.spec.mkt").write_text(
        "".join(
            f"""pub fn {name}(data: &[u8]) -> u32
    ensures result <= data.len()
    ensures data.len() > 4096 ==> result == 0;
example {name}([]) admits 0;
example {name}([1, 0, 1]) admits {expected};
example {name}([0]) forbids 2;

"""
            for name in ("measure", "preview")
        )
    )


# Pass offsets separately so the same batch functions support variable sizes
# for correctness checks and shuffled fixed-length slices for paired timing.
BATCH = """
void {name}(uint8_t *bytes, size_t *offsets, uint32_t *out, size_t n) {{
    for (size_t i = 0; i < n; ++i) {{
        mk_slice_uint8_t data = {{bytes + offsets[i], offsets[i + 1] - offsets[i]}};
        out[i] = makoto_7ordered_6signal_{name}(&data);
    }}
}}
"""


def compile_pair(makotoc, package):
    code = subprocess.check_output([makotoc, "emit-c", "--library", "--release", package])
    for name in ("measure", "preview"):
        code += BATCH.format(name=name).encode()
    darwin = sys.platform == "darwin"
    lib = package.parent / (package.name + (".dylib" if darwin else ".so"))
    subprocess.run(
        ["clang", "-std=c11", "-O3", "-fPIC", "-dynamiclib" if darwin else "-shared",
         "-x", "c", "-", "-o", lib],
        input=code, check=True,
    )
    dll = c.CDLL(str(lib))
    pair = [dll.measure, dll.preview]
    for fn in pair:
        fn.argtypes = [c.POINTER(U8), c.POINTER(c.c_size_t), c.POINTER(U32), c.c_size_t]
        fn.restype = None
    return pair


def batch(rows):
    offsets = [0]
    for x in rows:
        offsets.append(offsets[-1] + len(x))
    data = b"".join(map(bytes, rows))
    return (U8 * len(data)).from_buffer_copy(data), (c.c_size_t * len(offsets))(*offsets)


def compare(pair, task, trials):
    binary = list(product((0, 1), repeat=8))
    Random(71).shuffle(binary)
    other = list(product((0, 7, 255), repeat=6))
    limits = [(1,) * 4096, (0, 255) * 2048, (1,) * 4097, (0, 255) * 2049]
    checked = {}
    for name, rows in (("binary", binary), ("bytes", other), ("limits", limits)):
        expected = [TASKS[task](x) if len(x) <= 4096 else 0 for x in rows]
        inputs = batch(rows)
        for fn in pair:
            result = (U32 * len(rows))()
            fn(*inputs, result, len(rows))
            for x, want, got in zip(rows, expected, result):
                if want != got:
                    raise ValueError(
                        f"{task} {fn.__name__}({x[:8]}…, length {len(x)}) = {got}, expected {want}"
                    )
        checked[name] = len(rows)

    # Reuse the balanced order, warmups and independent output checks from
    # examples/learn. No Python call occurs inside a native batch.
    copies = 256
    n = len(binary) * copies
    answers = (U32 * n)(*([TASKS[task](x) for x in binary] * copies))
    timing = timed(task, n, pair, batch(binary * copies), [answers, answers], trials)
    return checked, timing


def run(tool, side, source, task, training, args):
    out = source.parent / f"{task}-{side}"
    cmd = [
        tool, "--package", source, "learn", "--item", "signal::measure",
        "--as", "signal::preview", "--architecture", "auto", "--selection", "static",
        "--max-error", "0", "--inputs", training, "--out", out,
    ]
    start = perf_counter_ns()
    result = subprocess.run(cmd, capture_output=True, text=True)
    record = dict(task=task, side=side, learn_command_ns=perf_counter_ns() - start)
    if result.returncode:
        diagnostic = result.stdout + result.stderr
        if ((side != "baseline" and task != "second_nonzero") or task == "nonzero"
                or result.returncode != 1 or out.exists()
                or "K0603" not in diagnostic or "no auto model" not in diagnostic):
            raise RuntimeError(diagnostic)
        print(side, task, "no exact fit", flush=True)
        return dict(record, rejected=diagnostic.strip())

    if task == "second_nonzero":
        raise ValueError("a model relying on these summaries cannot predict the second element")
    report = json.loads((out / "learn.json").read_text())
    validation, proof = report["validation"], report["proof"]
    if (validation["inputs"] != len(TRAIN) or validation["exact"] != len(TRAIN)
            or proof["assumptions"] or not proof["obligations"]):
        raise ValueError(f"invalid validation or proof counts for {side} {task}")
    for file in (source / "Kamotsu.toml", *(source / "src").glob("*.mkt")):
        changed = file.read_bytes() != (out / file.relative_to(source)).read_bytes()
        if changed != (file.name == "signal.mkt"):
            raise ValueError(f"unexpected change in {file.name} for {task}")
    print(side, task, report["model"]["active_features"], proof, flush=True)
    checked, timing = compare(compile_pair(args.makotoc, out), task, args.trials)
    return dict(record, fit=report, checked=checked, native=timing)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", required=True, help="kamotsu before ordered slice features")
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc", help="same C emitter for both sides")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--trials", type=int, default=40)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("--trials must be positive and even")
    tools = [("baseline", args.baseline), ("candidate", args.kamotsu)]
    versions = {k: subprocess.check_output([tool, "--version"], text=True).strip() for k, tool in tools}
    records, ceilings = [], {}
    initial_load = os.getloadavg()
    with TemporaryDirectory() as tmp:
        training = Path(tmp) / "train.json"
        training.write_text(json.dumps(TRAIN))
        for task in TASKS:
            ceilings[task] = dict(train=summary_ceiling(task, TRAIN),
                                  binary=summary_ceiling(task, product((0, 1), repeat=8)))
            print(task, "original feature ceilings", ceilings[task], flush=True)
            source = Path(tmp) / task
            fixture(source, task)
            for side, tool in tools:
                records.append(run(tool, side, source, task, training, args))

    if args.report:
        compiler = subprocess.check_output(["clang", "--version"], text=True).splitlines()[0]
        report = dict(host=platform.platform(), compiler=compiler, versions=versions,
                      cpus=os.cpu_count(), load_start=initial_load, load_end=os.getloadavg(),
                      training=TRAIN, original_feature_ceilings=ceilings, records=records)
        args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
