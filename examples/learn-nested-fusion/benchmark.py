"""Compare nested reductions and measure split and fused implementations on identical input pairs."""
import argparse
import ctypes as c
import json
import shutil
import subprocess
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
bridge = run_path(str(HERE.parent / "learn-length-graph" / "benchmark.py"))
shared = run_path(str(HERE.parent / "learn-sequence-graph" / "sequence.py"))
U8, Bytes, FLAGS = bridge["U8"], bridge["Bytes"], bridge["FLAGS"]
SHAPES = [(0, 7), (17, 0), (1, 1), (3, 7), (1, 4096), (4096, 1),
          (31, 255), (64, 1024), (257, 257)]


def perfect_nests(source):
    # Compare two full traversals of x × y against one. Both implementations
    # read x inside the inner loop so neither hoists a load across an empty y.
    def nest(i, j, *updates):
        body = "\n".join("            " + update for update in updates)
        return f"""    let mut {i}: usize = 0;
    while {i} < x.len()
        invariant {i} <= x.len()
        decreases x.len() - {i}
    {{
        let mut {j}: usize = 0;
        while {j} < y.len()
            invariant {j} <= y.len()
            decreases y.len() - {j}
        {{
{body}
            {j} = {j} + 1;
        }}
        {i} = {i} + 1;
    }}
"""

    a = "a = a +% (x[i] ^ y[j]);"
    split = nest("i", "j", a) + nest("k", "l", "b = b ^ (x[k] +% y[l]);")
    joined = nest("i", "j", a, "b = b ^ (x[i] +% y[j]);")
    for name, loops in [("split", split), ("joined", joined)]:
        start = source.index("    let mut i:", source.index("pub fn " + name + "("))
        end = source.index("    let mut out:", start)
        source = source[:start] + loops + source[end:]
    return source


def variant(root, perfect, failures, reserve_only=False):
    if not (perfect or failures):
        return HERE
    root.mkdir()
    shutil.copy(HERE / "Kamotsu.toml", root)
    shutil.copytree(HERE / "src", root / "src")
    path = root / "src" / "pairs.mkt"
    source = path.read_text()
    if reserve_only:
        # Isolate allocation equivalence by giving both functions the
        # same joined traversal before adding the extra request.
        joined = source[source.index("pub fn joined("):]
        source = joined.replace("pub fn joined(", "pub fn split(", 1) + "\n" + joined
    if perfect:
        source = perfect_nests(source)
    if failures:
        push = "    vec_push(&mut out, a);"
        if source.count(push) != 2 or source.index(push) > source.index("pub fn joined("):
            raise ValueError("expected split then joined with one first push each")
        source = source.replace(push, """    let extra = vec_try_reserve(&mut out, 1);
    if !extra {
        return vec_new();
    }
""" + push, 1)
    path.write_text(source)
    return root


def compare(args, root):
    source = variant(root / "source", args.perfect, args.failures, args.reserve_only)
    out = root / "checked"
    start = perf_counter_ns()
    command = [args.kamotsu, "--package", source, "learn", "--compare",
               "--item", "pairs::split", "--as", "pairs::joined",
               "--prove-equivalent", "all", "--out", out]
    subprocess.run(command, check=True)
    elapsed = perf_counter_ns() - start
    for path in [source / "Kamotsu.toml", *(source / "src").glob("*.mkt")]:
        if (out / path.relative_to(source)).read_bytes() != path.read_bytes():
            raise ValueError(f"comparison changed {path.name}")
    manifest = json.loads((out / "learn.json").read_text())
    proof = manifest["equivalence"]
    method = "core-allocation-v1" if args.reserve_only else "core-nested-fusion-v1"
    if (manifest["selection"] != "comparison" or manifest["item"] != "pairs::split"
            or manifest["as"] != "pairs::joined" or manifest["proof"]["assumptions"]
            or proof["domain"] != "all" or proof["status"] != "proved"
            or proof["method"] != method
            or proof["candidate_fusions"] or len(proof["teacher_fusions"]) != int(not args.reserve_only)
            or proof["teacher_digest"] == proof["candidate_digest"]):
        raise ValueError("expected a strict all-input proof across different implementations")
    if not args.reserve_only:
        site = proof["teacher_fusions"][0]
        levels = 2 if args.perfect else 1
        if (site["depth"] != 2 or site["loops"] != 2 or site["accumulators"] != 2
                or site.get("levels", 1) != levels or site["bounds_checks"] != 2 * levels):
            raise ValueError("expected two inner reductions over one shared domain")
    if args.failures and (proof["allocation"] != "all" or proof["teacher_elided_reservations"] != 2
                          or proof["candidate_elided_reservations"] != 1):
        raise ValueError("expected proof of both redundant reservations")
    start = perf_counter_ns()
    subprocess.run([args.kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
    replay = perf_counter_ns() - start
    subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
    return out, dict(comparison=manifest, compare_command_ns=elapsed, equivalence_replay_ns=replay)


class Row(c.Structure):
    _fields_ = [("x", Bytes), ("y", Bytes)]


def case(x, y):
    return Row(Bytes((U8 * len(x))(*x), len(x)), Bytes((U8 * len(y))(*y), len(y)))


def checked(status, fn, _args):
    if status:
        raise ValueError(f"{fn.__name__} returned unexpected length, capacity or allocation count")


def functions(makotoc, package, failures):
    core = json.loads(subprocess.check_output([makotoc, "emit-core", package]))
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"])
           if f["name"]["module"] == "pairs"}
    if any(core["fns"][ids[f]]["ret"] != {"Vec": {"Int": "U8"}} for f in ["split", "joined"]):
        raise ValueError("unexpected comparison result type")
    unit = subprocess.check_output([makotoc, "emit-c", "--release", package])
    prefix = (HERE / "failure.h").read_bytes() if failures else b""
    library = package.parent / "reductions.so"
    subprocess.run(["clang", *FLAGS, f"-DSPLIT=mk_fn{ids['split']}",
                    f"-DJOINED=mk_fn{ids['joined']}", "-x", "c", "-", "-o", library],
                   input=prefix + unit + b"\n" + (HERE / "bench.c").read_bytes(), check=True)
    lib = c.CDLL(str(library))
    pairs = [[lib.reference, lib.candidate]]
    if failures:
        pairs.append([lib.reference_fail, lib.candidate_fail])
    for pair in pairs:
        for fn in pair:
            fn.restype = c.c_int
            fn.argtypes = [c.POINTER(Row), c.c_size_t, c.POINTER(U8), c.c_size_t]
            fn.errcheck = checked
    return pairs


def check_bytes(pairs):
    for a in range(256):
        cases = (Row * 256)(*(case([a], [b]) for b in range(256)))
        labels = bytes(v for b in range(256) for v in [a ^ b, (a + b) % 256])
        for failed, pair in enumerate(pairs):
            wanted = b"" if failed else labels
            for fn in pair:
                result = (U8 * len(wanted))()
                fn(cases, len(cases), result, len(cases))
                if bytes(result) != wanted:
                    raise ValueError(f"incorrect single-pair result for {a} on {fn.__name__}")
    return 256 * 256


def oracle(x, y):
    # Use arbitrary precision. Reduce to the low byte only at the end.
    a = b = 0
    for v in x:
        for w in y:
            a += v ^ w
            b ^= v + w
    return bytes([a % 256, b % 256])


def workload(pair, trials, n, m, failed):
    rng = Random(n * 17 + m)
    rows = [(rng.randbytes(n), rng.randbytes(m)) for _ in range(8)]
    cases = (Row * len(rows))(*(case(x, y) for x, y in rows))
    repeats = max(1, (1 << 18) // (len(rows) * max(8, n * m + n)))
    labels = b"" if failed else b"".join(oracle(x, y) for x, y in rows) * repeats
    answers = (U8 * len(labels)).from_buffer_copy(labels)
    name = f"{n} by {m} " + ("failed allocation" if failed else "successful allocation")
    result = shared["helpers"]["timed"](name, len(cases) * repeats, pair,
                                        (cases, len(cases)), [answers, answers], trials)
    return dict(result, left_length=n, right_length=m, failed_allocation=bool(failed))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16, help="even number of timing pairs")
    parser.add_argument("--failures", action="store_true",
                        help="add a redundant reserve and inject native allocation failures")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--perfect", action="store_true",
                      help="fuse two complete loop nests over the same rectangle")
    mode.add_argument("--reserve-only", action="store_true",
                      help="keep the traversal fixed and inject allocation failures")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    args.failures = args.failures or args.reserve_only
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    with TemporaryDirectory() as tmp:
        out, report = compare(args, Path(tmp))
        pairs = functions(args.makotoc, out, args.failures)
        checked_pairs = check_bytes(pairs)
        workloads = [workload(pair, args.trials, *shape, failed)
                     for failed, pair in enumerate(pairs) for shape in SHAPES]
    shared["save"](args, FLAGS, report, workloads, byte_pairs_per_schedule=checked_pairs,
                   failure_injection=args.failures, perfect_nests=args.perfect,
                   reserve_only=args.reserve_only)


if __name__ == "__main__":
    main()
