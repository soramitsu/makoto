"""Fit the two examples, verify the outputs, then time paired native batches."""
import argparse
import ctypes as c
import json
import platform
import shutil
import subprocess
import sys
from pathlib import Path
from random import Random
from statistics import median
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
U8, U16, U32, U64 = c.c_uint8, c.c_uint16, c.c_uint32, c.c_uint64
ABSENT = 2**64 - 1


def learn(kamotsu, source, output, item, target, *options):
    command = [kamotsu, "--package", source, "learn", "--item", item, "--as", target,
               "--optimize", "latency", "--out", output, *options]
    start = perf_counter_ns()
    subprocess.run(command, check=True)
    elapsed = perf_counter_ns() - start
    print(f"Learn and verify {target} in {elapsed / 1e6:.1f} ms.")
    # The benchmark expects two successive body substitutions in this fixture.
    body = target.split("::")[0] + ".mkt"
    for file in [source / "Kamotsu.toml", *(source / "src").glob("*.mkt")]:
        generated = output / file.relative_to(source)
        if file.name == body:
            if generated.read_bytes() == file.read_bytes():
                raise ValueError(f"{target} was not fitted")
        elif generated.read_bytes() != file.read_bytes():
            raise ValueError(f"fitting {target} changed {file.name}")
    return json.loads((output / "learn.json").read_text()), elapsed


def reject_bad_candidates(kamotsu, workspace):
    controls = [
        ("tone", "preview", "    exact(x)", "    (x / 260) as u8"),
        ("search", "lookup", "    binary_search(&data, target)", "    None"),
    ]
    for module, name, delegate, replacement in controls:
        package = workspace / ("reject-" + name)
        shutil.copytree(HERE / "src", package / "src")
        shutil.copy(HERE / "Kamotsu.toml", package)
        path = package / "src" / (module + ".mkt")
        path.write_text(path.read_text().replace(delegate, replacement))
        result = subprocess.run([kamotsu, "--package", package, "check"],
                                capture_output=True, text=True)
        diagnostic = result.stdout + result.stderr
        if result.returncode == 0 or not any(
            f"{module}::{name}#" in line and "postcondition" in line
            for line in diagnostic.splitlines()
        ):
            raise ValueError(f"expected a rejected {name} postcondition\n{diagnostic}")
        print(f"Control passed. Makoto rejected {name} returning {replacement.strip()}.")


def compile_library(makotoc, package):
    source = subprocess.check_output([makotoc, "emit-c", "--library", "--release", package])
    darwin = sys.platform == "darwin"
    lib = package.parent / ("learned.dylib" if darwin else "learned.so")
    subprocess.run(
        ["clang", "-std=c11", "-O3", "-fPIC", "-dynamiclib" if darwin else "-shared",
         "-x", "c", "-", "-o", lib],
        input=source + b"\n" + (HERE / "bench.c").read_bytes(), check=True,
    )
    dll = c.CDLL(str(lib))
    for prefix in ["reference", "fitted"]:
        tone = getattr(dll, prefix + "_tone")
        index = getattr(dll, prefix + "_index")
        tone.argtypes = [c.POINTER(U16), c.POINTER(U8), c.c_size_t]
        index.argtypes = [c.POINTER(U32), c.c_size_t, c.POINTER(U32), c.POINTER(U64), c.c_size_t]
        tone.restype = index.restype = None
    return dll


def timed(title, count, functions, inputs, expected, trials):
    outputs = [type(array)() for array in expected]
    args = [(*inputs, out, count) for out in outputs]
    answers = [bytes(array) for array in expected]
    # Randomize which side runs first, with an equal number of each order.
    order = [0, 1] * (trials // 2)
    Random(41).shuffle(order)
    pairs = []
    for first in [0, 1, 0, 1] + order:
        elapsed = [0, 0]
        for side in (first, 1 - first):
            fn, call = functions[side], args[side]
            start = perf_counter_ns()
            fn(*call)
            elapsed[side] = perf_counter_ns() - start
            if bytes(outputs[side]) != answers[side]:
                raise ValueError(f"{title} returned incorrect results on side {side}")
        pairs.append(elapsed)
    pairs = pairs[4:]
    ratios = [a / b for a, b in pairs]
    baseline, fitted = (median(times) / count for times in zip(*pairs))
    wins = sum(r > 1 for r in ratios)
    print(f"{title:29} {baseline:7.3f} → {fitted:7.3f} ns/item   "
          f"{median(ratios):5.2f}×   {wins}/{trials} wins")
    return dict(name=title, items=count, exact_ns_per_item=baseline, learned_ns_per_item=fitted,
                median_paired_speedup=median(ratios), learned_wins=wins,
                first_side=order, paired_batch_ns=pairs)


def tone_test(dll, trials):
    domain = 65536
    channel = (U16 * domain)(*range(domain))
    expected = bytes((x + 128) // 257 for x in range(domain))
    preview = (U8 * domain)()
    dll.fitted_tone(channel, preview, domain)
    errors = [abs(a - b) for a, b in zip(expected, preview)]
    if max(errors) > 1 or not any(errors):
        raise ValueError("expected a distinct preview within one level of the exact output")
    print(f"All {domain:,} inputs. {errors.count(0):,} exact, maximum error {max(errors)}.")
    # Increase batch duration without adding Python calls inside the timer.
    copies = 16
    count = domain * copies
    inputs = (U16 * count).from_buffer_copy(bytes(channel) * copies)
    answers = [(U8 * count).from_buffer_copy(bytes(out) * copies) for out in (expected, preview)]
    return timed("16-bit → 8-bit", count, [dll.reference_tone, dll.fitted_tone],
                 (inputs,), answers, trials)


def edge_tests(dll):
    # The first duplicate maps to a candidate before the midpoint. The second
    # maps after it. Both must defer to the teacher to retain its index.
    cases = [([], 7, ABSENT), ([0], 0, 0), ([0], 1, ABSENT),
             ([2, 2, 2], 2, 1), ([0, 2000, 2000], 2000, 1),
             ([100, 500, 900], 900, 2), ([0, 2**32 - 1], 2**32 - 1, 1),
             ([0, 3], 2**32 - 1, ABSENT)]
    for keys, query, expected in cases:
        for fn in [dll.reference_index, dll.fitted_index]:
            result = (U64 * 1)()
            fn((U32 * len(keys))(*keys), len(keys), (U32 * 1)(query), result, 1)
            if result[0] != expected:
                raise ValueError(f"incorrect lookup for {query} in {keys}")
    print(f"Both search functions passed {len(cases)} edge cases including duplicate choice.")


def search_test(dll, spacing, percent_missing, trials):
    rng = Random(28)
    # One jittered key per interval, leaving key + 1 free for guaranteed misses.
    size, count = 65535, 32768
    keys = (U32 * size)(*(i * spacing + rng.randrange(spacing - 1) for i in range(size)))
    indices = [rng.randrange(size) for _ in range(count)]
    missing = [i < count * percent_missing // 100 for i in range(count)]
    rng.shuffle(missing)
    queries = (U32 * count)(*(keys[i] + miss for i, miss in zip(indices, missing)))
    answers = (U64 * count)(*(ABSENT if miss else i for i, miss in zip(indices, missing)))
    title = f"Spacing {spacing}, {percent_missing}% misses"
    return timed(title, count, [dll.reference_index, dll.fitted_index],
                 (keys, size, queries), [answers, answers], trials)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=40, help="even number of measured pairs")
    parser.add_argument("--report", type=Path, help="save raw paired timings as JSON")
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("--trials must be positive and even")
    with TemporaryDirectory() as temp:
        workspace = Path(temp)
        tone, both = workspace / "tone", workspace / "both"
        preview, preview_ns = learn(args.kamotsu, HERE, tone, "tone::exact",
                                    "tone::preview", "--max-error", "1")
        lookup, lookup_ns = learn(args.kamotsu, tone, both, "search::binary_search",
                                  "search::lookup", "--keys", HERE / "keys.json")
        subprocess.run([args.kamotsu, "--package", both, "test", "--native"], check=True)
        reject_bad_candidates(args.kamotsu, workspace)
        dll = compile_library(args.makotoc, both)
        edge_tests(dll)
        results = [tone_test(dll, args.trials)]
        for spacing, missing in [(1000, 0), (1000, 25), (1100, 25), (1000, 100)]:
            results.append(search_test(dll, spacing, missing, args.trials))
        if args.report:
            compiler = subprocess.check_output(["clang", "--version"], text=True).splitlines()[0]
            report = dict(host=platform.platform(), compiler=compiler,
                          learn_command_ns={preview["as"]: preview_ns, lookup["as"]: lookup_ns},
                          fits=[preview, lookup], workloads=results)
            args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
