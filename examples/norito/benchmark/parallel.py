#!/usr/bin/env python3
"""Compare a scheduled Makoto map with the same serial loop and an independent Makoto reference."""
import argparse
import array
import ctypes
import json
from pathlib import Path
import random
import re
import platform
import statistics
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SEED = ROOT / "target/toolchain/makoto-seed"


def run(args, **kwargs):
    return subprocess.run(args, check=True, text=True, **kwargs)


# Count unique workers on a separate, untimed invocation. Every callback owns
# one slot, and dispatch_apply_f joins before the caller reads the slots.
PROBE = r"""
#if defined(__APPLE__)
#include <dispatch/dispatch.h>
#include <pthread.h>
#include <pthread/qos.h>
#include <stdlib.h>
typedef void (*work_fn)(void *, size_t);
typedef struct { work_fn work; void *context; pthread_t *threads; } probe;
static unsigned workers;
static int record;
static void callback(void *p, size_t i) {
    probe *job = p;
    job->threads[i] = pthread_self();
    job->work(job->context, i);
}
static void observe(size_t n, dispatch_queue_t queue, void *ctx, work_fn work) {
    if (!record) { dispatch_apply_f(n, queue, ctx, work); return; }
    pthread_t *threads = calloc(n, sizeof(*threads));
    if (!threads) abort();
    probe job = {work, ctx, threads};
    dispatch_apply_f(n, queue, &job, callback);
    unsigned seen = 0;
    for (size_t i = 0; i < n; i++) {
        size_t j = 0;
        while (j < i && !pthread_equal(threads[j], threads[i])) j++;
        seen += j == i;
    }
    if (seen > workers) workers = seen;
    free(threads);
}
#define dispatch_apply_f observe
#endif
"""

BRIDGE = r"""
#if RUNTIME_SHIFT
#define SHIFT_PARAM , uint32_t shift
#define SHIFT_ARG , shift
#define PAIR_CAPTURES ((const uint64_t[]){shift})
#define SEED_CAPTURES ((const uint64_t[]){*keys, shift})
#else
#define SHIFT_PARAM
#define SHIFT_ARG
#define PAIR_CAPTURES NULL
#define SEED_CAPTURES keys
#endif
#if MAKOTO_EXPLICIT_MAP
#define MAP_ENTRY explicit_map
// The ABI below is shared with the existing synchronous dispatcher. Bind
// disjoint destination ranges to the seed's own contract-checked loop.
static void seed_range(void *dst, const void *src, size_t first, size_t count,
                       const uint64_t *args) {
    m_mut out = {(uint64_t *)dst + first, count};
#if PAIR
    const uint64_t *const *inputs = src;
    m_words input = {inputs[0] + first, count}, keys = {inputs[1] + first, count};
#if RUNTIME_SHIFT
    uint32_t shift = (uint32_t)args[0];
#endif
#else
    m_words input = {(const uint64_t *)src + first, count};
    uint64_t keys = args[0];
#if RUNTIME_SHIFT
    uint32_t shift = (uint32_t)args[1];
#endif
#endif
    SCALE(out, input, keys SHIFT_ARG);
}
#else
#define MAP_ENTRY automatic
#endif
int set_benchmark_qos(void) {
#if defined(__APPLE__)
    return pthread_set_qos_class_self_np(QOS_CLASS_USER_INITIATED, 0);
#else
    return 0;
#endif
}
void MAP_ENTRY(uint64_t *d, uint64_t *s, size_t n, uint64_t *keys SHIFT_PARAM) {
    while (n) {
        size_t len = n < 65535 ? n : 65535;
#if MAKOTO_EXPLICIT_MAP
        // A 4,096-word grain uses the backend's ordinary small-map fallback.
#if PAIR
        const uint64_t *inputs[] = {s, keys};
        mk_parallel_apply(d, inputs, len, 4096, PAIR_CAPTURES, seed_range);
        keys += len;
#else
        mk_parallel_apply(d, s, len, 4096, SEED_CAPTURES, seed_range);
#endif
#else
        mk_slice_uint64_t out = {d, len}, input = {s, len};
#if PAIR
        mk_slice_uint64_t key = {keys, len};
        SCALE(&out, &input, &key SHIFT_ARG);
        keys += len;
#else
        SCALE(&out, &input, *keys SHIFT_ARG);
#endif
#endif
        d += len; s += len; n -= len;
    }
}
void serial(uint64_t *d, uint64_t *s, size_t n, uint64_t *keys SHIFT_PARAM) {
    while (n) {
        size_t len = n < 65535 ? n : 65535;
#if PAIR
        const uint64_t *inputs[] = {s, keys};
        KERNEL(d, inputs, 0, len, PAIR_CAPTURES);
        keys += len;
#else
        KERNEL(d, s, 0, len, SEED_CAPTURES);
#endif
        d += len; s += len; n -= len;
    }
}
unsigned count_workers(uint64_t *d, uint64_t *s, size_t n, uint64_t *keys SHIFT_PARAM) {
#if defined(__APPLE__)
    workers = 1;
    record = 1;
    MAP_ENTRY(d, s, n, keys SHIFT_ARG);
    record = 0;
    return workers;
#else
    MAP_ENTRY(d, s, n, keys SHIFT_ARG);
    return 1;
#endif
}
"""

REFERENCE = r"""
void reference_map(uint64_t *d, const uint64_t *s, size_t n, const uint64_t *keys
#if RUNTIME_SHIFT
                   , uint32_t shift
#endif
                   ) {
#if !RUNTIME_SHIFT
    uint32_t shift = 30;
#endif
    REFERENCE((m_mut){d, n}, (m_words){s, n}, (m_words){keys, PAIR ? n : 1}, shift);
}
"""


def write_map_package(tmp, pair, prove_result, runtime_shift):
    src = tmp / "src"
    src.mkdir(parents=True)
    # Share the exact manifest with the independent lane audit.
    manifest = (ROOT / "formal/lean/audit/parallel/probe/manifest.toml").read_bytes()
    if b'proof_profile = "makoto-linear/3"' not in manifest.splitlines():
        raise RuntimeError("unexpected map proof profile")
    (tmp / "Kamotsu.toml").write_bytes(manifest)
    (src / "main.mkt").write_text(map_source(pair, prove_result, runtime_shift))


def map_source(pair, prove_result, runtime_shift):
    source = (HERE / "map.mkt").read_text()
    if runtime_shift:
        if source.count("seed: u64)") != 1 or source.count(">> 30") != 4:
            raise ValueError("expected a scalar seed and four first-round shifts in map.mkt")
        source = source.replace("seed: u64)", "seed: u64, shift: u32)\n    requires shift < 64")
        source = source.replace(">> 30", ">> shift")
    if pair:
        # Keep the same rounds and extend both the precondition and loop invariant.
        if (source.count("seed: u64") != 1 or source.count("input[i] ^ seed") != 1
                or source.count("out.len() == input.len()") != 2):
            raise ValueError("update the paired map transformation to match map.mkt")
        source = (source.replace("seed: u64", "keys: &[u64]")
                  .replace("input[i] ^ seed", "input[i] ^ keys[i]")
                  .replace("out.len() == input.len()",
                           "out.len() == input.len() && out.len() == keys.len()"))
    if prove_result:
        if source.count("\n{\n") != 1 or source.count("        decreases out.len() - i") != 1:
            raise ValueError("update the mixing contract insertion to match map.mkt")
        mask = "keys[k]" if pair else "seed"
        shift_arg = ", shift" if runtime_shift else ""
        result = f"out[k] == mix_word(input[k], {mask}{shift_arg})"
        source = source.replace(
            "\n{\n", f"\n    ensures forall |k in 0..out.len()| {result}\n{{\n", 1,
        ).replace(
            "        decreases out.len() - i",
            f"        invariant forall |k in 0..i| {result}\n        decreases out.len() - i",
            1,
        )
        # The specification and executable share a module so the invariant
        # refers to the same mixing function as the postcondition.
        spec = (HERE / "map.spec.mkt").read_text()
        if runtime_shift:
            calls = "mix_round(" * 4 + "word ^ mask"
            if spec.count(") -> u64 {") != 2 or spec.count(calls + ")" * 4) != 1 or spec.count(">> 30") != 1:
                raise ValueError("expected two declarations and four mixing rounds in map.spec.mkt")
            spec = spec.replace(") -> u64 {", ", shift: u32) -> u64\n    requires shift < 64\n{")
            spec = spec.replace(">> 30", ">> shift").replace(calls + ")" * 4, calls + ", shift)" * 4)
        source = spec + "\n" + source
    return source


def seed_function(code, name, parameters):
    # Match exactly one definition and its matching declaration. Fail
    # closed if the seed changes the generated calling convention.
    signature = rf"^void (f_[0-9]+_{name})\({re.escape(parameters)}\)"
    found = re.findall(signature + r"([;]| \{)$", code, re.M)
    if len(found) != 2 or found[0][1] != ";" or found[1] != (found[0][0], " {"):
        raise RuntimeError(f"unexpected {name} ABI in self-hosted output")
    return found[0][0]


def build_reference(tmp, seed, flags):
    code = run([seed], input=(HERE / "map_reference.mkt").read_text(), stdout=subprocess.PIPE).stdout
    entry = seed_function(code, "reference", "m_mut v_out, m_words v_input, m_words v_keys, m_u32 v_shift")
    (tmp / "reference.c").write_text(code + REFERENCE.replace("REFERENCE", entry))
    run([*flags, "-DMAKOTO_TEST", "reference.c", "-o", "tests"], cwd=tmp)
    run([tmp / "tests"], cwd=tmp)
    run([*flags, "-shared", "reference.c", "-o", "reference.so"], cwd=tmp)


def seed_map(seed, pair, runtime_shift):
    source = map_source(pair, False, runtime_shift)
    code = run([seed], input=source, stdout=subprocess.PIPE).stdout
    params = "m_mut v_out, m_words v_input, " + ("m_words v_keys" if pair else "m_u64 v_seed")
    entry = seed_function(code, "mix", params + (", m_u32 v_shift" if runtime_shift else ""))
    dispatcher = (ROOT / "crates/makoto-cgen/src/parallel.c").read_text()
    return code + PROBE + dispatcher + BRIDGE.replace("SCALE", entry).replace("KERNEL", "seed_range")


def scheduled_map(tmp, compiler, pair, prove_result, runtime_shift):
    write_map_package(tmp, pair, prove_result, runtime_shift)
    core = json.loads(run([compiler, "emit-core"], cwd=tmp, stdout=subprocess.PIPE).stdout)
    ident = next(i for i, f in enumerate(core["fns"]) if f["name"]["name"] == "mix")
    code = run([compiler, "emit-c"], cwd=tmp, stdout=subprocess.PIPE).stdout
    match = re.search(r"&& (mk_bulk_map64_[0-9]+)\(", code)
    if match is None or "dispatch_apply_f(" not in code:
        raise RuntimeError("compiler did not schedule the map")
    dispatch = re.search(rf"mk_parallel_apply\(out, in, count, \d+, args, {match[1]}_chunk\);", code)
    if dispatch is None:
        raise RuntimeError("compiler did not emit dispatch for the mixing kernel")
    return PROBE + code + BRIDGE.replace("SCALE", f"mk_fn{ident}").replace("KERNEL", f"{match[1]}_chunk")


def benchmark(tmp, compiler, n, samples, pair, native_cpu=False, prove_result=False, runtime_shift=False, seed=SEED):
    if prove_result and compiler is None:
        raise ValueError("result proof requires --makotoc")
    arch = "-mcpu=native" if platform.machine() in ("arm64", "aarch64") else "-march=native"
    flags = ["cc", *([arch] if native_cpu else []), f"-DPAIR={int(pair)}", f"-DRUNTIME_SHIFT={int(runtime_shift)}",
             "-std=c11", "-O3", "-fno-builtin", "-fno-strict-aliasing", "-fwrapv", "-fPIC",
             "-Werror=return-type", "-Werror=incompatible-pointer-types"]
    build_reference(tmp, seed, flags)
    if compiler is None:
        code = seed_map(seed, pair, runtime_shift)
    else:
        code = scheduled_map(tmp, compiler, pair, prove_result, runtime_shift)
    (tmp / "map.c").write_text(code)
    run([*flags, f"-DMAKOTO_EXPLICIT_MAP={int(compiler is None)}", "-shared", "map.c", "-o", "map.so"], cwd=tmp)
    native = ctypes.CDLL(str(tmp / "map.so"))
    independent = ctypes.CDLL(str(tmp / "reference.so"))
    native.set_benchmark_qos.argtypes = []
    native.set_benchmark_qos.restype = ctypes.c_int
    if native.set_benchmark_qos() != 0:
        raise RuntimeError("could not set a common user-initiated QoS")
    entry = native.explicit_map if compiler is None else native.automatic
    functions = [entry, native.serial, independent.reference_map]
    ptr = ctypes.POINTER(ctypes.c_uint64)
    for f in [*functions, native.count_workers]:
        f.argtypes = [ptr, ptr, ctypes.c_size_t, ptr] + ([ctypes.c_uint32] if runtime_shift else [])
        f.restype = None
    native.count_workers.restype = ctypes.c_uint
    words = array.array("Q", range(n))
    output = array.array("Q", [0]) * n
    assert words.itemsize == 8
    buf = ctypes.c_uint64 * n
    keys = array.array("Q", range(5, 5 + 7 * n, 7)) if pair else array.array("Q", [5])
    key_buf = (ctypes.c_uint64 * len(keys)).from_buffer(keys)
    args = (buf.from_buffer(output), buf.from_buffer(words), n, key_buf)
    probe_args = (*args, 30) if runtime_shift else args
    independent.reference_map(*probe_args)
    expected = output.tobytes()
    ctypes.memset(args[0], 0xa5, len(expected))
    workers = native.count_workers(*probe_args)
    if output.tobytes() != expected:
        raise RuntimeError("worker probe differs from the independent reference")
    del expected
    rows = [[], [], []]
    cpu_rows = [[], [], []]
    active_cores = [[], [], []]
    # Warm each implementation and rotate call order to distribute cache and
    # clock effects. Wall time includes waiting for all scheduled workers.
    # Each block uses every runner in each position twice. Avoid locking a
    # specific pair to a recurring scheduler time slice.
    rng = random.Random(0x4D4B)
    orders = []
    shifts = (0, 63, *range(1, 63))
    for sample in range(samples + 1):
        keys[sample % len(keys)] = 0x9e3779b1 - sample
        sample_args = (*args, shifts[sample % len(shifts)]) if runtime_shift else args
        reference = None
        if not orders:
            orders = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
            rng.shuffle(orders)
        for ix in orders.pop():
            # Distinct fill bytes expose missed stores even at shift zero.
            ctypes.memset(args[0], (sample + ix + 1) & 255, n * 8)
            cpu_start = time.process_time_ns()
            start = time.perf_counter_ns()
            functions[ix](*sample_args)
            elapsed = time.perf_counter_ns() - start
            cpu_elapsed = time.process_time_ns() - cpu_start
            observed = output.tobytes()
            if reference is None:
                reference = observed
            elif observed != reference:
                raise RuntimeError(f"map outputs differ at sample {sample}")
            if sample:
                rows[ix].append(elapsed)
                cpu_rows[ix].append(cpu_elapsed)
                active_cores[ix].append(cpu_elapsed / elapsed)
    results = [statistics.median(row) / 1e6 for row in rows]
    print("Two input slices" if pair else "One input slice and a scalar seed")
    if compiler is None:
        label = "explicit schedule" if platform.system() == "Darwin" else "serial fallback"
        print(f"Self-hosted runtime checks, {label}, 4,096-word grain")
    else:
        label = "Makoto automatic"
    if prove_result:
        print("Compiler replayed the exact pointwise result contract before C emission")
    if runtime_shift:
        print(f"Compared {min(samples + 1, len(shifts))} distinct runtime shift counts, including 0 and 63")
    if native_cpu:
        print(f"Host tuning for both Makoto builds ({arch})")
    print(f"{platform.machine()} {platform.system()}, {n} u64 elements ({n * 8 / (1 << 20):g} MiB per buffer), "
          f"{samples} samples, untimed probe peak worker count {workers}")
    if platform.system() == "Darwin":
        print("Same user-initiated QoS for all calls and inherited dispatch work")
    print("Wall and process CPU milliseconds, median [25th, 75th percentile]")
    def interval(row):
        ordered = sorted(t / 1e6 for t in row)
        q = len(ordered) - 1
        return f"{statistics.median(ordered):.3f} [{ordered[q // 4]:.3f}, {ordered[3 * q // 4]:.3f}]"
    for name, elapsed, cpu in zip([label, "same kernel serial", "Makoto reference"], rows, cpu_rows):
        print(f"{name:18} wall {interval(elapsed)}   CPU {interval(cpu)}")
    utilization = [statistics.median(row) for row in active_cores]
    print(f"Median process CPU / elapsed for {label} {utilization[0]:.2f}, "
          f"same kernel serial {utilization[1]:.2f}, reference {utilization[2]:.2f}")
    print(f"Serial / {label} {results[1] / results[0]:.2f}x, reference / {label} {results[2] / results[0]:.2f}x")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    size = parser.add_mutually_exclusive_group()
    size.add_argument("--mib", type=int, default=16, help="MiB per input array, split into slices of up to 65535 words")
    size.add_argument("--elements", type=int, help="measure one slice of 1..65535 words")
    parser.add_argument("--pair", action="store_true", help="combine two input slices instead of a scalar seed")
    parser.add_argument("--prove-result", action="store_true",
                        help="prove the exact pointwise mixing result with the embedded checker")
    parser.add_argument("--runtime-shift", action="store_true",
                        help="vary the first shift in every round across in-range u32 counts")
    parser.add_argument("--seed", type=Path, default=SEED, help="self-hosted compiler for the map and reference")
    parser.add_argument("--makotoc", type=Path, help="check compiler scheduling and use its emitted kernel")
    parser.add_argument("--native-cpu", action="store_true", help="tune both builds for the host CPU")
    parser.add_argument("--samples", type=int, default=11)
    args = parser.parse_args()
    if not 1 <= args.mib <= 256 or not 1 <= args.samples <= 1000:
        parser.error("--mib must be in 1..256 and --samples in 1..1000")
    if args.elements is not None and not 1 <= args.elements <= 65535:
        parser.error("--elements must be in 1..65535")
    n = args.elements if args.elements is not None else args.mib * (1 << 17)
    if args.prove_result and not args.makotoc:
        parser.error("--prove-result requires an explicit --makotoc compiler")
    compiler = args.makotoc.resolve(strict=True) if args.makotoc else None
    seed = args.seed.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="makoto-parallel-map-") as tmp:
        benchmark(Path(tmp), compiler, n, args.samples, args.pair, args.native_cpu,
                  args.prove_result, args.runtime_shift, seed)


if __name__ == "__main__":
    main()
