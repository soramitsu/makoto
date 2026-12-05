#!/usr/bin/env python3
"""Time an automatically scheduled Makoto map against its serial kernel and optimized Rust."""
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
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "conformance"))
from compare import MAKOTO, cargo_artifact, run, write_probe_manifest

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
int set_benchmark_qos(void) {
#if defined(__APPLE__)
    return pthread_set_qos_class_self_np(QOS_CLASS_USER_INITIATED, 0);
#else
    return 0;
#endif
}
void automatic(uint64_t *d, uint64_t *s, size_t n, uint64_t *keys SHIFT_PARAM) {
    while (n) {
        size_t len = n < 65535 ? n : 65535;
        mk_slice_uint64_t out = {d, len}, input = {s, len};
#if PAIR
        mk_slice_uint64_t key = {keys, len};
        SCALE(&out, &input, &key SHIFT_ARG);
        keys += len;
#else
        SCALE(&out, &input, *keys SHIFT_ARG);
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
    automatic(d, s, n, keys SHIFT_ARG);
    record = 0;
    return workers;
#else
    automatic(d, s, n, keys SHIFT_ARG);
    return 1;
#endif
}
"""

RUST = r"""
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rust_map(d: *mut u64, s: *const u64, n: usize, keys: *const u64,
                                  #[cfg(runtime_shift)] shift: u32) {
    let out = unsafe { std::slice::from_raw_parts_mut(d, n) };
    let input = unsafe { std::slice::from_raw_parts(s, n) };
    #[cfg(pair)]
    let mut keys = unsafe { std::slice::from_raw_parts(keys, n) }.chunks(65535);
    for (dest, source) in out.chunks_mut(65535).zip(input.chunks(65535)) {
        #[cfg(pair)]
        let factors = keys.next().unwrap().iter().copied();
        #[cfg(not(pair))]
        let factors = std::iter::repeat(unsafe { *keys });
        mix(dest, source, factors, #[cfg(runtime_shift)] shift);
    }
}
#[inline(never)]
fn mix(out: &mut [u64], input: &[u64], factors: impl Iterator<Item = u64>,
       #[cfg(runtime_shift)] shift: u32) {
    #[cfg(not(runtime_shift))]
    let shift = 30;
    for ((dst, src), factor) in out.iter_mut().zip(input).zip(factors) {
        let mut x = *src ^ factor;
        for _ in 0..4 {
            x = (x ^ (x >> shift)).wrapping_mul(0xbf58476d1ce4e5b9);
            x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
            x ^= x >> 31;
        }
        *dst = x;
    }
}
"""


def write_map_package(tmp, pair, prove_result, runtime_shift):
    src = tmp / "src"
    src.mkdir(parents=True)
    write_probe_manifest(tmp, use_norito=False, proof_profile="makoto-linear/3")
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
    (src / "main.mkt").write_text(source)


def benchmark(tmp, compiler, n, samples, pair, native_cpu=False, prove_result=False, runtime_shift=False):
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
    (tmp / "map.c").write_text(PROBE + code + BRIDGE.replace("SCALE", f"mk_fn{ident}").replace("KERNEL", f"{match[1]}_chunk"))
    (tmp / "map.rs").write_text(RUST)
    arch = "-mcpu=native" if platform.machine() in ("arm64", "aarch64") else "-march=native"
    run(["cc", *([arch] if native_cpu else []), f"-DPAIR={int(pair)}", f"-DRUNTIME_SHIFT={int(runtime_shift)}",
         "-std=c11", "-O3", "-fno-builtin", "-fno-strict-aliasing", "-fwrapv", "-fPIC", "-shared",
         "map.c", "-o", "map.so"], cwd=tmp)
    run(["rustc", *(["-C", "target-cpu=native"] if native_cpu else []),
         *(["--cfg", "pair"] if pair else []), *(["--cfg", "runtime_shift"] if runtime_shift else []),
         "--edition=2024", "--crate-type=cdylib", "-C", "opt-level=3", "map.rs",
         "-o", "rust-map.so"], cwd=tmp)
    native = ctypes.CDLL(str(tmp / "map.so"))
    rust = ctypes.CDLL(str(tmp / "rust-map.so"))
    native.set_benchmark_qos.argtypes = []
    native.set_benchmark_qos.restype = ctypes.c_int
    if native.set_benchmark_qos() != 0:
        raise RuntimeError("could not set a common user-initiated QoS")
    functions = [native.automatic, native.serial, rust.rust_map]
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
    workers = native.count_workers(*args, *((30,) if runtime_shift else ()))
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
            cpu_start = time.process_time_ns()
            start = time.perf_counter_ns()
            functions[ix](*sample_args)
            elapsed = time.perf_counter_ns() - start
            cpu_elapsed = time.process_time_ns() - cpu_start
            observed = output.tobytes()
            if reference is None:
                reference = observed
            elif observed != reference:
                raise RuntimeError("Makoto and Rust mixing outputs differ")
            # Poison before the next runner so a skipped store cannot pass.
            ctypes.memset(args[0], sample & 255, len(observed))
            if sample:
                rows[ix].append(elapsed)
                cpu_rows[ix].append(cpu_elapsed)
                active_cores[ix].append(cpu_elapsed / elapsed)
    results = [statistics.median(row) / 1e6 for row in rows]
    print("Two input slices" if pair else "One input slice and a scalar seed")
    if prove_result:
        print("Compiler replayed the exact pointwise result contract before C emission")
    if runtime_shift:
        print(f"Compared {min(samples + 1, len(shifts))} distinct runtime shift counts, including 0 and 63")
    if native_cpu:
        print(f"Host tuning enabled for both compilers ({arch}, -C target-cpu=native)")
    print(f"{platform.machine()} {platform.system()}, {n} u64 elements ({n * 8 / (1 << 20):g} MiB per buffer), "
          f"{samples} samples, untimed probe peak worker count {workers}")
    if platform.system() == "Darwin":
        print("Same user-initiated QoS for all calls and inherited dispatch work")
    print("Wall and process CPU milliseconds, median [25th, 75th percentile]")
    def interval(row):
        ordered = sorted(t / 1e6 for t in row)
        q = len(ordered) - 1
        return f"{statistics.median(ordered):.3f} [{ordered[q // 4]:.3f}, {ordered[3 * q // 4]:.3f}]"
    for name, elapsed, cpu in zip(["Makoto automatic", "same kernel serial", "optimized Rust"], rows, cpu_rows):
        print(f"{name:18} wall {interval(elapsed)}   CPU {interval(cpu)}")
    utilization = [statistics.median(row) for row in active_cores]
    print(f"Median process CPU / elapsed: Makoto automatic {utilization[0]:.2f}, "
          f"same kernel serial {utilization[1]:.2f}, Rust {utilization[2]:.2f}")
    print(f"Serial/automatic {results[1] / results[0]:.2f}x, Rust/automatic {results[2] / results[0]:.2f}x")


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
    parser.add_argument("--makotoc", type=Path, help="benchmark a specific compiler executable")
    parser.add_argument("--native-cpu", action="store_true", help="tune both C and Rust for the host CPU")
    parser.add_argument("--samples", type=int, default=11)
    args = parser.parse_args()
    if not 1 <= args.mib <= 256 or not 1 <= args.samples <= 1000:
        parser.error("--mib must be in 1..256 and --samples in 1..1000")
    if args.elements is not None and not 1 <= args.elements <= 65535:
        parser.error("--elements must be in 1..65535")
    n = args.elements if args.elements is not None else args.mib * (1 << 17)
    compiler = args.makotoc.resolve() if args.makotoc else cargo_artifact(
        MAKOTO, ["cargo", "build", "--locked", "-p", "makotoc"], "makotoc", binary=True)
    with tempfile.TemporaryDirectory(prefix="makoto-parallel-map-") as tmp:
        benchmark(Path(tmp), compiler, n, args.samples, args.pair, args.native_cpu, args.prove_result, args.runtime_shift)


if __name__ == "__main__":
    main()
