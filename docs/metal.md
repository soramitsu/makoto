# Metal emission and tuning on macOS

`makotoc emit-metal` runs the package proof check before lowering the requested public function and its callees from typed Core. The new backend is experimental. Proof replay covers the Makoto source obligations. It does not verify the translation to Metal, Apple's compiler or the host's buffer bindings. Compare with independent reference output before using a generated kernel.

## Run the pixel example

Use a Mac with a working Metal device, Xcode Metal tools, Python 3.10 or later and the normal Makoto Rust prerequisites. From the Makoto repository, run

```sh
export CARGO_TARGET_DIR="$PWD/target/metal-development"
cargo build --locked --release -p makotoc
export MAKOTOC_METAL="$CARGO_TARGET_DIR/release/makotoc"
out="$CARGO_TARGET_DIR/pixels"
python3 -B examples/metal-map/data.py "$out"
"$MAKOTOC_METAL" emit-metal --release --item pixels::opaque examples/metal-map > "$out/pixels.metal"
python3 -B tools/metal/autotune.py examples/metal-map \
    --compiler "$MAKOTOC_METAL" --item pixels::opaque \
    --inputs "$out/pixels.bin" --reference "$out/expected.bin" --out "$out/run"
```

The example packs three channels into an opaque ARGB pixel. The independent Python encoder writes 65,539 records so the last thread can have fewer items than its neighbors. The tuner reports the selected library, threadgroup width and items per thread. Read the full launch and evidence from `result.json` in the run directory. Launch the selected library's `mk_map` with `winner.threads` threads in groups of `winner.width`.

## Choose the interface

* A standalone map invokes the same function for independent records. Bind a read-only array of input words at buffer 0, one output word per record at buffer 1 and the record count as a 32-bit unsigned constant at buffer 2. Dispatch the ceiling of the record count divided by `--items-per-thread` (1, 2 or 4). The shader checks the last record. Map input records are contiguous little-endian 32-bit words in argument order. Fixed arrays use consecutive elements. A `u64` or `usize` occupies a low word followed by a high word. Use 0 or 1 for bool, and zero-extend smaller unsigned values. A parameterless function consumes one unused word per record. The map accepts at most 4,096 words per input and returns bool, u8, u16 or u32.
* `--device-function` emits inline functions ending in `mk_entry`. Supply the Metal standard library and namespace in the surrounding shader. Pass scalars by value and flat arrays through `thread` pointers. The caller owns initialization, bounds, lifetime and exclusive mutable access. The device function may return a 64-bit word or unit and may take mutable array arguments. Wrap separate emissions in distinct namespaces when combining them.
* `--library-json` emits the `makoto-metal-1` object containing source, entry name, ordered parameters, return type, operation count and map geometry. `--unroll` requests loop unrolling from the Metal compiler. It is a hint.

The backend accepts total, effect-free code using booleans, unsigned fixed-width integers through u64, 64-bit usize, fixed arrays, branches, loops and direct calls. Entry points must have no caller preconditions. Unsupported types or operations, including aggregate equality, signed arithmetic, recursion and slices, stop emission.

## Automatic lowering on Apple GPUs

Makoto expands small fixed array initializers and copies up to eight elements directly. The [fixed loop pass](../crates/makoto-cgen/src/metal/fixed.rs) also recognizes unsigned counters with an immediately preceding literal start, a literal upper bound, and a single checked increment of one. It emits the exact iterations, including the last increment and final condition test. Eligible loops have at most eight iterations and at most 512 expanded body statements. Data-dependent loops, branches inside the loop, calls, early exits and extra cursor writes keep the ordinary loop path. No annotation is required. The optional unroll hint still applies to remaining loops.

The pass also recognizes adjacent complementary shifts of the same unsigned 64-bit value joined by a bitwise OR. It uses two 32-bit words on Apple Silicon. A rotation by 32 swaps those words without shifting either word by its width. This transformation leaves the original shift results available to any other users.

## How selection works

The [probe](../tools/metal/runner.mm) queries device and per-pipeline limits. The [model](../tools/metal/model.py) filters illegal widths, then scores full SIMD groups using a static operation estimate, input/output sizes, tail utilization, and thread and scratch memory limits. The operation estimate counts each emitted copy of the loop body. These estimates cannot measure register spills, cache behavior or actual resident group counts.

The [tuner](../tools/metal/autotune.py) considers three batch sizes and both loop modes, skipping identical source for a given batch size. It gives each distinct shader one model-ranked width before spending the rest of `--budget` on other widths. The lowest median wins among measured configurations. The runner excludes warmups and uses GPU timestamps. Every measured variant must agree with the supplied reference. Measurements alternate randomized and reversed orders. A finite search cannot guarantee the globally fastest shader.

A second invocation with the same identities checks the cached measurements and reruns the winner for validation. Use `--refresh` to repeat the search. Treat the output directory as a build directory. A successful run publishes the selected Metal source and library by digest, then replaces `result.json`. Retain that file together with its named artifacts.

For applications with custom kernels, call `tune(device, pipelines, items, identity, measure, cache, ...)` from Python. Identify the compiler, worker, inputs and reference in `identity`. Supply per-item estimates and the compiled library identity for each pipeline. The callback receives a candidate and round index. Check the full result against the same independent reference for that round before returning elapsed nanoseconds and an output fingerprint. For such callbacks the objective can be full application wall time.

## Profile-guided compilation

Use [the profile driver](../tools/metal/pgo.py) to feed timings back into `makotoc`. The default invocation of `emit-metal` is unchanged. With the environment and input files from the pixel example, run

```sh
python3 -B tools/metal/pgo.py examples/metal-map \
    --compiler "$MAKOTOC_METAL" --item pixels::opaque \
    --inputs "$out/pixels.bin" --reference "$out/expected.bin" --out "$out/pgo"
```

The driver writes `result.json` with the profile, Metal source and library filenames, threadgroup width, items per thread and median nanoseconds. Use the map ABI above. Run the same command with `--reuse` to check the existing profile, rebuild and recheck the selected kernel. Remove `--reuse` to retrain.

1. `emit-metal --release --item MODULE::FUNCTION --profile-generate PACKAGE` checks the program once and emits a `makoto-metal-variants-1` bundle. Source-identical variants are coalesced. Choices include small array loads, loop hints, alternative implementations of eligible unsigned rotations and, for maps, one, two or four items per thread. Omit explicit unroll and batch flags in both profiling modes.
2. The driver compiles each distinct map, inspects the entry and reachable functions in [Apple IR](../tools/metal/air.py), and ranks legal widths. AIR statistics count each reachable function once. They cannot establish dynamic instruction counts, physical register spills or execution time. The driver includes the ordinary compiler output, limits the measured configurations to `--budget`, and checks each output against the independent reference. Each round records the median of `--reps` GPU samples. Use at least three rounds.
3. `emit-metal --release --item MODULE::FUNCTION --profile-use FILE --library-json PACKAGE` repeats proof checking, regenerates the candidates, checks the profile and emits the fastest measured implementation by median time. Ties follow record order. The returned `profile.width` specifies the launch width. Without `--library-json` this command writes Metal source only. The driver relinks it, checks the measured library digest and reruns the result.

For custom applications, add `--device-function` in both passes. Use the `entry` field to bind each candidate. The normal `mk_entry` uses thread arrays. The optional `mk_constant` accepts immutable input arrays in the constant address space when their combined length is at most 64 elements. Mutable arrays still use thread pointers. The host must supply the matching bindings. Record the linked application's measurements using `record`, `feedback` and `apply` in the driver. Each record needs one positive integer duration in nanoseconds and one matching reference digest per round. Use the same inputs across candidates within each round. Include the default candidate. Store program, host, compiler, toolchain and input identities, then revalidate the linked winner independently on held-out work.

The standalone compiler checks the Core, item, ABI, variant set, baseline, sample structure and agreement of recorded digests. It always emits its own code. It cannot authenticate timings or identify the target GPU offline. The driver checks workload and device identities and verifies actual output. Keep profiles with the build that produced them. Retrain after a change in workload, compiler, bindings or hardware.

## Tuning a kernel with a fixed launch size

Use [launch.train](../tools/metal/launch.py) after applying a device-function profile and binding the generated function into its caller. The adapter supplies the final Metal translation unit. The tuner generates a family of per-entry threadgroup limits, compiles them, and returns the fastest measured source and library. It always includes the unmodified build. Other entry points keep their original code.

```python
from tools.metal import launch

text, library, report = launch.train(
    metal_source, "my_kernel", device, width=128, grid=items,
    build=compile_kernel, measure=measure_sweeps, fine=True,
)
print(report["winner"], report["medians_ns"])
```

Use the thread count for `grid`, including any adjustment for items per thread. Keep the actual one-dimensional dispatch width fixed across the entire measurement. A label such as `max512` gives Metal a compile-time ceiling of 512. The example still dispatches at 128. Apple describes [how the ceiling can affect resource use](https://developer.apple.com/videos/play/tech-talks/10580/). Measure occupancy with [GPU counters](https://developer.apple.com/documentation/xcode/finding-your-metal-apps-gpu-occupancy) if needed. The pipeline limit alone cannot tell you how many threads are active.

* `compile_kernel(name, text)` writes a separate library for each name and returns its path and the dictionary from `autotune.probe(runner, library, entry)`. Use a plain `kernel void my_kernel(` declaration starting in column one. The tuner rejects existing threadgroup size attributes.
* `measure_sweeps(libraries)` receives all library paths by name. Return an ordered dictionary per sweep mapping each name to a pair of positive integer nanoseconds and a nonempty digest of the validated output. Compare the output with an independent reference. Use matched inputs within each sweep, shuffle the order, then reverse it for the next sweep. Include at least two pairs. Keep compilation and validation outside the timed interval.
* The default step between ceilings is the launch width. Set `fine=True` to use the device SIMD width instead. To confirm a shorter list on fresh data pass, for example, `shortlist=["max512", "max736"]` with `fine=True`. The baseline wins exact ties.
* Opt in to `exact=True` only with a Metal toolchain supporting `required_threads_per_threadgroup`. The tuner omits this build for grids with a partial last group. A selected fixed-size pipeline must keep that exact threadgroup shape and use full groups on later launches too.

### Selecting by device code and paired timings

Use [pressure.train](../tools/metal/pressure.py) when many threadgroup limits compile to the same instructions. This optional step works on the final Metal translation unit. It keeps the actual launch fixed and chooses the compiler limit independently. It accepts the same build and measurement callbacks as `launch.train`.

```python
from tools.metal import pressure

text, library, report = pressure.train(
    metal_source, "my_kernel", device, width=128, grid=items,
    build=compile_kernel, measure=measure_sweeps, fine=True,
)
print(report["groups"], report["pair_wins"], report["winner"])
```

1. On the target Mac, [archive.mm](../tools/metal/archive.mm) compiles one entry per [Metal binary archive](https://developer.apple.com/documentation/metal/metal-binary-archives) and requires a cache hit when reloading it. [native.inspect](../tools/metal/native.py) checks the pipeline and fingerprints the entire executable text, including the prologue. It uses the command-line tools from Xcode. No disassembler is needed.
2. The tuner groups builds by executable text, entry offset, SIMD width and static threadgroup allocation. It measures the first member of each group, preferring the unannotated baseline. If all builds match, it also times the ceiling at the actual launch width. This is a screening heuristic. Resource metadata and performance can still vary within a group. Only a timed, output-checked library can win.
3. Each adjacent pair of sweeps must use reverse order. A challenger must beat the baseline on summed time in at least three quarters of the pairs. The lowest median among qualifying builds and the baseline wins, with ties favoring the baseline. This stability rule is a selection heuristic. Check throughput on fresh inputs before deployment.

The pass is opt-in and builds every variant. It saves timing work when compilers emit duplicate programs. It requires a single native Apple GPU slice and a recognizable compute entry. An unsupported archive or changed library stops the pass. Use `launch.train` for other targets or to measure the full list. To reuse trusted records from the same system and toolchain, pass `inspect(library, entry, pipeline)` returning the complete `native.inspect` record. Refresh after changing hardware, OS, compiler, library, launch or workload.

## Scheduling independent arithmetic

Add `--schedule-arithmetic` to both profiling passes or to the Python profile driver. Device-function callers pass `schedule_arithmetic=True` to `pgo.emit` and `pgo.apply`. This mode keeps the ordinary baseline and the default rotation lowering. It explores two scheduling choices at widths two and four. The width here counts independent sequences in a single thread. It does not change the launch dimensions.

* `interleave2` and `interleave4` place corresponding operations from separate iterations next to each other. The compiler requires a small, fixed loop with a complete group, direct accesses at the current index and no scalar dependence across iterations. Each iteration retains its own temporary values. Updates, the final test and values visible after the loop are preserved.
* `calls2` and `calls4` combine adjacent calls to the same straight-line procedure, including small fixed loops. All arguments must be whole arrays. Mutable arguments must be separate arrays owned by the caller, with no other reads or writes through another argument in the group. Read-only arguments can repeat.

Ineligible code keeps the original order. Both modes retain the original per-sequence arithmetic. Apple may compile several source orders to the same library. For custom workloads, compare linked library digests at the same launch settings before deciding what to time. Include the default baseline in the feedback.

Use [dependencies.inspect](../tools/metal/dependencies.py) with an AIR path and an entry name to check the intermediate code. It reports the longest unit-cost arithmetic dependency chain within one function, the count of adjacent dependent arithmetic operations, and peak live temporary values in printed order. A lower adjacent count can coexist with an unchanged critical path. The analysis omits loop backedges, memory dependencies and interprocedural paths. Only matched timings on the intended device can establish a speedup.

## Profiling mixed rotations

Use `--mixed-rotations` on both `emit-metal` profiling passes or on `tools/metal/pgo.py`. Callers of `pgo.emit`, `pgo.apply` and `pgo.train_map` can pass `mixed_rotations=True`. Choose one profiling mode per training run. Existing rotation and scheduling profiles keep their original candidate sets.

This mode evaluates equivalent instruction sequences for recognized unsigned 64-bit constant rotations. The compiler expresses an exact 32-bit turn as a word swap. It classifies other distances by the shift remaining within a 32-bit word.

| Remainder | Available lowering |
|---|---|
| 1 or 31 | Vector shifts or paired scalar shifts |
| 16 | Vector shifts, paired scalar shifts or a four-halfword shuffle |
| Other nonzero values | Vector shifts or paired scalar shifts |

The ordinary vector baseline comes first. The combinations yield up to 12 choices per input, loop and batch configuration. `funnel` in a policy name means paired scalar shifts that the Metal optimizer can fuse into funnel shifts. The actual compiled operations depend on the toolchain. Source-identical variants are combined. The Python map driver also collapses identical libraries with the same input stride and items per thread before timing.

Use `dependencies.inspect_sensitivity(path, entry)` to interpret the compiled path. It reports the same baseline as `inspect`. The extra `sensitivity` field includes depth counting lane inserts and extracts, depth with free shuffles, and separate counts of 32-bit and 64-bit scalar funnel intrinsics. Each depth is recomputed from the dependency graph. A lower static depth can still take longer on the GPU. Choose the launch by matched timings and check on separate inputs.

## Fixed-size output records

Custom Metal callers sometimes pack a device function's results into several small records and reserve a destination for each one. Pass `--device-function --record-sink 2x7` to emit a writer for two records of seven unsigned 32-bit words. Both dimensions must be positive, with at most 64 words in total. This flag is opt-in. Include the same shape in profile generation and profile use. The writer participates in the source and variant digests. Python callers pass `record_sink="2x7"` to both `pgo.emit` and `pgo.apply`.

The [record writer](../crates/makotoc/src/metal/records.rs) emits a literal offset for every store. The adapter owns packing, destination selection, capacity checks and synchronization. For example, a caller can use the following sink for a contiguous 14-word output span.

```metal
struct Output {
    device uint *base;
    device uint *reserve(thread const uint *row, uint index) const thread {
        return base + 7u * index;
    }
};
// Inside the caller, packed is a fully initialized thread uint[14].
// destination points to 14 writable words owned by this work item.
Output sink{destination};
mk_store_records(packed, sink);
```

The sink receives a pointer to the current record and its zero-based index. Return a pointer to a writable span of the requested width, or `nullptr` to skip just that record. The writer calls `reserve` once per record in order and completes each accepted copy before the next call. The compiler checks the input extent through the emitted Metal array reference. The host is responsible for the validity and lifetime of all destination spans.

For small private arrays, expose the packing code to the same Metal compilation unit and inline the producer into the caller. Inspect the entire entry with `air.inspect` to see whether the compiler eliminated the temporary. Reduced private array sizes alone do not predict execution time. Include the cost of packing and writing in the training workload. The [pixel test](../tools/metal/test_records.py) demonstrates reservations, skipped records and order checks.

## Checks

```sh
cargo test --locked --release -p makoto-cgen -p makotoc --lib --bins
python3 -B -m unittest discover -s tools/metal
```

The GPU integration test runs when `MAKOTOC_METAL` points to the built compiler. It checks a cache replay and verifies that an incorrect reference cannot replace the prior selection.
