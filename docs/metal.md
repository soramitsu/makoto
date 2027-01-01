# Metal emission and tuning on macOS

`makotoc emit-metal` runs the package proof check before lowering the requested public function and its callees from typed Core. The new backend is experimental. Proof replay covers the Makoto source obligations. It does not verify the translation to Metal, Apple's compiler or the host's buffer bindings. Compare with independent reference output before using a generated kernel.

## Run the pixel example

Use a Mac with a working Metal device, Xcode Metal tools, Python 3.10 or later and the [prerequisites of the source build](../README.md#build-from-source). From the Makoto repository, run

```sh
tools="$PWD/target/metal-development"
sh toolchain/bootstrap.sh --snapshot
sh toolchain/driver/build.sh target/toolchain/makoto-seed "$tools"
export MAKOTOC_METAL="$tools/bin/makotoc"
out="$tools/pixels"
"$tools/bin/kamotsu" --package examples/metal-map/data build
examples/metal-map/data/target/debug/pixel_data "$out"
"$MAKOTOC_METAL" emit-metal --release --item pixels::opaque examples/metal-map > "$out/pixels.metal"
python3 -B tools/metal/autotune.py examples/metal-map \
    --compiler "$MAKOTOC_METAL" --item pixels::opaque \
    --inputs "$out/pixels.bin" --reference "$out/expected.bin" --out "$out/run"
```

The example packs three channels into an opaque ARGB pixel. The [Makoto generator](../examples/metal-map/data/src/main.mkt) writes 65,539 records so the last thread can have fewer items than its neighbors. It encodes the reference directly as four bytes per pixel. [Regression tests](../toolchain/package-tests/service-generators.sh) pin both files to the original Python output. The tuner reports the selected library, threadgroup width and items per thread. Read the full launch and evidence from `result.json` in the run directory. Launch the selected library's `mk_map` with `winner.threads` threads in groups of `winner.width`.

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

### Screening for register spills at a fixed ceiling

[residency.py](../tools/metal/residency.py) is an opt-in pass for checked Makoto device modules whose kernel has no explicit threadgroup or stack storage. The caller provides the same complete translation unit, input grid and output verification as for `launch.train`. Supply an unannotated reference first. Add alternatives from one or more equivalent Makoto lowerings of the same checked function.

```python
from tools.metal import native, residency

sources = {"default": metal_source}
sources.update(residency.variants(
    metal_source, "my_kernel", device, 128, items,
    chunks=(4, 8), carries=("left", "right"),
))
libraries, records = {}, {}
for name, source in sources.items():
    lib, pipeline = compile_kernel(name, source)
    libraries[name] = lib
    records[name] = native.inspect(
        archive_tool, lib, "my_kernel", pipeline, analyze=decode_body,
    )
library, report = residency.train(
    records, libraries, "my_kernel", device, 128, measure_sweeps,
    controls=("plain",),
)
print(report["winner"], report["best_capped"], report["excluded"])
```

Build `archive_tool` with `native.runner(output_directory)`. The target-specific `decode_body(body, arch)` callback must validate the full body through its final stop. Return an opcode count mapping in `ops`, the instruction count in `instructions`, a list of scratch accesses in `sites` and an access byte summary in `traffic_bytes`. Return `{"unsupported": reason}` on unfamiliar formats. A complete decode with no such accesses returns an empty list and empty byte mapping. The caller owns the accuracy of that classification. Without a decoder use `pressure.train`.

* [Batch scheduling](../tools/metal/stagger.py) changes how many consecutive statements execute per independent lane before the source switches lanes. Use only with the compiler's already alias-checked batches. It preserves each lane's statement order and skips unfamiliar helper bodies.
* [Word pairs](../tools/metal/word_pairs.py) expresses unsigned 64-bit addition using two 32-bit words and a carry on little-endian Apple GPUs. The alternatives compare the wrapped low sum with either input, check spare capacity before addition, use a vector sum or select the adjusted high word. Unsupported expressions keep their original lowering.
* [Exact grid specialization](../tools/metal/exact_grid.py) is off by default. `exact=True` removes a recognized tail check. Use it only when every call to that entry guarantees the specified grid, a zero origin and no extra threads. This promise concerns the entire dispatch and is independent of a fixed threadgroup size.

The pass excludes unknown, stack-using and threadgroup-using bodies. It times one representative per remaining native program, plus any requested diagnostic controls. A rejected control can be timed but cannot win. The baseline must pass inspection. The usual paired timing rule applies to the eligible builds. Only `winner` identifies the selected library. `best_capped` names a diagnostic alternative and can be slower. A compiler ceiling cannot establish physical register usage or GPU occupancy. Measure both throughput and active occupancy on the device.

### Scheduling live values across helper calls

[schedule_pgo.py](../tools/metal/schedule_pgo.py) adds an opt-in training pass for generated Metal on little-endian Apple GPUs. It starts from the checked, unannotated source. [Value scheduling](../tools/metal/value_schedule.py) recognizes repeated straight-line operations on fixed private arrays, validates each lane's index and follows reads and writes through the actual array arguments. It assigns new names to scalar results across calls, schedules backwards from the final outputs and emits each lane with literal indices. It skips unsupported call sequences.

The pass tries different dependencies for the carry of an unsigned sum. For complementary constant shifts it can express a pair of words as one wide input to a shift. This can turn several arithmetic instructions into a single native extract. The Metal compiler still determines instruction order, register allocation and any spills.

```python
from tools.metal import schedule_pgo

library, profile = schedule_pgo.tune(
    metal_source, "my_kernel", device, 128, build_and_inspect, measure_sweeps,
    limit=12,
)
selected_source = schedule_pgo.apply(
    metal_source, profile, "my_kernel", device, 128,
)
```

Use the same checked sweeps and native inspection as for the spill screen above. The build callback takes a tag and Metal text and returns the linked library path and its inspection record. Include the SHA-256 digest of the UTF-8 input in `source`. For each challenger supply `live.main` equal to the decoded main body digest. In `live.native`, provide the number of instruction boundaries in `boundaries`, the peak number of live general-register halves in `peak_halfwords` and the number of boundaries above 80 halves in `above_80`. Account for later consumers across branches, stores and atomics. Omit `live` on incomplete analyses. Use the baseline only when it passes scratch inspection.

The pass prioritizes lower peak pressure, then fewer instructions, then fewer boundaries above 80. It times up to `limit` distinct challengers plus the reference. Paired timings select the winner. Recompilation checks the original and emitted source digests, device, entry and launch width. Check the linked library against `profile["library"]` and the native program against `profile["native_text"]` before reuse. Refresh the profile after a toolchain or workload change. A static peak alone cannot establish occupancy.

### Reducing pressure around paired extracts

[extract_pgo.py](../tools/metal/extract_pgo.py) builds on the live-value scheduler. It can shorten the lifetime of a scalar used in the upper word of an unsigned sum. A value shifted left by 32 contributes zero to the low word, so the low word is unchanged and the high words can be added modulo 2³². The pass recognizes adjacent statements in the straight-line prefix of a generated `mk_entry`. It keeps the shift for any other consumers. The Apple compiler can then eliminate unused intermediates and read a grid coordinate close to its uses.

Use `exact=True` only when the host guarantees a zero-offset, one-dimensional `dispatchThreads` with exactly the guard's count on every launch of this entry. The API also requires the caller to pass `exact_dispatch=True` at generation, binding and replay. Omit exact specialization for a padded or variable grid. The grid size and the maximum threads per threadgroup are independent.

```python
from tools.metal import extract_pgo

plans = {
    "default": {"schedule": "right"},
    "exact": {"schedule": "right", "exact": True},
    "scalar": {"schedule": "right", "exact": True, "vector": False},
    "vector": {"schedule": "right", "exact": True, "vector": True},
}
target = entry, device, width
programs = extract_pgo.variants(
    metal_source, *target, grid, plans, exact_dispatch=True,
)
paths, rows = {}, {}
for key, program in programs:
    paths[key], rows[key] = build_and_inspect(key, program)
names, reasons = extract_pgo.shortlist(rows, *target, register_words=40)
library, timing = extract_pgo.residency.train(
    {key: rows[key] for key in names}, paths, *target, measure_sweeps,
)
key = timing["winner"]
binding = extract_pgo.bind(
    metal_source, *target, grid, plans[key], rows[key], exact_dispatch=True,
)
selected_source = extract_pgo.apply(
    metal_source, binding, *target, grid, exact_dispatch=True,
)
```

The example assumes the source matches the selected schedules. A missing pattern raises an error. The optional `edits` list uses tuples of shift distance, policy, period and zero-based phase within that distance. For example, `[(16, "low", 4, 2)]` expresses the first member of every fourth selected pair as two complementary unsigned shifts, starting with the third pair. Each element restarts the count. Independent edits use the original pairs and reject overlapping replacements. The optional `ceiling` uses a name from [launch.py](../tools/metal/launch.py).

Provide the same measurements and inspection records as above, including the highest zero-based register index in `analysis.highest_general_register`. Include the full tail and live execution mask when measuring pressure. The word budget prioritizes the shortlist. It cannot force register allocation. `finalist` identifies a low-pressure diagnostic build even when the paired timing decision keeps the reference. Check the regenerated library and native code against the binding before reuse. Measure occupancy separately on the target GPU.

### Placing unsigned carries with native feedback

[carry_sites.py](../tools/metal/carry_sites.py) identifies unsigned overflow tests in generated straight-line Metal. A site is the zero-based element index and the name of the scalar that holds the carry. The matcher checks that the wrapped sum and its two operands are defined in the same block. A comparison with the other addend tests the same overflow. Comparing an input with the complement of the other input removes the direct dependency on the sum. A zero-extended 64-bit addition can also supply the carry in its high word.

[carry_placement.py](../tools/metal/carry_placement.py) rewrites sites before device compilation. Some forms fuse a carry into the next addition and require a single use. [carry_pgo.py](../tools/metal/carry_pgo.py) can try the short carries, their competitors and both sets. The caller supplies two disjoint lists of sites mapped from a device listing of this exact source. Inspect the compiled result of each change. The Metal compiler chooses the physical locations and can reuse a vacated half for a different carry.

```python
from tools.metal import carry_pgo

target = entry, device, width
paths, rows, edits = {}, {}, {}
for key, changes, text in carry_pgo.variants(scheduled, short, competing):
    paths[key], rows[key] = build_and_inspect(key, text)
    edits[key] = changes
goal = dict(words=40, count=len(short))
names, reasons = carry_pgo.shortlist(rows, *target, **goal)
library, timing = carry_pgo.residency.train(
    {k: rows[k] for k in names}, paths, *target, measure_sweeps,
)
winner = timing["winner"]
binding = carry_pgo.bind(
    scheduled, *target, grid, edits[winner], rows[winner],
)
program = carry_pgo.apply(scheduled, binding, *target, grid)
```

Supply the same inspected records as for extract tuning. For each fully classified challenger, include the following additional data.

- `origin.located` counts uniquely traced short carries. `origin.changed` counts those assigned a different register half.
- `placement.main`, `placement.native` and `placement.highest` repeat the body digest, live summary and highest zero-based register index from that same build.
- `placement.slot_conflicts` counts carries in the original slot overlapping any value above the word budget. Include replacements. `placement.blocked` counts high values without a continuously free lower word. `placement.boundaries` counts instruction boundaries with any high value live.

The shortlist prioritizes the word budget, complete relocation, fewer conflicts than the starting count, and a lower register extent. The optional `finalist` function picks a diagnostic build by median time within that class. Use the paired training decision in `timing["winner"]` to choose the library. Repeat the upstream transformations and dispatch checks before replay. Check the linked library and native code against `binding["library"]` and `binding["native_text"]`. Measure occupancy using device counters.

### Keeping whole registers available

[whole_words.py](../tools/metal/whole_words.py) tests whether a compiled program's high values could share lower words without moving any existing lower assignments. Each interval begins at the definition and ends just before the final read completes. A new result can reuse a word read for the last time by that instruction. Only include a word in `continuous` if **both halves** are free for the entire interval. Account for every read, alias and intervening write, even an unused result.

```python
from tools.metal import whole_words

ranges = [
    dict(definition=5, last_read=11, word=40, halves=2, continuous=[4, 7]),
    dict(definition=9, last_read=14, word=41, halves=2, continuous=[4]),
]
solution = whole_words.assign(ranges, words=40)
assert solution == {"5": 7, "9": 4}
```

`assign` returns a simultaneous placement or `None`. It reserves an entire word for a half-width result as well. `diagnose` separates individually blocked values from a set of overlapping values whose choices conflict. A possible assignment describes the decoded live intervals. Only the device compiler chooses the actual register names.

[whole_schedule.py](../tools/metal/whole_schedule.py) uses traced carry lifetimes to propose rewrites near blocked ranges. Supply the exact incoming schedule and a map of unique carry sites to their definition and final read. Recompute liveness after each compile. [whole_pgo.py](../tools/metal/whole_pgo.py) screens distinct scratch-free variants, checks their joint assignments and prefers an actual fit within the word budget. Its `finalist` is a diagnostic choice. Use the paired timing winner and a workload benchmark for production decisions.

Include the same complete inspection and `live` records used for carry placement. The `placement` record contains `main`, `native`, `highest`, `boundaries`, `blocked`, the full `ranges` and `unused` lower word numbers. Store `assign` and `diagnose` results as `assignment` and `diagnosis`. For `avoid_mask`, repeat the assignment after removing word zero from every choice list. The screen recomputes the assignments. An empty set of high intervals has an empty assignment.

[whole_repair.py](../tools/metal/whole_repair.py) handles one remaining four-byte threadgroup store and reload at offset zero in a program with no explicit threadgroup storage. It verifies the listing against the native body, then uses the first complete extract pair inside the spill as a hint for a source ordinal. Device compilation can reorder instructions. Inspect all three alternatives and compare their outputs before selecting one. The example assumes `default` is an already verified spill-free reference. Keep the spilling program separate.

```python
from tools.metal import whole_repair, whole_pgo

target = entry, device, width
plans = {}
for key, plan, unit in whole_repair.variants(
    scheduled, *target, grid, spilling_plan, spilling_row, listing,
):
    plans[key] = plan
    paths[key], rows[key] = build_and_inspect(key, unit)
names, excluded = whole_pgo.shortlist(rows, *target, words=40)
library, timing = whole_pgo.residency.train(
    {k: rows[k] for k in names}, paths, *target, measure_sweeps,
)
winner = timing["winner"]
if winner in plans:
    binding = whole_pgo.bind(
        scheduled, *target, grid, plans[winner], rows[winner], words=40,
    )
    selected_source = whole_pgo.apply(scheduled, binding, *target, grid)
```

A plan contains a list of `[element, SSA name, policy]` entries in `changes`, an optional `extracts` list using the paired extract format and a `ceiling` from the launch tuner. Apply all upstream checks before reuse, particularly the exact dispatch guarantee. Compare the linked library and native text digests with `binding["carry"]` after recompilation. A ceiling is a compiler constraint. The host still supplies the launch width. Measure occupancy separately.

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
sh toolchain/check-tools.sh target/toolchain/makoto-seed cgen
sh toolchain/commands/check.sh --program "$tools/bin/kamotsu" makotoc
python3 -B -m unittest discover -s tools/metal
```

The GPU integration test runs when `MAKOTOC_METAL` points to the built compiler. It checks a cache replay and verifies that an incorrect reference cannot replace the prior selection.
