# Makoto runtime measurements, second pass

The [first pass](runtime-performance.md) was already present in the edited checkout at `1afe4be285d41c8f75ffee307e54dd943cc98fe622b03c646ec636a9ed422b67`. The baseline therefore includes the slice, module-dependency and registry work. These are incremental measurements. Ratios apply to the listed inputs. They cannot be multiplied to estimate application runtime.

## Benchmark summaries

The [benchmark helper](../tools/bench/src/main.mkt) reads the order and paired times from files, checks both columns and prints the full JSON report. I ran `summary 37 @sides @pairs` on 8,192 pairs per file. Each input used the same balanced order from `order 8192`. The command was timed from process startup through output, excluding compilation and fixture generation.

| Input | Package CLI, M cycles | Ratio | Seed-built CLI, M cycles | Ratio |
| --- | ---: | ---: | ---: | ---: |
| Mixed times | 2,509.63 → 20.87 | **120.3×** | 4,373.67 → 28.32 | 154.4× |
| Equal ratios | 1,849.01 → 16.70 | **110.7×** | 3,295.91 → 25.78 | 127.8× |
| Sorted times | 843.32 → 12.70 | **66.4×** | 1,925.62 → 14.64 | 131.6× |

The package CLI used the Makoto front end, default Core-to-C emitter and native ARM64 runtime. The seed-built CLI used the same command source with explicitly linked standard modules. In each build I ran three pairs per file, reversing the order for the second pair. All 36 processes returned success with empty stderr and identical stdout for each input across both build paths. Four invalid cases and one valid small control also matched. On the mixed package workload median retired instructions fell from 8.29 billion to 62.7 million.

The [standard library](../std/bench.mkt) now finds both middle ranks together with exact 128-bit cross products, preserves the first ratio on ties and validates nonzero times in bounded groups. Each JSON row is assembled in a 44-byte buffer, then copied once. Repeated checked appends used to revisit the growing output. The public command retains the original sample order and decimal text.

Three checks isolated the gains and the limits.

* Before changing the serializer, the median and validation changes together saved 7.35× in cycles on 8,192 mixed pairs. Formatting then reduced 588.79 to 23.03 million cycles on the same shape in a separate comparison.
* An input with both medians first and successive minima at the middle positions exposed a regression from 201.43 to 887.05 million cycles. Trying the first remaining observation once after a poorly balanced split reduced that to 11.12 million. Other adversarial orders can still force quadratic work.
* With dependencies held fixed, the final library driver used 4,509.33 → 23.73 million cycles for 8,192 mixed pairs (190×), 189.41 → 12.62 for duplicate-heavy inputs (15×), and 275.71 → 197.46 for 8,000 summaries of 16 pairs (1.40×). The smallest two-pair case improved only 1.04×. Sanitizer runs compared 7,698 outputs, 14 boundary summaries and 1,960 zero-time refusals. The formatter refused a 32,768-pair wide-decimal input under a 1 MiB allocation limit without printing a partial result.

## Other complete operations

| Workload | Before, M cycles | After, M cycles | Ratio |
| --- | ---: | ---: | ---: |
| Fit 512 paths of 4,096 vertices with contradictory labels | 11,605.77 | 415.75 | 27.9× |
| Fit 192 rings of 4,096 vertices with recoverable labels | 3,863.88 | 221.24 | 17.5× |
| Resume 32,768 saved points, descending | 963.41 | 18.78 | 51.3× |
| Resume 32,768 points, shuffled | 562.88 | 76.24 | 7.38× |
| Resume 32,768 sorted points 20 times | 413.66 | 98.41 | 4.20× |
| Core evaluator, two unshared map clauses of 8,192 inserts | 710.51 | 22.23 | 32.0× |
| Core evaluator, two unshared set clauses of 8,192 inserts | 370.27 | 20.89 | 17.7× |
| Core evaluator, 32 map clauses of 999 inserts at default depth | 197.44 | 31.10 | 6.35× |
| Core evaluator, two memoized map calls of 8,192 inserts | 730.77 | 722.07 | 1.01× |
| Compute a report on a constructed 1,024-package review graph | 390.10 | 265.52 | 1.47× |
| Compare 8,640 published solver observations with the full package CLI | 169.26 | 80.42 | 2.10× |

**Graph fitting.** [Final scoring](../toolchain/learn/hidden_graph/search.mkt) reuses a bounded incoming neighborhood for root-only outputs. Dense and oversized neighborhoods fall back to full propagation. Median user CPU fell from **4.61 to 0.15 seconds** on the 512 paths. All 16,822 model words agreed across the fit cases, excluding only the separate elapsed-time line from output comparisons. Thirteen invalid inputs were rejected. The full `toolchain/learn/hidden-check.sh` passed. The gated control used 8.2% more cycles with a change below 0.1% in instructions.

**Saved searches.** [Index construction](../toolchain/learn/big/index.mkt) detects monotone order and sorts other row IDs in place. Measurements still determine the first best point, bounds and stop precedence in their original order. The two signed coordinates include integers wider than 128 bits. All 21 process pairs agreed, including duplicate, out-of-bounds and truncated histories. The updated replay binary passed 48 tests.

**Interpreter.** [Insertion](../toolchain/interp/int_eval.mkt) can grow a uniquely owned sorted block when the key belongs at the end. Memoized calls retain earlier blocks and descending insertions still copy. The large clauses require a raised depth limit. The bounded candidate filter with 23 inserts improved 1.19×. The map and set clauses still consumed exactly 90,125 and 81,932 steps each.

Both builds passed unit tests, 85,240 operator comparisons, 2,277,120 byte comparisons and 1,865 stored requests in 16 files using the modules and commands from [the interpreter suite](../toolchain/interp/check.sh). The extra untracked `loans.txt` failed identically in both frozen trees. Case `main::four` produced `main::four#s3.bounds.1` at step four where the fixture expected an array. This left 25 of 26 passing and status 1. The fixture was left unchanged.

**Package review.** [Interface collection](../toolchain/learn/review/interfaces.mkt) over 768 modules twice took 342.14 → 15.85 million cycles without specifications (21.6×) and 405.48 → 85.30 with sealed specifications (4.75×). The report above uses precomputed inventory and interface records. A first implementation raised report peak footprint from 4.56 to 11.78 MB. The [single-reservation helper](../toolchain/learn/review/graph.mkt) retained the zero-content postcondition and used 4.50 MB. All six orderings of the three builds matched. The reserve refusal and public review checks passed.

**Solver comparison.** [The comparison tool](../examples/learn-minimize/scaling/compare/src/main.mkt) orders collected row indices in place while preserving tie order. The seed could not compile the existing array-valued record directly. The table uses the original packages built with the Makoto front end and Core C emitter. Both builds passed the seven-report suite, both solver orders and 12 refusals. All 24 timed runs matched.

## Front end

The combined tests include parsing, checking, producing the answer and comparing it with expected output. The table gives medians of three alternating pairs.

| Generated source | Before, M cycles | After, M cycles | Ratio |
| --- | ---: | ---: | ---: |
| Call with 16,384 array elements read from locals | 3,496.86 | 1,654.33 | 2.11× |
| 8,192 functions with eight references each | 610.61 | 315.19 | 1.94× |
| 8,192 local bindings | 143.83 | 31.74 | 4.53× |
| Descending recursion cycle, 16,384 members | 387.86 | 137.01 | 2.83× |
| Table referring to 16,384 constants | 2,041.78 | 1,768.67 | 1.15× |
| 256 calls with 16 array elements | 220.36 | 205.49 | 1.07× |
| 256 packages with 16 locals | 66.29 | 57.76 | 1.15× |
| Ascending recursion cycle, 8,192 members | 70.61 | 72.71 | 0.97× |

Both runners passed the unit tests, 2,323 cases and three damaged-file controls. All 12 generated inputs agreed on output, diagnostics and status in both print and Core modes. Reference mode prints references even when Core is requested. The recursion and overlap cases deliberately exercise errors. The front-end runners were frozen before later standard-library changes. The final shadow regression also ran separately.

Focused timings isolate individual routines, some with reduced compiler state.

* [Loan checks](../toolchain/front/fr_exec_loans.mkt) can skip pair searches on compatible accesses. Two checks of 8,192 reads took 960.68 → 7.83 million cycles (123×). Shared loans took 1,194.93 → 7.50 (159×). The differential tests compared verdicts and ordered diagnostic JSON on 20,437 logs.
* [Cycle ordering](../toolchain/front/fr_flow.mkt) reuses component storage for large unordered cycles. Twenty-four descending cycles of 8,192 vertices took 1,570.3 → 29.7 million cycles (52.9×). All 69,653 differential graphs agreed. Acyclic and tiny controls used 4.0% and 3.3% more cycles.
* [Reference collection](../toolchain/front/fr_facts.mkt) indexes exact file and span keys, keeping the last definition. With 16,896 records and 73,728 queries, lookup including construction improved 44.6× and the reference routine improved 10.4×. The unindexed fallback was exercised without injecting allocation failure.
* [Scopes and shadow counts](../toolchain/front/fr_body.mkt) add indexes to large bodies. Resets undo the newest bindings while retaining shadow counts. A replay of repository lookups improved 2.00×. Eight mixed names and 128 newest-only names took 4.7% and 11.3% more cycles. Declaring and binding 4,096 names three times improved 16.3× over indexed scopes alone. Tests covered reset, collisions, sparse IDs, randomized traces and missed reservations.

## Library and encoder measurements

* [Byte search](../std/bytes.mkt) checks the first eight starts directly and splits the remaining candidates into bounded ranges. A 4 KiB single-byte miss took 334.92 → 8.99 million cycles (37.3×), and a late CRLFCRLF took 338.69 → 8.90 (38.1×). Both compiler modes passed 157,838 comparisons each. Against the initial tail filter, very short checked scans used up to 14.5% more cycles.
* Matching 8 KiB values 128 times took 242.52 → 12.01 million cycles (20.2×). Prefix and suffix comparisons also reuse the bounded comparison helper. A mixed replay using compiler source lines improved 2.21× in both modes. Checked first-byte misses cost less than one additional cycle per call. Both modes passed 354,328 input pairs against an independent loop.
* [Byte patterns](../std/byte_pattern.mkt) skip failed starts only when the first greedy run guarantees the same suffix failure. Four failed searches for `x@w@=` on 4,096 copies of `x` took 252.22 → 9.64 million cycles (26.2×). Five APIs were checked across 824,148 text-pattern visits. A required-digit failure control took 2.6% more cycles.
* [Environment snapshots](../std/env.mkt) reserve a single buffer of the probed length. Four synthetic 32 KiB reads took 250.35 → 9.29 million cycles (26.9×). A 4 KiB value improved 14.7× and a one-byte value improved 1.08×.
* The [sequence encoder](../toolchain/learn/sequence/encoder.mkt) computes pooled outputs directly for eligible one-layer nonnegative models. Across 320 calls with 4,096 vertices and edges, local-only weights improved 13.0×, constant weights 22.5× and mixed nonnegative weights 6.19×. Signed and deeper models retain the general path. The sequence suite and sanitizer comparison passed, including 54,625 successful cases and 15,919 refusals.

## Verification and reproduction

Paired builds used frozen copies of the edited checkout and identical dependencies within each comparison, except for the changes under test. The machine was a shared M4 Max with Apple Clang 21.0.0 at `-O2`. Load sometimes exceeded 800 on 16 logical CPUs, so elapsed times include substantial scheduling delays. Ratios divide separately computed medians of process cycles from Darwin `/usr/bin/time -l`. User CPU times are rounded to 0.01 seconds. Small measurements can round to zero. The decompressed C snapshot SHA-256 was `eb42cef470e64f91c24ef6af32dcc2dec1eb462f87abc1f44204b3b8f15273eb`. The saved seed executable SHA-256 was `f79de94c0a34353a7d2001db717ad385c231c95171a9bc43faa6b11f65183e30`.

The seed and checked entry both passed the combined standard-module tests, with identical 1,145-byte output, empty stderr and success status. The package front end also accepted `tools/bench` (20 sources) and a package importing all four changed modules (16 sources) with `emit-core --std "$PWD/std"`. The new tests bind borrowed results before assertions. This avoids the E0114 package error that the seed alone missed. No full bootstrap, proof replay, release qualification or installed standard-library snapshot update was performed.

### Reproduce the package summary

Use an immutable `makotoc` and `emit` built with `KEEP="$bin" sh toolchain/front/check.sh "$seed" makotoc` and `sh toolchain/cgen/build.sh "$seed" "$bin/core-emit-c"`. Set `before` and `after` to absolute paths to the frozen roots. Run from the updated tree on Darwin ARM64. The [generator](../tools/bench/summary_inputs.mkt) reproduces the three timed inputs byte for byte.

```sh
set -eu
tmp=$(mktemp -d)
rt=crates/makoto-cgen/src
sh toolchain/build-tool.sh "$seed" tools/bench/summary_inputs.mkt "$tmp/gen"
for side in before after; do
    root=$before
    if [ "$side" = after ]; then root=$after; fi
    "$bin/makotoc" emit-core --std "$root/std" "$root/tools/bench" > "$tmp/$side.core"
    "$bin/core-emit-c" "$tmp/$side.core" > "$tmp/$side.c"
    cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -I "$rt" "$tmp/$side.c" \
        "$rt/rt_sched.c" "$rt/host_io.c" "$rt/host_net.c" "$rt/rt_switch_arm64.S" -o "$tmp/$side"
done
"$tmp/before" order 8192 | tr -d '[]' > "$tmp/sides"
for shape in m t s; do
    "$tmp/gen" "$shape" > "$tmp/pairs"
    for side in before after; do
        /usr/bin/time -l -o "$tmp/$shape.$side.time" "$tmp/$side" summary 37 \
            "@$tmp/sides" "@$tmp/pairs" > "$tmp/$side.out" 2> "$tmp/$side.err"
        test ! -s "$tmp/$side.err"
    done
    cmp "$tmp/before.out" "$tmp/after.out"
done
```

### Reproduce the front-end workload

Run these commands from each frozen source root, using a different fresh absolute `bin` for each and the same immutable `seed`.

```sh
KEEP="$bin" OPTIMIZE=-O2 sh toolchain/front/check.sh "$seed" programs tests cases noticed
```

From the updated tree, set `before` and `after` to the two binary directories. The [generator](../toolchain/front/runtime_bench.mkt) takes mode, size, reference width and number of packages.

```sh
set -eu
tmp=$(mktemp -d)
sh toolchain/build-tool.sh "$seed" toolchain/front/runtime_bench.mkt "$tmp/generate"
"$tmp/generate" l 16384 1 1 > "$tmp/input"
"$before/front" "$tmp/input" print > "$tmp/cases"
"$after/front" "$tmp/input" print > "$tmp/actual"
cmp "$tmp/cases" "$tmp/actual"
for side in before after; do
    runner="$before/front"
    if [ "$side" = after ]; then runner="$after/front"; fi
    "$runner" "$tmp/input" core > "$tmp/$side.core"
    /usr/bin/time -l -o "$tmp/$side.time" "$runner" "$tmp/cases" > "$tmp/$side.out"
done
cmp "$tmp/before.core" "$tmp/after.core"
cmp "$tmp/before.out" "$tmp/after.out"
```

Other timed arguments were `r 8192 8 1`, `s 8192 1 1`, `d 16384 1 1`, `q 16384 16384 1`, `l 16 1 256`, `s 16 1 256` and `u 8192 1 1`. The additional correctness inputs were `a 16384 1 1`, `b 256 1 1`, `c 128 4 1` and `d 8 1 1`.
