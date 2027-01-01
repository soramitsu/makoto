# Makoto runtime measurements

These measurements apply to specific Makoto workloads. A compiler check
measures the time to analyze a program. A prediction measures execution of
the compiled model. Neither predicts the time of an entire build or a
different application.

The baseline for the changed production modules was `3131247f8`. Both
sides used the same local bootstrap image on macOS ARM64, Apple Clang 21
and the same optimization level within each comparison. The uncompressed
seed C had SHA-256
`5db78503a2ffc599d238c15156fbbfa27198463c48bedf70be409fdeb9986d2e`.
A self-translation reproduced those bytes. The working tree already had
changes to the pinned compiler and its inputs, so the commit alone does
not identify this seed.

The host ran many other jobs. The table gives medians of CPU time (user
plus system) or retired instructions from `/usr/bin/time -lp`. The [raw
samples](samples.tsv) include wall time, peak resident memory and the
separate CPU times. The CPU timer displays hundredths of a second.
For short runs, instructions give a more precise measure of work. Wall
time varied substantially. Each ratio divides the before median by the
after median. Build time is excluded.

| Workload | Samples per version | Metric | Before | After | Ratio |
| --- | ---: | --- | ---: | ---: | ---: |
| Wasm copy fixture, 10,000 complete in-process runs | 3 | CPU seconds | 3.93 | 0.06 | 65.5× |
| Interpreter, 32 checked recursive sums over 3,000 elements | 3 | CPU seconds | 0.48 | 0.03 | 16.0× |
| Root prediction on a 4,096-vertex ring, 8 hops, 512 scalar and 512 three-head calls | 5 | CPU seconds | 0.79 | 0.06 | 13.2× |
| Rank codes on 53 recordings, 4 passes in each direction | 3 | CPU seconds | 0.49 | 0.03 | 16.3× |
| Scoring cutoffs and extremes on the same recordings | 3 | CPU seconds | 0.21 | 0.03 | 7.0× |
| Source to Core, all 1,281 stored cases | 3 | CPU seconds | 0.43 | 0.42 | 1.02× |
| Source to Core, 12 nested loops | 3 | Million instructions | 1,309.60 | 41.98 | 31.2× |
| Source to Core, 15 nested loops | 3 | Million instructions | 11,214.62 | 53.38 | 210.1× |
| Source to Core, 8 copies of the 15-loop case | 3 | CPU seconds | 5.38 | 0.02 | ≈269× |
| Source to Core, 1,024 nested record types | 3 | Million instructions | 2,510.10 | 71.29 | 35.2× |
| Core validation, 17 nested loops, accepted | 3 | Million instructions | 476.47 | 18.83 | 25.3× |
| Core validation, 17 nested loops, refused | 3 | Million instructions | 498.66 | 20.50 | 24.3× |
| Registry diff, 2,048 names, one version, full command | 6 | Million instructions | 2,454.8 | 704.9 | 3.5× |
| Registry diff, one name, 1,024 versions, full command | 6 | Million instructions | 2,225.7 | 356.8 | 6.2× |
| Solve 240 dependencies, lock accepted | 3 | CPU seconds | 1.38 | 0.22 | 6.3× |
| Same graph, late pin conflict | 3 | CPU seconds | 1.32 | 0.13 | 10.2× |
| Same graph, foreign registry | 3 | CPU seconds | 1.29 | 0.14 | 9.2× |

## Repeating a comparison

Run these commands in a POSIX shell from the repository root, with the
same self-hosted compiler for both builds. Use a fresh output directory and the same inputs for each. In an
original checkout, copy across the benchmark entry points before building
against the original modules. For the Wasm probe also use the updated
`wasm/build.sh` to select the benchmark. Compare stdout, stderr and exit
status separately from timing. In reports that include times, compare the
other fields.

```sh
seed=$PWD/target/toolchain/makoto-seed
out=$(mktemp -d)
bench=toolchain/maintainer/benchmarks
```

### WebAssembly generator

The [runner](../../wasm/wasm_run.mkt) now starts with a small list of
constants. It builds the hash index after 16 distinct constants. New
memory pages are zeroed in blocks. The [benchmark](../../wasm/bench.mkt)
reads the 158-byte fixture once. Each iteration loads and validates the
module, creates a machine, runs the generator and checks output names,
bytes and fuel. Fuel stayed at 5. Median instructions fell from 57.52
billion to 1.015 billion. Median user time was 3.89 → 0.06 seconds. The
separate CLI benchmark covered 11 one-shot invocations. Median instructions
per command fell by 20.9%, but median wall time rose from 16 to 23 ms. Both builds passed the same 383 cases and package checks.
All 33,576,001 bytes of case data, including diagnostics and fuel, matched.

```sh
sh toolchain/wasm/build.sh "$seed" "$out/wasm" makoto-wasm-bench
/usr/bin/time -lp "$out/wasm/makoto-wasm-bench" \
    crates/kamotsu/tests/fixtures/generator/copy.wasm 10000
sh toolchain/wasm/check.sh "$seed"
```

### Graph prediction

[Root prediction](../../learn/hidden_graph/network.mkt) validates the
whole graph and works backwards from the requested vertex. A fixed buffer
holds up to 16 vertices and 16 edges. Dense graphs, larger neighborhoods
and all-vertex output use the original propagation path. Scalar prediction
still needs no heap allocation.

The combined batch measured 14.80 → 1.05 seconds of wall time and 14.30
billion → 980 million instructions. User time was 0.78 → 0.06 seconds. Both
checksums matched in all five pairs. To reproduce the batch, keep the
[standalone benchmark](../../learn/hidden_graph/root_bench.mkt) and
select only the two eight-hop calls in a temporary entry point.

```sh
graph=toolchain/learn/hidden_graph
cp "$graph/data.mkt" "$graph/network.mkt" "$out/"
sed '/^fn main()/,$d' "$graph/root_bench.mkt" > "$out/roots.mkt"
cat >> "$out/roots.mkt" <<'MKT'
fn main() uses alloc, time, io {
    assert measure(4096,8,true,false,false,false,512) == Some(());
    assert measure(4096,8,false,false,false,false,512) == Some(());
}
MKT
sh toolchain/maintainer/reference-input.sh "$out/roots.mkt" "$out/src" \
    -- data network > "$out/roots.input"
"$seed" < "$out/roots.input" > "$out/roots.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$out/roots.c" -o "$out/roots"
/usr/bin/time -lp "$out/roots"
```

The full benchmark also exercises small, dense, star and all-output
controls. In a separate nine-pair run using a thread CPU clock in the
scratch benchmark, scalar and three-head prediction improved 13.73×
and 13.39× at eight hops. Two-hop prediction improved 6.74×. All-vertex
and small scalar medians increased 8.6% and 4.3%. Both bypass compaction.
Five longer pairs with the ordinary executable measured 0.37 → 0.34 user
CPU seconds for 1,024 all-vertex calls and 0.18 → 0.19 for 262,144 small
scalar calls. Both instruction counts changed by less than 0.5%. The `graph`,
`outputs` and `length` suites, sanitizer runs and 512 comparisons against
dense propagation passed.

### Ranking recordings

The [rank benchmark](ranks.mkt) snapshots 663,689 observations from the
Kepler, EEG and Parkfield transfer data. Timed runs include reading the
snapshot. Both the code assignment and scoring pass count observations
by rank and fall back to sorting for ranks outside the row bounds.
The two implementations agreed on 1,327,378 codes, 106 scoring records
and six invalid inputs. All 9,618 transfer rows matched the published
checksum. All four extrema studies matched their published results.
For the complete Kepler transfer study, a single comparison used
0.9% fewer instructions and 6.06 → 6.38 combined CPU seconds. Search still accounts
for most of that workload.

```sh
sh toolchain/learn/extrema/build.sh "$seed" "$out/ranks" "$bench/ranks.mkt"
"$out/ranks" crates/makoto-learn/examples/extrema/data r > "$out/data.bin"
"$out/ranks" "$out/data.bin" v > "$out/results.bin"
for mode in 0 c t
do
    /usr/bin/time -lp "$out/ranks" "$out/data.bin" "$mode"
done
sh toolchain/learn/extrema/build.sh "$seed" "$out/tests" tests
"$out/tests"
sh toolchain/learn/extrema/studies-check.sh "$seed"
```

Mode `0` measures loading, `c` computes codes and `t` scores the extremes.
Use `cmp` on the complete binary output from `v` for both builds.

### Interpreter

[Sequence ranges](../../interp/int_heap.mkt) retain the original sequence,
even for nested ranges. Empty ranges allocate nothing. Writes copy the
visible elements first. A small nonempty range can keep a large block
alive. Peak resident memory fell from 140.5 MB to 4.5 MB in the checked
recursive sum. The runs used 7.64 billion → 591 million instructions.
An independent batch using `facts` used 0.52 → 0.03 combined CPU seconds.
At 1,500 elements and 64 calls this was 0.25 → 0.04 seconds. At ordinary
lengths, 10,000 calls took 0.06 → 0.05 seconds. These are spec function
calls evaluated by the interpreter.

Both runners agreed on the eight golden programs, invalid ranges, cache
hits, exhausted budgets, incorrect sums and malformed requests. An
additional sanitizer run checked 5,984 ranges on vectors of lengths
1 through 32, including mutation of the original.

The interpreter quick checks used the rebuilt CLI and test binaries.
Unit tests, 1,803 stored requests, 85,240 operator comparisons, all eight
programs and the coverage checks passed. The quick suite stops on the
unchanged CLI parser's diagnostic for `test FILE --skip-contracts`.
It exits 2 with “a value is missing” where the fixture expects “unknown
option”. An earlier executable from a tree with the original interpreter
sources returned identical stdout, stderr and status. The remaining
reason and option reporting checks passed when run separately.

Use the module lists from [interp/check.sh](../../interp/check.sh) to
build its case runner and reuse the recursive case from the corpus.

```sh
here=toolchain/interp
eval "$(sed -n '/^std=/,/^done$/p' "$here/check.sh")"
OPTIMIZE=-O1 sh toolchain/build-tool.sh "$seed" "$here/cases.mkt" "$out/interp" \
    --std "$std" -- $modules "$here/int_facts" "$here/int_operators" "$here/int_tests"
file=toolchain/interp/cases/contracts.txt
{
    sed -n '/^\$[A-Z] /p' "$file"
    grep -B1 '^# recursive_spec_functions_and_their_limits$' "$file" | head -1
    sed -n '/^# recursive_spec_functions_and_their_limits$/,/^> set records /{ /^> set /p; }' "$file"
    i=0
    while [ "$i" -lt 32 ]
    do
        printf '%s\n' '> call main::f ([1;3000],3000)' 'held 1'
        i=$((i+1))
    done
} > "$out/recursive.txt"
/usr/bin/time -lp "$out/interp" check "$out/recursive.txt"
sh toolchain/interp/check.sh --quick "$seed"
```

### Front end and Core validator

The [source checker](../../front/fr_init.mkt) and [Core validator](../../validate/val_body.mkt)
each used to traverse a nested loop again after finding the same state at
its head. A stable analysis can reuse the exit state when a surrounding
pass already suppresses diagnostics. The final diagnostic pass still
runs. The Core validator also repeats a pass if it saw a jump to an
enclosing loop, emitted a diagnostic or changed a projection identity.
This leaves deeply nested loops with such jumps as a potential slow case.

The stand-alone validator passed 1,386 checks, including eight stored
programs and seven reference listings. Before and after produced identical
output, errors and statuses for both accepted and refused inputs. In
particular, malformed ghost spans still produced all five diagnostics.
At depth 12, the simple valid case used 32.11 → 17.94 million instructions.
At the same depth, a case retaining a vector length used 358.44 → 24.87
million and an invalidated length used 367.08 → 24.67 million.

With the initialization change alone and the original validator at
`-O2`, separate depth-12 `for` and `while` fixtures used 9.4% and 8.2%
fewer instructions on valid input. Their invalid counterparts used 91.6%
and 88.8% fewer. Both changes contribute to the improvement for deep
accepted sources.

The [type check](../../front/fr_sema.mkt) builds the by-value graph once
and uses the existing strongly connected component finder. It reports
cycles in declaration order. Types containing a cyclic type without
being part of the cycle get no spurious diagnosis.

[The workload generator](front.mkt) prints complete cases for the source
runner or the Core assembler. The `loops` and `records` cases measure
source analysis and canonical Core emission. The resulting programs are
never executed.

With all three changes together, the source runner produced the same
5,092,928 bytes of canonical Core and diagnostics on 1,281 cases. Both
sides used `-O1`. The full corpus used 3.418 → 3.414 billion instructions
and 0.43 → 0.42 CPU seconds. The common `cases.txt` control retired 76.58 million
instructions on both versions. The seven examples in `cases_packages.txt`
used 78.44 → 79.41 million. At 3, 6 and 9 loops, the instruction ratios
were 1.01×, 1.42× and 4.75×. For chains of 64, 256 and 512 record types
they were 1.21×, 3.56× and 10.53×. These controls show why the deep cases
are poor predictors of ordinary compilation time.

Eight copies of the 15-loop source ran in one process. Old CPU times
were 5.84, 5.38 and 5.22 seconds. New times were 0.02, 0.03 and 0.02
seconds. Treat the time ratio as approximate given the timer resolution.
Median instructions fell from 89.26 billion to 311 million. The runner
checked every copy and emitted the same Core bytes.

All stored cases, the array and review checks, and three damage controls
passed. The two added initialization tests ran successfully before the
unit suite stopped. Both builds fail in `fr_intrinsics_test::added_body`
when lowering a host contract with no registered function head. Both
also exit 101 on `cases_packages.txt mutants`, with identical stdout
(757 accepted and 1,086 refused), stderr and status. The checkout lacks
`front/runs.txt` and `front/cases_data.txt`, so the additional replay and
data mutation checks could not run. The reproducer below selects the
successful checks. Invoke `tests`, `mutants` and `runs` separately to
inspect those issues.

```sh
sh toolchain/build-tool.sh "$seed" "$bench/front.mkt" "$out/input" --std bytes
KEEP="$out/front" OPTIMIZE=-O1 sh toolchain/front/check.sh "$seed" programs cases noticed
"$out/input" loops 12 > "$out/loops"
"$out/input" records 1024 > "$out/records"
for name in loops records
do
    "$out/front/front" "$out/$name"
    /usr/bin/time -lp "$out/front/front" "$out/$name" core > "$out/$name.core"
done
for i in 1 2 3 4 5 6 7 8
do
    "$out/input" loops 15
done > "$out/batch"
/usr/bin/time -lp "$out/front/front" "$out/batch" core > "$out/batch.core"
cat toolchain/front/cases*.txt > "$out/corpus"
/usr/bin/time -lp "$out/front/front" "$out/corpus" core > "$out/all.core"
sh toolchain/validate/check.sh "$seed"
```

For a direct validator timing, use the module list from
[validate/check.sh](../../validate/check.sh). The `invalid17` case must
report a non-Boolean condition and exit 101.

```sh
tmp="$out/validation"
mkdir "$tmp"
here=toolchain/validate
std="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs"
modules="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types"
for m in print diag types spec flow profile body records graph items
do
    modules="$modules $here/val_$m"
done
sh toolchain/build-tool.sh "$seed" "$here/main.mkt" "$tmp/core-check" --std "$std" -- $modules
sh toolchain/build-tool.sh "$seed" "$here/cases.mkt" "$tmp/core-cases" --std "$std" -- \
    $modules "$here/val_asm" "$here/val_test_types"
"$out/input" core 17 > "$out/assembly"
for name in valid17 invalid17
do
    "$tmp/core-cases" emit "$out/assembly" "$name" > "$out/$name.json"
    /usr/bin/time -lp "$tmp/core-check" validate "$out/$name.json"
done
```

### Registry comparisons

The [registry comparison](../../sources/src_index.mkt) merges sorted names
and versions and reuses the release nodes. The version order for the diff
uses the original bytes. Parsing still orders releases by numeric version.
The 2,048-name case used an estimated 1,772.3 → 25.0 million instructions
in the comparison itself, after subtracting input preparation and dividing
by four calls. The complete command still reads, parses and seals both
indexes. Its median user CPU time fell from 0.22 to 0.04 seconds.
All 128 differential commands matched, including 56 refusals.

Build [diff_workload.mkt](../../sources/tests/diff_workload.mkt) with the
same module list as [sources/main.mkt](../../sources/main.mkt). Use the
same two files for each version of the command.

```sh
modules=toolchain/base/diag
for m in text names value toml digest semver codes schema report manifest files sources policy lock
do
    modules="$modules toolchain/certify/cert_$m"
done
for m in toml object git strict lock index catalog graph solve fetch control
do
    modules="$modules toolchain/sources/src_$m"
done
std="bytes little_endian path fs directory file_args decimal sha256 byte_index hex utf8 unicode git_tree file_snapshot file_buffer"
for m in main tests/diff_workload tests/solve_workload
do
    OPTIMIZE=-O2 sh toolchain/build-tool.sh "$seed" "toolchain/sources/$m.mkt" \
        "$out/${m##*/}" --std "$std" --host -- $modules
done
"$out/diff_workload" old 2048 1 > "$out/before"
"$out/diff_workload" new 2048 1 > "$out/after"
/usr/bin/time -lp "$out/main" diff "$out/before" "$out/after" > "$out/diff"
for times in 0 4
do
    /usr/bin/time -lp "$out/diff_workload" diff "$out/before" "$out/after" "$times"
done
sh toolchain/sources/check.sh "$seed"
```

### Dependency resolution

The [solver](../../sources/src_solve.mkt) summarizes active requirements
in one pass. It compares interned names in place, sorts only the names
needed for foreign registry diagnostics and recomputes the summary after
backtracking. Temporary space scales with interned names. Path-only
eligibility can still require another scan.

[The workload](../../sources/tests/solve_workload.mkt) creates 15 groups
of 15 components with overlapping dependencies and supplies matching
starting pins. Both runs used identical index code. The timings include
digest checks of local trees and exclude repository acquisition. Median
instructions fell from 18.31 to 1.86 billion for the lock, from 17.62 to
1.19 billion for the pin conflict and from 17.50 to 1.19 billion for the
foreign registry. The last two invocations must fail. The 18 measured
runs and 61 CLI comparisons, including 39 refusals, agreed on output,
diagnostics and exit status. The combined sources suite passed.

```sh
mkdir "$out/store"
"$out/solve_workload" make "$out/store" 15 > "$out/index"
/usr/bin/time -lp "$out/solve_workload" solve "$out/store" "$out/index" app > "$out/lock"
/usr/bin/time -lp "$out/solve_workload" solve "$out/store" "$out/index" app component1224
/usr/bin/time -lp "$out/solve_workload" solve "$out/store" "$out/index" foreign
```

## Private compiler variants

The repository keeps the qualified compiler sources and the snapshot
together. The experiments below stage new compiler inputs in private
directories. They do not affect the installed seed or claim new source
proofs. Each linked directory contains its own build, checks and timings.

* [Big integer division](../fast-division/README.md) processes one
  32-bit word per step for small divisors and skips quotient words known
  to be zero. With the private compiler, formatting 256 large decimal
  integers used 3.918 billion → 167 million instructions and 0.30 → 0.01
  user CPU seconds. General multi-word division improved by a smaller
  3.30× in instructions. The tests compared 2,481 records, signed and
  Euclidean cases, carry propagation, refusals and sanitizer runs.
* [Function lookup](../function-index/README.md) builds hash chains in
  unused catalog space. A 2,048-function common-prefix workload used
  73.34% fewer instructions. Self-translation used 7.45% fewer and took
  10.52 → 9.42 combined CPU seconds. A catalog just over capacity used
  1.31% more instructions. Eleven existing suites and nine differential
  refusals passed. All six translations of the original compiler frame
  matched the snapshot.
* [Record imports](../record-imports/README.md) tracks the owning module
  as the compiler scans import candidates. Seven syntax modules used
  13.51% fewer instructions. A dense fixture used 40.84% fewer and a
  sparse one used 0.07% more. All 18 translations matched. Checks covered
  overflow, scoped lookups and 17 refusals. The compiler reproduced its
  own C. This variant was measured separately.

As an additional check, a private tree combined the division and function
index experiments. With the previous compiler as the argument to
`sh toolchain/bootstrap.sh --seed`, two successive generations produced
identical C and executable bytes. The C had SHA-256
`51e5b52dccd12535e4e3bb06b88b06c1e1d32f67eb1b1be53ba7c3a532520ee6`.
The run stopped at that checkpoint, before the remaining bootstrap suites.
The private variants still require independent qualification for adoption.
