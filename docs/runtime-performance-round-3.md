# Makoto runtime measurements with the proof-closed library

The strongest repeatable win from the [second pass](runtime-performance-round-2.md)
is the complete benchmark summary command. It took **119.7× fewer CPU cycles**
on 8,192 mixed pairs after the library proof work. Pattern search also cleared
10× in a native package. Several earlier results depended on the compiler
path and data distribution. There is no single application-wide multiplier.

## Comparison method

The runs used the shared Apple M4 Max, Darwin arm64, Apple clang 21.0.0 and
the self-hosted Makoto tools. The source checkout already contained changes
on top of `1afe4be285d4`. Each new experiment froze the working files before
editing its target. Each library rerun substituted the original implementation
from the previous study into a copy of the current dependencies. The summary
rerun substituted both `bench` and `bytes`. All measurements exclude compilation.

Ratios divide the original median CPU cycles by the new median from
`/usr/bin/time -l`. Tables use millions of cycles. Most rows use three pairs
in alternating order. The summary used three runs of each of three versions,
varying the order. Load averages exceeded 400 on 16 logical CPUs, making
elapsed time unreliable. Retired instructions provide a cross-check. Small
differences near 1× are inconclusive. Rows for different drivers or inputs
cannot be combined to estimate a total speedup.

The seed was `f79de94c0a34`. Its checked counterpart was `fa19d8634456`.
Native packages used `makotoc emit-core --std` (`56ce51135f18`), the default
`core-emit-c` (`affa178d2788`) and the native runtime. Both paths used
`-O2` except where indicated. The [library sources](../std/) and compiler
sources were left untouched. A separate scratch `kamotsu build` compiled
a 45-source package including the five library modules with their proof and
specification companions. Local module names gained an `x` prefix, and
references to `std::bytes` were redirected to that local copy. Reversing
the rename reproduced every input. The build linked successfully after
all **3,747 obligations** replayed under `makoto-linear/4`. This check covers
the library probe. It does not qualify the benchmark drivers or profile /5.

## Public benchmark summary

The [CLI](../tools/bench/src/main.mkt) read files, validated the columns,
computed the ranks and printed all JSON fields. The middle column reruns
the saved optimized executable from before proof closure. Ratios compare
the original with the proof-closed result.

| Build and input | Original | Earlier optimized | Proof-closed | Ratio |
| --- | ---: | ---: | ---: | ---: |
| Native, mixed | 2,676.57 | 23.46 | 22.37 | 119.7× |
| Native, equal ratios | 1,969.88 | 20.94 | 22.33 | 88.2× |
| Native, sorted | 887.57 | 14.10 | 12.08 | 73.5× |
| Seed, mixed | 4,550.15 | 32.63 | 27.45 | 165.8× |
| Seed, equal ratios | 3,551.27 | 30.36 | 28.62 | 124.1× |
| Seed, sorted | 1,996.23 | 15.80 | 14.87 | 134.2× |

Every run of `summary 37 @sides @pairs` used order data from `order 8192`.
All 54 timed executions agreed on stdout, empty stderr and successful status
for their inputs. Both build paths agreed on four invalid inputs and one
small valid input. The native mixed case retired 8.31 billion instructions
before and 63.0 million after. The measured improvement largely predates
proof closure.

I also reran the direct library driver with the current `bytes` on both
sides, varying only `bench`. This reproduced 201.1× for mixed pairs,
19.5× for duplicate-heavy input and 20.6× for the adverse pivot order
at 8,192 pairs. Small summaries of 16 and two pairs gave 1.31× and
1.04×. All 42 timed runs matched on output, diagnostics and status.

## Library results by compiler

The seed executes checks on loop invariants which can revisit the entire
prefix during comparison. The original native loop was already inexpensive.
The proof-closed recursive range helper retains extra bounds checks and
offset arithmetic in the native code. For 16,384 equality operations on
8 KiB, native instructions rose from 825 million to 2.30 billion. Each
before/after pair uses identical inputs and repetition counts. Repetitions
differ across compiler paths to keep the work measurable.

| Workload | Seed ratio | Native cycles | Native ratio |
| --- | ---: | ---: | ---: |
| Pattern `x@w@=`, miss in 4 KiB of x, four searches | 28.0× | 126.96 → 7.15 | 17.75× |
| Same pattern, late hit | 27.1× | 130.51 → 7.95 | 16.41× |
| Find 1,024-byte pattern in 1,280 zeros, last byte differs | 15.9× | 252.07 → 8.38 | 30.09× |
| Find 1,024-byte pattern in 1,056 zeros, penultimate byte differs | 0.066× | 256.26 → 301.93 | 0.85× |
| Find absent byte in 4 KiB | 32.3× | 167.45 → 448.84 | 0.37× |
| Find final CRLFCRLF in 4 KiB | 37.8× | 196.56 → 500.22 | 0.39× |
| Equal 8 KiB | 3.74× | 164.83 → 323.84 | 0.51× |
| Matching prefix, 8 KiB | 3.52× | 172.04 → 325.86 | 0.53× |
| Matching suffix, 8 KiB | 48.7× | 163.46 → 320.82 | 0.51× |
| Compare and classify 1,414 compiler source lines, 96 passes | 0.42× | 26.77 → 37.81 | 0.71× |
| Read synthetic 32 KiB PATH four times | 21.4× | 9.47 → 9.24 | 1.02× |
| Copy a new 4 KiB file, whole program | 6.71× | 7.87 → 8.52 | 0.92× |

The last-byte precheck quickly rejects the first padded search. A mismatch
one byte earlier defeats it, costing about 15× more seed cycles. The checked
compiler reproduced both directions. The PATH result stayed near parity
with 1,024 native reads (80.98 → 85.14). The native file-copy comparison
used the exact original. The seed rejected its unused `tree_new` syntax,
so that pair kept the current `tree_new` on both sides and preserved the
original `copy_new` path. The file-copy row includes inspection and output.

## Other earlier results

* Rebuilding [checkpoint resume](../toolchain/learn/big/) with the frozen
  library reproduced 49.2× for 32,768 descending points. The duplicate
  refusal returned status 1 and the same diagnostic at 8.7×.
* [Interface collection](../toolchain/learn/review/interfaces.mkt) improved
  21.9× for 768 modules without sealed specifications and 4.66× with them.
  Computing the complete constructed 1,024-package report improved 1.49×.
* The previous unshared map and set insertion routines improved 48.4×
  and 27.6× respectively in four pairs using the current library. Reverse
  insertion and retained snapshots stayed close to parity. Including Core
  decoding and output, two unshared clauses with 8,192 insertions each
  improved 28.3× for maps and 16.9× for sets. At default depth, 32 map
  clauses of 999 insertions improved 6.66×.
* Saved learning workloads without standard imports were timed again with
  their original binaries. Fitting 512 paths improved 25.3× and fitting
  192 rings improved 13.4×. Ring evaluation improved 54.4×, seeking 34.2×
  and selected pooling workloads 10.5–26.3×. The earlier ARM64 dynamic
  fill pair measured 17.9× on fresh runs. The archived timings and CSV
  for that pair differ, so the old numbers were excluded.
* Eleven focused front-end source manifests also had no standard imports.
  Repeating the saved programs gave 136.5× on read-only loan checks, 180.3×
  on shared loans, 51.2× on descending cycle ordering, 43.2× on owner
  construction and lookup, and 15.7× on shadow counts. Including reference
  sorting dropped the owner workload to 8.72×. These reruns isolate earlier
  changes and exclude this pass.

## New implementation measurements

These comparisons start with the edits already present at the beginning of
this pass. The learning programs use the seed and the project build scripts.
They measure process startup, the stated operations and output validation.

| Workload | Before | After | Ratio |
| --- | ---: | ---: | ---: |
| Fit a four-channel fold, 32,768 rows with one varying field | 2,857 | 34.5 | 82.8× |
| Same row count, four identical fields | 3,206 | 139 | 23.1× |
| Pool a 4,096-vertex ring through eight layers, 80 calls | 527.35 | 17.00 | 31.0× |
| Same ring through two layers, 160 calls | 350.68 | 27.57 | 12.7× |
| 2,304 relative seeks, feedback periods 3–8 | 596.86 | 13.70 | 43.6× |
| 3,072 bulk tails on those periods | 530.06 | 27.39 | 19.4× |
| 1,536 relative seeks, period 7 | 1,117.21 | 13.05 | 85.6× |

[Readout selection](../toolchain/learn/readout.mkt) groups equal columns and
ignores zero columns when their coefficients produce the same values.
Cheaper later choices are still considered and ties retain the original order.
All 144 fitted words matched. A separate comparison checked 6,875 calls
across 625 column layouts. Four distinct fields improved only 1.16×.

[Graph pooling](../toolchain/learn/sequence/encoder.mkt) propagates totals
when each vertex sends equally often and the bounds rule out intermediate
clipping. Signed, irregular or potentially clipped cases retain per-vertex
evaluation. The irregular control used about 5% more cycles.

[The stream reader](../toolchain/learn/stream/rows.mkt) detects cycles one
row at a time when the transition is independent of position. Otherwise it
retains phase alignment. Seeks matched all 86 state words against stepping.
Bulk output, exhaustion and retry behavior matched. The opaque phase and
last row may differ after bulk exhaustion. Five-row bulk tails used 12%
more cycles. Position-dependent seeks were within 3%.

### Front end, validator and interpreter

The following rows time the named operations using focused Makoto drivers.
Some drivers extract production routines into smaller test programs.
They exercise selected data structures and exclude substantial parts of
parsing and interpretation.

| Workload | Before | After | Ratio |
| --- | ---: | ---: | ---: |
| Check for later writes in an array of 16,384 local reads | 1,644.95 | 10.14 | 162.2× |
| Check for later writes in a 16,384-element constant table | 1,732.34 | 90.66 | 19.1× |
| Look up 4,096 distinct literals over 64 passes | 588.61 | 21.60 | 27.3× |
| Validate conflicts for 8,192 shared arguments | 727.61 | 7.93 | 91.8× |
| Overwrite 8,192 unshared map keys twice | 1,415.48 | 15.90 | 89.0× |
| Append 8,192 singleton sequences twice | 358.14 | 9.82 | 36.5× |
| Insert 16,384 sorted environment variables | 898 | 29 | 30.8× |

[Operand lowering](../toolchain/front/fr_exec.mkt) records the last possible
write once per list. The order in which values are evaluated and frozen is
unchanged. The typed argument tests covered 12,960 combinations, including
borrowed arguments and failed calls. The array harness covered 4,050 cases.
[Literal lookup](../toolchain/front/fr_state.mkt) keeps the first four
IDs in the vector and indexes the remainder. One repeated ID cost 44%
more cycles in the focused loop. Peak resident memory for 32,768 unique IDs
increased from 6.5 to 9.5 MB.

[Core validation](../toolchain/validate/val_body.mkt) skips pairs with
no move or mutable loan while preserving the first conflict per root.
The complete validator in `partial` mode read, decoded and validated
a 4.46 MB program containing a ghost argument with 32,768 reads in
6,611.34 → 364.51 million cycles (**18.1×**). At 16,384 reads, the ratio
was 9.31×. Eight calls with 2,048 shared arguments each gave 3.56×.
Dense exclusive accesses can still require quadratic work.

[Sequence and map operations](../toolchain/interp/int_eval.mkt) drop
consumed operands before testing whether the remaining block is uniquely
owned. Shared controls remained near parity. The focused tests cover nested
owners, wrappers, overlapping views, aliases and refusals.
[Interpreter environment insertion](../toolchain/interp/int_world.mkt)
checks the final row first, then searches for the insertion point. Parsing
the entire 16,384-variable JSON input gave 7.75×. Reverse insertion still
shifts all rows and used 8% more cycles on the 1,024-entry control.

[Interpreter entry snapshots](../toolchain/interp/int_body.mkt) now track
which parameters are read directly under `old` in simple postconditions.
[Frame setup](../toolchain/interp/int_exec.mkt) can omit an unobserved
unique mutable buffer while retaining the old cursor. Shared buffers,
indirect reads, unsupported expressions and oversized masks keep the
conservative snapshot. In the full Core evaluator, 4,096 checked writes
to a 32 KiB array used **790.56 → 23.84 million cycles (33.2×)**.
Both runs returned 23 at step 36,884. Eight writes to eight bytes gave
0.92×. Repeating the small call 1,024 times gave 1.14×. A separate
6,447-case test checked snapshot and ownership decisions.

The full `core-cases facts` rerun used the combined interpreter with the
same bytecode, contracts and raised recursion limits on both sides. Two
16,384-element prefix concatenation clauses took **1,487.38 → 31.38 million
cycles (47.4×)**. Two 8,192-entry clauses that inserted and then overwrote
each key took **753.30 → 34.36 million cycles (21.9×)**. Both answers
were true in each case. The interpreter still charged exactly 180,236
and 131,085 specification steps per clause respectively. Memoized
concatenation at 2,048 elements improved only 1.10×.

The `core-run run` command also loaded a synthetic JSON world and ran
the stored `talk` program with empty stdin. It printed the same two lines
and diagnostic in all 36 runs. With 65,536 sorted six-byte keys this
cost **14,029.96 → 1,228.50 million cycles (11.4×)**. At 32,768, 16,384
and 4,096 keys the ratios were 9.78×, 7.68× and 3.99×. This unusually
large simulated environment illustrates scaling. With 128 keys the
difference was 1.15×.

### Complete front-end comparisons

For these measurements the two `-O1` case runners differed only in
`fr_exec.mkt`. They parsed, checked, lowered and compared the expected
answers. Inputs were generated in advance. Each row includes all work
in the process.

| Workload | Before | After | Ratio |
| --- | ---: | ---: | ---: |
| 16,384 local reads in one array | 1,451.78 | 29.29 | **49.6×** |
| Table referring to 16,384 constants | 1,612.61 | 127.89 | **12.6×** |
| One call with 4,096 arguments | 379.67 | 224.82 | 1.69× |
| 256 arrays of 16 local reads | 283.78 | 263.30 | 1.08× |
| Repeated four-argument calls | 276.84 | 280.58 | 0.99× |
| Expected E0652 refusal, borrow and 256-element array | 9.21 | 9.87 | 0.93× |

The first row retired 8.87 billion instructions before and 131 million
after. The improvement comes from avoiding repeated scans of the unprocessed
part of a long list. Small calls spend most of their time elsewhere.

## Verification and reproduction

The separate operand builds and the combined `-O2` front end passed the
unit tests, 2,373 stored and generated cases, and three damaged-file
controls. On the combined build, Core bytes, printed answers, diagnostics
and exit status matched the saved results for all 12 earlier stress inputs.
All three additional literal cases matched, including two refusals.
The validator suite passed 1,086 cases with 1,364 checks, eight stored
programs, seven listings and the negative controls.

The learning checks passed with the combined code. Sequence and stream
checks exercised tests, text and JSON Lines reports, and the 64 KiB
stack checks. The fold tests and benchmark passed. Both standard byte
client programs also ran successfully with the seed, checked compiler
and native package front end. Each used the client source extracted
from its shell fixture and the frozen library.

The following commands use an absolute path to the measured seed.
Run them in a copy of the measured source tree.

```sh
OPTIMIZE=-O2 sh toolchain/front/check.sh "$SEED" programs tests cases noticed
sh toolchain/validate/check.sh "$SEED"
sh toolchain/learn/sequence/check.sh "$SEED"
sh toolchain/learn/stream/check.sh "$SEED"
sh toolchain/learn/hidden-build.sh "$SEED" fold "$TMP/fold" "$TMP/fold-tests"
"$TMP/fold-tests"
"$TMP/fold"
```

Two new case files and extra command checks arrived in the shared checkout
during the builds. Replaying the updated test body with line buffering on
both frozen binary sets passed **1,911 requests across 20 files**, including
the 14 added requests, plus 47 command-level arithmetic and exit checks.
The two complete logs matched.

### Interpreter console limitation

Both original and optimized interpreters passed the 1,897 stored requests,
85,240 operator comparisons and 2,277,120 byte comparisons. With the
default buffering, **both runs exited 1** at the interactive FIFO test.
The first line appeared only after the reply. The pinned seed's generated
`println` writes a newline, and the redirected stream can keep it buffered.

With Darwin's `stdbuf -oL`, both completed all checks including the eight
stored programs, with identical output and status 0. The timing samples
used default buffering. For this comparison the build commands from
[the interpreter suite](../toolchain/interp/check.sh) ran in parallel,
and its test body reused those binaries in fresh directories. These
commands reproduce the two configurations on the measured sources.
The current [interpreter build](../toolchain/interp/README.md) uses a
private emitter that flushes each `println` even with default buffering.

```sh
sh toolchain/interp/check.sh "$SEED"
/usr/bin/stdbuf -oL sh toolchain/interp/check.sh "$SEED"
```
