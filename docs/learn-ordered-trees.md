# Ordered sequence folds and error-bounded trees

**The main gain for sequences was coverage.** The previous learner could
fit none of the nine order-sensitive functions exactly. The updated learner
fit all nine and returned the expected results on 8,901 unseen calls.

**The main gain for trees was depth.** On 65,536 small tables, the new
fitter found 11,166 more solutions using at most two comparisons. With a
nonzero error allowance, a shorter tree sometimes made many more errors.
Use `--max-error 0` for exact observations or `--optimize accuracy` to
prioritize smaller errors among feasible models.

The [learning guide](learn.md#choose-an-architecture) describes the options.
These measurements compare two release builds on the same Apple M2 Ultra
using Apple Clang 21.0.0 at `-O3`. The baseline is revision `c6591479`
(build `25ca4c21`). The implementation under test used build `4008672e`.
The host was busy with other builds. Treat timings as measurements of
these batches, especially where the ratios approach one.

## Sequences

The [driver](../examples/learn-shapes/ordered.py) uses `auto` with static
selection and zero error. Both builds receive the same 67 slices, covering
all binary inputs of lengths zero through five and four examples with
other byte values. Each new model chose one count with coefficient one.
The nine generated packages passed 375 proof obligations in total with
zero assumptions. The contracts cover bounds and the length guard.
Agreement with a handwritten implementation is measured separately.

Each row below passed all 256 binary slices of length eight, all 729
length-six slices over `{0, 7, 255}`, two 4,096-element slices and two
oversized slices. The last two exercise the fallback to the teacher.
The driver checks both native outputs against Python formulas. The ceiling
is the most binary cases any predictor using the old seven summaries could
answer correctly, even if it knew the test labels. Group identical summaries
and count the most frequent answer in each group.

| Target | Old ceiling out of 256 | Handwritten ns/slice | Learned ns/slice | Median paired speedup |
| --- | ---: | ---: | ---: | ---: |
| Rises | 160 | 3.439 | 3.435 | 1.00× |
| Drops | 160 | 3.541 | 3.522 | 1.00× |
| Changes | 160 | 3.409 | 3.415 | 1.00× |
| Equal pairs | 160 | 3.430 | 3.417 | 1.00× |
| Nondecreasing pairs | 160 | 3.451 | 3.431 | 1.00× |
| Nonincreasing pairs | 160 | 3.443 | 3.437 | 1.00× |
| Nonzero runs | 160 | 6.374 | 4.253 | 1.51× |
| Longest nonzero run | 145 | 3.761 | 3.757 | 1.00× |
| Longest equal run | 118 | 4.184 | 6.089 | 0.75× |

There is no previous learned code to time for these nine tasks. The
timed comparison pairs the handwritten teacher with the generated function
on 65,536 length-eight slices per batch. Counting nonzero runs was faster
in 34 of 40 pairs. Longest equal run was faster in only five.

Both learners generated identical source for the original nonzero-count
control and passed all 989 checks. Timed in separate runs that same code
measured 1.84 and 2.74 ns per slice. The one-minute load average ranged
from 101 at the start to 93 at the end on 24 CPUs. This variation is why
the speedups above use neighboring, paired measurements.

Both returned K0603 and published nothing for the second-element
control. The inputs `[0,0,1,0]` and `[0,1,0,0]` have identical values for
every feature and different second elements.

## Trees

The [Makoto comparison](../toolchain/learn/trees/study.mkt)
counts fits of depth at most two. It checks the error-tree
trial even when the selector discarded it as a duplicate. An independent
partition search checks feasibility on every eight-input table.

| Data | Tables | Greedy | Greedy after pruning | Error-tree |
| --- | ---: | ---: | ---: | ---: |
| Four bands on a byte, exact | 455 | 449 | 449 | 455 |
| All labels 0–3 on eight points, error ≤ 1 | 65,536 | 51,298 | 51,298 | 62,464 |
| XOR of two of nine input bits, exact | 36 | 35 | 35 | 36 |

The original automatic search could already fit every table at some
capacity. The new tree beat the previous automatic winner on estimated
longest-path cost on 14,676 of the 65,536 tables. In 3,465 of those cases
both maximum and total absolute error stayed the same or improved.
See the [survey](learn-algorithms.md#comparison-with-the-greedy-fitter)
for the test families and pruning control.

The [CLI driver](../examples/learn-general/tree_budget.py) compares the
old `tree` directly with `error-tree`, then runs each version's `auto`.
All four workloads use native selection. Each of the 16 published packages
passed contract replay with zero assumptions. The driver then uses a common
C backend, checks all 256 inputs against the original function and times
1,048,576 shuffled bytes per batch. Bytes count the generated Makoto
function body, including braces. Error is summed over the entire byte
domain. Each arrow runs from baseline to updated learner.

| Case | Selection | Depth | Bytes | Total error | ns/byte | Paired speedup | Faster pairs |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Six observations, error ≤ 1 | Direct | 2 → 1 | 100 → 60 | 1 → 256 | 0.0242 → 0.0246 | 0.99× | 17/40 |
| Six observations, error ≤ 1 | Auto | 2 → 1 | 100 → 60 | 1 → 256 | 0.0228 → 0.0225 | 1.02× | 25/40 |
| Skewed bands, exact | Direct | 3 → 2 | 168 → 168 | 0 → 0 | 0.0488 → 0.0433 | 1.13× | 37/40 |
| Skewed bands, exact | Auto | 3 → 2 | 168 → 168 | 0 → 0 | 0.0448 → 0.0400 | 1.12× | 40/40 |
| Irregular bands, error ≤ 1 | Direct | 2 → 1 | 168 → 61 | 57 → 143 | 0.0405 → 0.0230 | 1.77× | 40/40 |
| Irregular bands, error ≤ 1 | Auto | 3 → 1 | 289 → 61 | 0 → 143 | 0.0685 → 0.0251 | 2.73× | 40/40 |
| Exposure control, exact | Direct | 2 → 2 | 169 → 169 | 0 → 0 | 0.0407 → 0.0407 | 0.99× | 15/40 |
| Exposure control, exact | Auto | 2 → 2 | 169 → 169 | 0 → 0 | 0.0408 → 0.0405 | 1.00× | 20/40 |

The six observations were `[0,0,0,2,3,5]` at inputs 0 through 5. The
teacher returns 5 thereafter. The new tree returns 1 through input 3 and
4 above it. Every prediction is within one and **none is exact**. Even
on the six fit rows, total error rose from 1 to 6. The other workloads
train on the full byte domain. On irregular bands the automatic selector
picked a larger exact tree in the baseline run. Native selection can pick
a different winner on another run. The whole irregular `auto` command,
including selection and verification, took 28.4 s before and 40.3 s after
in this run. Faster inference can cost more during learning.

## Reproduce

To reproduce the tree counts from the repository root, use a
[bootstrapped seed](../toolchain/README.md#start-without-rust).

```sh
sh toolchain/learn/trees/check.sh target/toolchain/makoto-seed
```

The separate CLI comparisons require Cargo, Python 3 and Clang.
Use separate build directories and keep both executables fixed for the
comparison. The JSON reports retain the models, verification counts,
command durations and raw paired timings. Both drivers warm up four times,
balance which side runs first and verify every timed output. Per-item
figures are batch medians. Speedup is the median of the paired ratios.
These batches allow compiler vectorization and measure throughput.

```sh
work=$(mktemp -d)
mkdir "$work/before"
git archive c6591479 Cargo.toml Cargo.lock .cargo crates formal std |
    tar -xf - -C "$work/before"
(cd "$work/before" && cargo build --release --locked --offline \
    --target-dir "$work/base-target" -p kamotsu)
cargo build --release --locked --offline --target-dir "$work/new-target" \
    -p kamotsu -p makotoc
before="$work/base-target/release/kamotsu"
tools="$work/new-target/release"
python3 -B examples/learn-shapes/ordered.py --baseline "$before" \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" --report "$work/ordered.json"
python3 -B examples/learn-general/tree_budget.py --baseline "$before" \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" --report "$work/tree.json"
```
