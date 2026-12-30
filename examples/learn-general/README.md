# Learning four photometry functions

The `photometry` library has four reference functions. Each module also exports a
`preview` function that initially calls the reference. Run `kamotsu learn` to
replace a preview in a separate source package. The compiler checks the new body
against the original contract. The generated package needs no model runtime.

| Reference | Domain | What the preview must do | A suitable model |
| --- | --- | --- | --- |
| [`exposure::band`](src/exposure.spec.mkt) | 256 channel levels | Assign the correct band across thresholds 32, 128 and 208 | Decision tree |
| [`contrast::distance`](src/contrast.spec.mkt) | 65,536 pairs of levels | Return the exact absolute difference | One ReLU with a linear term |
| [`meter::score`](src/meter.spec.mkt) | 65,536 two-channel `Pixel` records | Return `3 × red + 5 × green + 7` | Affine model with two inputs |
| [`calibration::corrected`](src/calibration.spec.mkt) | 256 sensor readings | Stay within one level of a calibrated response | Affine model with one input |

For contrast, a single rectified linear unit (ReLU) can express the turn at
equal inputs. With `d = a - b`, the expression `2 × max(0, d) - d` equals
the absolute difference. For calibration, the reference applies corrections
of one level in three ranges. The simpler line `2 × level + 10` agrees on
128 readings and differs by one on the other 128. Its error is acceptable
because the preview contract explicitly allows it.

The [learning guide](../../docs/learn.md) covers supported types, architecture
selection, sampling and the contents of the fit report.
The [tree benchmark](../../docs/learn-ordered-trees.md#trees) compares
greedy splits with `--architecture error-tree`, including the exposure
thresholds and two cases with a one-level error allowance.
The [boosted tree benchmark](../../docs/learn-boosted.md) compares
separate sensor corrections with single trees and neural models on full
grids and on combinations withheld from training.
The [expression ranking benchmark](../../docs/learn-ranking.md) compares
`--induce --ranking learned` with size ordering and other wide-record
learners. It also checks both generated versions of `contrast::preview`
against the absolute difference contract.
The [adaptive search benchmark](../../docs/learn-adaptive.md) checks
guarded arithmetic, `xor_half` and rare exceptions on every byte pair.
Pass `--previous PATH` to `adaptive.py` to compare an earlier adaptive
compiler. Pass `--wide` to compare eight isolated exceptions in
32-bit and 64-bit teachers with source guidance, blind sampling at two
budgets, a synthetic list of candidate IDs and an unrelated list.
The candidate list contains the eight relevant scalar IDs at each
width among 56 distractors. The driver supplies no pairings or labels.
Each published function is compiled and tested on 5,124 full-width pairs.
Pass `--opaque` to test black-box probes on ten teachers with shifts,
isolated pairs, thresholds and interior intervals. Both suites include
`adaptive+feedback`. This mode gets runtime comparison orderings with
each label and receives no input IDs or teacher source. Its teacher
interface is stronger than the label-only `adaptive+opaque` baseline.
The [wide-input comparison](../../docs/learn-adaptive.md#black-box-probes-for-opaque-teachers)
includes 96 Rust panels and separates discovery from successful fitting.

Use `adaptive.py --multiple` to compare 32 more teachers with three or
four isolated exceptions each. This suite supplies no input values.
With `--previous PATH`, the previous compiler must support `feedback`,
`guided` and `opaque`. The [results and reproduction commands](../../docs/learn-adaptive.md#multiple-isolated-exceptions)
include the matching Rust experiment.

Run `adaptive.py --multiple --bit` to add `adaptive+bit` and a separate
summary for the 24 teachers missed by label-only search. This mode requests
one extra boolean on selected probes. It tells the learner whether an odd
number of executed integer equality tests had the left operand below the
right, counting up to 32 tests. No input values are supplied. Add
`--controls` to include discovery, memory, representation and bit trees.
`--wide` and `--opaque` also accept `--bit`. The [comparison](../../docs/learn-adaptive.md#one-bit-of-comparison-feedback)
includes three alternative signals tested with the Rust driver.

Use `adaptive.py --parity-case --controls` for the 32-bit teacher whose
four exceptional pairs were hidden by cancellation. Add
`--previous /path/to/434bd3ac/kamotsu` to compare the previous parity
search. The [cancellation benchmark](../../docs/learn-adaptive.md#when-parity-changes-cancel)
also covers 512 teachers using the Rust driver's `--fresh` option.

Run `adaptive.py --cancellations --controls` for the 14 misses on
the next two sets. Add `--previous /path/to/ec014a29/kamotsu` to
reproduce the earlier failures. The [full comparison](../../docs/learn-adaptive.md#resolving-the-remaining-cancellations)
also runs the Rust driver's `--paired` and `--held` suites on all
64 and 1,024 teachers, respectively. No input values are supplied.

Use `adaptive.py --close-pairs --controls` for the two later 64-bit
misses and `adaptive.py --two --controls` to measure the cost of
searching for an extra pair on 64 teachers with just two exceptions.
Add `--previous /path/to/40e3dc12/kamotsu` to either run. The
[comparison](../../docs/learn-adaptive.md#choosing-how-far-to-look-for-another-pair)
includes the full Rust suites under `--stress` and `--stress-held`.

Use `adaptive.py --tight --controls` for the two 32-bit misses on the
next stress test. Compare `--two` with `--random-two` to measure cost on
64 teachers with separated guards and 256 with independently placed
guards. All three accept `--previous /path/to/84bde429/kamotsu`.
The [benchmark](../../docs/learn-adaptive.md#staggered-probes-for-hidden-pairs)
also covers the Rust driver's `--tight-stress` and `--tight-held` suites.

Use `adaptive.py --three --controls` for two hidden pairs and one
shared guard from the [next comparison](../../docs/learn-adaptive.md#shared-guards-and-flat-sweeps).
Add `--previous /path/to/1ceebfc9/kamotsu` to replay those failures.
The same comparison works with `--wide --bit` and `--opaque --bit`
for measuring query cost. The Rust driver replays the two complete
sets of 1,408 teachers with `--extra` and `--blind`.

Use `adaptive.py --new-three --controls` to replay the next three
misses. Add `--previous /path/to/0a28d13c/kamotsu` for the earlier
parity search. The Rust `counterexamples` example accepts `--new-three`
for the same teachers and `--follow` and `--holdout` for their original
sets of 1,408 teachers each. Use `--extended` for the development cases
and `--unseen` for the separate holdout, each with 1,408 teachers.
The [benchmark](../../docs/learn-adaptive.md#staggered-retries-and-shorter-sweeps)
compares query counts with fixed feedback and budgets.

Use `adaptive.py --holdout-three --controls` for the three misses from
`--unseen`. Add `--previous /path/to/02decfe1/kamotsu` to compare the
previous search. The Rust example accepts `--holdout-three` for the
same cases, `--validation` for an additional development set and
`--reserve` for a separate holdout of 1,408 teachers. See the
[query counts and coverage](../../docs/learn-adaptive.md#shorter-sweeps-and-alternating-cuts).

Use `adaptive.py --shared-case --controls` for the 64-bit teacher at
seed 38125. Add `--previous /path/to/42800e84/kamotsu` to compare
with the previous search. The Rust example accepts `--shared-case`
for the same teacher, `--reserve` for its original set,
`--guard-holdout` for the development cases and `--guard-test` for
1,408 independent teachers. See the
[shared guard results](../../docs/learn-adaptive.md#finding-the-hidden-pair-at-seed-38125).

Use `adaptive.py --guard-three --controls` for the three 32-bit
teachers at seeds 40055, 41008 and 44085. Add
`--previous /path/to/e834f261/kamotsu` for the earlier parity search.
The Rust example accepts `--guard-three` for the same comparison
cases and `--trio-holdout` for 1,408 new teachers. See the
[parity benchmarks](../../docs/learn-adaptive.md#three-kinds-of-parity-cancellation).

Run `adaptive.py --trio-six --controls` to replay the six misses
from `--trio-holdout`. Add `--previous /path/to/574f1db6/kamotsu`
for the previous parity search. The Rust example accepts
`--trio-six` for the same teachers and `--six-holdout` for 1,408
new teachers. See the [six replays and query costs](../../docs/learn-adaptive.md#six-missed-pairs-on-the-wide-holdout).

Run `adaptive.py --six-three --controls` for seeds 48075, 49028 and
50018. Add `--previous /path/to/db2ac048/kamotsu` to compare with
the previous parity search. The Rust example also accepts
`--six-three`, plus `--next-holdout` and `--next-validation` for
two separate sets of 1,408 teachers. See
[flat sweeps and a shared guard](../../docs/learn-adaptive.md#flat-sweeps-and-a-shared-guard).

Run `adaptive.py --next-seven --controls` to replay the seven misses
from those two sets. Add `--previous /path/to/f899bc6d/kamotsu` to
compare parity versions. The Rust example accepts `--next-seven`
for the replays and `--seven-holdout` and `--seven-validation` for
two new sets of 1,408 teachers. See the
[results and limitations](../../docs/learn-adaptive.md#seven-hidden-pairs).

Run `adaptive.py --seven-eight --controls` for the eight misses from
those sets. Add `--previous /path/to/76e4b7ee/kamotsu` to compare
parity versions. The Rust example accepts `--seven-eight` for the
same replays and `--eight-holdout` and `--eight-validation` for two
more sets of 1,408 teachers. See the
[eight parity replays](../../docs/learn-adaptive.md#eight-parity-replays).

Run `adaptive.py --eight-one --controls` for the 32-bit shared guard
at seed 65042. Add `--previous /path/to/b66fd234/kamotsu` to compare
parity versions. The Rust example accepts `--eight-one` for the same
replay and `--nine-holdout` and `--nine-validation` for two new sets
of 1,408 teachers. See the
[shared-guard results](../../docs/learn-adaptive.md#shared-guard-at-seed-65042).

Run `adaptive.py --nine-six --controls` for the six missed pairs from
those sets. Add `--previous /path/to/aa546156/kamotsu` for the previous
parity search. The Rust example accepts `--nine-six` for the same
replays and `--ten-holdout` and `--ten-validation` for two more sets
of 1,408 teachers. See the
[six pair results](../../docs/learn-adaptive.md#six-cancelling-pairs).

Run `adaptive.py --ten-eight --controls` to replay the eight misses
from those two sets. Add `--previous /path/to/b69e8a33/kamotsu` to
compare parity sweeps. The Rust example supports `--ten-eight` and
two new sets of 1,408 teachers each, `--eleven-holdout` and
`--eleven-validation`. See the
[wide and shared guard results](../../docs/learn-adaptive.md#eight-parity-misses-on-wide-and-shared-guards).

Run `adaptive.py --eleven-five --controls` and
`adaptive.py --twelve-five --controls` to replay two groups of five
misses from build `b84408d7`. Add `--previous /path/to/b84408d7/kamotsu`
for the matched comparison. The Rust driver accepts the same replay
flags. It also supports `--twelve-holdout`, `--twelve-validation`,
`--thirteen-holdout` and `--thirteen-validation`, each with 1,408
teachers. See the
[ten replays and held-out results](../../docs/learn-adaptive.md#ten-cancelling-pairs-and-four-outer-guards).

Run `adaptive.py --thirteen-three --controls` for the three misses
from those last two sets. Add `--previous /path/to/e7979053/kamotsu`
to compare with the previous sweep. The Rust example accepts
`--thirteen-three` and two new sets of 1,408 teachers each,
`--fourteen-holdout` and `--fourteen-validation`. See the
[results for deferred outer probes](../../docs/learn-adaptive.md#three-cancelling-pairs-and-deferred-outer-probes).

Run `adaptive.py --fourteen-five --controls` to replay the five misses
from those sets. Add `--previous /path/to/dab38c77/kamotsu` to compare
with the previous parity sweep. The Rust example accepts
`--fourteen-five`, `--fifteen-holdout` and `--fifteen-validation`.
Use `--two` and `--random-two` for the 320 two-exception controls.
See [adaptive interval subdivision](../../docs/learn-adaptive.md#adaptive-interval-subdivision).

Run `adaptive.py --fifteen-two --controls` to replay the misses on
seeds 106017 and 110061. For the previous parity sweep add
`--previous /path/to/e2031a00/kamotsu`. The Rust example accepts
`--fifteen-two`, `--sixteen-holdout` and `--sixteen-validation`.
See [shorter parity sweeps](../../docs/learn-adaptive.md#shorter-parity-sweeps)
for the two-exception costs and fresh holdouts.

Run `adaptive.py --sixteen-five --controls` to replay the five misses
on those holdouts. Add `--previous /path/to/583ac54c/kamotsu` for the
earlier parity sweep. The Rust example accepts `--sixteen-five`,
`--seventeen-holdout` and `--seventeen-validation`. See
[staggered intervals and shared guards](../../docs/learn-adaptive.md#staggered-intervals-and-shared-guards)
for the measured costs and remaining misses.

Run `adaptive.py --seventeen-five --controls` to replay the next five
misses. Add `--previous /path/to/ecfebf23/kamotsu` to compare with
the previous parity sweep. The Rust example accepts `--seventeen-five`,
`--eighteen-holdout` and `--eighteen-validation`. See
[the benchmark results](../../docs/learn-adaptive.md#fewer-probes-after-two-visible-changes)
for query costs and sensitivity to the spacing between changes.

Use `adaptive.py --eighteen-eleven --controls` for the eleven misses
on those two sets. Add `--previous /path/to/8081edca/kamotsu` for a
matched comparison. The Rust example accepts `--eighteen-eleven`,
`--nineteen-holdout` and `--nineteen-validation`. See
[the eleven replays and new holdouts](../../docs/learn-adaptive.md#recovering-eleven-hidden-pairs)
for call counts, placement tests and remaining failures.

Run `adaptive.py --nineteen-three --controls` to replay the three
misses on those sets. Add `--previous /path/to/14fb2769/kamotsu` for
the earlier parity sweep. The Rust example accepts `--nineteen-three`,
`--twenty-holdout` and `--twenty-validation`. See
[the three replays and new holdouts](../../docs/learn-adaptive.md#staggered-probes-for-three-hidden-pairs)
for query costs and sensitivity to probe placement.

Use `adaptive.py --twenty-three --controls` for the three misses on
those holdouts. Add `--previous /path/to/40f83d47/kamotsu` to compare
CLI builds. The Rust example accepts `--twenty-three`,
`--twenty-one-holdout` and `--twenty-one-validation`. See
[probe spacing and query costs](../../docs/learn-adaptive.md#a-shorter-sweep-for-two-exception-teachers)
for results and remaining misses.

Run `adaptive.py --twenty-one-six --controls` for the six misses
on those sets. Use `--previous /path/to/a4e4f17a/kamotsu` for
the CLI comparison. The Rust example accepts `--twenty-one-six`,
`--twenty-two-holdout` and `--twenty-two-validation`. See the
[six recoveries and query costs](../../docs/learn-adaptive.md#six-hidden-pairs-and-a-shorter-sweep).

## Fit the same calibration two ways

Run these commands from the repository root. The first uses only
[five input and output pairs](calibration.json). The second runs the
reference on all 256 byte values. Both generate the line
`2 * level + 10` and check the emitted code against every observation.

```sh
cargo build --locked -p kamotsu
tool="${CARGO_TARGET_DIR:-target}/debug/kamotsu"
out="$(mktemp -d)"
"$tool" learn --examples examples/learn-general/calibration.json \
  --max-error 1 --out "$out/pairs"
"$tool" --package examples/learn-general learn --item calibration::corrected \
  --max-error 1 --selection static --out "$out/teacher"
cat "$out/pairs/src/model.mkt" "$out/teacher/src/calibration.mkt"
```

Compare the [generated specifications](../../docs/learn.md#what-the-generated-specification-covers).
`model::predict` has bounds at selected observations.
`calibration::corrected_learned` has a one-level error bound relative
to the calibration formula for every input.

## Inspect a selected architecture

From the repository root, build the tools together using the
[native prerequisites](../../README.md#build-from-source).

```sh
export CARGO_TARGET_DIR="$PWD/target/learn-demo"
cargo build --locked --release -p kamotsu -p makotoc
tools="$CARGO_TARGET_DIR/release"
out="$(mktemp -d)"
"$tools/kamotsu" --package examples/learn-general learn \
  --item contrast::distance --as contrast::preview \
  --architecture auto --max-error 0 --out "$out/contrast"
cat "$out/contrast/src/contrast.mkt" "$out/contrast/learn.json"
"$tools/kamotsu" --package "$out/contrast" learn \
  --item calibration::corrected --as calibration::preview \
  --architecture auto --max-error 1 --out "$out/both"
cat "$out/both/src/calibration.mkt" "$out/both/learn.json"
"$tools/kamotsu" --package "$out/both" test --native
```

Each output directory must be new. The second invocation starts from the
first fit and preserves its source. Each `learn.json` describes one fit.
To see why model choice matters, try `--architecture affine` on contrast in
a fresh output directory with zero error. Hold one level fixed at 128. The
distance decreases and then increases as the other level rises. A clipped
affine function can only move in one direction, so the fit must fail.

## Compare probe budgets

The [adaptive sampling guide](../../docs/learn.md#choose-inputs-adaptively)
explains how the next input depends on earlier outputs. Run these checks
from the repository root using the variables above.

```sh
python3 -B examples/learn-general/probes.py \
  --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
  --report "$out/probes.json"
cargo run --locked --release -p makoto-learn --example geometry
```

The [photometry check](probes.py) uses static selection with 32 generated
inputs, 32 adaptive probes, then all inputs. Each fit starts from the
original package. For every accepted model the driver compiles the package
and compares both native functions with independent formulas on every input.
The report keeps rejected attempts and separates training observations from
this full-domain check. Command times include fitting and proof checks.

With 32 probes per function, all four previews passed proof replay. The
compiled exposure tree was exact on all 256 inputs. Fixed sampling at 32
rows left two exposure postconditions open. Both schedules recovered the
exact contrast and meter functions on all 65,536 inputs each. Both fitted
calibration lines were exact on 128 inputs and differed by one on the other
128. A smaller training set can still be slower to fit because the sampler
scores the entire remaining pool before each query.

The [Rust example](../../crates/makoto-learn/examples/geometry.rs) isolates
the effect of feedback. It compares a tree fitted on adaptive probes with
the same fitter using positions chosen by distance alone. It scores every
possible cut and isolated spike on a byte, then both axis-aligned and diagonal
cuts on a 32 × 32 grid. The final column counts all unmeasured inputs across
the family. This check runs the fitter directly, without compiler proofs.

| Family | Probes per function | Exact using distance alone | Exact with feedback |
| --- | ---: | ---: | ---: |
| Byte threshold | 11 | 10/255 | 255/255 |
| Single positive byte | 11 | 0/256 | 2/256 |
| Cut on either grid axis | 16 | 18/62 | 62/62 |
| Diagonal grid cut | 16 | 0/62 | 4/62 |

A response that changes once is easy to bracket. A single exceptional
input can be invisible to every probe. The diagonal is also a difficult
case for this fitter because every branch tests one coordinate.

## Run the exhaustive native benchmark

With jq and Clang on macOS or Linux, reuse the shell variables above.

```sh
examples/learn-general/benchmark.sh \
  --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
  --report "$out/photometry.json"
```

The [script](benchmark.sh) fits all four previews with automatic selection
in temporary packages. It checks that forcing an exact affine fit to contrast
fails without publishing anything. It runs the package's native tests and
compiles the emitted release C with [batch loops](bench.c) using Clang at
`-O3`. Both implementations can benefit from inlining and vectorization.

The benchmark shuffles all 65,536 channel pairs, then repeats that order 16
times per batch. Each single-channel input occurs equally often. Independent
Makoto formulas check every possible input and bound the preview error before
timing. After each batch the harness compares all outputs with the expected
reference or the validated preview values.

The [paired timing adapter](../learn/bench/batches.c) discards four warmup pairs
and measures 40 pairs in balanced random order. Use `--trials 4` for a smoke
test. The report includes each command's elapsed time, its fit report,
the host, compiler, error statistics and raw native timings. Speedup is the
median of the paired reference time divided by preview time. A ratio below
one means the learned code ran slower. A model that meets its error budget
can cost more than a short handwritten function, especially when the fitted
arithmetic needs wider integers. Proof replay covers the Makoto contracts.
Native timings and output comparisons are measurements of this build.
