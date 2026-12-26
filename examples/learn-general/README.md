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

With Python 3 and Clang on macOS or Linux, reuse the shell variables above.

```sh
python3 -B examples/learn-general/benchmark.py \
  --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
  --report "$out/photometry.json"
```

The [script](benchmark.py) fits all four previews with automatic selection
in temporary packages. It checks that forcing an exact affine fit to contrast
fails without publishing anything. It runs the package's native tests and
compiles the emitted release C with [batch loops](bench.c) using Clang at
`-O3`. Both implementations can benefit from inlining and vectorization.

The benchmark shuffles all 65,536 channel pairs, then repeats that order 16
times per batch. Each single-channel input occurs equally often. Independent
Python formulas check every possible input and bound the preview error before
timing. After each batch the harness compares all outputs with the expected
reference or the validated preview values.

The [paired timing helper](../learn/benchmark.py) discards four warmup pairs
and measures 40 pairs in balanced random order. Use `--trials 4` for a smoke
test. The report includes each command's elapsed time, its fit report,
the host, compiler, error statistics and raw native timings. Speedup is the
median of the paired reference time divided by preview time. A ratio below
one means the learned code ran slower. A model that meets its error budget
can cost more than a short handwritten function, especially when the fitted
arithmetic needs wider integers. Proof replay covers the Makoto contracts.
Native timings and output comparisons are measurements of this build.
