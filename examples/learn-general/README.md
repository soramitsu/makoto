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
