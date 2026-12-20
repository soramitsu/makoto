# Learn a decision boundary from byte pairs

Each module has a checked `classify` function and a `preview` with the same
contract. Before training, `preview` calls `classify`. The generated package
replaces that call with integer arithmetic and branches learned from queries.
No runtime learner or table of labels is required.

## Generate and check a function

Run from the Makoto repository root with a fresh output directory.

```sh
export CARGO_TARGET_DIR="$PWD/target/learn-demo"
cargo build --release --locked -p kamotsu -p makotoc
tools="$CARGO_TARGET_DIR/release"
out="$(mktemp -d)"
"$tools/kamotsu" --package examples/learn-geometry learn \
  --item band::classify --as band::preview --architecture geometry \
  --probes 19 --max-error 0 --selection static --out "$out/band"
cat "$out/band/src/band.mkt" "$out/band/learn.json"
"$tools/kamotsu" --package "$out/band" test --native
```

For `band` the sampler starts without the 5 to 3 ratio in its initial
directions. It uses the observed classes to find other plausible directions
and queries points where they predict different results. The resulting
function computes the absolute difference by taking the larger of two
signed readings.

```rust
pub fn preview(a: u8, b: u8) -> u8 {
    let learn0p0a = (a as i64) * (5i64) + (b as i64) * (-3i64);
    let learn0p0b = (b as i64) * (3i64) + (a as i64) * (-5i64);
    let learn0p0 = if learn0p0a >= learn0p0b { learn0p0a } else { learn0p0b };
    (if learn0p0 <= 70i64 { 0i64 } else { 1i64 }) as u8
}
```

Inspect `model.coordinates` and `model.tree` for the two coefficient vectors
and threshold. `validation.probes.indices` lists measured rows in order.
In the default byte pool row `i` is `(i % 256, i / 256)` with integer division.

## Check all five functions

The [script](benchmark.py) needs Python 3 and Clang on macOS or Linux.
It starts each fit from the original package, checks proof replay and
compiles both functions. It compares their outputs against a separate
Python formula over every byte pair. It also checks that a two-probe fit
of the diagonal fails without publishing a package.

```sh
python3 -B examples/learn-geometry/benchmark.py --kamotsu "$tools/kamotsu" \
  --makotoc "$tools/makotoc" --report "$out/checks.json"
python3 -B examples/learn-geometry/benchmark.py --kamotsu "$tools/kamotsu" \
  --makotoc "$tools/makotoc" --probes 19 --report "$out/checks19.json"
cargo run --release --locked -p makoto-learn --example projected -- --prefixes
cargo run --release --locked -p makoto-learn --example projected
```

| Module | Returns one when | Probes at cap 24 | Probes at cap 19 | Correct native outputs at either cap |
| --- | --- | ---: | ---: | ---: |
| `diagonal` | `a + b > 237` | 24 | 19 | 65,536/65,536 |
| `stripe` | `abs(a - b) > 39` | 21 | 19 | 65,536/65,536 |
| `tilt` | `2*a - b > 107` | 24 | 19 | 65,536/65,536 |
| `slope` | `5*a - 3*b > 173` | 24 | 19 | 65,536/65,536 |
| `band` | `abs(5*a - 3*b) > 70` | 21 | 19 | 65,536/65,536 |

The smaller cap was chosen after inspecting the prefix results for these
examples. It is specific to these functions and this pool order. The first
exact fit can be temporary. For `tilt`, the fit at 11 queries was exact,
the next three each missed 128 inputs and the fit at 15 was exact again.

The last command compares the original sampler and tree, the original
sampler with the new fitter and the full geometry method. It scores the
first ranked candidate before any proof retries. On a 32 × 32 grid the new
method learned all 62 diagonal cuts with 13 probes and all 31 symmetric
difference bands with 12. At 16 probes it missed all 15 circular boundaries.
An isolated exception can escape every query. The contracts and exhaustive
checks do separate work beyond the fitting budget. For costs and limits see
[the learning guide](../../docs/learn.md#learn-coordinates-for-generated-code).
