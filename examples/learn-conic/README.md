# Learn curved boundaries in Makoto

Two readings can be individually normal yet unusual together. This
[example](src/rotated.mkt) flags readings outside a tilted ellipse. The
learner gets byte pairs and can ask for the label at each selected pair.
It infers the center, quadratic weights, cutoff and outputs. The compiler
then checks the proposed source against the [contract](src/rotated.spec.mkt).

## Try it

Run from the Makoto repository root.

```sh
export CARGO_TARGET_DIR="$PWD/target/learn-demo"
cargo build --release --locked -p kamotsu -p makotoc
tools="$CARGO_TARGET_DIR/release"
out="$(mktemp -d)"
"$tools/kamotsu" --package examples/learn-conic learn \
  --item rotated::classify --as rotated::preview --architecture conic \
  --probes 48 --selection static --max-error 0 --out "$out/rotated"
cat "$out/rotated/src/rotated.mkt" "$out/rotated/learn.json"
"$tools/kamotsu" --package "$out/rotated" test --native
```

The original `preview` delegates to `classify`. The generated body uses
the following learned calculation, shown with shorter names.

```rust
let u = (x as i64) - 101i64;
let v = (y as i64) - 146i64;
let q = 2i64 * u * u + u * v + v * v;
(if q <= 6241i64 { 0i64 } else { 1i64 }) as u8
```

See `model.center`, `model.weights`, `model.threshold`, `model.below` and
`model.above` in the report. The weights correspond to `u*u`, `u*v` and
`v*v`. `validation.probes.indices` records each training query. Row `i`
in this byte pool is `(i % 256, i / 256)` with integer division.

## Verify all four functions

Use Python 3 and Clang on macOS or Linux. The [script](benchmark.py)
trains each replacement in a fresh copy. After the fit it compiles the
checked source and compares both functions with an independent expanded
polynomial over all 65,536 byte pairs. A two-probe disk fit must fail
verification and leave no package behind.

```sh
python3 -B examples/learn-conic/benchmark.py --kamotsu "$tools/kamotsu" \
  --makotoc "$tools/makotoc" --probes 48 --report "$out/conic.json"
cargo run --release --locked -p makoto-learn --example conic > "$out/grid.csv"
cargo run --release --locked -p makoto-learn --example conic -- --holdout > "$out/extra.csv"
cargo run --release --locked -p makoto-learn --example conic -- --paths > "$out/paths.csv"
```

| Module | Learned center | Weights | Cutoff | Probes | Exact native predictions |
| --- | --- | --- | ---: | ---: | ---: |
| [Disk](src/disk.mkt) | 113, 137 | 1, 0, 1 | 4,489 | 38 | 65,536 |
| [Ellipse](src/ellipse.mkt) | 144, 99 | 1, 0, 3 | 6,889 | 38 | 65,536 |
| [Rotated ellipse](src/rotated.mkt) | 101, 146 | 2, 1, 1 | 6,241 | 38 | 65,536 |
| [Saddle](src/saddle.mkt) | 117, 131 | 0, 1, 0 | 2,304 | 44 | 65,536 |

A budget of 48 covered these examples. In the additional 32 byte-pair
cases, one needed 51 probes for agreement. For an unfamiliar function
within the supported family, a cap of 64 allows more room and the sampler
can still stop early.

The score has one quadratic boundary. The learner tests the midpoint of
the declared input range first. It can miss a narrow region or agree on
an incorrect curve when the true function has two boundaries or higher
powers. The input pool, proof checks and full-domain comparisons all
cost additional work beyond the training labels. See the
[learning guide](../../docs/learn.md#learn-a-curved-boundary) for scope
and the [benchmark source](../../crates/makoto-learn/examples/conic.rs)
for the comparison with the earlier geometry mode.
