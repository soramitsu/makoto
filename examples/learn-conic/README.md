# Learn curved boundaries in Makoto

Two readings can be individually normal yet unusual together. This
[example](src/rotated.mkt) flags readings outside a tilted ellipse. The
learner gets byte pairs and can ask for the label at each selected pair.
It infers the center, quadratic weights, cutoff and outputs. A compiler
that checks contracts then runs the proposed source on every byte pair
against the [contract](src/rotated.spec.mkt).

The learner is written in Makoto. It needs the
[self-hosted tools](../../toolchain/README.md) and a C11 compiler.

## Try it

Run from the Makoto repository root.

```sh
sh toolchain/bootstrap.sh --snapshot
out="$(mktemp -d)"
sh toolchain/learn/conic/learn.sh examples/learn-conic \
  --item rotated::classify --as rotated::preview --probes 48 --out "$out/rotated"
cat "$out/rotated/src/rotated.mkt" "$out/rotated/learn.json"
```

Set `MAKOTO_TOOLS` to use tools from another directory. The original
`preview` delegates to `classify`. The generated body uses the learned
calculation.

```makoto
pub fn preview(x: u8, y: u8) -> u8 {
    let vx = (x as i64) - (101i64);
    let vy = (y as i64) - (146i64);
    let vq = (vx * vx) * (2i64) + (vx * vy) + (vy * vy);
    (if vq <= 6241i64 { 0i64 } else { 1i64 }) as u8
}
```

See `model.center`, `model.weights`, `model.threshold`, `model.below` and
`model.above` in the report. The weights correspond to `vx*vx`, `vx*vy`
and `vy*vy`. `probes.indices` records each training query. Row `i` in this
byte pool is `(i % 256, i / 256)` with integer division.

`check` reports the run over all 65,536 inputs. This covers the complete
contract, but it is a run and not a proof certificate. The new package is
an ordinary one, so any verifier that accepts its source can still prove it.

## Verify all four functions

The [script](benchmark.sh) trains each replacement in a fresh copy. It then
compares both functions with an independent expanded polynomial over all
65,536 byte pairs. A two-probe disk fit must break its contract and leave
no package behind.

```sh
sh examples/learn-conic/benchmark.sh --probes 48 --report "$out/conic.json"
```

| Module | Learned center | Weights | Cutoff | Probes | Exact predictions |
| --- | --- | --- | ---: | ---: | ---: |
| [Disk](src/disk.mkt) | 113, 137 | 1, 0, 1 | 4,489 | 38 | 65,536 |
| [Ellipse](src/ellipse.mkt) | 144, 99 | 1, 0, 3 | 6,889 | 38 | 65,536 |
| [Rotated ellipse](src/rotated.mkt) | 101, 146 | 2, 1, 1 | 6,241 | 38 | 65,536 |
| [Saddle](src/saddle.mkt) | 117, 131 | 0, 1, 0 | 2,304 | 44 | 65,536 |

A [study program](../../toolchain/learn/conic/study.mkt) compares the sampler
with the earlier geometry sampler on known boundaries.

```sh
study="$out/study"
sh toolchain/learn/conic/build.sh target/toolchain/makoto-seed "$study" study
"$study" > "$out/grid.csv"
"$study" --holdout > "$out/extra.csv"
"$study" --paths > "$out/paths.csv"
```

A budget of 48 covered these examples. In the additional 32 byte-pair
cases, one needed 51 probes for agreement. For an unfamiliar function
within the supported family, a cap of 64 allows more room and the sampler
can still stop early.

The score has one quadratic boundary. The learner tests the midpoint of
the declared input range first. It can miss a narrow region or agree on
an incorrect curve when the true function has two boundaries or higher
powers. The complete checks cost additional work beyond the training
labels. See the [learning guide](../../docs/learn.md#learn-a-curved-boundary)
for the supported functions.
