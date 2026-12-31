# Learn a decision boundary from byte pairs

Each module has a checked `classify` function and a `preview` with the same
[contract](src/band.spec.mkt). At first `preview` calls `classify`. The
learner asks `classify` about a few chosen pairs and replaces that call with
integer arithmetic and branches. The new package needs no learner or table
of labels when it runs.

The learner is written in Makoto. It needs the
[self-hosted tools](../../toolchain/README.md) and a C11 compiler.

## Try it

Run from the Makoto repository root.

```sh
sh toolchain/bootstrap.sh --snapshot
out="$(mktemp -d)"
sh toolchain/learn/geometry/learn.sh examples/learn-geometry \
  --item band::classify --as band::preview --probes 19 --out "$out/band"
cat "$out/band/src/band.mkt" "$out/band/learn.json"
```

Set `MAKOTO_TOOLS` to use tools from another directory.

The learner's own list of directions lacks the 5 to 3 ratio in
[`band`](src/band.mkt). It works out which other directions fit the labels
seen so far and asks about pairs on which they disagree.

```makoto
pub fn preview(a: u8, b: u8) -> u8 {
    let vx0 = a as i64;
    let vx1 = b as i64;
    let vp0a = vx0 * 5i64 - vx1 * 3i64;
    let vp0 = if vp0a < 0i64 { -vp0a } else { vp0a };
    if vp0 <= 70i64 {
        return 0;
    }
    1
}
```

In the report `model.coordinates` holds the weights. The value of a
coordinate is the larger of its `first` and `second` sums, which for `band`
is an absolute difference. `model.tree` holds the threshold and the outputs.
`probes.indices` lists the queries in order. Row `i` is the pair
`(i % 256, i / 256)` with integer division.

`check` reports the run over all 65,536 pairs. This covers the complete
contract, but it is a run and not a proof certificate. The new package is
an ordinary one, so any verifier that accepts its source can still prove it.

## Check all five functions

The [script](benchmark.sh) learns each function in a fresh copy. It then
compares both versions with separate formulas over every byte pair. A
two-probe fit of the diagonal must break its contract and leave no package
behind.

```sh
sh examples/learn-geometry/benchmark.sh --report "$out/checks.json"
sh examples/learn-geometry/benchmark.sh --probes 19 --report "$out/checks19.json"
```

| Module | Returns one when | Probes at cap 24 | Probes at cap 19 | Correct outputs at either cap |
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

A [study program](../../toolchain/learn/geometry/study.mkt) compares the
original sampler and tree, the original sampler with the new fitter and
the full geometry method.

```sh
study="$out/study"
sh toolchain/learn/geometry/build.sh target/toolchain/makoto-seed "$study" study
"$study" > "$out/families.csv"
"$study" --prefixes > "$out/prefixes.csv"
```

On a 32 × 32 grid the full method learned all 62 diagonal cuts with 13
probes and all 31 symmetric difference bands with 12. At 16 probes it missed
all 15 circular boundaries. An isolated exception can escape every query.
The complete checks cost additional work beyond the training labels. See
[the learning guide](../../docs/learn.md#learn-coordinates-for-generated-code)
for the supported functions and their limits.
