# Learning concentric boundaries

These classifiers take two byte readings. Each `preview` initially calls
`classify`. The learner finds a center, an even power, ordered cutoffs and
responses from the selected readings. The replacement uses ordinary Makoto
integer arithmetic and comparisons. The caller supplies neither the degree
nor the number of cutoffs.

The learner is written in Makoto. It needs the
[self-hosted tools](../../toolchain/README.md) and a C11 compiler.

## Try it

Run from the Makoto repository root.

```sh
sh toolchain/bootstrap.sh --snapshot
out="$(mktemp -d)"
sh toolchain/learn/radial/learn.sh examples/learn-radial \
    --item frame::classify --as frame::preview --probes 48 --out "$out/frame"
cat "$out/frame/src/frame.mkt" "$out/frame/learn.json"
```

Set `MAKOTO_TOOLS` to use tools from another directory. The
[frame](src/frame.mkt) has label 1 between two fourth-power curves. The
generated body is

```makoto
pub fn preview(x: u8, y: u8) -> u8 {
    let vx = (x as i64) - (104i64);
    let vy = (y as i64) - (142i64);
    let vx2 = vx * vx;
    let vy2 = vy * vy;
    let vq = (vx2 * vx2) + (vy2 * vy2);
    if vq <= 3111696i64 { return 0; }
    if vq <= 59969536i64 { return 1; }
    0
}
```

The [contract](src/frame.spec.mkt) describes the inner edge, the band and the
exterior separately. A compiler that checks contracts runs the generated
function on all 65,536 inputs before the package appears. This covers the
complete contract, but it is a run and not a proof certificate.

## Check all four functions

```sh
sh examples/learn-radial/benchmark.sh --probes 48 --report "$out/radial.json"
sh toolchain/learn/radial/build.sh target/toolchain/makoto-seed "$out/panel" panel
"$out/panel" --paths --models > "$out/prefixes.csv"
```

The [benchmark](benchmark.sh) starts each fit from the original package.
Afterwards it compares the original and learned functions with independent
expanded formulas on all 65,536 byte pairs. A two-probe fit of `quartic`
must break its contract and leave no package behind.

| Function | Center | Degree | Inclusive cutoffs | First exact prefix | Probes at cap 48 |
| --- | --- | ---: | --- | ---: | ---: |
| [Ring](src/ring.mkt) | (113, 131) | 2 | 1,156 and 6,889 | 40 | 41 |
| [Fourth-power curve](src/quartic.mkt) | (142, 117) | 4 | 22,667,121 | 31 | 35 |
| [Frame](src/frame.mkt) | (104, 142) | 4 | 3,111,696 and 59,969,536 | 36 | 37 |
| [Nested shells](src/shells.mkt) | (136, 122) | 2 | 784, 3,844 and 9,409 | 43 | 45 |

With `--probes` set to its first exact prefix, each function was learned
exactly. One fewer probe broke its contract in each case.

The probe count covers acquisition only. Fitting, compilation and the check
of every input have separate costs. The prefix experiment can
tell you after the fact when each model became exact. The sampler only
observes labels it requested. It can miss narrow bands, even when all
minimum-cut fits agree. See [learning rings and nested boundaries](../../docs/learn.md#learn-rings-and-nested-boundaries)
for the degree and threshold limits and the meaning of the stop reason.

## Inspect the probes for hidden regions

The [panel program](../../toolchain/learn/radial/panel.mkt) is written in
Makoto. It prints results to standard output and probe histories to standard
error. The original panel has 32 byte functions. The fresh panel adds 32 with
different centers and cutoff spacing, plus four thin bands. Without a panel
option it also compares the earlier conic sampler on 32 by 32 grids.

```sh
study="$out/panel"
"$study" --holdout --models --cap=68 --trace > "$out/panel.csv" 2> "$out/probes.csv"
"$study" --fresh --models --cap=96 --trace > "$out/fresh.csv" 2> "$out/fresh-probes.csv"
```

The `kind` column separates ordinary fitting from checks of a competing
geometry, the inferred center or an interior gap. A check with different
`predicted` and `label` values raises the minimum threshold count.
For example, on `offset2` case 2, query 39 at (14, 237) invalidated the
single-boundary fit. It took 63 measurements to settle the ring.
The 68-probe cap is specific to this original panel.

## Reproduce the all-equal probe sequence

On a complete byte grid, nine identical responses trigger checks marked
`cover`. The sequence learned from 524,288 synthetic rings covers both
label orientations. Each additional identical response eliminates some
possibilities. The first different response ends this phase.

```sh
trainer="$out/cover"
sh toolchain/learn/radial/build.sh target/toolchain/makoto-seed "$trainer" cover
"$trainer" | cmp - toolchain/learn/radial/plan.mkt
"$trainer" --csv > "$out/cover.csv"
"$trainer" --static > "$out/initial-ranking.csv"
```

The CSV columns after the coordinates give the training count before
a probe, the number it distinguishes and the number still unresolved.
They start after the nine shared probes. The static control ranks all
later points once, using the scores after those nine probes.

The [trainer](../../toolchain/learn/radial/cover.mkt) is written in Makoto
and needs only the [self-hosted seed](../../toolchain/README.md#start-without-rust)
and a C11 compiler. To check every probe order, including the
[clipped one](../../docs/learn.md#search-for-clipped-or-intact-thin-bands), run

```sh
sh toolchain/learn/radial/check.sh target/toolchain/makoto-seed
```

With a cap of 96, the four `thin` cases in `--fresh` first changed label
at probes 42, 8, 35 and 7. All four fitted functions were exact by probes
86, 60, 81 and 56 respectively. These development cases helped select the
length of the shared prefix. Very narrow bands can still go undetected.
