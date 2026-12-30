# Learning concentric boundaries

These classifiers take two byte readings. Each `preview` initially calls
`classify`. Kamotsu learns a center, an even power, ordered cutoffs and
responses from the selected readings. The replacement uses ordinary Makoto
integer arithmetic and comparisons. The caller supplies neither the degree
nor the number of cutoffs.

## Run from the Makoto repository root

```sh
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo build --locked --release -p kamotsu -p makotoc
tools="$CARGO_TARGET_DIR/release"
out="$(mktemp -d)"
"$tools/kamotsu" --package examples/learn-radial learn \
    --item frame::classify --as frame::preview --architecture radial \
    --max-error 0 --probes 48 --selection static --out "$out/frame"
cat "$out/frame/src/frame.mkt" "$out/frame/learn.json"
"$tools/kamotsu" --package "$out/frame" test --native
```

The [frame](src/frame.mkt) has label 1 between two fourth-power curves.
The generated function squares each centered input, squares the two
results again and adds them. It returns 1 when that score exceeds
3,111,696 and is at most 59,969,536. The [contract](src/frame.spec.mkt)
checks the inner edge, the band and the exterior separately.

## Check all four functions

```sh
examples/learn-radial/benchmark.sh --probes 48 \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
    --report "$out/radial.json"
sh selfhost/learn/radial/build.sh target/selfhost/makoto-seed "$out/panel" panel
"$out/panel" --paths --models > "$out/prefixes.csv"
```

The [benchmark](benchmark.sh) starts each fit from the original package.
It requires jq and Clang. After learning, it compares the compiled
teacher and replacement with independent integer formulas on all 65,536
byte pairs. It also checks that a two-probe fit of `quartic` fails proof
and publishes no package.

| Function | Center | Degree | Inclusive cutoffs | First exact prefix | Probes at cap 48 |
| --- | --- | ---: | --- | ---: | ---: |
| [Ring](src/ring.mkt) | (113, 131) | 2 | 1,156 and 6,889 | 40 | 41 |
| [Fourth-power curve](src/quartic.mkt) | (142, 117) | 4 | 22,667,121 | 31 | 35 |
| [Frame](src/frame.mkt) | (104, 142) | 4 | 3,111,696 and 59,969,536 | 36 | 37 |
| [Nested shells](src/shells.mkt) | (136, 122) | 2 | 784, 3,844 and 9,409 | 43 | 45 |

Each first exact prefix reproduced the same verified source in a fresh
command run. One fewer probe left a postcondition open in each case.

The probe count covers acquisition only. Fitting, proof replay, tests and
full-domain comparisons have separate costs. The prefix experiment can
tell you after the fact when each model became exact. The sampler only
observes labels it requested. It can miss narrow bands, even when all
minimum-cut fits agree. See [learning rings and nested boundaries](../../docs/learn.md#learn-rings-and-nested-boundaries)
for the degree and threshold limits and the meaning of the stop reason.

## Inspect the probes for hidden regions

The [panel program](../../selfhost/learn/radial/panel.mkt) is written in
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
sh selfhost/learn/radial/build.sh target/selfhost/makoto-seed "$trainer" cover
"$trainer" | cmp - selfhost/learn/radial/plan.mkt
"$trainer" --csv > "$out/cover.csv"
"$trainer" --static > "$out/initial-ranking.csv"
```

The CSV columns after the coordinates give the training count before
a probe, the number it distinguishes and the number still unresolved.
They start after the nine shared probes. The static control ranks all
later points once, using the scores after those nine probes.

The [trainer](../../selfhost/learn/radial/cover.mkt) is written in Makoto
and needs only the [self-hosted seed](../../selfhost/README.md#start-without-rust)
and a C11 compiler. To check every probe order, including the
[clipped one](../../docs/learn.md#search-for-clipped-or-intact-thin-bands), run

```sh
sh selfhost/learn/radial/check.sh target/selfhost/makoto-seed
```

With a cap of 96, the four `thin` cases in `--fresh` first changed label
at probes 42, 8, 35 and 7. All four fitted functions were exact by probes
86, 60, 81 and 56 respectively. These development cases helped select the
length of the shared prefix. Very narrow bands can still go undetected.
