# Searching for polyhexes with many coronas

This study looks for one hole-free polyhex that can be surrounded by
seven or more complete coronas of its own copies and still does not tile
the plane. Rotations and reflections are allowed. **It has not found
one.** The search covers a bounded set of shapes.

The [larger search](LARGER.md) checked selected shapes with 9–12 cells.
It found seven complete coronas for one nine-cell polyhex. Eight copies
tile a fundamental domain, ruling it out as a finite example. The
[search beyond twelve cells](BEYOND.md) found two more shapes with seven
coronas, and both also tile.

The [newest modes](MATCHED.md) start from small tiles with matching rules on
their edges, turn the best ones into plain shapes, and search those from
scratch. They also sample plain shapes of 18 to 24 cells. They found no
candidate either.

## Run

```sh
work=$(mktemp -d)
sh examples/learn-prizes/build.sh heesch "$work/tests" tests
"$work/tests"
sh examples/learn-prizes/build.sh heesch "$work/study"
"$work/study"
"$work/study" --deep
"$work/study" --survivors
"$work/study" --larger
"$work/study" --beyond
"$work/study" --matched
"$work/study" --matched-more
"$work/study" --plain
"$work/study" --plain-more
"$work/study" --sample
```

## What a result means

A corona is every tile touching the patch so far. Corona counts here
require the tile and every successive patch to be a disk without holes.

Polyhexes were chosen because the grid costs nothing. At a boundary
corner of a polyhex the uncovered angle is 120 or 240 degrees. Other
copies can fill it only with corners of 120 and 240 degrees, never with a
straight side, so each neighbour lies on the same hexagonal grid. This is
a pen-and-paper argument, not a machine-checked proof. A square-grid
search would not have this property.

| Verdict | Evidence |
| --- | --- |
| tiler | A periodic tiling with at most six copies per period, accepted by the separate checker |
| `exact_k` | A checked patch with k coronas, and an exhausted search for k+1 |
| `at_least_k` | A checked patch with k coronas. The next depth hit the step limit, so the true value is unknown |
| refuted | Exhausted even with holes allowed, so no tiling exists. Attempted only for exact shapes |

A step limit, or finding no small periodic tiling, never counts as a
finite corona number. Exhaustion depends on [the search](src/corona.mkt)
being correct. Its tests compare one-corona answers with a second solver
on every hole-free shape through seven cells. Deeper exhaustion has no
independent check.

[The checker](src/check.mkt) receives only a shape and tile coordinates.
It has its own symmetry table, recomputes each corona, and finds holes by
flooding the complement. [The controls](src/controls.mkt) accept a
seven-corona patch of a three-cell bar, which tiles, and refuse missing,
overlapping, altered and mislabelled tiles.

See the [deeper run](DEEP.md) for the paired probe counts and unresolved cases.

## Results

Measured on 31 December 2026 on a heavily loaded ARM64 Mac. The default
run took 10.4 seconds of CPU and `--deep` took 9.0. They allow 3000 and
4000 search steps per depth through seven cells, and 500 and 1000 beyond.

**No shape without a known tiling reached more than two checked
coronas.** Seven is far outside what this search found.

| Cells | Hole-free shapes | Tilers | Exact 0 / 1 / 2 | Unresolved, at least 0 / 1 / 2 |
| ---: | ---: | ---: | ---: | ---: |
| 1 to 5 | 34 | 34 | none | none |
| 6 | 81 | 77 | 0 / 3 / 0 | 0 / 1 / 0 |
| 7 | 331 | 294 | 5 / 16 / 0 | 2 / 13 / 1 |
| 8 | 1435 | 1047 | 58 / 96 / 1 | 106 / 119 / 8 |

These are the `--deep` counts. All 179 exact shapes were also refuted as
tilers. The 250 unresolved shapes may have more coronas or may tile. At
least one eight-cell shape does tile. An earlier run with 200 cover steps
per lattice found 1048 tilers, and the current limit of 60 misses one.

**The eight previously unresolved eight-cell shapes with two coronas
are now decided.** The
`--survivors` mode finds that all eight have exactly two and that none
tiles. That leaves 242 shapes unresolved, each with at least zero, one or,
in one seven-cell case, two coronas. See the [method and evidence](SURVIVORS.md).

### Ranking with Learn

[The ranking](src/rank.mkt) gives the [finite-pool search](../../toolchain/learn/pool.mkt)
eight shape features and a cost of seven minus the checked coronas. The
table shows mean probes over 32 shuffled orders until the first
eight-cell shape with two coronas, out of 388 candidates.

| Order | Default, one such shape | `--deep`, nine such shapes |
| --- | ---: | ---: |
| Learn | 116.7 | 34.4 |
| Random | 167.3 | 35.8 |
| Compact shapes first | 49.5 | 35.3 |
| Expected for a uniform order | 194.5 | 38.9 |

Learn showed no dependable advantage. Sorting by compactness was much
better in the default run, and all orders were close in the deeper one.
The costs depend on the step limit, so the two columns rank different
targets.

The last stage grows the 16 best eight-cell shapes to nine cells and
spends 48 probes per order. Learn and a single random order both stopped
at two coronas. They first got there on probes 38 and 35 by default, and
on 8 and 12 with `--deep`.

## Limits

- Only polyhexes through eight cells are covered completely. The
  additional samples reach sixteen cells, and 18 to 127 cells in the
  [newest modes](MATCHED.md). The target allows 200.
- The first five modes hold a shape in one 16-cell key and a period in 127
  cells. The newest modes take 200 cells, bounding spans that sum to 29, and
  up to 16 copies of 200 cells per period.
- The census does not try tilings with more than six copies per period,
  and each lattice gets 60 cover steps. The `--survivors`, `--larger`
  and `--beyond` runs go further.
- All 187 small shapes resolved so far stop at two coronas or fewer.
