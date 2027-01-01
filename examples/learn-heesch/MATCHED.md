# Edge-matched tiles and plain shapes of 18 cells and more

**These modes found no candidate for a finite Heesch number of seven.**
The best results have three coronas, far from seven.

- **Marked tile.** A straight row of five hexagons with bumps and dents has
  exactly three coronas and cannot tile. It is the only five-cell tile of
  its family with three or more and no tiling.
- **Plain shapes.** Two shapes made from it, with 79 and 81 cells, also have
  exactly three coronas and do not tile. Two smaller ones do tile.
- **Other converted tiles.** `--plain` studied 130 shapes of 35 to 127
  cells. None of them tiles. `--plain-more` was needed to settle the last
  two. 48 have exactly one corona, 81 exactly two, and one with 63 cells has
  two or three.
- **Random shapes.** The 12 deepest shapes of 18 to 24 cells were studied in
  full. The only one that reached seven coronas tiles with 8 copies per
  period. The others have one or two coronas and do not tile.

Whether larger tiles or other shapes do better is unknown. The
[limits](#limits-and-open-cases) list what was not searched.

## Reproduce

Run from the repository root. The commands create a private directory.

```sh
export MAKOTO_SEED=$PWD/target/learn-prizes/makoto-seed
umask 077
work=$(mktemp -d target/learn-prizes/heesch-matched.XXXXXX)
sh examples/learn-prizes/build.sh heesch "$work/tests" tests
"$work/tests"
SANITIZE=1 sh examples/learn-prizes/build.sh heesch "$work/checked" tests
"$work/checked"
sh examples/learn-prizes/build.sh heesch "$work/study"
"$work/study" --matched
"$work/study" --matched-more
"$work/study" --plain
"$work/study" --plain-more
"$work/study" --sample
```

The modes read no clock and no files, and every random draw starts from a
fixed seed. Two runs of each mode, on 31 December 2026 and
1 January 2027, gave the same bytes.

| Mode | CPU seconds | SHA-256 of the output |
| --- | ---: | --- |
| `--matched` | 43 and 50 | `2d83f690d2848d126b8b3c9d1a5e096ca498c2683e4a7745a7185869aad69d7a` |
| `--matched-more` | 349 and 352 | `cefa8cc9ba5f496338f06be6dbb1159223121e48f492fd7062a0f729dc6395d7` |
| `--plain` | 1,138 and 1,141 | `21731ddf09f58de75f58e21de2143afdaad8400faf54d478174351456423f5b4` |
| `--plain-more` | 27 and 27 | `b4a1e9846968d90988370ed40c5b3ecbeb02d415100ca838a5e3bacdc61002ff` |
| `--sample` | 75 and 83 | `fc9448f4ad18c925cfe1571d57057e12dc5ef17ad91fa9b80a0a78463973b1ef` |

The older modes still give the bytes they gave before these modes existed.

| Mode | SHA-256 of the output |
| --- | --- |
| default | `e314cd2372d2793ad8cc556c10eeaa3b82576a348e9da61c11b165c76ceed4bf` |
| `--deep` | `825cb7f59d497d65b26f12cfc0f96e6686a6d753b1997ba00b5ee49c2865bcb9` |
| `--survivors` | `4e39498560fdc9c6ea9d7c144034f25685d30b9730ae5c1d22e4a0941ba0da1b` |
| `--larger` | `6f795c106d3c034d248494e6670a2ae65dead8976419e11bd43bdc7f1a9021b2` |
| `--beyond` | `b1a663331372569de1a3c95007e79a7e2308345d2a989e060df745094d4c5fdb` |

The normal tests and the tests with `SANITIZE=1` passed on the final build.
The older modes, `--matched` and `--plain-more` ran on it too. `--plain`,
`--matched-more` and `--sample` ran twice just before `--plain-more` was
finished. In the C generated for the final build, every function outside
that mode and the tests is the same, byte for byte.

### Seeds and limits

| Mode | Seeds | Limits |
| --- | --- | --- |
| `--matched`, lists | none | 150 steps per search while sorting and 20,000 for the last one, then 3,000 per depth for each tile left. Periods of up to 8 copies with 300 steps per lattice, and up to 16 with 3,000 for three coronas or more |
| `--matched`, orders | 1, 2 and 3, one per family | 10,000 probes, 500 steps per depth |
| `--matched-more` | none | as for the lists |
| `--plain`, `--plain-more` | `--plain` repeats the ranked orders with seeds 1, 2 and 3, `--plain-more` has none | 400, 1,500 and 4,000 steps for one, two and more coronas, 1,500 per depth level by level, 8 copies or 640 cells per period, 200 steps per lattice |
| the same, retried | | ten times the steps and cells per period, 16 copies |
| `--plain-more`, deeper | none | 100,000 steps per depth for the marked tile, and for the level-by-level searches with and without holes |
| `--sample` | 1 plus the number of cells | 300 probes, 300 steps per depth, 6 copies, 100 steps per lattice, then the `--plain` limits for the 12 deepest |

Every mode stops at seven coronas. A step limit leaves a case undecided.

## Marked tiles

A marked tile is a small polyhex with a rule on each outer edge. A bump only
meets a dent. A left edge only meets a left edge, and a right edge only a
right edge. A mirror image swaps left and right.

| Family | Marks | Mirror images |
| --- | --- | --- |
| `bumps_dents` | bump, dent | allowed |
| `halves_rotations` | all four | not allowed |
| `halves_all` | all four | allowed |

### Complete lists

Each row covers every marking of every hole-free shape of that size. A
marking with a checked periodic tiling is dropped. Markings count once up to
symmetry, and up to exchanging bumps with dents or left with right.

| Family | Cells | Coronas wanted | Tiles found | Coronas they have |
| --- | ---: | ---: | ---: | --- |
| `bumps_dents` | 1 | 1 | 1 | exactly 1 |
| `bumps_dents` | 2 | 2 | 0 | |
| `bumps_dents` | 3 | 2 | 9 | exactly 2 |
| `bumps_dents` | 4 | 2 | 12 | exactly 2 |
| `bumps_dents` | 5 | 3 | 1 | exactly 3 |
| `halves_rotations` | 1 | 1 | 5 | exactly 1 |
| `halves_rotations` | 2 | 2 | 0 | |
| `halves_rotations` | 3 | 3 | 0 | |
| `halves_all` | 1 | 1 | 6 | exactly 1 |
| `halves_all` | 2 | 2 | 0 | |

**The deepest marked tile is a straight row of five hexagons with exactly
three coronas.** Each cell is `q:r` with its six edges, towards `(1,0)`,
`(0,1)`, `(-1,1)`, `(-1,0)`, `(0,-1)` and `(1,-1)`. `b` is a bump, `d` a dent and
a dot an edge inside the tile.

```text
0:0/.ddddb 1:0/.dd.bb 2:0/.dd.bb 3:0/.dd.bb 4:0/bdd.bb
```

It has 12 dents and 10 bumps. In a tiling every dent would need a bump of
its own, so the tile cannot tile.

No step limit cut a list short. In the five-cell list two groups of
markings were left undecided by the sorter. Every marking in them was then
searched on its own, and each one either tiles or is the tile above.

### Ranked against shuffled

Both orders got 10,000 probes on each family with the same limits. Tilers
were dropped. Counts are tiles without a known tiling, by checked coronas.

| Family | Cells | Order | Tilers dropped | No corona | One corona | Two or more |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| `bumps_dents` | 6 | ranked | 988 | 8,391 | 104 | 0 |
| `bumps_dents` | 6 | shuffled | 45 | 9,952 | 3 | 0 |
| `halves_rotations` | 5 | ranked | 87 | 9,604 | 209 | 0 |
| `halves_rotations` | 5 | shuffled | 3 | 9,997 | 0 | 0 |
| `halves_all` | 5 | ranked | 0 | 9,617 | 37 | 0 |
| `halves_all` | 5 | shuffled | 2 | 9,997 | 1 | 0 |

The remaining ranked probes drew a tile already in memory. **Ranking finds
one-corona tiles far more often than the shuffled control. It does not get
any deeper.** Neither order found a second corona at these sizes. This is
one seed per family. The step limits were equal, but the ranked order used
more steps because its tiles got further before failing.

## Plain shapes from marked tiles

Bumps and dents were tried both ways round. Shapes under 18 cells were left
out, because the older modes cover small shapes.

`--plain` takes all 21 `bumps_dents` tiles with exactly two coronas, and 12
tiles with one corona from each of the other two families. They gave 130
different shapes inside the limits. The 24 shapes with 25 cells per hexagon
from `halves_rotations` tiles did not fit and were left out.

| Family | Cells per hexagon | Shapes | Cells | Exactly 1 corona | Exactly 2 coronas | Retried |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| `bumps_dents` | 16 | 41 | 47 to 65 | 0 | 34 | 7 |
| `bumps_dents` | 25 | 41 | 73 to 102 | 0 | 34 | 7 |
| `halves_rotations` | 7 | 24 | 35 | 24 | 0 | 0 |
| `halves_all` | 25 | 24 | 123 to 127 | 24 | 0 | 0 |

**None of the 116 shapes settled in the first round tiles, and none has
more than two coronas.** Each was settled by an exhausted search that allows
holes. The other 14 hit a step limit or met a cover with holes. They were
searched again with ten times the steps and up to 16 copies per period.

| Cells | Shapes | Result of the retry |
| --- | ---: | --- |
| 47 | 2 | exactly 2 coronas, does not tile |
| 63 | 3 | exactly 2 coronas, does not tile |
| 63 | 1 | 2 coronas or more, no tiling with up to 16 copies, open |
| 65 | 1 | exactly 2 coronas, does not tile |
| 73 | 1 | exactly 2 coronas, does not tile |
| 98 | 2 | exactly 2 coronas, does not tile |
| 98 | 1 | exactly 2 coronas, no tiling with up to 16 copies, open |
| 102 | 3 | exactly 2 coronas, does not tile |

For the 12 settled shapes both searches were exhausted. The two open ones
have a cover with holes one corona further, and `--plain` looks no deeper.
The next mode does.

### The row of five and the open shapes

`--plain-more` turns the marked tile with three coronas into plain shapes and
studies them in the same way. The converted patch was replayed as three
coronas of each one, so three is a lower bound.

| Cells per hexagon | Bumps and dents | Cells | Spans | Result of the study |
| ---: | --- | ---: | ---: | --- |
| 4 | as listed | 19 | 12 | tiles, 1 copy per period |
| 4 | exchanged | 21 | 13 | tiles, 2 copies per period |
| 16 | as listed | 79 | 26 | open |
| 16 | exchanged | 81 | 26 | exactly 3 coronas, does not tile |
| 25 | both | | | outside the limits |

The mode then searches deeper for the two that do not tile here, and for the
two shapes that `--plain` left open. This settles whether each one tiles.

| Cells | Spans | Replayed | Most coronas with holes | Without holes | Coronas | Tiles |
| ---: | ---: | ---: | ---: | --- | --- | --- |
| 79 | 26 | 3 | 3 | 2, then the limit | exactly 3 | no |
| 81 | 26 | 3 | 3 | 3 | exactly 3 | no |
| 63 | 22 | 2 | 3 | 2, then the limit | 2 or 3 | no |
| 98 | 27 | 2 | 3 | 2 | exactly 2 | no |

**The shapes with 79 and 81 cells are the deepest ones here that are proved
not to tile.** For 81 cells three searches rule out a fourth corona: the
any-order search, and the level-by-level search with and without holes. For
the other three shapes the proof rests on the search with holes alone. The
marked tile fits this result, because a fourth marked corona would give both
shapes a fourth one.

The shape with 79 cells:

```text
2:0 3:0 1:1 2:1 3:1 4:1 0:2 1:2 2:2 3:2 0:3 1:3 2:3 3:3 0:4 1:4 2:4 3:4 1:5
2:5 3:5 4:5 0:6 1:6 2:6 3:6 0:7 1:7 2:7 3:7 0:8 1:8 2:8 3:8 1:9 2:9 3:9 4:9
0:10 1:10 2:10 3:10 0:11 1:11 2:11 3:11 0:12 1:12 2:12 3:12 1:13 2:13 3:13
4:13 0:14 1:14 2:14 3:14 0:15 1:15 2:15 3:15 0:16 1:16 2:16 3:16 1:17 2:17
3:17 4:17 0:18 1:18 2:18 3:18 0:19 1:19 2:19 3:19 1:20
```

The shape with 81 cells:

```text
2:0 3:0 4:0 1:1 2:1 3:1 4:1 0:2 1:2 2:2 3:2 0:3 1:3 2:3 3:3 0:4 1:4 2:4 3:4
1:5 2:5 3:5 4:5 0:6 1:6 2:6 3:6 0:7 1:7 2:7 3:7 0:8 1:8 2:8 3:8 1:9 2:9 3:9
4:9 0:10 1:10 2:10 3:10 0:11 1:11 2:11 3:11 0:12 1:12 2:12 3:12 1:13 2:13
3:13 4:13 0:14 1:14 2:14 3:14 0:15 1:15 2:15 3:15 0:16 1:16 2:16 3:16 1:17
2:17 3:17 4:17 0:18 1:18 2:18 3:18 0:19 1:19 2:19 3:19 0:20 1:20
```

The shape with 63 cells, which has two or three coronas:

```text
2:0 3:0 1:1 2:1 3:1 4:1 0:2 1:2 2:2 3:2 0:3 1:3 2:3 3:3 0:4 1:4 2:4 3:4 1:5
2:5 3:5 4:5 0:6 1:6 2:6 3:6 0:7 1:7 2:7 3:7 0:8 1:8 2:8 3:8 1:9 2:9 3:9 4:9
0:10 1:10 2:10 3:10 0:11 1:11 2:11 3:11 0:12 1:12 2:12 3:12 1:13 2:13 3:13
4:13 0:14 1:14 2:14 3:14 0:15 1:15 2:15 3:15 1:16
```

## Plain shapes drawn directly

Both orders got 300 probes per size, with 300 steps per depth. Shapes with a
tiling of up to six copies per period were dropped. Counts are the other
shapes, by checked coronas.

| Cells | Order | Tilers dropped | None | One | Two | Five |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 18 | ranked | 90 | 156 | 53 | 0 | 0 |
| 18 | shuffled | 85 | 158 | 55 | 1 | 1 |
| 21 | ranked | 66 | 172 | 58 | 1 | 0 |
| 21 | shuffled | 69 | 175 | 56 | 0 | 0 |
| 24 | ranked | 51 | 192 | 53 | 0 | 0 |
| 24 | shuffled | 34 | 235 | 31 | 0 | 0 |

Ranking shows no dependable advantage here. The shuffled order found the
deepest shape.

The twelve deepest shapes then went through the full study. **One of them
reached seven coronas, and eight copies of it tile a period.** The checker
replayed both the patch and the tiling. The other eleven have exactly one or
two coronas, and none of them tiles. These are the three with more than one.

| Cells | Spans | Coronas | Verdict | Shape |
| ---: | ---: | --- | --- | --- |
| 18 | 10 | 7 or more | tiles, 8 copies per period | 1:0 2:0 4:0 1:1 2:1 3:1 4:1 0:2 1:2 2:2 3:2 0:3 1:3 2:3 3:3 4:3 0:4 1:4 |
| 18 | 11 | exactly 2 | does not tile | 1:0 2:0 3:0 1:1 2:1 3:1 4:1 0:2 1:2 2:2 3:2 4:2 1:3 2:3 0:4 1:4 2:4 1:5 |
| 21 | 12 | exactly 2 | does not tile | 1:0 3:0 4:0 1:1 2:1 3:1 4:1 0:2 1:2 2:2 3:2 4:2 0:3 1:3 2:3 3:3 0:4 1:4 2:4 2:5 2:6 |

## Method

1. **Marked tiles.** The [corona search](src/marked.mkt) is the any-order
   search of `--survivors`. It also rules out a placement that touches
   another tile with edges that do not match.
2. **Complete lists.** [The sorter](src/sift.mkt) splits each edge into two
   halves. A bump keeps both, a dent neither, and a left or right edge one.
   Two halves can face each other only if exactly one is kept. The search
   finds a tiling or a patch, reads off which halves faced each other, and
   removes every marking that satisfies all contacts of a tiling together.
   The checker replays that tiling for one of them. The rest are split by
   the first contact that fails. A step limit never removes a marking.
3. **Orders.** [Both orders](src/matching.mkt) get 10,000 probes, 500 steps
   per depth and the same seed. The shuffled one draws a fresh tile each
   time. The ranked one mostly changes a mark or two of a tile it has
   measured, chosen by checked coronas and then by the most tiles that stood
   at once. A tile with a tiling of up to eight copies is dropped.
4. **Conversion.** [Each hexagon becomes a block of cells](src/realize.mkt)
   of 4, 7, 16 or 25 cells on a coarser hexagonal grid. The cells on the
   border between two blocks go to the side that the mark names.
5. **Plain search.** [The study](src/plain.mkt) starts from the plain cells
   alone. It runs the any-order search, and the level-by-level search where
   that one hits a limit. A second level-by-level search allows holes, and
   only its exhaustion, or an any-order exhaustion that met no cover with
   holes, counts as proof that a shape does not tile. Shapes left open get
   ten times the steps and up to 16 copies per period.
6. **Leads.** A shape with seven coronas and no tiling would then have to
   reach seven in both searches with 50,000 steps per depth, pass a fresh
   replay of both patches, and survive periods of up to 24 copies. No shape
   got that far.
7. **Deeper covers.** The study allows holes only one corona past the depth
   it has reached. [`--plain-more`](src/row.mkt) searches on, one corona
   after the next up to seven, with 100,000 steps per depth. If the search
   with holes is exhausted, the shape does not tile, and its corona number is
   at most the depth reached. A second search, without holes, can lower that
   bound when it is exhausted. The deepest patch that the checker replayed is
   the lower bound. No exhausted search may stop short of it.
8. **Direct samples.** [Random shapes](src/sample.mkt) of 18, 21 and 24
   cells grow one cell at a time. The ranked order mostly moves one cell of
   a shape it has measured.

## Controls

- **Checker.** [It](src/check.mkt) now also takes shapes of up to 200 cells
  and marked tiles. It replays every reported patch and tiling from plain
  coordinates. It must refuse each patch of the plain study one corona
  deeper, with a tile missing, with a tile doubled and with a cell moved.
- **Same search, larger grid.** On a ninth of the seven-cell shapes the new
  searches take the same steps and give the same answers as the old ones.
  On every six-cell shape the new period search tries the same lattices as
  the old one and finds the same tilings.
- **Largest shapes.** Seven coronas of a 200-cell shape with spans of 29 fit
  both grids and replay, and so do those of a bar of 28 cells. A period of
  16 copies of 200 cells replays. A 182-cell shape is refused with one copy
  per period and tiles with two.
- **Covers with holes.** On every seven-cell shape without an easy tiling,
  both searches agree on whether a cover exists once holes are allowed.
- **Old and new verdicts.** On shapes with a finite corona number, the plain
  study never exceeds the older survey, and equals it when it finishes.
- **Complete lists.** For one cell in all three families, and for two cells
  with bumps and dents, every single marking was also searched on its own.
  The sorter keeps exactly the right ones.
- **Conversion.** Marked patches and one marked tiling of twelve copies must
  turn into plain ones that the checker accepts. A bump against a bump must
  be refused.
- **Leads.** The confirmation accepts a tiler only as a tiler, refuses three
  shapes with a finite corona number, and confirms nothing at a step limit.
- **Bounds.** 200 cells and spans of 29 pass. One more cell, longer spans, a
  ring, a gap and a repeated cell are refused.
- **The row of five.** The tile is spelled out in the source. A test checks its
  edges, its three coronas and the exhausted fourth, also with bumps and
  dents exchanged.
- **Deeper covers.** The deeper search settles three open shapes in a test.
  It never refutes the two tilers made from the row of five, and it claims
  nothing when the steps run out.

## Limits and open cases

- **Scope.** The complete lists stop at five cells for `bumps_dents`, three
  for `halves_rotations` and two for `halves_all`. The ranked and shuffled
  orders are samples of one larger size each, with one seed per family.
- **Converted tiles.** `--plain` takes every marked tile with two coronas
  from the complete lists through four cells, and 12 one-corona tiles from
  each of the other two families. The other one-corona tiles were not
  converted. `--plain-more` takes the one tile with three coronas.
- **One open number.** The shape with 63 cells has two or three coronas. The
  search for a third one without holes stopped at 100,000 steps.
- **Direct samples.** Only the 12 deepest shapes got the full study.
- **A marked result is only a lower bound for the plain shape.** A plain
  shape can also fit in ways the marks forbid, so each one is searched from
  scratch.
- **What counts as proof.** A shape is called non-tiling only after an
  exhausted search that allows holes. For marked tiles the lists show an
  exact corona number, and only that no tiling with up to 8 copies per
  period was found, or 16 for tiles with three coronas or more. A tile with
  unequal numbers of bumps and dents cannot tile, since each bump needs a
  dent.
- **Trusted code.** Patches and tilings are replayed by a separate checker.
  An exhausted search has no such replay. Two different searches agree
  wherever both finish, but they share the grid code and the shape's
  orientations. One-corona answers for small shapes have a second solver.
- **Spans.** The span sum is the number of columns plus the number of rows
  in axial coordinates, in the best of the 12 orientations.
