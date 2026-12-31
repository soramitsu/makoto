# Shapes of thirteen to sixteen cells

The `--beyond` mode repeats the [larger search](LARGER.md) above twelve
cells. **It found no candidate for a finite Heesch number of seven.** Two
shapes reached three or more coronas. Both reached all seven the mode
looks for, and both have a checked periodic tiling.

## Reproduce

Run from the repository root. The commands create a private directory.

```sh
export MAKOTO_SEED=$PWD/target/learn-prizes/makoto-seed
umask 077
work=$(mktemp -d target/learn-prizes/heesch-beyond.XXXXXX)
sh examples/learn-prizes/build.sh heesch "$work/tests" tests
"$work/tests"
sh examples/learn-prizes/build.sh heesch "$work/study"
"$work/study" --beyond
```

The random seed is fixed and the mode reads no clock or files. It took
17.7 and 24.9 seconds of CPU in two runs on 31 December 2026, with the
same output. This is its SHA-256.

```text
b1a663331372569de1a3c95007e79a7e2308345d2a989e060df745094d4c5fdb
```

## Finds

Cells are `q:r` in axial coordinates.

| Cells | Coronas | Tiling, copies per period | Shape |
| ---: | ---: | ---: | --- |
| 14 | 7 | 8 | 2:0 3:0 4:0 6:0 2:1 3:1 4:1 5:1 1:2 2:2 3:2 4:2 1:3 0:4 |
| 16 | 7 | 6 | 2:0 3:0 4:0 5:0 2:1 3:1 4:1 5:1 0:2 1:2 2:2 3:2 4:2 1:3 2:3 0:4 |

## Orders compared

Each order got the same pool, 240 probes per size and the same limits.
The shuffled order is the control. Counts are shapes with three or more
coronas and no tiling of up to four copies.

| Cells | Pool | Learn | Compact first | Shuffled |
| ---: | ---: | ---: | ---: | ---: |
| 13 | 2183 | 0 | 0 | 0 |
| 14 | 658 | 1 | 1 | 0 |
| 15 | 540 | 0 | 0 | 0 |
| 16 | 562 | 1 | 1 | 1 |

These are the same two shapes, found by more than one order. That is too
few to rank the orders.

## Method

1. Start from every eight-cell shape. Grow to twelve cells one at a time,
   keeping 600 random hole-free shapes at each size. These do not descend
   from the shapes that `--larger` chose.
2. Draw 2,400 of their thirteen-cell children. Drop those with holes or
   with a tiling of one or two copies.
3. Probe with 400 steps for one corona, 1,200 for two, and 4,000 for each
   later depth up to seven. At three, look for a tiling of up to four
   copies.
4. Grow 40 probed shapes into the next pool, the deepest first, then the
   most compact.
5. For up to twelve finds, look for a tiling of up to nine copies. A shape
   without one would go to both corona searches with 40,000 steps each.
   No shape got that far.

## Controls

The code stopped at twelve cells before. A shape key can hold sixteen, so
the searches and [the checker](src/check.mkt) now accept that many.

- **Every find.** The checker accepted each patch at its depth. It refused
  it one corona deeper, with a tile missing, and with a duplicated tile.
  It also replayed both tilings.
- **Sixteen cells.** [The tests](src/beyond.mkt) accept a four by four
  block, its patch and its tiling. They refuse the patch with the wrong
  shape or a moved cell, and the tiling with a moved cell.
- **First coronas.** The checker's own solver compares one corona on 48
  random shapes of nine to sixteen cells. The searches never miss a cover
  that a tiling could use. Where the any-order search finishes within 500
  steps, it agrees exactly on whether a corona without holes exists.
- **Grid size.** A long shape whose patch could leave the grid is left
  undecided, never exhausted.

The comparison first failed on a fourteen-cell shape. The solver accepted
a corona with a gap too small for any tile, which the search rightly
drops. The solver now also answers with such gaps refused, and that shape
is a permanent test. No earlier result changed.

All tests also passed under the address and undefined-behaviour
sanitizers. The default, `--deep`, `--survivors` and `--larger` outputs
are byte for byte the same as before.

## Limits

- This is a small sample. There are far more shapes of these sizes than
  the pools hold, and the larger pools descend from 40 shapes each.
- Most probed shapes stopped below three coronas under small step limits.
  They are undecided, and no finite corona number is claimed for any
  shape here.
- The period search holds at most 127 cells. That is nine copies at
  thirteen and fourteen cells, eight at fifteen and seven at sixteen.
- Beyond one corona, exhaustion has no independent check at these sizes.
- Sixteen cells is the most a shape key can hold. Going further needs a
  new shape encoding.
