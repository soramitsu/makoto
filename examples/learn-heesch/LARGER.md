# Larger shapes with three or more coronas

The `--larger` mode screens polyhexes of nine to twelve cells for three or
more checked coronas without a tiling. **It found no candidate for a
finite Heesch number of seven.** Four shapes reached three or more
coronas, and one reached seven. All four have a checked periodic tiling.

## Reproduce

Run from the repository root. The commands create a private directory.

```sh
export MAKOTO_SEED=$PWD/target/learn-prizes/makoto-seed
umask 077
work=$(mktemp -d target/learn-prizes/heesch-larger.XXXXXX)
sh examples/learn-prizes/build.sh heesch "$work/tests" tests
"$work/tests"
sh examples/learn-prizes/build.sh heesch "$work/study"
"$work/study" --larger
```

The random seed is fixed and the mode reads no clock or files. It took
16.5 seconds of CPU on 31 December 2026. Its output has this SHA-256.

```text
6f795c106d3c034d248494e6670a2ae65dead8976419e11bd43bdc7f1a9021b2
```

## Finds

Cells are `q:r` in axial coordinates. Coronas are the checked number
within the screening limits.

| Cells | Coronas | Tiling, copies per period | Shape |
| ---: | ---: | ---: | --- |
| 9 | 7 | 8 | 1:0 3:0 4:0 1:1 2:1 1:2 0:3 1:3 2:3 |
| 11 | 6 | 6 | 0:0 1:0 2:0 3:0 0:1 1:1 3:1 4:1 0:2 1:2 0:3 |
| 11 | 4 | 6 | 0:0 1:0 2:0 3:0 0:1 1:1 2:1 0:2 2:2 3:2 0:3 |
| 12 | 4 | 6 | 1:0 2:0 3:0 4:0 5:0 2:1 3:1 4:1 2:2 3:2 0:3 1:3 |

Their tilings need six or eight copies, more than the four tried while
screening. Several checked coronas and no small tiling therefore say
little on their own. The larger period search settled every case.

## Orders compared

Each order got the same pool, 240 probes per size and the same limits.
The shuffled order is the control. The table counts shapes with three or
more coronas and no tiling of up to four copies, before the larger
period search.

| Cells | Pool | Learn | Compact first | Shuffled |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 1187 | 0 | 1 | 0 |
| 10 | 398 | 0 | 0 | 0 |
| 11 | 490 | 1 | 2 | 1 |
| 12 | 366 | 1 | 1 | 1 |

Learn did no better than the shuffled order. Compact shapes came out
ahead, but counts this small do not establish an advantage.

## Method

1. Draw 2,400 random nine-cell shapes. Drop those with holes or with a
   tiling of one or two copies.
2. Probe the pool in each order with the [any-order search](src/layers.mkt).
   It gets 200 steps for one corona, 600 for two, and 2,000 for each
   later depth up to seven.
3. At three coronas, look for a tiling of up to four copies.
4. Grow 40 probed shapes by one cell for the next pool. The deepest shapes
   without a tiling go first, then the most compact.
5. For up to eight finds, look for a tiling of up to eight copies. A shape
   without one would go to both corona searches with 20,000 steps each.
   No shape got that far.

## Controls

[The checker](src/check.mkt) is separate from the searches. For every
patch with three or more coronas, it had to accept the patch at its depth.
It also had to refuse it one corona deeper, with a tile missing, and with
that tile replaced by a copy of the centre. It replayed every tiling
found at three coronas or later.

[The new tests](src/larger.mkt) accept a three-cell bar as a tiler and
refuse its patch with the wrong depth, the wrong shape, a missing tile or
a shifted tile. They stop one known eight-cell shape at two coronas and
leave another undecided under a small step limit. All tests also passed
under the address and undefined-behaviour sanitizers.

The default, `--deep` and `--survivors` outputs are byte for byte the
same as before. The usage message now lists `--larger`.

## Limits

- This is a sample. The nine-cell pool is part of the full list, and the
  larger pools descend from 40 chosen shapes each. Other shapes of these
  sizes may do better.
- Most probed shapes stopped below three coronas under small step limits.
  They are undecided, and no finite corona number is claimed for any
  shape here.
- Every patch must be a disk without holes, as in the [README](README.md).
- The target allows 200 cells. This mode stops at twelve.
