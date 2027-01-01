# The eight open two-corona shapes

The [deeper run](DEEP.md) left eight eight-cell polyhexes with two checked
coronas and no decision about a third. **All eight have exactly two
coronas, and none of them tiles the plane.** None reaches three, so none
is a candidate for seven. This result depends on search completeness
and the grid argument below.

## Reproduce

Run from the repository root. The commands create a private directory.

```sh
export MAKOTO_SEED="${MAKOTO_SEED:-$PWD/target/toolchain/makoto-seed}"
work=$(mktemp -d)
sh examples/learn-prizes/build.sh heesch "$work/tests" tests
"$work/tests"
sh examples/learn-prizes/build.sh heesch "$work/study"
"$work/study" --survivors
```

The mode has no random choices, clock or input files. It took 7.4 seconds
of CPU on 31 December 2026. Its output has this SHA-256.

```text
4e39498560fdc9c6ea9d7c144034f25685d30b9730ae5c1d22e4a0941ba0da1b
```

## Results

Cells are `q:r` in axial coordinates. Both searches exhausted depth three
for every shape.

| Shape | Cells | Any-order steps | Level-by-level steps |
| ---: | --- | ---: | ---: |
| 1 | 4:0 4:1 5:1 1:2 2:2 3:2 4:2 0:3 | 9,568 | 14,340 |
| 2 | 2:0 3:0 4:0 1:1 3:1 4:1 0:2 0:3 | 16,360 | 389,427 |
| 3 | 3:0 1:1 2:1 3:1 4:1 0:2 3:2 0:3 | 101,869 | 24,114 |
| 4 | 2:0 3:0 4:0 2:1 4:1 5:1 1:2 0:3 | 1,783 | 23,569 |
| 5 | 2:0 1:1 2:1 3:1 4:1 0:2 3:2 0:3 | 388 | 1,799 |
| 6 | 2:0 3:0 0:1 1:1 3:1 4:1 0:2 0:3 | 2,086 | 4,048 |
| 7 | 0:0 1:0 3:0 1:1 2:1 3:1 0:2 0:3 | 4,138 | 1,992 |
| 8 | 1:0 5:0 0:1 3:1 4:1 0:2 1:2 2:2 | 1,313 | 4,296 |

The any-order steps are for depth three alone. The level-by-level steps
add up depths one to three. No period of 1 to 15 copies gave a tiling.
Each shape was tried on all 2,261 period lattices of those sizes, and no
lattice stopped at its limit.

## How the shapes were decided

- **Starting point.** [The mode](src/resolve.mkt) first reproduces the
  `--deep` verdict for each table entry. The deeper census counts eight
  such shapes, and the table holds eight distinct ones, so none is missing.
- **Any-order search.** [This search](src/layers.mkt) branches on the
  most constrained cell that must be covered, in whichever corona it lies.
  A tile's corona number is its shortest tile path from the centre. Adding
  tiles can only lower it, so a cell that must be covered stays that way
  and no completion is lost.
- **Level-by-level search.** The [original search](src/corona.mkt) runs
  again with a higher limit and with holes allowed.
- **Period search.** [This search](src/lattice.mkt) looks for an exact
  cover of each torus. It is a consistency check here, since a tiling
  would contradict the two searches above.

Both corona searches drop a partial patch when it encloses a gap whose
area is not a multiple of eight. Whole tiles cannot fill such a gap, so
neither a patch of disks nor a tiling is lost.

The [existing checker](src/check.mkt) replays every corona patch and
would replay any tiling found. A disagreement between finished searches
stops the program.

## Controls

[The tests](src/trials.mkt) include these cases.

- The checker accepted seven coronas of one hexagon, four of a three-cell
  bar and the bar's periodic tiling.
- It refused patches with a missing tile, a moved cell, the wrong depth or
  the wrong shape, and tilings with a moved cell or the wrong lattice.
- Small step limits leave a shape open.
- The two corona searches agree on all 13 six- and seven-cell
  refusals that both finish within the test limits. The two torus searches
  agree on every hole-free six-cell shape for one and two copies.

All tests passed, and a separate local run also passed them under the
address and undefined-behaviour sanitizers. The default and `--deep`
outputs are byte for byte the same as before this mode was added. The
usage message now lists `--survivors`.

## Limits

- The checker verifies patches and tilings. It cannot verify that a search
  was exhaustive. Two different algorithms agree on that, but they share
  the shape and orientation code in [hex.mkt](src/hex.mkt).
- The result covers the whole plane only through the pen-and-paper grid
  argument in the [README](README.md#what-a-result-means).
- Every corona patch must be a disk. A definition that allows holes in the
  last corona could give a larger number, and this mode does not decide it.
- Each depth allows 200,000 any-order and 500,000 level-by-level steps.
  Each lattice allows 2,000.
- Only these eight shapes were pursued. The other 242 unresolved shapes
  through eight cells are still open.
