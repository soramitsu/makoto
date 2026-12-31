# Packing unit squares with Makoto Learn

This private [Squares in Squares](https://www.kaggle.com/competitions/squares-in-squares/overview)
experiment produced **446 improvements over grid layouts** among the
1,000 sizes. It writes 229,657 squares. Measuring the bounding boxes from
the exported coordinates gives a local total of **22.785415**. The padded
construction gives 22.785466 and the grid estimate is 28.937669. Lower
is better. Only the official evaluation can establish a leaderboard position.

## Replay

Run from the repository root with the [self-hosted seed](../../toolchain/README.md).

```sh
umask 077
work=$(mktemp -d)
sh examples/learn-prizes/build.sh squares "$work/test" tests
"$work/test"
sh examples/learn-prizes/build.sh squares "$work/pack"
"$work/pack"
"$work/pack" --csv > "$work/packing.csv"
"$work/pack" --replay "$work/packing.csv"
"$work/pack" --score "$work/packing.csv"
"$work/pack" --strips > "$work/before.csv"
"$work/pack" --score "$work/before.csv"
"$work/pack" --patches > "$work/patches.csv"
"$work/pack" --score "$work/patches.csv"
"$work/pack" --rectangles > "$work/base.csv"
"$work/pack" --score "$work/base.csv"
"$work/pack" --discover "$work/base.csv" > "$work/discovery.txt"
"$work/pack" --staggered > "$work/staggered.csv"
"$work/pack" --wide "$work/staggered.csv" > "$work/wide.txt"
cmp "$work/wide.txt" examples/learn-squares/audit/wide.txt
"$work/pack" --prior-wide > "$work/prior-wide.csv"
"$work/pack" --boundary "$work/prior-wide.csv" > "$work/boundary.txt"
cmp "$work/boundary.txt" examples/learn-squares/audit/boundary.txt
```

The [file reader](src/replay.mkt) checks complete groups in increasing n,
sequential zero-based IDs, six decimal places for centers and these radian angles
`0`, `0.7853981633974483`, or a six-decimal multiple of one microradian
from 0.000001 through 0.785398. It infers the grid ceiling from n, then checks
the enlarged shapes against a box one millionth smaller on each side than
the grid side length. Missing sizes retain the default grid score.
After the same validation, `--score` reconstructs the two coordinate
extents from the centers. It uses half a unit for the upright squares
and rounds the half-diagonal up to 0.707106781187 for the π/4 squares.
For the other angles it uses an upper bound on (cos θ + sin θ)/2.
It sums the larger extent divided by √n minus one over all 1,000 sizes.
Both score displays truncate to six decimal places. The coordinate
estimate does not use the planner's side lengths.
This is a deliberately narrow reader for local artifacts. Any use on Kaggle
requires separate review of the [data format](https://www.kaggle.com/competitions/squares-in-squares/data)
and [rules](https://www.kaggle.com/competitions/squares-in-squares/rules).

## Combining square patches

The [composition pass](src/compose.mkt) uses two existing layouts and
upright grids to fill the other corners. A related public method uses
rectangular pieces and subsequent seam repair. See [Mondrian, issue
500](https://github.com/jlevy/squares/issues/500) and [issue
914](https://github.com/jlevy/squares/issues/914). We use only our
own layouts from the strip search below, with at most two square
patches per composition. The stored input for each size is the strip
winner before composition.

Take two patches with i² + x and j² + y squares and lengths A, B,
where i + j = k. Set L = max(A + jW, B + iW), with W the padded grid
step. Put A at the lower left and B at the upper right. An i-by-j
grid fits at the upper left and a j-by-i grid fits at the lower right.
Their reserved rectangles avoid the two patches by the definition of L.
There are now k² + x + y squares. The two patches may intersect within
a square of width A + B − L, less than W.

Try reflections and transposes, dropping a common transpose by symmetry.
For each collision, compute the smallest shift (z,z) of the upper patch
that separates those two squares along any tested axis. Because the
overlap window is narrower than the sum of any two padded radii,
the x and y differences are nonnegative. Take the largest required z
and increase L by z. As a separate trial start with one extra square
and delete a square meeting every collision, if possible, at the base
length L. Consider only gains of more than eight millionths in padded
length. Recheck all pairs before retaining a result.

Of 186 patch pairs tried without dropping a square, 27 final layouts
improved with no shift. Shifts produced no further gains. The two
trials using a surplus square both improved the incumbent. Against
the unchanged strip export (`--strips`), the coordinate estimate fell
from 23.014838 to 22.987900. The [per-size replay](audit/patches.csv)
found 29 wins, 971 ties and no losses. Sizes 378, 418, 550, 754,
809 and 810 previously used the grid. Reversing the two files gave
29 losses and a failing exit code. A truncated file was rejected.
Ordinary and sanitizer runs agreed on the complete exports and replay.

## Combining rectangular patches

The [rectangular search](src/mosaic.mkt) reuses the four-corner strip
construction with a larger choice of corner spans. For 2 ≤ h ≤ w ≤ 31,
build a patch of width wW + δ and height hW + δ. The original planner
adds w − h rows above this rectangle. Discard those rows and record the
surplus r of the remaining count over wh. Each patch begins with an
upright square in its lower left corner. Keep the smallest δ for each
(w,h,r) and discard a patch if another fits in the same nominal spans
with at least as much surplus and at most its margin. This leaves 556
choices before transposition.

Place a sequence of these rectangles along the diagonal of a square
of side kW + Δ, using the largest selected δ as Δ. A dynamic program
retains the smallest Δ for a given length, sum of widths, sum of heights
and total surplus. It stores 36,240 such states. Both nominal sums are
at most 31, so at most 15 rectangles fit. The first patch fixes the
choice of axes. Subsequent patches may be transposed.

If the sums are x and y, use the k − x spare columns and k − y spare
rows to separate consecutive patches, one column or row per seam.
When neither is available, the overlap is confined to a corner of
width and height below W. Delete the upright square at the lower left
of the later patch. A separator itself is a rectangle of nominal height
or width zero. For each pair of rectangles or separators, fill the two
off-diagonal products with grids of upright squares. Shift the upper
grid up by Δ and the right grid right by Δ. Keep any remaining columns
and rows as final separators. The count is k² plus the sum of surpluses
less one per unseparated seam. A smaller count may omit cells.

The packing checker tests every proposed winner against the box and
every other square. Small controls include the touching and separated
two-patch cases and a 52-square construction from three five-square
patches. Moving two centers together must fail.

For the `--rectangles` baseline relative to `--patches`, [43 sizes improved](audit/rectangles.csv)
with 957 ties. Ten used a single rectangular patch, 24 used two and
nine used three. Against `--strips`, [71 sizes improved](audit/changes.csv)
with 929 ties. Neither comparison had a loss. The reversed comparisons
failed with the same loss counts. The two baselines reproduce their
previous CSV files byte for byte. The sanitized export matched the
ordinary export and score.

The [comparison reader](audit/main.mkt) links the existing geometry
checker and CSV reader without the planner. After the commands above,
run the following from the same directory.

```sh
cp examples/learn-squares/audit/main.mkt examples/learn-squares/src/angle.mkt \
  examples/learn-squares/src/geometry.mkt \
  examples/learn-squares/src/replay.mkt toolchain/learn/real.mkt "$work/"
sh toolchain/maintainer/reference-input.sh "$work/main.mkt" "$work/src" \
  binary64 bytes csv decimal fs -- angle geometry real replay > "$work/compare.input"
"${MAKOTO_SEED:-target/toolchain/makoto-seed}" < "$work/compare.input" > "$work/compare.c"
cc -std=c11 -O2 -DMAKOTO_TEST "$work/compare.c" -o "$work/check-tests"
"$work/check-tests"
cc -std=c11 -O2 "$work/compare.c" -o "$work/compare"
"$work/compare" "$work/before.csv" "$work/base.csv" > "$work/changes.csv"
cmp "$work/changes.csv" examples/learn-squares/audit/changes.csv
"$work/compare" "$work/patches.csv" "$work/base.csv" > "$work/rectangles.csv"
cmp "$work/rectangles.csv" examples/learn-squares/audit/rectangles.csv
"$work/compare" "$work/before.csv" "$work/patches.csv" > "$work/squares.csv"
cmp "$work/squares.csv" examples/learn-squares/audit/patches.csv
"$work/compare" "$work/base.csv" "$work/staggered.csv" > "$work/rotations.csv"
cmp "$work/rotations.csv" examples/learn-squares/audit/rotations.csv
"$work/compare" "$work/staggered.csv" "$work/prior-wide.csv" > "$work/wide.csv"
cmp "$work/wide.csv" examples/learn-squares/audit/wide.csv
"$work/compare" "$work/prior-wide.csv" "$work/packing.csv" > "$work/boundary.csv"
cmp "$work/boundary.csv" examples/learn-squares/audit/boundary.csv
```

## Strip search

The [planner](src/study.mkt) enumerates pairs of triangular arrays of
axis-aligned squares in opposite corners. The space between them can hold
squares rotated by π/4. It evaluates rows of constant x+y and two alternate
alignments of columns of constant x−y. Each plan can cover a range of n
by deleting surplus squares. Adding one row, one column and a corner to
a packing of m²+r gives a packing of (m+1)²+r. A separate five-square
construction puts a diamond between four corner squares.

The next sweep places triangular arrays at all four corners. In a box
of width L and height B, the lower right and upper left corners restrict
the centers by x−y ≤ L−cW−D and x−y ≥ −B+dW+D respectively for occupied
corners. Each fixed u = x+y yields an integer interval for x by substituting
2x−u for x−y and rounding inwards. Fill that interval at spacing D. Rows
are spaced by 2D in u, so they can use different offsets. A further
sweep takes B = L−qW and adds q upright rows above the rectangle. It
restricts the paired corner spans to differ by at most two across the
long sides and limits the difference of the first two spans to q+2.
The tests include a one-millionth overlap at the horizontal seam.

Diagonal strips have a long history. [Erich Friedman's survey](https://erich-friedman.github.io/papers/squares/squares.html)
discusses Göbel's construction, wider bands and adding an L-shaped border.
Sections 2 and 3 of the [2005 survey](https://www.combinatorics.org/files/Surveys/ds7/ds7v4-2005/ds7-2005.html)
describe the central rotated square and the off-center rectangle.
The coordinates here are generated locally from the integer constraints.
No competition files, previous entrants' coordinates or copied solutions
are inputs.

[Geometry](src/geometry.mkt) works in millionths. The half-width of an
axis-aligned square is padded to 500,001. A rotated square is covered by
a diamond of taxicab radius 707,109, allowing more than two millionths
for rounding the radian angle. Two such diamonds separate if their
centers differ by at least twice that radius on either diagonal projection.
For a mixed pair the diagonal bound is twice the half-width plus the
diamond radius. Horizontal and vertical separating axes are tested too.
All pairs in every exported group are checked without reference to the
layout construction. Tests include exact padded contact, one-micro-unit
overlap, boundary errors, malformed or truncated records and a known
ten-square construction.

## Comparisons

Within each band k² < n < (k+1)² for k from 2 through 31, the learner
and a seeded shuffle each measure 16 layouts from the same near-symmetric
pool. Features are the two corner sizes, side length and first-line offset.
The objective sums unweighted side savings for a plan, while the final
portfolio keeps the best length found for each n. Larger sums below are
better. The extra sweeps have more evaluations. These figures precede
adding borders and the five-square construction.

| Selection | Layout evaluations | Sum of side saved |
| --- | ---: | ---: |
| Learn | 480 | 31.247650 |
| Seeded shuffle | 480 | 33.953236 |
| Whole near-symmetric pool | 13,159 | 84.872380 |
| Including asymmetric corners | 65,108 | 87.983197 |
| Including four corners | 2,185,414 | 101.979945 |
| Including rectangles | 4,004,399 | 102.390436 |
| Including extra contact thresholds | 5,787,835 | 102.390436 |

The shuffle beat Learn on this deterministic sample. The final file uses
the full sweep. The estimated total decreased from 24.159809 with rows
alone to 24.133807 with columns, then 23.957337 with asymmetric corners,
23.073097 with four corners and 23.014888 with rectangles. The sweeps
count proposals, including equivalent layouts, and retain earlier winners.
For the final 1,783,436 proposals, consider a row of r diamonds with the
outer corner and wall constraints simultaneously tight. Its u coordinate
must be at least max(c,d+q)W + (2r+1)D − L. Equating candidate lower and
upper contacts gives additional trial sides. On a restricted set of
spans with q ≤ 3, these extra trials left the entire CSV unchanged.

## Staggered rows at other angles

The [first search](src/ladder.mkt) varies the width and height from
two to eight, the four triangular corner spans and a list of 19 angles.
A preliminary test with a single rigid block gave no gain. With rows
free to shift relative to one another, twelve sizes improved before
combining patches. Public background includes the [11-square case](https://squaremath.org/cases/11.html)
and [packing discussion](https://github.com/jlevy/squares/issues/967).
No coordinates from these sources are used.

At angle θ write (C,S) for the nearest even components of a side
vector of length 1,000,008 millionths. Use u = Cx + Sy and q = C² + S².
For each sampled u, increase y along the row, rounding x down to an
integer. Jump past upright obstacles using separating axes. After
placing a cell increase y by at least C. Distinct rows must be at least
q apart in nominal u. For each reachable count store the earliest
possible next u and the preceding count. This permits reconstruction
by regenerating just the selected rows. It optimizes the combination
of the sampled rows with their greedy counts, subject to the spacing
rule. It does not optimize the underlying continuous problem.

The optional `--discover` report lists n, two digits for width and height,
four for SW/NE/SE/NW spans, one million plus the angle in microradians,
the candidate margin and the previous margin, both in millionths.
It prunes based on earlier improvements. Coarse sampling and bisection
can miss feasible layouts. These are proposals only. The `--staggered` baseline
uses 16 selected rows, refines angles on grids with steps of 7,000,
1,000, 125 and 16 microradians and regenerates each patch. The
rectangular search then uses 572 blocks and 37,921 states. A clockwise
quarter turn preserves the angle of a square and moves an upright
SE corner to the SW position. A patch without an upright SW corner
can enter only in the turned orientation.

The [angle checker](src/angle.mkt) uses the exported centers and angles,
independent of row placement. It works with half-side 500,001 millionths
and fixed point sine and cosine at scale 10¹². Each Taylor recurrence
uses integer division. The first new term loses less than one scaled
unit. Subsequent error multipliers are at most 0.8²/12, so the total
from ten recurrences is below 10.57 units. The omitted tail adds less
than one unit, giving an error bound of 12 per component. The π/4
spelling has error below one scaled unit in either component. The
checker rounds the bounding half-width upwards. On the two axes of
either square, the required center separation is the padded half-side
times 1 + |cos Δ| + |sin Δ|, where Δ is the angle difference. It
tests the four axes. Computing the last two terms uses four products,
each with error below 25 scaled units. The guard adds 101 for these
and the final division, plus 12 times the coordinate differences'
taxicab norm for the center projection. Equal angles use the exact
factor two. Groups with only upright and π/4 squares still use the
earlier diamond test. The separate comparison executable shares these
checks. Neither executable runs the competition evaluator.

Compared with the `--rectangles` file, [37 sizes improved](audit/rotations.csv),
963 tied and none regressed. Sizes 29, 55 and 71 previously used the
grid. The coordinate estimate decreased from 22.942848 to 22.879176.
The reversed comparison failed with 37 losses. The new sweep keeps this file as its baseline.

## Wider patches

The [second sweep](src/ladder.mkt) extends the larger dimension k
from nine through 31, stopping at 1,000 cells. Use width k−1 or k
and height k−2, k−1 or k. At least one dimension must equal k.
Test twelve initial angles spaced 48,000 microradians apart down
from 785,398. Restrict the SW and NE corner spans to at most three.
Require each long corner to come within one grid step of another
corner along at least one wall.

Write C and S for the positive components of the padded edge vector,
with C ≥ S. Restrict each tilted center to satisfy

```text
dW − height + C ≤ x − y ≤ width − cW − C
```

where c and d count the SE and NW corner spans, and width and height
here include the margin. Use one extra micro-unit on the lower side
before rounding x down. On the SE side the nearest interior diagonal
of upright centers has x−y = width−cW+2W. Its difference from any
tilted center is at least 2W+C, exceeding W+C+S, the combined
axis-aligned box allowance on that diagonal. The NW side works the
same way. Only the outer diagonal of each long corner remains. At a
given x, test its own grid column and the two adjacent columns from
that wall. More distant centers are at least 1.5W away horizontally.
Check both short corners in full. These restrictions can miss
arrangements. The final checker still compares every pair.

The [93 proposals](audit/wide.txt) include repeats. Each line gives
the refined angle code, row divisions and margin, then n, width and
height in cells, the SW/NE digits together, SE and NW separately, the
initial angle code, coarse margin and previous margin. The coarse
margin controls pruning. Refinement does not change subsequent
search decisions. The ordinary export stores just the parameters in
`wide_seed` and regenerates every patch. Its bytes matched a separate
run that refined all 93 from their coarse parameters.

Admitting these patches to the same composition search produced
665 blocks and 38,236 states. Across all 1,000 sizes,
[89 improved](audit/wide.csv), 911 tied and none regressed relative
to `--staggered`. All 446 non-grid sizes remained the same. The
coordinate estimate decreased from 22.879176 to 22.808943.
The test at n = 87 repeats angle refinement from a coarse proposal.
The n = 983 test rejects a box narrowed by one millionth.
The earlier comparison program reads the new file without changes.

Two exploratory variations shortened successive rows of each long
corner by an additional floor or ceiling of a multiple of one
quarter. Neither produced a better coarse proposal on its small
sample. A second trial with no upright corners also yielded none.
These pilots were exploratory and are outside the reproduction
commands. The next search lets each staircase change
independently.

## Removing selected boundary squares

Consider the new layout for 54 squares. Its four upright corner
triangles start with 1, 0, 21 and 21 squares. Removing the last three
outer squares on each of the two long staircases leaves 37 upright
squares. Seventeen tilted squares complete the packing. The measured
side fell from 7.886304 to 7.860540.

The [boundary search](src/ladder.mkt) can shorten the two long corners
independently, including changes partway along a staircase. A mask
has one bit per square on each outer diagonal, indexed by column
from its wall. Bits 0 through 30 refer to SE, bits 31 through 61
to NW. The high bit selects the new obstacle test. Removing every
outer square from a corner simply shortens the whole corner by one.
Some proposals therefore repeat earlier types at different angles.

At projected row coordinate u, let q = C² + S² as above. An upright
center with projection v affects a row only if

```text
|u − v| < q/2 + H(C + S).
```

Here H = W/2. The projection used in the obstacle test can fall
below u by less than C when x is rounded down. The test uses the
right side less C, so outside the displayed interval this obstacle
cannot change a row. Along one staircase the v values differ by
W(C+S). The interval length q+W(C+S) is less than twice this spacing
for the angles sampled. Thus at most **four decisions** are active
across both corners. The inner diagonal is tested too, using the
previous restriction with each long span shortened by one. More
distant diagonals are excluded by the same separation argument.

For each sampled u and each subset of active cells to remove,
store the largest total size seen so far, including the upright
corners. Either skip this row and look back one sample, or take
its greedy count and look back a full pitch. The two choices
must agree about every cell active at both sample positions.
Pay for a new removal only once. Each cell's interval is contiguous,
so an expired removal cannot affect any later row. The winning full
mask is saved for regeneration. This recurrence operates on sampled
rows and the particular greedy placement rule. It gives no continuous
optimality guarantee.

The sweep tries k from 4 through 31, widths and heights k or k−1
with at least one k, and SW and NE spans from 0 to 2 with NE no
larger than SW. The long spans are maximal subject to the neighboring
short ones. Skip long spans summing to more than width + height − 2.
Use 27 angles starting at 785,398 microradians with decrement 22,000,
and eight samples per pitch. Try a margin 500 millionths below the
current one, reducing the target when a trial falls short. The
fixed-mask refinement tries finer angles and row positions. A
temporary-space guard skips cases where the target plus the
number of removals exceeds 1,040. Earlier improvements prune
later proposals. Outputs depend on the input portfolio.

The [parameter rows](audit/boundary.txt) from 39,726 trials record
28 proposals, each regenerated and checked in the default export.
They give surplus, width, height, four corner spans, angle code,
margin, missing-cell mask and row divisions. The combined search
used 693 blocks and 38,308 states. Relative to `--prior-wide`,
[38 sizes improved](audit/boundary.csv), 962 tied and none regressed.
The reverse comparison reported 38 losses. All 446 groups remain.
The local coordinate estimate is **22.785415**, down from 22.808943.

For three angles and four sampling resolutions per pitch, the
small control compares the recurrence with all 64 fixed removal
masks of a four-by-four example using the earlier row recurrence.
The 54-square test rejects a box narrowed by one millionth and a
duplicated square. The final coordinate comparison uses the earlier
reader and its full pair tests. The next experiment is to let the
active decisions include part of the second diagonal and measure
whether the new choices pay for the extra search.
