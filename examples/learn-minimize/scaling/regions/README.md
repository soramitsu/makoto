# Can Learn leave a local minimum on a small box?

Learn now closes **90% of the gap on 1,046 of 1,296 new cases** with up
to 1,024 calls. The previous solver did so on 970 and uniform random
search on 346. Mean calls, counting every miss as 1,024, fell from
326.93 to 275.48. These [eight formulas](#landscapes) were run once,
after the last change to the solver.

On the [integer benchmark](../ranges/README.md) with 256 calls, hits at 90%
rose from 1,668 to 2,042 of 2,496. Most of the gain comes from the
eight-axis competing wells, which went from 24 to 344 of 448. Some
searches [got worse](#what-got-worse). Boxes with 288 or more movable
axes keep the search from the [Weierstrass studies](../ridge6/README.md)
unchanged.

## Why the previous solver stalled

We traced its proposals on the eight-axis wells. Each axis has four wells
a quarter of the span apart, and only one of them is the deepest.

* A single-axis probe moved at most 1/20 of the span in practice. The
  neighboring well is five times as far away. The search reached the
  bottom of the well it started in and kept refining it.
* Every later step was smaller. The step size only resets after eight
  halvings, to the same 1/20.
* The joint step moves up to eight axes at once. With one axis in the
  wrong well it can improve the others, so the best cost kept falling
  slightly and nothing signaled a stall.
* In a narrow rotated valley each joint step crossed the floor. Progress
  along the floor was a small remainder of each step.
* Once a group's proposals repeated, the search fell back to uniform
  samples of the whole box. In eight dimensions these almost never win.

One-axis wells worked because the line search looks at the whole axis.
The new search gives larger boxes the same view of each axis.

## What changed

The [region search](../../../../toolchain/learn/regions.mkt)
handles 2–287 movable axes. It keeps the block fit for descending and
adds three moves. [How the search works](../../../../docs/learn-minimize.md#how-the-search-works)
gives the details.

1. **Search single axes.** Each axis keeps its measured costs. The next
   call goes to the axis and interval with the largest improvement that
   the nearby slopes allow.
2. **Follow a valley.** After each pass, extend the line from an earlier
   best input to the current one.
3. **Open another region.** When the latest half of a region's calls
   brought at most 1% of its improvement, descend from a new uniform
   point. Then alternate with the best region.

Measured gain per call decides between descending and searching axes.
Boxes of up to 16 axes start with 2(D + 1) single-axis calls. The solver
sees bounds and costs. It never sees the budget, the ceiling, the family
or the hidden center.

### Tried and rejected

We chose among these on the tuning set, COCO instances 11–15 and the
64-call benchmark. These runs are not archived.

* Starting with single axes at every size. At 24–48 axes it hit more of
  the tuning targets, but on COCO at 20–80 axes the hits at 90% within
  64 calls fell from 58 to 41 of 216.
* Choosing the start from the first joint step, by comparing its gain
  with the largest single probe. The two cases looked alike by then.
* A fixed trial of 16 calls that doubled after each failure. It was
  gentler on smooth costs but found 146 instead of 167 of 195 targets
  at 48 axes.
* Keeping a prior slope on axes with one measurement. We tried three
  versions after the fresh run. At 1,024 calls they gave up 2 to 7 of 2,195
  hits at 90% and gained 7 to 16 on 1,780 at 99%. One also cut the three
  separate errors below from 23.45 to 20.78 calls. Adopting a change this
  small would have used up the fresh set.

## Results

Each entry gives random / previous / current. A miss costs 1,024 calls in
the mean. The two hopeless controls are left out of these totals.

| Set, cases | Gap closed | Hits by 1,024 | Mean calls |
| --- | ---: | ---: | ---: |
| **Fresh**, 1,296 | 50% | 750 / 1,189 / 1,256 | 494.32 / 140.58 / 89.72 |
| | 90% | 346 / 970 / 1,046 | 799.60 / 326.93 / 275.48 |
| | 99% | 104 / 813 / 892 | 960.51 / 482.89 / 424.35 |
| **Unseen**, 1,701 | 50% | 823 / 1,549 / 1,594 | 591.13 / 160.71 / 129.53 |
| | 90% | 369 / 1,312 / 1,426 | 844.20 / 344.28 / 281.99 |
| | 99% | 151 / 988 / 1,127 | 957.91 / 546.09 / 480.06 |
| **Signed**, 440 | 50% | 230 / 421 / 430 | 554.62 / 98.92 / 72.37 |
| | 90% | 80 / 335 / 381 | 886.92 / 353.72 / 256.09 |
| | 99% | 27 / 230 / 294 | 979.64 / 605.41 / 475.23 |
| **Tuning**, 934 | 50% | 582 / 932 / 934 | 458.88 / 42.58 / 35.67 |
| | 90% | 244 / 731 / 851 | 810.92 / 328.57 / 225.97 |
| | 99% | 67 / 527 / 634 | 965.84 / 564.02 / 448.48 |

**How strict is each set?** The tuning set guided the design. The unseen
set was written before the first change and run on a finished version,
where it hit 1,388 of 1,701 at 90%. Its rows by axis count showed that
three-axis boxes had become slower. That led to the single-axis start and
to a repair of the axis model, which had forgotten the best input after
another axis improved. So the unseen and signed sets are no longer
strictly held out. A second repair in between stopped the axis model from
growing without bound on a plateau and moved no total by more than two hits.
Before choosing the new start we wrote the fresh set, with new formulas
and seeds and some new axis counts. We ran it once, after freezing the solver.

**Hits by budget on the fresh set**

| Gap closed | 16 | 32 | 64 | 128 | 256 | 512 | 1,024 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 50% | 343 / 648 / 669 | 439 / 867 / 904 | 506 / 972 / 1,008 | 590 / 1,062 / 1,109 | 648 / 1,113 / 1,185 | 702 / 1,156 / 1,224 | 750 / 1,189 / 1,256 |
| 90% | 47 / 197 / 247 | 106 / 433 / 475 | 149 / 612 / 692 | 197 / 778 / 870 | 253 / 885 / 944 | 314 / 943 / 999 | 346 / 970 / 1,046 |
| 99% | 10 / 68 / 100 | 30 / 178 / 234 | 37 / 341 / 429 | 47 / 502 / 588 | 65 / 655 / 723 | 90 / 758 / 825 | 104 / 813 / 892 |

Among the successful fresh searches at 90%, the median number of calls
went from 40 to 37 and the 90th percentile from 232 to 242. The tail
grew because 57 of the 95 searches that newly hit do so after call 242.

**Fresh set by landscape**, 162 cases each

| Landscape | Hits at 90% | Mean calls, previous / current | Hits at 99% | Mean calls, previous / current |
| --- | ---: | ---: | ---: | ---: |
| Balance | 103 / 115 / 109 | 381.62 / 390.46 | 4 / 24 / 21 | 922.04 / 923.60 |
| Braid | 14 / 67 / 131 | 665.59 / 354.96 | 0 / 38 / 111 | 877.56 / 526.46 |
| Craters | 55 / 158 / 160 | 84.30 / 58.03 | 22 / 158 / 160 | 101.04 / 69.53 |
| Cusp | 0 / 42 / 43 | 800.25 / 807.12 | 0 / 16 / 25 | 945.33 / 920.97 |
| Fence | 37 / 142 / 152 | 244.13 / 200.63 | 0 / 134 / 136 | 376.58 / 338.89 |
| Moguls | 21 / 162 / 162 | 73.10 / 54.85 | 2 / 159 / 150 | 210.40 / 218.84 |
| Shelf | 54 / 122 / 127 | 315.39 / 286.62 | 52 / 122 / 127 | 315.80 / 287.44 |
| Weave | 62 / 162 / 162 | 51.06 / 51.17 | 24 / 162 / 162 | 114.37 / 109.03 |

**By axis count at 90%**, previous / current

| Set | Axes | Hits by 64 | Hits by 1,024 | Mean calls |
| --- | ---: | ---: | ---: | ---: |
| Fresh | 2 | 124 / 127 | 143 / 144 | 51.04 / 36.13 |
| | 3 | 100 / 120 | 136 / 138 | 118.96 / 88.74 |
| | 4 | 84 / 112 | 129 / 128 | 179.12 / 154.05 |
| | 6 | 61 / 102 | 120 / 123 | 272.12 / 206.15 |
| | 9 | 71 / 72 | 104 / 119 | 359.76 / 246.41 |
| | 13 | 62 / 51 | 99 / 119 | 370.60 / 258.80 |
| | 20 | 62 / 60 | 95 / 110 | 431.72 / 356.08 |
| | 40 | 43 / 43 | 77 / 93 | 540.92 / 508.85 |
| | 100 | 5 / 5 | 67 / 72 | 618.13 / 624.12 |
| Unseen | 8 | 94 / 104 | 154 / 182 | 280.40 / 132.93 |
| | 16 | 72 / 80 | 142 / 165 | 428.10 / 292.20 |
| | 32 | 50 / 57 | 120 / 138 | 506.51 / 437.72 |
| | 64 | 0 / 0 | 97 / 114 | 616.59 / 602.09 |
| | 128 | 0 / 0 | 89 / 91 | 699.34 / 705.98 |

Numeric width matters little. On the fresh set the mean at 90% fell from
311.21 to 253.20 calls on 8-bit axes, 337.57 to 275.10 on 32-bit axes and
343.16 to 274.68 on 128-bit axes. Irregular bounds, pinned axes
and signed mixed widths improved by 9–14%. Print every
group with `--by space`, `--by axes` and `--by family`.

**The controls stay hopeless.** No solver found the hidden point or
closed 90% of the gap on the random hash in any case. Learning
from earlier costs cannot help if they carry no information.

### Integer benchmark

This compares hits by 256 calls on the [original corpus](../ranges/README.md).
Entries give previous / current.

| Landscape, cases | 50% | 90% | 99% | Mean calls at 90% |
| --- | ---: | ---: | ---: | ---: |
| Distance, 1D, 384 | 384 / 384 | 384 / 384 | 384 / 384 | 3.86 / 3.86 |
| Four wells, 1D, 384 | 384 / 384 | 384 / 384 | 384 / 384 | 11.49 / 11.49 |
| Hidden point, 1D, 384 | 64 / 64 | 64 / 64 | 64 / 64 | 234.46 / 234.46 |
| Ridge, 8D, 448 | 448 / 448 | 364 / 418 | 32 / 108 | 133.08 / 96.44 |
| Terraces, 8D, 448 | 448 / 448 | 448 / 448 | 446 / 448 | 35.13 / 30.27 |
| Wells, 8D, 448 | 422 / 448 | 24 / 344 | 0 / 73 | 249.80 / 183.43 |
| **All, 2,496** | 2,150 / 2,176 | 1,668 / 2,042 | 1,310 / 1,461 | 113.46 / 94.10 |

Mean calls over all cases went from 52.10 to 49.90 at 50% and from 139.84
to 134.46 at 99%. No hit was lost at 50%, 29 were lost at 90% (24 ridges
and 5 wells) and 18 at 99%, all ridges.

### COCO functions and other optimizers

[COCO](https://coco-platform.org)'s 24 functions are mostly smooth, which
favors the old descent. Entries count hits by 64 / 256 / 1,024 calls.

| Cases | Solver | 50% | 90% | 99% |
| --- | --- | ---: | ---: | ---: |
| 3–10 axes, instances 111–115, 360 | Previous | 305 / 332 / 346 | 194 / 243 / 275 | 116 / 153 / 181 |
| | **Current** | 326 / 343 / 350 | 224 / 290 / 309 | 141 / 174 / 218 |
| 20–160 axes, instances 111–115, 480 | Previous | 240 / 401 / 447 | 111 / 243 / 276 | 54 / 153 / 233 |
| | **Current** | 240 / 400 / 444 | 113 / 245 / 304 | 61 / 153 / 231 |
| 20–160 axes, instances 11–15, 480 | Previous | 245 / 397 / 455 | 104 / 242 / 278 | 56 / 153 / 231 |
| | **Current** | 244 / 395 / 445 | 108 / 251 / 306 | 62 / 149 / 232 |
| | AMM | 82 / 242 / 387 | 28 / 131 / 273 | 16 / 87 / 179 |
| | Diagonal CMA-ES | 113 / 247 / 373 | 20 / 58 / 184 | 11 / 22 / 96 |
| | Subplex | 89 / 215 / 379 | 17 / 92 / 250 | 14 / 51 / 150 |
| | L-SRTDE | 56 / 170 / 262 | 18 / 40 / 76 | 13 / 18 / 36 |
| | Random | 42 / 61 / 79 | 12 / 17 / 20 | 10 / 13 / 14 |

The other optimizers' rows come from the [archived scaling study](../README.md).
The previous solver repeated all 480 of its archived searches exactly.
Instances 11–13 at 20–80 axes also helped choose the length of an axis
search, so the fresh instances are the cleaner comparison.

## What got worse

* **Lost hits.** On the fresh set 6 cases that the previous solver hit
  are missed at 50%, 19 at 90% and 21 at 99%, against 73, 95 and 100 new
  hits. Most of the losses at 90% are in balance, where one narrow
  constraint spans all axes. On the unseen set it lost 27 and gained 141
  at 90%. The losses are in lunar, lock, checker, ring, chebyshev and groove.
* **Early calls on 9–20 axes** pay for the single-axis moves. On the
  fresh set at nine axes, hits at 90% by 32 calls fell from 53 to 34. At
  13 axes, hits by 64 calls fell from 62 to 51 at 90% and from 42 to 29 at
  99%. By 128 calls the new search is ahead at 90%, but at 99% it still
  trails by 53 to 66 at 13 axes and 34 to 50 at 20. By 256 calls it has
  caught up at both targets.
* **Separable costs on two or three axes** suited the old cycle of line
  searches. Three separate absolute errors now take 23.45 calls in the
  [64-call benchmark](../../../../docs/learn-minimize.md#results-under-a-64-call-budget)
  instead of 13.12. All 64 cases still hit.
* **Precision on smooth costs above 16 axes.** On COCO at 256 calls the
  remaining gap grew by 65% at 20 axes and 31% at 40 in the geometric
  mean. At 1,024 calls it shrank by 20% at 20 axes and grew by 14% at 40,
  73% at 80 and 25% at 160. Most of this growth comes from
  searches where both versions had closed more than 99% of the gap.
* **50% targets on COCO at 20–160 axes** lost a net 3 of 447 and 10 of
  455 hits by 1,024 calls.
* **At 100 or more axes** there is little change. An axis search
  costs at least two calls per axis there. The mean at 99% rose from
  780.22 to 818.60 on the fresh set at 100 axes.

Steep rotated ripples, balance, cusp, decoys and interacting pairs remain
hard. The search has no model of which axes interact beyond the direction
of its own progress.

Comparing best costs call by call is closer than the hit counts. On the
fresh set the new search has the lower cost on more prefixes in 626
cases and on fewer in 670. Where both versions closed 99% of the gap,
it leads in 277 cases and trails in 515. Everywhere else it leads in 349
and trails in 155. It leaves poor regions sooner and refines
a solved case more slowly. [The archive](prefixes.csv.gz) holds
both counts for every case.

## Time

**Time to a tenth of the first cost**, or to the 1,024-call cap, on 3,437
cases of the fresh, unseen and signed sets. Each entry sums the medians of
seven rounds and gives previous / current. The two builds took turns going
first. The objectives are cheap formulas, so this mostly measures the
optimizers.

| Set | Axes | Cases | Total time, ms | Calls |
| --- | --- | ---: | ---: | ---: |
| Fresh | 2–7 | 576 | 4,715.1 / 47.0 | 89,459 / 69,849 |
| | 8–16 | 288 | 30.6 / 40.9 | 105,172 / 72,750 |
| | 17–100 | 432 | 318.1 / 374.9 | 229,071 / 214,423 |
| Unseen | 2–7 | 567 | 831.2 / 14.0 | 48,831 / 35,963 |
| | 8–16 | 567 | 57.2 / 67.2 | 192,347 / 113,742 |
| | 17–128 | 567 | 543.7 / 589.0 | 344,440 / 329,955 |
| Signed | 2–7 | 176 | 1,401.8 / 5.0 | 24,879 / 14,539 |
| | 8–16 | 88 | 11.3 / 7.8 | 34,634 / 16,661 |
| | 17–56 | 176 | 67.6 / 68.9 | 96,122 / 81,478 |

Below eight axes the old line search rescanned its log on every call, and
the new one returns far sooner. From eight axes on, the new search makes
fewer calls and spends more on each. With objectives this cheap it can
return later.

[A second run](searches-repeat.csv.gz) through `reproduce.sh` shows which
differences hold on this busy host. Entries give the first / second run.

| Axes | Cases | Total time, current over previous | Median ratio per case |
| --- | ---: | ---: | ---: |
| 2–7 | 1,319 | 0.01 / 0.01 | 0.35 / 0.34 |
| 8–16 | 943 | 1.17 / 1.03 | 1.40 / 1.43 |
| 17–128 | 1,175 | 1.11 / 0.89 | 1.02 / 1.07 |

At 8–16 axes a typical search takes about 40% longer on these cheap
formulas. The runs disagree on the total above 16 axes, so treat
that row as no clear change. On the fresh set at 8–16 axes the
saved calls repay the extra time once an objective takes about 0.4 µs.

**Optimizer CPU time per call** without the objective, in nanoseconds.
Each entry is the median of three problems with 21 repeats, previous /
current, at a fixed number of calls.

| Axes | 64 calls | 256 calls | 1,024 calls |
| ---: | ---: | ---: | ---: |
| 2 | 783 / 202 | 2,569 / 484 | 8,487 / 623 |
| 4 | 1,079 / 158 | 2,426 / 502 | 9,002 / 854 |
| 8 | 60 / 155 | 61 / 197 | 134 / 694 |
| 16 | 62 / 177 | 64 / 232 | 88 / 459 |
| 32 | 82 / 111 | 205 / 255 | 261 / 368 |
| 64 | 82 / 92 | 90 / 204 | 145 / 361 |
| 128 | 117 / 143 | 120 / 159 | 124 / 427 |
| 256 | 174 / 190 | 172 / 180 | 255 / 624 |
| 320 | 176 / 176 | 208 / 182 | 212 / 207 |

The current search stays below 1 µs per call. At 320 axes both versions run
the same search, so that row shows the noise. Everything ran on a shared
Apple M2 Ultra with rustc 1.95.0 while other jobs kept it heavily loaded.
Trust the paired ratios more than the absolute times.

## Landscapes

Each case hides the zero at a random input. Errors are taken as fractions
of each span and combined in floating point, so formulas are comparable
across widths. Costs scale by 2⁹⁰ and round down. The first call is the
upper midpoint, and the ceilings are 1/2, 1/10 and 1/100 of its cost.
The [source](../../../../crates/makoto-learn/examples/minimize/landscapes.mkt)
defines every formula in a few lines.

| Set | Formulas | Bounds | Axes |
| --- | --- | --- | --- |
| Tuning | sphere, valley, ridge, wells, ripple, rripple, bend, decoy, steps, cliff, sparse, pairs, abs, needle | 32-bit, irregular, pinned | 2, 4, 6, 8, 12, 24, 48, 96 |
| Unseen | chebyshev, ladder, lunar, groove, checker, product, saddle, lock, ring, hash | 8 to 128-bit, irregular, pinned | 2, 3, 5, 8, 10, 16, 32, 64, 128 |
| Signed | all of the above on new centers | signed 8 to 128-bit, mixed | 3, 7, 14, 28, 56 |
| Fresh | balance, moguls, shelf, craters, cusp, fence, weave, braid | 8, 32 and 128-bit, irregular, pinned, signed | 2, 3, 4, 6, 9, 13, 20, 40, 100 |

They include rotated valleys (valley, groove, saddle), deceptive basins
(decoy, lunar, craters), jumps (cliff, checker, fence), plateaus (steps,
shelf, chebyshev), interactions (ridge, pairs, weave, balance, bend) and
many wells per axis (wells, ladder, ripple, braid, moguls). Irregular
maxima range from 4 to 127 bits. Pinned axes do not count toward the axes.
Two tuning cases start on the lowest terrace and are left out.

## Reproduce

Check the archives from `examples/learn-minimize/scaling` with a current
Kamotsu on PATH. The [landscape reader](../landscape/src/main.mkt)
accepts archived prefix counts or regenerates them from two complete
sets of curves. Use a fresh `--prefixes` path when regenerating.
The [regional comparison](../regions.sh) combines the Makoto readers for
[integer widths](../ranges/src/main.mkt), [COCO](coco/src/main.mkt) and
[timings](times/src/main.mkt). The regression checks both archived timing
runs against the original reports, including their rounding.

```sh
./landscapes.sh
./landscapes.sh --by axes
./landscapes.sh --losses losses.csv --summary summary.csv
./regions.sh
./test_landscapes.sh
./regions/test.sh
./summary/check.sh
```

Build the [Makoto solver](../../../../toolchain/learn/minimize.mkt)
from the repository root with the [self-hosted seed](../../../../toolchain/README.md).

```sh
work=$(mktemp -d)
sh toolchain/learn/build.sh target/toolchain/makoto-seed "$work/minimize"
sh toolchain/learn/curves.sh "$work/minimize" > "$work/current.csv"
cut -d, -f1-12 "$work/current.csv" |
    cmp - <(gzip -dc examples/learn-minimize/scaling/regions/landscapes.csv.gz)
"$work/minimize" --ranges |
    cmp - <(gzip -dc examples/learn-minimize/scaling/regions/ranges.csv.gz)
```

From `examples/learn-minimize/scaling`, run
[`bash regions/reproduce.sh --solver-only`](reproduce.sh) to check both
policies offline. The [curve launcher](../../../../toolchain/learn/curves.sh)
assigns consecutive cases to up to eight processes and joins them in order.
Running `"$work/minimize" --landscapes` directly produces the same CSV
serially. Timed searches always run serially.
The [previous policy](previous.mkt) keeps the original
cycle of line searches and resumes interrupted block passes. The
[paired timer](timing.mkt) checks the same cases and call counts as the
archive. Wall and thread CPU times are new measurements on each machine.
Set `MAKOTO_SEED` to select another self-hosted executable.

With the Python environment from the [ridge6 study](../ridge6/README.md#reproduce),
run `sh overhead.sh --previous regions/previous.mkt --check-inputs --movable 288`.
The [callback adapter](../coco/solver.mkt) records the costs. The
[comparison](../check_inputs.mkt) checks each proposal in order. Omit
`--solver-only` from the reproduction command for the full study with the
package readers and COCO. The earlier studies used a reverse patch[^source-regions-previous]
to reconstruct the previous solver. Current comparisons select the
[Makoto policy](previous.mkt) directly.

### Historical source identities

| Source | SHA-256 |
| --- | --- |
| Previous `minimize.rs` | `2c512168253487a3ceae30206e1c301daced076b1cc218ab27765de7cf4c5247` |
| Updated `minimize.rs` | `f4178f8233b4c15825b4fef2baadb0297f013a42b7f49ad8c20e859378486878` |
| Previous `minimize/block.rs` | `f988c91bc39705ada0d3b723c0f812b6c3456d07e781891d739d7f90c588622c` |
| Updated `minimize/block.rs` | `2749232f49539573a464c6383d52984770c84344177a096b269644a6b55490f2` |
| Updated `minimize/regions.rs` | `dc2b79c2cb66e6bb8ee9c740a2684c469cfbc46c7fdf5095c3f66af336c0bd86` |

The archived runs used an earlier text of the updated `minimize.rs`, with
hash `ce628505b7e86e9b7ad8e92a5f60e34fa47f8c8fe2279363c8b11ecb6b68aa98`.
It chose the opening points with `if let` match guards, which Rust 1.94
does not accept. Both texts measure the same points. The previous solver
used those guards too. The Makoto comparison uses neither text as a build input.

[^source-regions-previous]: `git show 955093ddf:examples/learn-minimize/scaling/regions/previous.patch`
