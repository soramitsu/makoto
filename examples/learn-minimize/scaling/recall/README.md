# Eight late 640D Weierstrass hits

**All eight cases reached 50% gap closure in 761–948 evaluations.**
With a 1,024-call cap, mean evaluations charged fell from 1,024 to
867.875, a 15.25% reduction. When allowed to continue until a hit,
the previous optimizer took 1,074 evaluations on average. Across the
eight complete 2,048-call trajectories, the new best cost was lower
at 12,265 positions and tied at the other 4,119.

| Instance | First hit, previous → updated | Gap closed by 1,024 | First changed call | First lower best cost |
| ---: | ---: | ---: | ---: | ---: |
| 1425 | 1,030 → 877 | 49.54% → 56.96% | 385 | 469 |
| 1505 | 1,033 → 795 | 49.56% → 55.77% | 473 | 489 |
| 1631 | 1,050 → 829 | 48.38% → 55.45% | 473 | 523 |
| 1633 | 1,084 → 948 | 47.87% → 53.17% | 473 | 489 |
| 1669 | 1,047 → 877 | 49.33% → 55.28% | 453 | 575 |
| 1682 | 1,081 → 911 | 49.22% → 54.47% | 487 | 554 |
| 1695 | 1,067 → 761 | 48.58% → 55.34% | 473 | 474 |
| 1696 | 1,200 → 945 | 45.29% → 53.36% | 453 | 554 |

![Fraction of the original gap closed at each evaluation on all eight problems](progress.svg)

These problems were the remaining misses from the
[previous study](../turns/README.md). We used their traces to choose
the conditions and step sizes below. The [optimizer](../../../../crates/makoto-learn/src/minimize/block.rs)
sees the box and observed costs. Only the benchmark uses the instance
number and the optimum to calculate a hit. A hit closes at least half
the gap from the initial midpoint to that optimum.

## What delayed progress

Each joint batch measures 16 probes and fits a new center to the
differences in their costs. The new checks apply above 512 movable
axes. They reuse existing measurements and leave the evaluation
budget, target check and local fallback intact.

### Four provisional starts

On 1505, 1631, 1633 and 1695 the best of the first 16 joint probes
beat the midpoint but lost to a point found in the first 64 calls.
Learn used its first fitted center to generate the next batch without
charging a measurement for that center. All four later established
a new best at call 472, four batches after the existing review at
half a probe per axis. The optimizer now checks whether the early
probes support changing the directions around that record.

| Instance | Probe wins over midpoint, batches 1–3 | Gap closed, second probe winner → second fit | Third fit | Record at 472 |
| ---: | ---: | ---: | ---: | ---: |
| 1505 | 1, 5, 6 | 4.07% → 3.23% | 5.77% | 35.13% |
| 1633 | 1, 3, 6 | 6.07% → 7.30% | 7.54% | 34.68% |
| 1631 | 3, 5, 5 | 6.16% → 2.50% | 1.21% | 31.89% |
| 1695 | 7, 8, 10 | 6.93% → 3.12% | 3.82% | 33.43% |

With a single first-batch win and a record on the third fit, Learn
probes around the latest record using a smaller radius and balances
the signs over 16 batches. On 1631 and 1695 the second fit retained
less than half its best probe's gain. The next probe winner got worse
and the fit lost to the very first probe winner. These searches use a
wider radius and a 64-batch cycle.

We also [tried a broader rule](broad.patch) that allowed up to three
initial wins and removed the half-gain check. In a
[screened sample](pilot.txt) of 21 earlier problems it worsened 5,685
interim best values on 13 problems and delayed the hit on 674 by 17
calls. Only the [rejected pilot](pilot.csv.gz) allows worse results in
the archive audit.

### Four delayed starts

On the other four cases, the coordinate search remained productive
enough to hold off on joint probes for 384 calls. The previous joint
search needed another 119–272 evaluations to improve the earlier
winner. The [algorithm notes](../../../../docs/learn-minimize.md)
describe the exact tests and step sizes.

* **1425** set just one record in each of the last two 64-call
  windows. After improving by 4.15 and 0.74 percentage points in
  the middle windows, the last two gained only 0.57 and 0.14.
  Learn starts three quarters of the way from the midpoint to the
  best measurement, retaining more of the earlier progress.
* **1669 and 1696** both improved the best probe and the number of
  probes beating the midpoint in each of their first three batches.
  The fourth probe winner fell back on 1669, while the fit fell back
  on 1696. Learn keeps the fourth fit on 1669 because it beat all
  its probes. On 1696 it returns to the earlier best point.
* **1682** had already switched to balanced signs. All six centers
  improved in sequence but still trailed the earlier winner. The
  fifth fit lost to its best probe, then the sixth won as the best
  probe got worse. Learn narrows the radius around that sixth fit.

## Coverage and remaining misses

The [audit](../study.sh) checks the best value after every evaluation,
the gap at each checkpoint and first hits at 50%, 90% and 99% closure.
It counts each case once across repeated trials. The scaled budget is
3.2 calls per dimension, giving 1,024 calls at 320D and 2,048 at 640D.
The fixed results use the first 1,024 calls. A miss costs the full
budget. Separate fixed runs on the eight cases agree up to that cap.

| Weierstrass sample | Fixed hits, previous → updated | Scaled hits on both | Better best values | Worse |
| --- | ---: | ---: | ---: | ---: |
| [1–850](weier-a.csv.gz) and [851–1700](weier-b.csv.gz) at both dimensions | 3,392 → 3,400 | 3,400 | 12,265 | 0 |
| Held out, [1701–1750](fresh.csv.gz) and [1751–1800](extra.csv.gz) | 196 → 196 | 200 | 0 | 0 |
| Combined | 3,588 → 3,596 | 3,600 | 12,265 | 0 |

Of 5,529,600 comparisons, **every improvement came from the eight
development cases**. On the 200 new problems, both versions used
625.07 calls on average at the fixed cap and tied on all 307,200
best values. We saw no evidence of improved success on unseen cases.
The first 100 held-out problems had two pairs each and the other
100 had one. We left all four shared misses out of tuning.

| Remaining 640D instance | Gap closed by 1,024 | First hit, both versions |
| ---: | ---: | ---: |
| 1707 | 47.81% | 1,149 |
| 1708 | 44.70% | 1,132 |
| 1781 | 49.88% | 1,047 |
| 1792 | 48.75% | 1,081 |

Across all 1,800 instances at 640D the first extra success arrived by
call 768. Both versions hit 82 targets by call 640. By 768, 896, 960
and 1,024 calls the counts changed from 763, 1,507, 1,700 and 1,788
to 764, 1,512, 1,708 and 1,796. At 320D all 1,800 hit within 896
calls in both versions. Combined mean fixed charges fell from 629.339
to 628.992 calls. With the scaled budget they fell from 629.537 to
629.079.

## Wall time to return

The archived experiment passed a cost ceiling to the Rust optimizer.
The [timing script](../target_time.sh) now collects new measurements
with the [Makoto solver](../coco/solver.mkt) and
`--study recall --previous turns --current recall`.

The driver verifies the exact evaluation count at return.
Timing includes the COCO objective, Python callback
and model destruction. Each of the [first](target.csv.gz) and
[second](target-repeat.csv.gz) blocks warmed up both versions and
alternated order over 16 adjacent pairs per case. Times in milliseconds
are medians for each version. Ratios divide updated by previous time
within each pair, then take the median across both blocks. The 95%
intervals use a sign test across repeats of the same problem.

| Instance | First block, ms | Second block, ms | Pairs faster | Median ratio | 95% interval |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1425 | 678.55 → 541.24 | 307.03 → 264.04 | 26/32 | 0.8352 | 0.714–0.925 |
| 1505 | 408.37 → 339.50 | 269.36 → 203.94 | 28/32 | 0.7779 | 0.672–0.892 |
| 1631 | 378.28 → 342.12 | 275.62 → 230.66 | 24/32 | 0.8209 | 0.723–0.973 |
| 1633 | 401.36 → 372.97 | 278.08 → 254.25 | 19/32 | 0.8884 | 0.757–1.138 |
| 1669 | 279.35 → 255.91 | 387.95 → 362.86 | 25/32 | 0.8860 | 0.790–0.933 |
| 1682 | 302.69 → 229.11 | 343.02 → 332.20 | 23/32 | 0.9008 | 0.778–0.994 |
| 1695 | 349.45 → 246.44 | 307.63 → 221.32 | 27/32 | 0.6919 | 0.645–0.826 |
| 1696 | 271.32 → 261.39 | 223.43 → 207.39 | 22/32 | 0.9552 | 0.842–1.028 |

**Median paired return time fell 15.61%** with 194 wins in 256 pairs.
Earlier stopping accounts for most of this improvement. The previous
optimizer exhausted its budget on each problem. Load on the shared host
can correlate repeated timings, and the intervals for 1633 and 1696
include a tie.

The [fixed replay](replay640.csv.gz) continued after crossing the
threshold. In 24 pairs per case, median elapsed time through the first
hit or cap improved on seven cases and rose on 1696. The median ratio
across the eight cases was 0.8032 with a 95% interval of 0.727–1.039.
Across all 3,600 problems, median time to first hit or scaled cap had
a ratio of 0.9819 (0.9666–0.9989). Only 1,865 of those cases were
faster. With so few changed trajectories, host variability matters.

## Short-budget wall time

Learn now caches the first 16 KiB of signed column choices at compile
time. It finds the position from the random generator state and advances
that state by the same number of draws, including after a search resumes.
It generates a whole batch directly if any part falls outside the cache.
For equal spans that fit a machine word, each row selects coordinates
in groups of eight with a scalar remainder. This changes neither the
allowed coordinate range nor the sequence of proposals.

The table reports the original Rust timings. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.

The benchmark checked identical points and costs for 256 calls on ten
recorded cost streams and ten live shifted quadratics.
Each measurement covers five searches. Each cell is
the median of 2,880 paired ratios across [six](overhead.csv.gz)
[runs](overhead-repeat.csv.gz) ([3](overhead-3.csv.gz),
[4](overhead-4.csv.gz), [5](overhead-5.csv.gz), [6](overhead-6.csv.gz)).
Ratios below one favor the update.

| Workload | D | 64 calls | 128 calls | 256 calls |
| --- | ---: | ---: | ---: | ---: |
| Recorded costs | 320 | 0.9930 | 0.9714 | 0.9584 |
| Recorded costs | 640 | 1.0078 | 0.9538 | 0.9406 |
| Live quadratic | 320 | 0.9938 | 0.9963 | 0.9966 |
| Live quadratic | 640 | 0.9974 | 0.9985 | 0.9977 |

At 640D the median time per search on recorded costs fell from
56.03 to 53.38 µs at 128 calls and 126.78 to 118.27 µs at 256.
All six runs favored the change at both budgets and dimensions.
At 128 calls the individual run ratios ranged from 0.9678 to 0.9750
at 320D and 0.9505 to 0.9604 at 640D. The 64-call 640D replay was
0.78% slower. The optimized projection code starts after call 64.
The live quadratic showed only small differences.

For complete 128-call searches, including conversion to the grid and
the Python callback, each case had 24 alternating pairs per objective.
The case ratio divides median durations on each problem, and the
adjacent ratio compares the two runs within each pair. The intervals
use a sign test across cases.

| Objective | D | Median case ratio | 95% interval | Cases faster | Median adjacent ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weierstrass | 320 | 1.0035 | 0.8718–1.1379 | 50/100 | 0.9995 |
| Weierstrass | 640 | 0.9543 | 0.8850–1.0346 | 58/100 | 0.9832 |
| Weierstrass | Both | 0.9675 | 0.9012–1.0374 | 108/200 | 0.9983 |
| Sphere | 320 | 1.0014 | 1.0000–1.0029 | 37/100 | 1.0028 |
| Sphere | 640 | 1.0000 | 0.9991–1.0017 | 46/100 | 1.0000 |
| Sphere | Both | 1.0009 | 1.0000–1.0014 | 83/200 | 1.0000 |

**The full 128-call Weierstrass speedup remains uncertain.** On
the first 100 cases, the [initial block](short.csv.gz) gave a case
ratio of 1.0454 and the [repeat](short-repeat.csv.gz) gave 0.8609.
The [additional 100](short-extra.csv.gz) gave 0.9757. The cheaper
Sphere control was nearly flat, with a small slowdown at 320D.
See the [Sphere timings](sphere.csv.gz), [repeat](sphere-repeat.csv.gz)
and [extension](sphere-extra.csv.gz).

## Six-optimizer comparison

All 9,504 trials in the [fixed](fixed.csv.gz), [scaled](scaled.csv.gz)
and [single-worker](serial.csv.gz) controls matched the previous
study on every non-timing field. The first two use COCO large-scale
BBOB instances 11–15 with 24 functions at six dimensions. The
single-worker control uses instance 10. The scaled budget is 3.2
evaluations per dimension.

| Solver | Fixed hits / 720 | Scaled hits / 720 | Single-worker fixed hits / 144 |
| --- | ---: | ---: | ---: |
| Makoto Learn | 670 | 623 | 135 |
| Diagonal CMA-ES | 486 | 318 | 97 |
| AMM | 441 | 326 | 94 |
| Subplex | 404 | 175 | 84 |
| L-SRTDE | 275 | 113 | 59 |
| Uniform random | 86 | 53 | 20 |

Learn was first to reach 60 of 120 targets at every dimension under
both budgets in this harness. The table shows milliseconds to that
60th hit, including the cost of each solver interface. A dash means
no competitor reached 60 targets.

| D | Fixed Learn | Next fastest | Scaled Learn | Next fastest |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 0.111 | 0.664 Subplex | 0.086 | 46.444 diagonal CMA-ES |
| 40 | 0.217 | 1.646 Subplex | 0.199 | 22.106 AMM |
| 80 | 0.828 | 5.228 Subplex | 0.457 | — |
| 160 | 2.400 | 361.053 AMM | 2.817 | — |
| 320 | 11.617 | 460.321 diagonal CMA-ES | 11.382 | 444.995 diagonal CMA-ES |
| 640 | 112.540 | — | 115.880 | 942.026 diagonal CMA-ES |

On the [720 fixed problems](main.csv.gz), four alternating pairs
per case matched at all 737,280 distinct evaluation positions.
The median case ratio for time to hit or cap was 1.0000 overall,
0.9949 on 100 high-dimensional multimodal cases and 1.0355 on ten
high-dimensional Weierstrass cases. Full-duration ratios were
1.0015, 1.0010 and 0.9763. These timings do not show a consistent
advantage across objectives.

The [Griewank–Rosenbrock and Lunacek control](family.csv.gz)
matched all 122,880 best values, with 70 of 80 fixed hits and
77 scaled hits in each version.

## Reproduce

Start in `examples/learn-minimize/scaling`. The [archive audit](../study.sh)
uses Kamotsu, gzip and shell utilities. To verify the actual trajectories,
build both solvers from source with the [pinned packages](../requirements.txt).
The live replay reconstructs the first changed batch from the common
history, checks that each axis has eight steps in each direction and
compares every incumbent. These runs used Python 3.12.16 and rustc 1.95.0
on an Apple M2 Ultra.

```sh
./study.sh recall
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r requirements.txt
./test_scaling.sh --live
# Restore both versions in a temporary source tree.
src="$work/tree/crates/makoto-learn/src"
runner="$work/tree/examples/learn-minimize/scaling"
old="$work/previous"
mkdir -p "$src/minimize" "$runner"
cp ../../../crates/makoto-learn/src/minimize.rs "$src/"
cp ../../../crates/makoto-learn/src/minimize/block.rs "$src/minimize/"
patch -d "$src" -F0 -p1 < regions/previous.patch
patch -d "$src" -p1 < ridge6/previous.patch
patch -d "$src" -p1 < bend8/previous.patch
patch -d "$src" -p1 < trough7/previous.patch
patch -d "$src" -p1 < horizon5/previous.patch
patch -d "$src" -p1 < range14/previous.patch
patch -d "$src" -p1 < reconsider/previous.patch
patch -d "$src" -p1 < crossing/previous.patch
patch -d "$src" -p1 < fourlate/previous.patch
patch -d "$src" -p1 < ninth/previous.patch
patch -d "$src" -p1 < twins/previous.patch
patch -d "$src" -p1 < sweep/previous.patch
patch -d "$src" -p1 < rescue/previous.patch
patch -d "$src" -p1 < rebound/previous.patch
cp -R "$src" "$old"
patch -d "$old" -p1 < recall/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R recall turns "$runner/"
"$runner/study.sh" recall --replay "$old"
```

The [reverse patch](previous.patch) restores the optimizer measured by
the preceding study. To regenerate the trials, run
`bash recall/reproduce.sh` in the same environment. The [script](reproduce.sh)
copies the source to a temporary tree and builds each candidate separately.
It runs the studies sequentially. The archived studies ran concurrently
on a shared machine, so absolute timings can vary substantially.

| Optimizer source | SHA-256 |
| --- | --- |
| Previous minimize.rs | `1fc66f31810c51936a649c1a13fe37b7c4c403713c8b06b3e0754cc698b923cf` |
| Previous minimize/block.rs | `c748ec659fdc53b36dce0875e3696b836dcba5af1d85e48a68bcc9586f331a41` |
| Updated minimize.rs | `bd879cf743a5529b39a37952eed5b3eb4e3f7b378e824294c58078aa83044676` |
| Updated minimize/block.rs | `cf7c9211216ce94b674ba2d5cdea691edcca1217aee7ebc4363eb1c3bd98e453` |
