# Four delayed 640D Weierstrass searches

**All four reached the target within 979 evaluations.** Mean calls
charged at the 1,024 limit fell from 1,024 to 877, saving 14.36%.
With enough time to hit the target, the previous optimizer used
1,102.25 calls on average. Median time to return fell 14.64% across
128 paired measurements.

| Instance | First hit, previous → updated | Gap closed by 1,024 | First changed call | First lower best cost |
| ---: | ---: | ---: | ---: | ---: |
| 1707 | 1,149 → 826 | 47.81% → 54.74% | 555 | 588 |
| 1708 | 1,132 → 809 | 44.70% → 55.31% | 385 | 482 |
| 1781 | 1,047 → 894 | 49.88% → 53.00% | 385 | 537 |
| 1792 | 1,081 → 979 | 48.75% → 52.45% | 555 | 571 |

![Best gap closure through the fixed budget on four 640D Weierstrass problems](progress.svg)

A hit closes half the gap from the initial midpoint cost to the known
optimum. These four were the [previous study's misses](../recall/README.md).
We used them to select the rules below, so they are development cases.
The [optimizer](../../../../crates/makoto-learn/src/minimize/block.rs)
uses only the box, random stream and observations. The harness supplies
the target for early stopping and uses the optimum for scoring.

## What delayed the four searches

The coordinate sweep kept improving enough to defer joint probes
until call 385 on every case. A record is a new best cost over the
whole run. The table counts records in consecutive 64-call windows.

| Instance | 1–64 | 65–128 | 129–192 | 193–256 | 257–320 | 321–384 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1707 | 7 | 3 | 0 | 8 | 2 | 3 |
| 1708 | 8 | 1 | 0 | 4 | 3 | 5 |
| 1781 | 15 | 8 | 8 | 5 | 1 | 1 |
| 1792 | 6 | 3 | 0 | 1 | 1 | 4 |

**1708 and 1781 lost useful progress at the switch.** The old joint
search took until calls 642 and 644 respectively to improve the best
point from the coordinate sweep. Starting three quarters of the way
from the midpoint to that point shortened the wait. Two successive
integer midpoints keep the operation safe over the full numeric range.

* On 1708, two bursts of at least four records separated by a quieter
  window followed a flat window. Learn previously restarted from the
  midpoint. It now retains more of the winner and uses the existing
  smaller radius for a late start.
* On 1781, the middle of the sweep was productive. The old start
  retained half the displacement. The last two windows each set a
  single record and the gain grew from 0.10 to 0.45 percentage points.
  Learn retains more of the winner when that second isolated gain
  is larger. The radius and step stay the same.

**1707 and 1792 needed time for joint probes to pay off.** Both went
64 calls without a record in the third window. Each subsequent batch
uses 16 probes and fits a new center. After ten complete batches,
roughly a quarter probe per axis, the ninth and tenth centers had
each set a record. On 1707 the previous optimizer then went 135 calls
without improvement. On 1792 two of the next three fits lost ground.

At this review the new version keeps the latest winning center and
changes to balanced signs over 64 batches. The initial radius and step
coefficients stay at 0.035 and 0.09, with faster decay. This works
for both a search that had already returned to its second center
(1707) and one still using random probes (1792). The [algorithm
notes](../../../../docs/learn-minimize.md) describe when these reviews
apply. They need no extra evaluations.

## Rejected alternative

A [broader restart](broad.patch) after a flat third window or a
pair of isolated late records recovered all four cases by the cap.
The [screened pilot](pilot.csv.gz) compared ten relevant
histories. Seven had worse best values at a total of 3,190 evaluation
positions. Instance 230 lost a fixed-budget success.

| Instance | First hit, previous → broad → final | Worse best values, broad → final |
| ---: | ---: | ---: |
| 230 | 1,013 → 1,030 → 1,013 | 988 → 0 |
| 1154 | 894 → 894 → 894 | 1,383 → 0 |
| 1707 | 1,149 → 859 → 826 | 67 → 0 |
| 1792 | 1,081 → 928 → 979 | 54 → 0 |

On 1792 we accepted a later hit than the broad restart to preserve
every previous best value. On 943 the broad version also improved a
hit from 962 to 809 without setbacks. The final version leaves 943
unchanged. Only this rejected pilot allows worse values in the audit.

## Coverage and remaining misses

The [archive audit](../study.sh) compares every best-so-far value,
the gap at each checkpoint, final cost and first hits at 50%, 90%
and 99% closure. It counts a repeated problem once. The scaled cap
is 3.2 calls per dimension, or 1,024 calls at 320D and 2,048 at 640D.
Fixed results use the first 1,024 calls. A miss costs the full cap.
Separate [fixed runs](replay640.csv.gz) verify the four reported
trajectories' checkpoint values and hit counts through that budget.

| Weierstrass sample | Fixed hits, previous → updated | Scaled hits on both | Improved best values | Worse |
| --- | ---: | ---: | ---: | ---: |
| [1–900](weier-a.csv.gz) and [901–1800](weier-b.csv.gz) at both dimensions | 3,596 → 3,600 | 3,600 | 6,018 | 0 |
| Held out, [1801–1850](fresh.csv.gz) and [1851–1900](extra.csv.gz) | 194 → 194 | 198 | 0 | 0 |
| Combined | 3,790 → 3,794 | 3,798 | 6,018 | 0 |

The four development problems account for every improvement among
5,836,800 comparisons. On the 200 new problems all 307,200 best
values tied. Both versions used 628.305 evaluations on average with
the fixed budget and 629.445 with the scaled allowance. The first
100 cases had two pairs each, the other 100 had one. **There was
no measured improvement in success on unseen problems.**

| Dimension | Shared miss | Gap closed by 1,024 | First hit, both versions |
| ---: | ---: | ---: | ---: |
| 320 | 1822 | 39.42% | No hit in 4,096 |
| 320 | 1845 | 28.82% | No hit in 4,096 |
| 640 | 1830 | 47.23% | 1,098 |
| 640 | 1849 | 48.40% | 1,098 |
| 640 | 1850 | 47.82% | 1,081 |
| 640 | 1858 | 48.56% | 1,047 |

A separate [4,096-call extension](extended.csv.gz) on the two 320D
cases found only 40.48% and 29.35% closure respectively. Neither
version hit. Those extra calls stay outside the main totals. None
of these six cases informed the search changes.

At 640D both versions hit 811 of 1,900 targets by 768 calls. The
counts rose from 1,594 to 1,597 at 896 calls, 1,801 to 1,804 at 960
and 1,892 to 1,896 at 1,024. At 320D both hit 1,898 by 896 calls.
Combined mean fixed charges fell from 628.956 to 628.801 evaluations.

## Wall time to return

The archived experiment passed a target ceiling to the Rust optimizer.
The [timing script](../target_time.sh) now collects new measurements
with the [Makoto solver](../coco/solver.mkt) and
`--study rebound --previous recall --current rebound`.

The driver verifies how many evaluations the solver used. Timing
includes the COCO objective, Python callback, returning the result
and dropping the model. The previous optimizer exhausted its budget
in all four cases. The updated version stopped as soon as it hit.

The [first block](target.csv.gz) and [repeat](target-repeat.csv.gz)
each warmed both versions and alternated order for 16 pairs per case.
The millisecond columns show separate medians per version. To estimate
the effect of the change under varying machine load we divided updated
by previous duration within each adjacent pair, then took the median
of the 32 ratios. A ratio below one favors the update. Intervals use
a sign test on the ratios. Shared load can correlate repeats.

| Instance | First block, ms | Repeat, ms | Pairs faster | Median ratio | 95% interval |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1707 | 807.26 → 670.09 | 508.60 → 453.52 | 23/32 | 0.8594 | 0.710–0.997 |
| 1708 | 877.07 → 620.86 | 515.93 → 436.49 | 25/32 | 0.7476 | 0.618–0.880 |
| 1781 | 579.99 → 609.96 | 577.66 → 583.65 | 21/32 | 0.8901 | 0.789–1.100 |
| 1792 | 781.84 → 620.56 | 386.18 → 637.69 | 18/32 | 0.9402 | 0.740–1.283 |

The update returned sooner in **87/128 pairs**, with a median ratio
of 0.8536. With the previous solver running first the ratio was 0.8536,
and with the updated solver first it was 0.8559. Individual timings
were noisy. In particular, the second block was slower on 1792 and
the intervals on 1781 and 1792 include a tie.

The [separate fixed replay](replay640.csv.gz) continued after a hit.
The table gives median paired ratios with 95% intervals across 24 pairs
per instance. All four full-duration intervals include a tie. Most of
the practical benefit comes from earlier stopping.

| Instance | Time to hit or cap | Full 1,024 calls |
| ---: | ---: | ---: |
| 1707 | 0.791 (0.663–0.946) | 0.911 (0.780–1.162) |
| 1708 | 0.734 (0.630–0.924) | 0.986 (0.736–1.087) |
| 1781 | 0.853 (0.777–1.017) | 0.894 (0.832–1.132) |
| 1792 | 0.938 (0.861–1.077) | 0.951 (0.886–1.088) |

Across all 3,800 Weierstrass problems, time to first hit or scaled
cap was effectively flat. The median ratio of per-case medians was
1.0028 (0.9924–1.0202), with 1,881 faster cases.

## Short-budget wall time

Two changes reduce the work required to generate the same proposals.

* A thread keeps the first shuffle for one fully movable box dimension
  through 2,048 axes. It saves at most 16 KiB of axis indices on this
  host. A match requires the original random seed and advances the
  stream by the exact draw count. Changing the dimension replaces
  the permutation. Pinned axes and larger searches shuffle directly.
* For uniform spans of up to 48 bits, store the 16 probe sign bits
  in the same word as the upper endpoint. Probe selection reads
  one pair of words per axis. Wider spans retain the previous paths.

The table reports the original Rust timings. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.

The benchmark compared every proposed point and cost against
the original 256-call sequence before timing each
64-, 128- and 256-call budget. Each timing covers five searches.
The recorded-cost test measures the optimizer with fixed input costs.
The live quadratic also includes computation of the objective.

| Workload | Axes | 64 calls | 128 calls | 256 calls |
| --- | ---: | ---: | ---: | ---: |
| Recorded costs | 320 | 0.9647 | 0.9514 | 0.9448 |
| Recorded costs | 640 | 0.9633 | 0.9425 | 0.9327 |
| Live quadratic | 320 | 0.9939 | 0.9975 | 1.0003 |
| Live quadratic | 640 | 0.9931 | 0.9961 | 0.9979 |
| Recorded costs, changing size | 320–324 | 1.0185 | 0.9834 | 0.9550 |
| Recorded costs, changing size | 640–644 | 1.0138 | 0.9591 | 0.9483 |
| Live quadratic, changing size | 320–324 | 1.0022 | 1.0020 | 1.0016 |
| Live quadratic, changing size | 640–644 | 1.0004 | 0.9994 | 1.0004 |

The first four rows pool 2,880 paired ratios per cell over
[six](overhead.csv.gz) [runs](overhead-repeat.csv.gz)
([3](overhead-3.csv.gz), [4](overhead-4.csv.gz), [5](overhead-5.csv.gz),
[6](overhead-6.csv.gz)). At 640D median recorded-cost times fell from
19.68 to 19.02 µs at 64 calls, 51.03 to 48.35 µs at 128 and 118.18 to
109.98 µs at 256. Each of the six runs favored the update across all
three budgets and both dimensions. At 640D and 128 calls, separating
the pairs by order gave ratios of 0.9497 and 0.9348.

The last four rows pool 1,440 pairs from [three](vary.csv.gz)
[additional](vary-repeat.csv.gz) [runs](vary-3.csv.gz). Each search
used a different dimension from its predecessor to force a cache miss.
At 64 calls the optimizer paid for saving the permutation and never
reused it. This cost 1.85% at 320–324 axes and 1.38% at 640–644 on
recorded costs. At 128 and 256 calls the update remained faster on
recorded costs. Quadratic changes were small.

### Complete 128-call searches

Each new problem had 24 pairs per objective including the cost of grid
conversion and the Python callback. We first took the median paired
ratio for each problem, then computed a sign interval over the 100
problems per dimension. The last two columns pool adjacent ratios by
which version ran first.

| Objective | D | Median of paired case ratios | 95% interval | Previous first | Updated first |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weierstrass | 320 | 1.0005 | 0.9988–1.0020 | 0.9989 | 1.0030 |
| Weierstrass | 640 | 0.9992 | 0.9624–1.0063 | 0.9977 | 1.0003 |
| Sphere | 320 | 1.0014 | 1.0000–1.0029 | 1.0029 | 0.9972 |
| Sphere | 640 | 0.9957 | 0.9948–0.9971 | 0.9983 | 0.9931 |

**Full 128-call Weierstrass time showed no clear improvement.**
Using the ratio of separate case medians as in the previous study
also gave an inconclusive result across 200 cases, 0.9827 with an
interval of 0.9207–1.0556. The much cheaper Sphere control showed a
small slowdown at 320D and a small speedup at 640D. See the
[Weierstrass measurements](short.csv.gz), [repeat](short-repeat.csv.gz),
[extension](short-extra.csv.gz), [Sphere measurements](sphere.csv.gz),
[repeat](sphere-repeat.csv.gz) and [extension](sphere-extra.csv.gz).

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
| 20 | 0.104 | 0.638 Subplex | 0.094 | 43.867 diagonal CMA-ES |
| 40 | 0.219 | 1.765 Subplex | 0.189 | 9.858 AMM |
| 80 | 0.681 | 5.197 Subplex | 0.588 | — |
| 160 | 2.617 | 428.109 AMM | 4.139 | — |
| 320 | 7.788 | 566.742 diagonal CMA-ES | 15.202 | 339.969 diagonal CMA-ES |
| 640 | 71.644 | — | 70.848 | 1,137.489 diagonal CMA-ES |

Four alternating pairs on the [720 fixed problems](main.csv.gz)
confirmed equality at all 737,280 distinct evaluation positions.
The median ratio of case medians for time to hit or cap was 1.0000
overall, 1.0027 on the 100 high-dimensional multimodal problems
and 0.9407 on the ten high-dimensional Weierstrass problems. Ratios
for running all 1,024 calls were 1.0071, 0.9854 and 1.0331.

The [Griewank–Rosenbrock and Lunacek control](family.csv.gz)
matched all 122,880 best values. Both versions hit 70 of 80 fixed
targets and 77 of 80 with a scaled budget.

## Reproduce

Start in `examples/learn-minimize/scaling`. The [archive audit](../study.sh)
uses Kamotsu, gzip and shell utilities. To verify the actual trajectories,
build both solvers from source with the [pinned packages](../requirements.txt).
The live replay reconstructs the first changed probe batch from the common
history, checks that each axis has eight steps in each direction and
compares every incumbent. These runs used Python 3.12.16 and rustc 1.95.0
on an Apple M2 Ultra.

```sh
./study.sh rebound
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
cp -R "$src" "$old"
patch -d "$old" -p1 < rebound/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R rebound recall "$runner/"
"$runner/study.sh" rebound --replay "$old"
```

The [reverse patch](previous.patch) restores the optimizer measured by
the preceding study. To regenerate the trials, run
`bash rebound/reproduce.sh` in the same environment. The [script](reproduce.sh)
copies the source to a temporary tree and builds each candidate separately.
It runs the studies sequentially. The archived studies ran concurrently
on a shared machine, so absolute timings can vary substantially.

| Optimizer source | SHA-256 |
| --- | --- |
| Both versions of minimize.rs | `bd879cf743a5529b39a37952eed5b3eb4e3f7b378e824294c58078aa83044676` |
| Previous minimize/block.rs | `cf7c9211216ce94b674ba2d5cdea691edcca1217aee7ebc4363eb1c3bd98e453` |
| Updated minimize/block.rs | `df93dd42ed78e378419e21f42a2f2cdf0ae54af71f96155661c2af888ec940b9` |
