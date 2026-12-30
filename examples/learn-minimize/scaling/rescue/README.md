# Recovering six Weierstrass misses

All six crossed the 50% target in **485–911 objective calls**. At 320D,
instances **1822** and **1845** had still missed after 4,096 calls.
They now hit at 485 and 519. With failures charged the full 1,024 calls,
the six-case mean fell from 1,024 to 743.5 calls (27.4% fewer).

![Best gap closure against objective calls on all six cases](progress.svg)

The target is halfway from the initial midpoint cost to COCO's known
optimum on BBOB large-scale function 16. The optimizer only sees the box
and the measured costs. The stopping benchmark also gives it the cost
ceiling. No test uses function or instance identity to select a search
strategy. The benchmark supplies the known optimum only to the scoring
and stopping harnesses.

| D | Instance | First hit, previous → updated | Gap closed by 1,024 | First different input | First lower best cost |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 320 | 1822 | >4,096 → 485 | 39.42% → 67.81% | 129 | 142 |
| 320 | 1845 | >4,096 → 519 | 28.82% → 64.89% | 129 | 156 |
| 640 | 1830 | 1,098 → 911 | 47.23% → 53.45% | 385 | 505 |
| 640 | 1849 | 1,098 → 843 | 48.40% → 54.61% | 385 | 520 |
| 640 | 1850 | 1,081 → 894 | 47.82% → 56.53% | 385 | 517 |
| 640 | 1858 | 1,047 → 809 | 48.56% → 56.03% | 385 | 488 |

## Why the searches stalled

### 320D

Let P be the largest absolute cost change on the initial eight
single-axis probes relative to the best of the first three observations.
On both cases, the cost range on calls 14–64 fell below the 4P threshold
for switching to joint probes. At 256 the ranges exceeded 4P, but the
search needed ten new lows on calls 14–256 to switch. It had eight and
six. Continuing the same search made little further progress.

| Instance | Range / P at 64 | Range / P at 256 | Calls setting records on 14–64 | On 65–128 | Gain / P by 128 |
| ---: | ---: | ---: | --- | --- | ---: |
| 1822 | 2.85 | 4.12 | 16, 40, 52 | 85, 106 | 1.84 |
| 1845 | 3.62 | 4.87 | 26, 55 | 99, 122 | 1.29 |

The [new check](../../../../crates/makoto-learn/src/minimize/block.rs)
uses observations already available at 128 calls. With 288–384 movable
axes and no pending switch, look for two new lows at least eight calls
apart in each window and at most five new lows in total. Each window
must also contain a cost more than P above the initial reference.
Require overall improvement above P, retain the initial spread and
joint-fit checks, then center 16 balanced probes at the best measured
input. Use a 5% radius, step coefficient 0.12 and a 16-batch sign cycle.
The [algorithm notes](../../../../docs/learn-minimize.md) give the full
conditions and decay schedule.

The [4,096-call replay](extension.csv.gz) matched the
[previous measurements](../rebound/extended.csv.gz) for both baselines.
At that cap gap closure rose from 40.48% to 78.93% on 1822 and from
29.35% to 77.75% on 1845. Best values improved on 7,896 of 8,192 calls
and tied on the rest. These extra calls do not count toward the headline
success rates.

### 640D

The four searches were already scheduled to switch after 384 calls.
They had made useful progress, yet the previous joint search started
back at the box midpoint. All four set at least four records on both
65–128 and 193–256, with most of the middle gain in the latter window.

| Instance | Gain / P on 193–256 | On 129–256 | On 257–384 | Step coefficient |
| ---: | ---: | ---: | ---: | ---: |
| 1830 | 1.218 | 1.365 | 0.629 | 0.14 |
| 1849 | 1.428 | 1.729 | 0.828 | 0.15 |
| 1850 | 1.187 | 1.285 | 0.549 | 0.14 |
| 1858 | 1.104 | 1.104 | 1.920 | 0.125 |

For delayed starts above 512 movable axes, give the existing rules
priority. With those record counts, require a gain above P on 193–256
and at most 2P in each of the longer windows in the table. Move three
quarters of the way to the winner with two integer midpoints, then use
a 4% radius and a 64-batch sign cycle. Take the shorter step when the
gain on 257–320 exceeded P and therefore slowed in the last window.
Use the longest step on a rising gain. The switch costs no extra calls.

## Rejected alternatives

We compared the best measured cost **after every call**, even after
the target had been reached. These pilots are separate from the final
trials.

* The [broader rule](broad.patch) used only a low record count for
  the early switch. It worsened [intermediate values](pilot320.csv.gz)
  on 910, 1277, 1333, 1768 and 1880. On 910 the hit moved from 545
  to 706. At 640D, dropping the limit on recent gains gave an earlier
  hit on [242](pilot640.csv.gz) but worsened 297 best values. The final
  version preserves the previous results on all six.
* The [first step schedule](stride.patch) hit 640D case
  [1906](stride.csv.gz) at 826 instead of 1,038 but lost ground on
  calls 1,965–1,981. The 0.125 step hits at 894 without losing ground.
* [Accepting clustered records](cluster.patch) hit 320D case
  [2013](cluster.csv.gz) at 434 instead of 651, but the best value
  was worse on calls 131–143. Its last two records were consecutive
  on calls 101 and 102. Requiring separated records preserves the old
  hit and every earlier best value.

Instances 1901–2100 informed those decisions. We counted **all 400**
as development problems and set aside a further 200 for validation.
The rules are empirical. The six cases that motivated them cannot
estimate how often the same patterns will help on another objective.

## Coverage and remaining misses

The fixed cap is 1,024. The scaled cap is 3.2 × D, which gives 1,024
at 320D and 2,048 at 640D. Each problem counts once, regardless of
timing repeats. Each call contributes one comparison of the best
value so far, through the scaled cap. Empty hit fields count as misses.

| Sample, both dimensions | Fixed hits, previous → updated | Scaled hits, previous → updated | Improved best values | Worse |
| --- | ---: | ---: | ---: | ---: |
| Previous [1–950](weier-a.csv.gz) and [951–1900](weier-b.csv.gz) | 3,794 → 3,800 | 3,798 → 3,800 | 9,431 | 0 |
| Additional development [1901–2100](review.csv.gz) | 388 → 389 | 397 → 397 | 1,495 | 0 |
| Held out [2101–2150](fresh.csv.gz) and [2151–2200](extra.csv.gz) | 197 → 197 | 199 → 199 | 0 | 0 |
| All 4,400 | 4,379 → 4,386 | 4,394 → 4,396 | 10,926 | 0 |

No previous 50%, 90% or 99% target was lost or delayed. Of 6,758,400
best values, 6,747,474 tied. Apart from the six motivating cases, the
only gains were at 640D on 230 (1,013 → 842) and 1906 (1,038 → 894).
The overall mean charge fell from 630.337 to 629.886 calls at the fixed
cap and from 630.736 to 630.230 at the scaled cap. Both versions used
635.65 and 641.085 respectively on the holdout.

The first 128 evaluations gave no hits in either dimension. At 320D,
the 512-call count rose from 1,653 to 1,654 and the 640-call count
from 2,018 to 2,020. At 640D, 934 cases hit by 768 calls in both
versions. By 896 the count rose from 1,837 to 1,842.

Fourteen fixed misses remain, all shared. Ten hit shortly after the
cap. The four marked with a dash still missed in separate
[320D](pending320.csv.gz) and [640D](pending640.csv.gz) extensions.

| D | Sample | Instance | Gap closed by 1,024 | First hit through 4,096 |
| ---: | --- | ---: | ---: | ---: |
| 320 | Development | 1916 | 34.51% | — |
| 320 | Development | 2000 | 26.03% | — |
| 320 | Development | 2068 | 34.53% | — |
| 640 | Development | 1901 | 47.32% | 1,047 |
| 640 | Development | 1907 | 48.79% | 1,115 |
| 640 | Development | 1930 | 47.99% | 1,047 |
| 640 | Development | 1942 | 49.80% | 1,033 |
| 640 | Development | 1943 | 43.33% | 1,166 |
| 640 | Development | 1969 | 49.94% | 1,030 |
| 640 | Development | 2080 | 47.24% | 1,081 |
| 640 | Development | 2096 | 49.39% | 1,098 |
| 640 | Held out | 2111 | 48.51% | 1,047 |
| 640 | Held out | 2126 | 37.03% | — |
| 640 | Held out | 2187 | 48.14% | 1,064 |

By 4,096 calls, the three remaining 320D cases closed 35.07%, 26.88%
and 35.49% of their gaps. The 640D case closed 37.80%.

## Short-budget wall time

### Actual return at the target

The archived experiment passed a ceiling to the Rust optimizer.
The [timing script](../target_time.sh) now collects new measurements
with the [Makoto solver](../coco/solver.mkt) and
`--study rescue --previous rebound --current rescue`.

The driver checks both the returned call count and COCO's evaluation
counter. Timing includes the live objective, callback, return and model
destruction. Each of [two](target.csv.gz) [blocks](target-repeat.csv.gz)
warmed both solvers and alternated order for 16 pairs per case. The
millisecond columns show each version's median. The ratio column uses
the median of 32 adjacent updated / previous times. Intervals use a
sign test. Shared load can correlate repeated measurements.

| Instance | First block, ms | Repeat, ms | Updated faster | Median ratio | 95% interval |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1822 | 326.94 → 154.22 | 236.37 → 118.05 | 31/32 | 0.4694 | 0.412–0.591 |
| 1845 | 286.97 → 156.66 | 207.28 → 95.13 | 28/32 | 0.5046 | 0.390–0.678 |
| 1830 | 497.78 → 444.10 | 479.32 → 394.26 | 24/32 | 0.8781 | 0.830–0.965 |
| 1849 | 494.05 → 396.02 | 396.09 → 343.33 | 25/32 | 0.8239 | 0.741–0.966 |
| 1850 | 412.54 → 403.75 | 413.24 → 350.40 | 23/32 | 0.8762 | 0.789–0.977 |
| 1858 | 497.14 → 382.76 | 395.56 → 322.84 | 27/32 | 0.7349 | 0.694–0.883 |

The updated optimizer returned sooner in **158/192 pairs**. The median
paired ratio was 0.7691, or 23.09% less time. The ratio was 0.7576
when the previous version ran first and 0.7766 in the reverse order.

The [320D](replay320.csv.gz) and [640D](replay640.csv.gz) fixed replays
continued through 1,024 calls. Using the first-hit timestamp or the
full duration for misses, all six case medians improved. The median
ratio across those six was 0.8163. Across all 4,400 Weierstrass cases,
time to the first hit or scaled cap was essentially flat at 0.9990
(95% interval 0.9850–1.0104).

### Native optimizer time

The tables report the original Rust timings. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.

The benchmark checked proposed inputs and costs before timing.
Recorded costs isolated the search loop. The shifted quadratic
included a live objective. Ratios below one favor the
update. Each pair times five searches. The repeated-dimension test
uses 2,880 pairs per cell across six runs. The changing-dimension test
uses 1,440 pairs per cell across three runs.

| Workload | D | 64 calls | 128 calls | 256 calls |
| --- | ---: | ---: | ---: | ---: |
| Recorded costs | 320 | 0.9500 | 0.9331 | 0.9234 |
| Recorded costs | 640 | 0.9760 | 0.9427 | 0.9207 |
| Live quadratic | 320 | 0.9848 | 0.9828 | 0.9801 |
| Live quadratic | 640 | 0.9920 | 0.9898 | 0.9894 |
| Recorded costs, changing size | 320–324 | 0.9429 | 0.9475 | 0.9356 |
| Recorded costs, changing size | 640–644 | 0.9622 | 0.9485 | 0.9388 |
| Live quadratic, changing size | 320–324 | 0.9812 | 0.9821 | 0.9791 |
| Live quadratic, changing size | 640–644 | 0.9875 | 0.9902 | 0.9920 |

At 128 calls, separate median replay times went from 29.60 to
27.53 µs at 320D and from 47.88 to 44.95 µs at 640D. At 256 calls
the 640D times were 106.76 and 97.45 µs. These are per search.

The implementation reuses the initial shuffle draws when dimension
changes, advances the generator identically and uses smaller integer
operations when the operands fit. For a batch of equal spans below
2⁴⁸, it computes the visited key with every offset high, then subtracts
the decreases for each signed column. It checks that all decreases fit
in a word and uses the wider path otherwise. The full numeric domain
and the objective interface are unchanged.

Raw repeated-size runs are [1](overhead.csv.gz), [2](overhead-repeat.csv.gz),
[3](overhead-3.csv.gz), [4](overhead-4.csv.gz), [5](overhead-5.csv.gz)
and [6](overhead-6.csv.gz). The varying-size runs are [1](vary.csv.gz),
[2](vary-repeat.csv.gz) and [3](vary-3.csv.gz).

### Complete 128-call searches

These runs include conversion to COCO's grid, the Python callback and
the objective. The first study used 24 adjacent pairs for each of the
200 held-out problems on [Weierstrass](short.csv.gz) and
[Sphere](sphere.csv.gz). For each problem we took the median of the
paired time ratios. The table summarizes those 100 medians per dimension.
The order columns pool individual ratios by which version ran first.

| Objective | D | Median ratio | 95% interval | Previous first | Updated first |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weierstrass | 320 | 0.9999 | 0.9984–1.0022 | 0.9962 | 1.0031 |
| Weierstrass | 640 | 1.0181 | 0.9797–1.0592 | 0.9473 | 1.0891 |
| Sphere | 320 | 0.9923 | 0.9899–0.9958 | 0.9942 | 0.9913 |
| Sphere | 640 | 0.9974 | 0.9965–0.9983 | 1.0000 | 0.9948 |
| Weierstrass, separate rerun | 320 | 1.0006 | 0.9995–1.0014 | 0.9996 | 1.0008 |
| Weierstrass, separate rerun | 640 | 1.0000 | 0.9992–1.0010 | 1.0006 | 0.9995 |

The 640D Weierstrass estimate changed direction with execution order.
After the other benchmark jobs finished, we ran a [separate single-worker
check](short-serial.csv.gz) with 12 pairs per problem. The large order
effect disappeared. Neither run established an end-to-end speedup on
Weierstrass at 128 calls. The median over all 2,400 adjacent pairs in
the rerun was 1.0000. Calculating the two medians separately within
each case and then taking the median ratio across cases gave a slight
slowdown of 0.11% (95% interval 0.02–0.23%). Sphere showed small gains. The remaining
first-study files contain the [Weierstrass repeat](short-repeat.csv.gz),
[second half](short-extra.csv.gz), [Sphere repeat](sphere-repeat.csv.gz)
and [second half](sphere-extra.csv.gz).

## Six-optimizer comparison

We reran all 24 BBOB large-scale functions at 20, 40, 80, 160, 320
and 640 dimensions, with five instances per dimension and function.
The [fixed](fixed.csv.gz), [scaled](scaled.csv.gz) and separate
[single-worker](serial.csv.gz) trials matched the previous archives on
all non-timing fields across 9,504 rows. A miss costs the full budget.
All numbers below use the 50% target.

| Solver | Fixed hits / 720 | Mean fixed calls | Scaled hits / 720 | Mean scaled calls | Single-worker fixed hits / 144 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Makoto Learn | 670 | 267.85 | 623 | 239.23 | 135 |
| Diagonal CMA-ES | 486 | 544.95 | 318 | 485.20 | 97 |
| AMM | 441 | 578.02 | 326 | 586.72 | 94 |
| Subplex | 404 | 619.04 | 175 | 632.03 | 84 |
| L-SRTDE | 275 | 720.78 | 113 | 713.03 | 59 |
| Uniform random | 86 | 923.17 | 53 | 652.86 | 20 |

Milliseconds to the 60th hit of 120 problems at each dimension include
the solver interface. A dash means no competitor hit 60 targets. The
comparison depends on the configured solvers, implementations, targets,
caps and machine load.

| D | Fixed Learn | Next fastest | Scaled Learn | Next fastest |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 0.095 | 0.535 Subplex | 0.089 | 29.387 diagonal CMA-ES |
| 40 | 0.284 | 1.706 Subplex | 0.199 | 10.190 AMM |
| 80 | 0.676 | 10.653 Subplex | 0.460 | — |
| 160 | 2.633 | 253.059 AMM | 2.564 | — |
| 320 | 14.078 | 344.718 diagonal CMA-ES | 12.128 | 461.290 diagonal CMA-ES |
| 640 | 89.250 | — | 78.945 | 877.729 diagonal CMA-ES |

In the [four-repeat comparison](main.csv.gz) of the two Learn versions,
the median ratio of case medians was 0.9915 for full duration and
1.0000 for time to hit or cap. On the 100 high-dimensional multimodal
controls those ratios were 1.0159 and 1.0219. The [80 additional
Griewank–Rosenbrock and Lunacek problems](family.csv.gz) tied on all
122,880 best values, with 70 fixed and 77 scaled hits per version.
The runs do not support a claim that all workloads got faster.

## Reproduce

Start in `examples/learn-minimize/scaling`. The [archive audit](../study.sh)
uses Kamotsu, gzip and shell utilities. Live replay needs the
[pinned packages](../requirements.txt) and Rust. It checks the first
changed input, the center and both offsets for every axis in the first
changed batch, then compares every best value on all eight changed
trajectories. The measurements used Python 3.12.16 and rustc 1.95.0 on
an Apple M2 Ultra.

```sh
./study.sh rescue
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r requirements.txt
./test_scaling.sh --live
# Restore the two optimizer versions in a temporary tree.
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
cp -R "$src" "$old"
patch -d "$old" -p1 < rescue/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R rescue rebound "$runner/"
"$runner/study.sh" rescue --replay "$old"
```

The [reverse patch](previous.patch) restores the optimizer used in
the [previous study](../rebound/README.md). Run
`bash rescue/reproduce.sh` in the same environment to regenerate
all 37 trial files. The [script](reproduce.sh) stages sources and
builds each candidate separately. It schedules the experiments
sequentially. Most archived experiments ran concurrently on a busy
shared host, so absolute times can change substantially.

| Optimizer source | SHA-256 |
| --- | --- |
| Both versions of minimize.rs | `bd879cf743a5529b39a37952eed5b3eb4e3f7b378e824294c58078aa83044676` |
| Previous minimize/block.rs | `df93dd42ed78e378419e21f42a2f2cdf0ae54af71f96155661c2af888ec940b9` |
| Updated minimize/block.rs | `dccb25bece4a48d30c6682e376f5246b6cca0bc349941301cf7dbef1965a866e` |
