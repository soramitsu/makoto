# Recovering fourteen Weierstrass misses

All 14 [previous misses](../rescue/README.md#coverage-and-remaining-misses)
reached the 50% target within **498–979 evaluations**. With a miss charged
the full 1,024 calls, mean cost fell from 1,024 to **758.86 calls** (25.9%
fewer). Median paired wall time to return fell **23.0%**. Across all 4,600
problems, the gain was much smaller at one evaluation per search on average.

## The four misses at 4,096 calls

![Previous and updated progress through 4,096 evaluations](progress.svg)

The target closes half the gap between the initial midpoint cost and
COCO's known optimum on BBOB large-scale function 16. The search sees
the box, measured costs and, for early return, a cost ceiling. The
[optimizer](../../../../crates/makoto-learn/src/minimize/block.rs)
receives no benchmark identifier or known optimum.

| D | Instance | First hit | Gap closed at 1,024, previous → updated | At 4,096 | First changed input | First lower best cost |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 320 | 1916 | 551 | 34.51% → 65.27% | 35.07% → 78.01% | 193 | 229 |
| 320 | 2000 | 498 | 26.03% → 71.00% | 26.88% → 80.79% | 193 | 250 |
| 320 | 2068 | 583 | 34.53% → 66.10% | 35.49% → 79.45% | 193 | 269 |
| 640 | 2126 | 508 | 37.03% → 64.65% | 37.80% → 78.72% | 73 | 81 |

The [320D](extension320.csv.gz) and [640D](extension640.csv.gz) runs
matched the old [320D](../rescue/pending320.csv.gz) and
[640D](../rescue/pending640.csv.gz) baselines. From 1,024 to 4,096 calls,
the previous search gained less than one percentage point on each case.
The update needed **535 calls on average**, 47.8% below the fixed cap.
Through 4,096, the best measured value improved at 15,559 of 16,384
evaluation counts and tied at the others. These extensions are separate
from the success totals below.

### Why the 320D searches stalled

Let P be the largest absolute change on the first eight single-axis
probes relative to the best of the first three costs. Let S be the
range of those three costs. Gains use that same reference. The range
from call 14 through 64 missed the 4P threshold on every case. By
call 256 the range was large enough, but the previous search required
ten new lows on calls 14–256. All three fell short.

| Instance | S / P | Joint gain / P | Range / P through 64 | Through 192 | Gain / P by 128 | New lows on 129–192 | Previous new lows on 14–256 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1916 | 3.564 | 0.227 | 3.377 | 4.959 | 2.677 | 1 | 9 |
| 2000 | 3.177 | 0.694 | 3.034 | 6.340 | 2.891 | 0 | 7 |
| 2068 | 4.145 | 0.786 | 3.820 | 4.928 | 2.593 | 2 | 9 |

The new check at 192 looks for a weak positive joint gain up to P, a
gain between 2P and S by call 128, then fewer than 4% new lows in the
next 64 calls. The wider range must now exceed 4P. With 288–384 movable
axes and no pending switch, start balanced probes halfway from the box
midpoint to the best measured input. This keeps part of the improvement
while leaving room to explore in both directions.

### Why 640D instance 2126 stalled

Here the joint gain was **8.381P**. This exceeded the 8P limit on
ordinary switches but fell below half the initial spread (9.136P)
needed to follow the winner. The search was still setting records, so
the earlier stall check did not apply. The gain reached 12.784P by
call 64 and 15.806P on call 69.

Above 512 movable axes, the new rule checks whether later measurements
crossed half the spread and also had a setback of more than P. It
allows eight more evaluations before choosing the halfway start. Both
halfway starts reuse the 16-call balanced probe batch with radius
coefficient 0.035 and step coefficient 0.12. The [algorithm notes](../../../../docs/learn-minimize.md)
give the range checks, decay and priority of the rules.

## Ten late hits at 640D

| Instance | First hit, previous → updated | Gap closed at 1,024 | First changed input | First lower best cost |
| ---: | ---: | ---: | ---: | ---: |
| 1901 | 1,047 → 843 | 47.32% → 55.22% | 385 | 514 |
| 1907 | 1,115 → 928 | 48.79% → 52.96% | 385 | 571 |
| 1930 | 1,047 → 758 | 47.99% → 58.36% | 385 | 588 |
| 1942 | 1,033 → 557 | 49.80% → 58.99% | 133 | 149 |
| 1943 | 1,166 → 979 | 43.33% → 51.71% | 385 | 622 |
| 1969 | 1,030 → 928 | 49.94% → 53.47% | 385 | 393 |
| 2080 | 1,081 → 758 | 47.24% → 57.00% | 385 | 554 |
| 2096 | 1,098 → 945 | 49.39% → 52.66% | 385 | 656 |
| 2111 | 1,047 → 826 | 48.51% → 56.91% | 385 | 520 |
| 2187 | 1,064 → 962 | 48.14% → 51.98% | 385 | 607 |

On **1942**, the provisional step on call 128 set the record. Both
previous fitted centers had lost to the best probe of the second
batch. Every third-batch probe lost to the second center. Once the
full fourth fit beat the second batch's best probe, the update kept
the even better preview and changed directions around it. The
[tests](../../../../crates/makoto-learn/src/minimize/tests.rs) also
cover a flat partial fit that skips the preview. An ordinary probe on
call 128 cannot trigger this rule.

The other nine searches already planned to switch after call 384.
The update retains three quarters of the move toward the measured
winner, using two integer midpoints. On 1930 and 2111, two successive
64-call gains above P ended in a complete stop. On 1943 and 1969,
records kept coming but their gains were small. The other five slowed
after gaining more than 2P on calls 193–256. A single last-window
record after that slowdown selects a wider step, as on 1901. These
checks reuse previous observations and add no evaluations.

## Rejected alternatives

The [broader rules](broad.patch) illustrate why reviewing every
best-so-far value matters, even when a target is reached earlier.

* Omitting the upper bound S on early gain worsened 4,251 best
  values on 14 of 18 [320D cases](pilot320.csv.gz). Instance 225
  hit 105 calls earlier but lost progress on 26 calls.
* One strong window before a stop was insufficient. The [640D pilot](pilot640.csv.gz)
  delayed 843 from 928 to 979 and worsened 730 best values. Requiring
  two successive strong windows preserved the original trajectory.
* Omitting the setback test lost two [linear-slope targets](linear.csv.gz)
  even at 2,048 evaluations. The [final check](linear-control.csv.gz)
  matched the original 403 and 413 calls on 640D instances 5 and 12.

## Coverage and remaining misses

Each instance is tested at both 320D and 640D. The fixed cap is 1,024
calls. The scaled cap here is 1,024 at 320D and 2,048 at 640D. Each
case counts once. Repeated timings and extensions add no cases.

| Cases | Fixed hits, previous → updated | Scaled hits | Better best values | Worse |
| --- | ---: | ---: | ---: | ---: |
| Prior [1–1100](weier-a.csv.gz) and [1101–2200](weier-b.csv.gz) | 4,386 → 4,400 | 4,396 → 4,400 | 25,667 | 0 |
| Held out [2201–2250](fresh.csv.gz) and [2251–2300](extra.csv.gz) | 197 → 198 | 200 → 200 | 1,512 | 0 |
| All 4,600 | 4,583 → 4,598 | 4,596 → 4,600 | 27,179 | 0 |

Across 7,065,600 best-so-far comparisons, 7,038,421 tied. No previous
50%, 90% or 99% hit was lost or delayed. Mean evaluations to hit or cap
fell from 629.830 to 628.829 fixed and from 630.198 to 628.866 scaled.
Four earlier 640D successes also improved on 677, 943, 1244 and 1452.
The one new held-out success was 640D **2286** (1,030 → 826). Most
gains were on development cases, so evidence for new problems is limited.

At 640D, **2271** closed 48.93% by call 1,024 and hit on call 1,118.
**2277** closed 49.72% and hit on call 1,101. Both versions matched on
every best value on both cases.

| Call cap | 320D hits / 2,300, previous → updated | 640D hits / 2,300, previous → updated |
| ---: | ---: | ---: |
| 128 | 0 → 0 | 0 → 0 |
| 256 | 1 → 1 | 0 → 0 |
| 512 | 1,731 → 1,732 | 2 → 3 |
| 640 | 2,115 → 2,118 | 97 → 99 |
| 768 | 2,271 → 2,274 | 977 → 981 |
| 896 | 2,297 → 2,300 | 1,929 → 1,940 |
| 960 | 2,297 → 2,300 | 2,172 → 2,186 |
| 1,024 | 2,297 → 2,300 | 2,286 → 2,298 |

## Short-budget wall time

### Time to return on the 14 misses

The archived experiment passed a ceiling to the Rust optimizer.
The [timing script](../target_time.sh) now collects new measurements
with the [Makoto solver](../coco/solver.mkt) and
`--study sweep --previous rescue --current sweep`.

The optimizer exited on success or after 1,024 evaluations. The
[first block](target.csv.gz) and [second block](target-repeat.csv.gz)
each ran 16 adjacent pairs per case after warming both versions,
alternating order. Rows show separate median milliseconds and the
median of the 32 paired updated/previous time ratios. The intervals
are 95% sign-test intervals over repeats. Host load varied greatly.

| Instance | Previous ms | Updated ms | Faster pairs / 32 | Median ratio | 95% interval |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1916 | 377.68 | 224.28 | 30 | 0.6045 | 0.438–0.701 |
| 2000 | 335.72 | 166.45 | 28 | 0.4914 | 0.362–0.653 |
| 2068 | 460.06 | 260.06 | 27 | 0.5779 | 0.439–0.725 |
| 2126 | 400.74 | 248.13 | 30 | 0.5512 | 0.435–0.608 |
| 1901 | 695.86 | 587.72 | 25 | 0.8584 | 0.751–0.928 |
| 1907 | 772.52 | 686.37 | 24 | 0.8430 | 0.773–0.940 |
| 1930 | 616.42 | 484.75 | 27 | 0.7803 | 0.694–0.891 |
| 1942 | 438.62 | 241.48 | 31 | 0.5570 | 0.455–0.658 |
| 1943 | 497.57 | 448.03 | 22 | 0.9328 | 0.774–1.078 |
| 1969 | 464.71 | 547.70 | 15 | 1.0327 | 0.888–1.118 |
| 2080 | 561.86 | 366.95 | 30 | 0.6679 | 0.533–0.796 |
| 2096 | 578.83 | 525.85 | 21 | 0.9432 | 0.800–1.035 |
| 2111 | 436.00 | 424.12 | 23 | 0.8691 | 0.727–0.973 |
| 2187 | 505.35 | 478.63 | 17 | 0.9493 | 0.892–1.101 |

The update returned sooner in **350 of 448 pairs** with median ratio
0.7697. It was 0.7853 when the previous version ran first and 0.7527
in the other order. On the four former long misses, 115 of 128 pairs
were faster, with median ratio **0.5470**. These repeated measurements
describe 14 distinct problems.

**1969** was the only case with a slower paired median in that test.
Its interval included both improvement and slowdown. A [separate
64-pair check](target-check.csv.gz) after the other runs returned
sooner in 50 pairs. The paired ratio was 0.8771 (95% interval
0.8270–0.9223). This follow-up stays separate because the original
timing prompted it. Both runs used 928 calls against the previous
1,024-call limit.

The [320D](replay320.csv.gz) and [640D](replay640.csv.gz) replays
continued through call 1,024. At the first hit or budget limit, the
ratio of the two median times improved on all 14 cases, with a median
of 0.7323 across cases. Across all 4,600 Weierstrass cases, time to
the first hit or scaled cap was effectively unchanged at 1.0021
(95% interval 0.9946–1.0151).

### Native optimizer time

The tables report the original Rust timings. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.

The benchmark checked the proposals before timing five searches
per pair. Recorded costs isolated the optimizer. A shifted
quadratic included a live objective. There were 2,880
pairs per cell at a repeated dimension and 1,440 with changing
dimensions. Each value is the median updated/previous time ratio.

| Workload | D | 64 calls | 128 calls | 256 calls |
| --- | ---: | ---: | ---: | ---: |
| Recorded costs | 320 | 0.9886 | 0.9953 | 1.0009 |
| Recorded costs | 640 | 0.9907 | 0.9975 | 1.0050 |
| Live quadratic | 320 | 0.9978 | 0.9988 | 1.0011 |
| Live quadratic | 640 | 0.9984 | 0.9994 | 0.9991 |
| Recorded costs, changing size | 320–324 | 0.9930 | 0.9902 | 0.9893 |
| Recorded costs, changing size | 640–644 | 0.9864 | 0.9926 | 0.9911 |
| Live quadratic, changing size | 320–324 | 0.9960 | 1.0002 | 0.9985 |
| Live quadratic, changing size | 640–644 | 0.9984 | 0.9978 | 0.9990 |

Single-axis probes update the visited key using one signed displacement
and one wrapping product. Span and cost conversions use a single word
when the value fits. The full-width path remains available. The search
computes scales when preparing or fitting a batch and keeps less
frequent paths out of the loop that proposes each point. A differential
check against the same strategy without the speed edits matched 869,120
observations, including mixed spans, fixed axes and full-width boxes.

The largest repeatable gain was at 64 calls. Each of six runs improved
on recorded costs in both dimensions. At 128 calls the effects were
small and varied in sign between runs. At 256 calls the fixed-size
recorded-cost medians were 0.09% and 0.50% slower, while varying the
dimension gave about a 1% improvement.

Repeated-size data are in runs [1](overhead.csv.gz), [2](overhead-repeat.csv.gz),
[3](overhead-3.csv.gz), [4](overhead-4.csv.gz), [5](overhead-5.csv.gz)
and [6](overhead-6.csv.gz). Changing-size data are in [1](vary.csv.gz),
[2](vary-repeat.csv.gz) and [3](vary-3.csv.gz).

### Complete 128-call searches

These runs include grid conversion, the Python callback and the COCO
objective. Each of 200 fresh cases had 24 alternating pairs per
objective. A separate single-worker run used 12 pairs per Weierstrass
case after the other timing jobs finished. The central estimate is the
median of the 100 case medians of paired ratios per dimension. The
order columns pool individual ratios by execution order.

| Objective | D | Median ratio | 95% interval | Previous first | Updated first |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weierstrass | 320 | 0.9994 | 0.9898–1.0002 | 0.9965 | 1.0017 |
| Weierstrass | 640 | 0.9964 | 0.9715–1.0345 | 0.9817 | 1.0042 |
| Sphere | 320 | 0.9971 | 0.9971–0.9986 | 1.0000 | 0.9943 |
| Sphere | 640 | 0.9983 | 0.9975–0.9992 | 1.0017 | 0.9950 |
| Weierstrass, separate run | 320 | 1.0018 | 0.9985–1.0091 | 0.9977 | 1.0023 |
| Weierstrass, separate run | 640 | 1.0134 | 0.9721–1.1547 | 0.9974 | 1.0258 |

Weierstrass showed **no clear speedup at 128 calls**. The median across
all 2,400 adjacent pairs in the [separate run](short-serial.csv.gz)
was 1.0008. The result changed with order on both dimensions. Sphere
showed a small improvement. See the [first](short.csv.gz),
[repeat](short-repeat.csv.gz) and [remaining](short-extra.csv.gz)
Weierstrass trials and the corresponding Sphere trials
[1](sphere.csv.gz), [2](sphere-repeat.csv.gz) and [3](sphere-extra.csv.gz).

## Six-optimizer comparison

The [fixed](fixed.csv.gz), [scaled](scaled.csv.gz) and
[single-worker](serial.csv.gz) reruns matched every non-timing field
of the previous 9,504 trials. The full suite covers 24 large-scale BBOB
functions, six dimensions and five instances. The single-worker run uses
one instance per function and dimension. A miss costs the full cap.

| Solver | Fixed hits / 720 | Mean fixed calls | Scaled hits / 720 | Mean scaled calls | Single-worker fixed hits / 144 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Makoto Learn | 670 | 267.85 | 623 | 239.23 | 135 |
| Diagonal CMA-ES | 486 | 544.95 | 318 | 485.20 | 97 |
| AMM | 441 | 578.02 | 326 | 586.72 | 94 |
| Subplex | 404 | 619.04 | 175 | 632.03 | 84 |
| L-SRTDE | 275 | 720.78 | 113 | 713.03 | 59 |
| Uniform random | 86 | 923.17 | 53 | 652.86 | 20 |

The times below are milliseconds to reach 60 of 120 targets at each
dimension, including solver interfaces. A dash means no other solver
hit 60. The ranking applies to these implementations, settings, budgets,
target and machine load.

| D | Fixed Learn | Next fastest | Scaled Learn | Next fastest |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 0.101 | 0.656 Subplex | 0.106 | 58.879 diagonal CMA-ES |
| 40 | 0.232 | 1.637 Subplex | 0.196 | 14.212 AMM |
| 80 | 0.629 | 8.693 Subplex | 0.583 | — |
| 160 | 3.485 | 378.478 AMM | 3.955 | — |
| 320 | 31.151 | 431.228 diagonal CMA-ES | 16.498 | 523.192 diagonal CMA-ES |
| 640 | 113.308 | — | 115.456 | 1,352.831 diagonal CMA-ES |

The separate [four-repeat comparison](main.csv.gz) gave median case
ratios of 0.9968 for full time and 0.9934 for time to target or cap.
On 100 high-dimensional multimodal controls these were 0.9812 and
1.0123. The [80 additional Griewank–Rosenbrock and Lunacek cases](family.csv.gz)
tied on all 122,880 best values with 70 fixed and 77 scaled hits.

## Reproduce

Start in `examples/learn-minimize/scaling`. The [archive audit](../study.sh)
uses Kamotsu, gzip and shell utilities. Live replay needs Rust and the
[pinned dependencies](../requirements.txt). It checks the first changed
batch and every best value on all 19 improved trajectories, including
the four extensions through 4,096 calls. Measurements used Python
3.12.16 and rustc 1.95.0 on an Apple M2 Ultra.

```sh
./study.sh sweep
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r requirements.txt
./test_scaling.sh --live
unset PYTHONPATH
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
cp -R "$src" "$old"
patch -d "$old" -p1 < sweep/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R sweep rescue "$runner/"
"$runner/study.sh" sweep --replay "$old"
```

The [reverse patch](previous.patch) restores the [previous version](../rescue/README.md).
Run `bash sweep/reproduce.sh` in the same environment to regenerate
the 36 trial files and replay them. The [script](reproduce.sh) stages
the sources and runs each experiment sequentially. The archived runs
shared a busy host, most ran concurrently and several used multiple
workers. Expect absolute timings to vary. The [paired runner](../paired.sh)
splits long instance selections into COCO suites of at most 500 and
looks up each problem by its original identifier.

| Optimizer source | SHA-256 |
| --- | --- |
| Both versions of minimize.rs | `bd879cf743a5529b39a37952eed5b3eb4e3f7b378e824294c58078aa83044676` |
| Previous minimize/block.rs | `dccb25bece4a48d30c6682e376f5246b6cca0bc349941301cf7dbef1965a866e` |
| Updated minimize/block.rs | `8ca69bf59b169d11f8795b2ff35a22e8c6e54323ba4190a519a944f29f10d581` |
