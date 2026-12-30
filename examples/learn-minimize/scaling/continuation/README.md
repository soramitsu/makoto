# Recovering the 24 fixed-budget Weierstrass misses

**Learn reached the target on all 2,200 previously measured cases.**
The 24 recoveries took 455–962 evaluations, averaging 828.4 against
a cap of 1,024. The median paired time to the target or cap fell
13.2% on those cases. For a much shorter run of 128 calls, the
estimated end-to-end saving on fresh problems was 1.5%, with
uncertainty spanning zero.

**All 24 recoveries came from the development set.** We tuned the
search rules, cutoffs and probe scales using the known trajectories,
then froze the optimizer before running 200 additional problems.
On those problems the two versions had identical best costs at every
call. The new measurements show that previous successes held up,
with no observed improvement in success rate on unseen instances.

## How much budget did it take?

The target is the first measurement closing at least half the gap
between the initial midpoint and the known continuous optimum. The
optimizer sees only the measured costs. The [runner](../benchmark.sh)
uses the direct Learn library, a 48-bit grid per axis and the COCO
large-scale BBOB problems. The CLI limit remains 256 inputs.

| Weierstrass sample | Cases | Hits by 1,024 | Mean calls charged | Hits by scaled cap |
| --- | ---: | ---: | ---: | ---: |
| Known, 320D | 1,100 | 1,098 → 1,100 | 470.09 → 469.09 | 1,098 → 1,100 |
| Known, 640D | 1,100 | 1,078 → 1,100 | 794.41 → 791.14 | 1,098 → 1,100 |
| Fresh, both sizes | 200 | 198 → 198 | 628.08 → 628.08 | 200 → 200 |
| All | 2,400 | 2,374 → 2,398 | 631.90 → 629.95 | 2,396 → 2,400 |

Each miss pays the full budget. The scaled cap is 1,024 at 320D
and 2,048 at 640D. We read the fixed result from the same trace and
also repeated the 24 misses at the fixed cap. The two remaining fresh
640D misses, **1101 and 1129**, closed 49.21% and 48.97% by call
1,024. Both versions reached 50% on calls 1,067 and 1,030.

| Calls available | 320D hits out of 1,200 | 640D hits out of 1,200 |
| ---: | ---: | ---: |
| 128 | 0 → 0 | 0 → 0 |
| 256 | 1 → 1 | 0 → 0 |
| 512 | 891 → 893 | 0 → 0 |
| 640 | 1,101 → 1,103 | 59 → 59 |
| 768 | 1,185 → 1,187 | 497 → 501 |
| 896 | 1,198 → 1,200 | 994 → 1,006 |
| 960 | 1,198 → 1,200 | 1,119 → 1,139 |
| 1,024 | 1,198 → 1,200 | 1,176 → 1,198 |

Across [1–550](weier-a.csv.gz), [551–1,100](weier-b.csv.gz),
[1,101–1,150](fresh.csv.gz) and [1,151–1,200](extra.csv.gz),
36,015 of 3,686,400 best-so-far costs improved and none worsened.
No previous 50%, 90% or 99% hit moved later. The counts use each
problem once, excluding timing repeats.

## Where the previous search lost time

These are observed patterns on the 24 traces. The
[implementation](../../../../crates/makoto-learn/src/minimize/block.rs)
uses only movable dimensions and feedback already measured. It takes
no extra objective readings and has no function or instance identifiers.
The [algorithm description](../../../../docs/learn-minimize.md#how-the-search-works)
gives the thresholds.

* **Five cases stayed local too long.** On 320D 975 and 981 and 640D
  1073 a strong first joint move discouraged switching even after a
  better input appeared. Learn can now start balanced probes at the
  measured winner. On 834 and 891 the first window's cost range was
  below the threshold for switching. Setbacks in a second window
  justified a second look after 96 or 128 calls.
* **Five cases started joint probes early but kept weak directions.**
  On 893 a good fitted center was followed by a reversal and the local
  winner held up for six batches. On 601, 739, 896 and 1098 few initial
  probes improved the midpoint. Later probe winners weakened even as
  centers improved. Learn now redistributes the axes over the probe
  directions, retaining the latest center.
* **Ten cases lost useful displacement after a long local sweep.**
  The old search returned to the box midpoint after 384 calls. On
  651, 796, 843, 863, 879, 889 and 944 gains and then the frequency of
  records fell. Keeping half the progress toward the winner helped.
  On 513, 646 and 856 a large gain followed a slow start. These
  retained three quarters of the displacement.
* **Four delayed searches lost momentum after a short burst.**
  On 719, 767, 823 and 943 six batches failed to beat the old local
  winner. The seventh made a large gain over the preceding probes,
  and the eighth lost to it. At half a probe per axis, progress had
  more than halved on 767 and 943. Learn changed the grouping then.
  The other two kept their directions for four more batches. A
  winning center on 719 warranted a longer step than on 823.

### What changed on each miss?

The [diagnostic replay](../study.sh) verifies the first changed
batch against its expected center and radius including clipping, then
checks each best cost. A dash means the old run never hit by its
scaled cap. Times are medians in milliseconds from eight alternating
pairs on one worker per [320D](replay320.csv.gz) and [640D](replay640.csv.gz)
case. Each old miss is charged the full fixed run. Each new hit uses
the timestamp of the first qualifying measurement.

| D | Instance | First changed query | First improved incumbent | First hit, old → new | 1,024-call closure | Time to hit or cap, ms |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 320 | 975 | 65 | 79 | – → 455 | 47.67% → 60.19% | 199.10 → 91.59 |
| 320 | 981 | 65 | 78 | – → 489 | 41.17% → 60.53% | 180.77 → 103.88 |
| 640 | 513 | 385 | 588 | 1115 → 928 | 46.77% → 54.96% | 655.00 → 579.00 |
| 640 | 601 | 405 | 453 | 1084 → 846 | 47.27% → 55.05% | 538.45 → 462.79 |
| 640 | 646 | 385 | 503 | 1047 → 877 | 48.78% → 55.38% | 587.53 → 594.25 |
| 640 | 651 | 385 | 486 | 1234 → 928 | 46.73% → 52.63% | 605.33 → 601.21 |
| 640 | 719 | 793 | 809 | 1047 → 962 | 49.05% → 51.92% | 322.25 → 295.82 |
| 640 | 739 | 405 | 421 | 1084 → 744 | 48.17% → 55.53% | 512.31 → 327.80 |
| 640 | 767 | 725 | 758 | 1064 → 945 | 48.47% → 51.79% | 506.01 → 449.64 |
| 640 | 796 | 385 | 520 | 1081 → 945 | 47.89% → 54.57% | 479.99 → 445.26 |
| 640 | 823 | 793 | 809 | 1030 → 928 | 49.19% → 54.47% | 379.72 → 416.56 |
| 640 | 834 | 97 | 122 | 1089 → 674 | 46.87% → 61.77% | 497.06 → 357.86 |
| 640 | 843 | 385 | 639 | 1149 → 928 | 44.73% → 51.84% | 496.39 → 502.75 |
| 640 | 856 | 385 | 520 | 1166 → 877 | 49.93% → 56.93% | 453.29 → 285.07 |
| 640 | 863 | 385 | 639 | 1132 → 860 | 47.38% → 55.11% | 542.34 → 415.69 |
| 640 | 879 | 385 | 463 | 1047 → 945 | 49.44% → 52.55% | 405.01 → 394.41 |
| 640 | 889 | 385 | 622 | 1047 → 945 | 47.32% → 52.22% | 367.87 → 303.65 |
| 640 | 891 | 129 | 212 | – → 654 | 25.56% → 61.23% | 216.97 → 138.17 |
| 640 | 893 | 167 | 171 | 1169 → 846 | 47.70% → 53.82% | 459.31 → 402.20 |
| 640 | 896 | 405 | 406 | 1033 → 778 | 49.94% → 57.84% | 528.54 → 369.25 |
| 640 | 943 | 725 | 741 | 1081 → 962 | 47.47% → 50.98% | 461.43 → 417.89 |
| 640 | 944 | 385 | 588 | 1081 → 877 | 47.93% → 53.99% | 344.14 → 260.79 |
| 640 | 1073 | 65 | 75 | – → 659 | 35.21% → 57.60% | 435.20 → 333.00 |
| 640 | 1098 | 405 | 411 | 1067 → 829 | 49.34% → 54.17% | 395.68 → 348.89 |

Twenty-one of the 24 cases finished sooner. Cases 646, 823 and 843
took 1.1%, 9.7% and 1.3% longer respectively. The median ratio of
new to previous time was 0.8676. These are run-to-run measurements
on a shared host. Selecting old misses makes this a test of recovery
on difficult cases.

## Short runs

The [optimizer](../../../../crates/makoto-learn/src/minimize.rs) reuses
the movable axis list for shuffling and reserves at most 256 initial
entries for the search history and visited index. It forms the 16
visited keys together with wrapping integer arithmetic, reuses squared
column contrasts and avoids wide float conversions when the result
fits in one machine word. Full-width inputs retain the wider path.

### End-to-end time for 128 calls

We timed complete searches including initialization, coordinate
conversion, callbacks and the objective, excluding compilation, imports
and problem construction. For each of the 200 fresh problems we ran
24 alternating pairs with one worker per study. Instances 1,101–1,150
had two runs of 12 pairs each, and 1,151–1,200 had one of 24.
The table gives the median across cases of current divided by previous
median duration. The last column takes the median of individual
adjacent pairs. Smaller than one is faster.

| Objective | D | Case ratio | 95% interval | Faster cases | Adjacent ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weierstrass | 320 | 0.9848 | 0.9456–1.0147 | 54/100 | 0.9979 |
| Weierstrass | 640 | 0.9783 | 0.9405–1.0200 | 57/100 | 1.0006 |
| Weierstrass | Both | 0.9848 | 0.9562–1.0055 | 111/200 | 0.9989 |
| Sphere | 320 | 0.9989 | 0.9957–1.0011 | 53/100 | 0.9979 |
| Sphere | 640 | 0.9968 | 0.9940–0.9980 | 68/100 | 0.9958 |
| Sphere | Both | 0.9974 | 0.9958–0.9989 | 121/200 | 0.9972 |

The sign-test intervals use cases as independent observations. Common
machine load can correlate their timings. The first two Weierstrass
runs on the same 100 cases went in opposite directions (1.0067 and
0.9718). The 200-case result is consistent with a modest speedup or
little change. No 128-call run on Weierstrass reached the target.

Raw trials cover Weierstrass [first](short.csv.gz), [repeat](short-repeat.csv.gz)
and [additional](short-extra.csv.gz) cases, plus the corresponding
Sphere [first](sphere.csv.gz), [repeat](sphere-repeat.csv.gz) and
[additional](sphere-extra.csv.gz) cases.

### Native wall time

The archived results below used Rust. For fresh measurements use the
[paired timing commands](../studies/README.md#paired-timings).
The [Makoto harness](../overhead/measure.mkt) checks exact agreement of proposals
and values through 256 calls for ten recorded cost sequences and ten
shifted quadratics before timing. The replay measures search overhead.
The quadratic includes live objective evaluation. We ran two processes,
then four more after the first two disagreed. Each run alternated
480 pairs of five searches per workload and budget. Each entry is
the median time ratio over all 2,880 pairs, followed by the range of
the six run medians.

| Workload | D | 64 calls | 128 calls | 256 calls |
| --- | ---: | ---: | ---: | ---: |
| Recorded costs | 320 | 0.9888 (0.9839–0.9988) | 0.9897 (0.9727–1.0392) | 0.9735 (0.9517–1.0491) |
| Recorded costs | 640 | 0.9819 (0.9785–0.9928) | 0.9816 (0.9655–1.0756) | 1.0014 (0.9688–1.1359) |
| Live quadratic | 320 | 1.0005 (0.9949–1.0042) | 1.0007 (0.9931–1.0050) | 0.9875 (0.9809–0.9918) |
| Live quadratic | 640 | 0.9977 (0.9922–1.0003) | 0.9943 (0.9873–0.9997) | 0.9890 (0.9732–0.9970) |

Both replay sizes were faster at 64 calls in all six runs.
At 256 calls the 640D replay was 0.14% slower overall, with large
variation. The live 320D quadratic was also slightly slower at 64
and 128 calls. See runs [1](overhead.csv.gz), [2](overhead-repeat.csv.gz),
[3](overhead-3.csv.gz), [4](overhead-4.csv.gz), [5](overhead-5.csv.gz)
and [6](overhead-6.csv.gz).

## Other optimizers and regression checks

The [fixed](fixed.csv.gz), [scaled](scaled.csv.gz) and
[single-worker](serial.csv.gz) runs reproduced every non-time field
of the [preceding study](../wide/README.md) across 9,504 trials.
The main suite uses 24 functions with five instances each at six
dimensions. The 24 recovered cases were outside this suite.

| Solver | Fixed hits / 720 | Scaled hits / 720 |
| --- | ---: | ---: |
| Makoto Learn | 670 | 623 |
| Diagonal CMA-ES | 486 | 318 |
| AMM | 441 | 326 |
| Subplex | 404 | 175 |
| L-SRTDE | 275 | 113 |
| Uniform random | 86 | 53 |

Learn had the shortest time to reach the goal on half the problems at
each dimension and both budget schedules. At 640D the 60th fixed hit
took 37.29 ms. No competitor reached 60 fixed hits. With 2,048 calls,
the 60th hit took 36.11 ms for Learn and 451.22 ms for diagonal CMA-ES.

In [four alternating pairs per fixed problem](main.csv.gz), all
737,280 best costs matched. Median paired time to hit or cap fell
0.35% overall, rose 0.26% on 100 high-dimensional multimodal problems
and rose 2.54% on the ten high-dimensional Weierstrass problems.
Full-run durations were flat overall and fell 1.15% and 3.52% on
those two subsets. The separate [Griewank–Rosenbrock and Lunacek
comparison](family.csv.gz) matched all 122,880 best costs on 80
problems, with 70 fixed and 77 scaled hits for both versions.

## Reproduce

Run from `examples/learn-minimize/scaling`. The archive check uses
Kamotsu, gzip and shell utilities. Live runs used Python 3.12, rustc 1.95.0,
the [pinned packages](../requirements.txt) and a shared Apple M2 Ultra.
The [reverse patch](previous.patch) reconstructs the previous optimizer.

```sh
./study.sh continuation
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r requirements.txt
./test_scaling.sh --live
# Restore the optimizer measured here in a disposable tree.
tree="$work/tree"
src="$tree/crates/makoto-learn/src"
mkdir -p "$src/minimize" "$tree/examples/learn-minimize"
cp -R . "$tree/examples/learn-minimize/scaling"
./stage-results.sh "$tree/examples/learn-minimize/scaling"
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
patch -d "$src" -p1 < recall/previous.patch
patch -d "$src" -p1 < turns/previous.patch
patch -d "$src" -p1 < plateau/previous.patch
patch -d "$src" -p1 < stalls/previous.patch
cd "$tree/examples/learn-minimize/scaling"
old="$work/previous"
mkdir -p "$old/minimize"
cp ../../../crates/makoto-learn/src/minimize.rs "$old/"
cp ../../../crates/makoto-learn/src/minimize/block.rs "$old/minimize/"
patch -d "$old" -p1 < continuation/previous.patch
./study.sh continuation --replay "$old"
```

| SHA-256 | Previous | Current |
| --- | --- | --- |
| minimize.rs | `948408e376c24f7ef8ce6241ef69fb45c4709a1e966bc0609ea4abf394302def` | `1fc66f31810c51936a649c1a13fe37b7c4c403713c8b06b3e0754cc698b923cf` |
| minimize/block.rs | `4519e39449525fa836e191a1a52949499b9c1145ba99022810c49516bb094ded` | `f6777e49f641f94b7ef112f2c2a6ed430070924e244f9538bae7b8673230df7d` |

To regenerate all trials continue in the same shell with fresh output
paths. The comparison accepts both CSV and compressed CSV.

```sh
./benchmark.sh --workers 4 --out "$work/fixed.csv"
./benchmark.sh --workers 4 --scaled --out "$work/scaled.csv"
./benchmark.sh --workers 1 --instances 10 --out "$work/serial.csv"
./paired.sh --previous "$old" --workers 4 --repeats 4 --out "$work/main.csv"
./paired.sh --previous "$old" --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 550) --out "$work/weier-a.csv"
./paired.sh --previous "$old" --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 551 1100) --out "$work/weier-b.csv"
./paired.sh --previous "$old" --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1101 1150) --out "$work/fresh.csv"
./paired.sh --previous "$old" --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1151 1200) --out "$work/extra.csv"
./paired.sh --previous "$old" --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85) --out "$work/family.csv"
./paired.sh --previous "$old" --workers 1 --repeats 8 --dimensions 320 --functions 16 --instances 975 981 --out "$work/replay320.csv"
./paired.sh --previous "$old" --workers 1 --repeats 8 --dimensions 640 --functions 16 --instances 513 601 646 651 719 739 767 796 823 834 843 856 863 879 889 891 893 896 943 944 1073 1098 --out "$work/replay640.csv"
for suffix in "" "-repeat"
do
    ./paired.sh --previous "$old" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1101 1150) --out "$work/short$suffix.csv"
    ./paired.sh --previous "$old" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1101 1150) --out "$work/sphere$suffix.csv"
done
./paired.sh --previous "$old" --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1151 1200) --out "$work/short-extra.csv"
./paired.sh --previous "$old" --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1151 1200) --out "$work/sphere-extra.csv"
for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
do
    ./overhead.sh --previous wide --current continuation --short-batches --out "$work/overhead$suffix.csv"
done
./study.sh continuation "$work" --replay "$old"
```
