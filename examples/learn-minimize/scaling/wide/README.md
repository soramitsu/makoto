# Recovering the seven 640D Weierstrass misses

All seven reached **50% gap closure in 608–979 calls**. The mean cost
to reach the target or the 1,024-call limit fell from 1,024 to 812.7
evaluations. The median of the seven time ratios fell to 0.8613.
On the original 1,070 cases this raised fixed-budget success from
1,063 to 1,070. The demonstration uses the Rust optimizer in Makoto
Learn. The CLI still accepts up to 256 coordinates.

| 640D instance | First target call | Gap closed at 1,024 | Median ms to target or cap | Time saved |
| ---: | ---: | ---: | ---: | ---: |
| 440 | 1,084 → 625 | 48.33% → 60.34% | 287.16 → 146.68 | 48.9% |
| 446 | 1,132 → 894 | 44.90% → 52.56% | 143.80 → 128.00 | 11.0% |
| 468 | 1,081 → 979 | 48.17% → 54.05% | 213.57 → 194.11 | 9.1% |
| 472 | 1,033 → 744 | 49.9957% → 57.88% | 236.10 → 169.50 | 28.2% |
| 476 | Over 2,048 → 608 | 23.68% → 61.70% | 238.26 → 132.47 | 44.4% |
| 1,038 | 1,115 → 945 | 46.82% → 52.76% | 188.50 → 162.36 | 13.9% |
| 1,040 | 1,064 → 894 | 48.50% → 53.03% | 372.94 → 326.49 | 12.5% |

The [fixed replays](replay.csv.gz) used 16 alternating pairs on one
worker per case. An earlier hit uses its first observation time. Each
old miss is charged the entire 1,024-call duration. The [longer runs](weier-a.csv.gz)
and [second half](weier-b.csv.gz) supply the old first hits beyond
the cap. The scorer measures progress from the common midpoint toward
the continuous optimum. Only the scorer receives that optimum.

## Why the searches missed

The [new rules](../../../../crates/makoto-learn/src/minimize/block.rs)
apply above 512 movable coordinates. They use measured responses,
without instance IDs, objective names, budgets or extra objective calls.
See the [exact thresholds and formulas](../../../../docs/learn-minimize.md#how-the-search-works).

* **440 and 472** switched to groups of simultaneous probes at call 65.
  The best probe improved in three successive batches, yet only four
  of 16 probes in the second batch beat the midpoint. The third batch
  found a new winner, but the gain was under half the cost range of
  the early local trials. Learn now regroups the axes and starts halfway
  between the latest fitted center and the incumbent. On 440 it first
  finishes a provisional step and the rest of that batch.
* **446, 468, 1,038 and 1,040** made repeated gains locally, then slowed.
  At call 385 the old search started its joint probes back at the box
  midpoint. Learn now keeps half the displacement toward the best point
  when the gains over calls 257–384 fall below a substantial gain over
  calls 129–256. It balances the groups and varies the signs over
  64 batches. The longer cycle separates more axes within each group.
  [Removing the slowdown check](unconditional.csv.gz) reduced fixed
  misses from 22 to two on 42 delayed starts, but worsened 6,708
  comparisons on 23 cases and delayed six hits. Instance 385 slipped
  from call 911 to 1,183. The final version keeps the old paths on
  those 23 cases, including 385.
* **476** gained 8.68 times the largest individual probe response on
  an early joint move. That exceeded the old 8× limit for a switch.
  Call 27 remained the winner through 256, and calls 36 and 59 gave up
  the entire initial gain. Learn can now start balanced probes at call
  65 after this kind of stall. This was the only original miss that
  also exceeded the scaled budget.

The [diagnostic](../study.sh) compares the proposal sequences and
checks the center, radius and sign balance of all 16 probes at each
switch. It verifies every best cost through call 2,048.

| Instance | First different proposal | First better best cost | Better out of 2,048 | Worse |
| ---: | ---: | ---: | ---: | ---: |
| 440 | 133 | 135 | 1,914 | 0 |
| 446 | 385 | 486 | 1,563 | 0 |
| 468 | 385 | 571 | 1,478 | 0 |
| 472 | 116 | 120 | 1,929 | 0 |
| 476 | 65 | 141 | 1,908 | 0 |
| 1,038 | 385 | 503 | 1,546 | 0 |
| 1,040 | 385 | 625 | 1,424 | 0 |

## How far the improvements extend

We ran all instances 1–1,100 at 320D and 640D. A fixed run costs at
most 1,024 calls. The scaled limit is 1,024 at 320D and 2,048 at 640D.
The fixed counts use the shared first 1,024 observations. Each case
counts once regardless of repeats. Misses cost the entire cap.

| Set | Cases | Fixed hits | Mean fixed calls | Scaled hits | Mean scaled calls |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original 1–485 and 1,001–1,050 | 1,070 | 1,063 → 1,070 | 632.32 → 630.94 | 1,069 → 1,070 | 633.62 → 630.94 |
| Extended 486–1,000 | 1,030 | 1,004 → 1,008 | 633.71 → 632.94 | 1,027 → 1,027 | 636.46 → 635.22 |
| [Fresh 1,051–1,100](fresh.csv.gz) | 100 | 98 → 98 | 639.23 → 639.23 | 99 → 99 | 649.90 → 649.90 |
| Combined | 2,200 | 2,165 → 2,176 | 633.28 → 632.25 | 2,195 → 2,196 | 635.69 → 633.80 |

The previous study screened most instances 486–1,000 through only 269
calls at 640D. We used the full 640D trajectories in development this
time. Four additional fixed misses recovered on 527, 554, 576 and 787.
Instances 519 and 521 also hit earlier. **All gains were on development
cases.** We froze the optimizer before testing the fresh set. Both
versions needed 1,067 calls on 1,098, and neither hit by 2,048 on 1,073.

Across 3,379,200 best-cost comparisons after individual evaluations,
20,920 improved and none worsened. No previous 50%, 90% or 99% hit
was lost or delayed. These results describe this sample. A new search
trajectory can still make less progress on an unseen function.

**24 fixed misses remain** in the expanded study. The 320D misses
are 975 and 981. The 640D misses are 513, 601, 646, 651, 719, 739,
767, 796, 823, 834, 843, 856, 863, 879, 889, 891, 893, 896, 943,
944, 1,073 and 1,098. At the scaled limit, both 320D misses and
640D instances 891 and 1,073 remain. All 24 missed previously too.

## Wall time at short budgets

The [visited-point index](../../../../crates/makoto-learn/src/minimize.rs)
stores observation indices in a vector of buckets, checking the full
input on a key match. The solver now fills the probe tables and new
centers in coordinate order. It retains the existing shuffled order
for random choices and floating-point summation.

The archived results below used Rust. For fresh measurements use the
[paired timing commands](../studies/README.md#paired-timings).
The [Makoto harness](../overhead/measure.mkt) verifies exact proposals and
costs for ten recorded Weierstrass traces and ten live quadratics
through call 256 before timing. Each entry pools [two](overhead.csv)
[studies](overhead-repeat.csv) of 480 alternating pairs of five
searches. Numbers are median new/previous wall-time ratios, including
setup and destruction. Smaller is faster. Replay measures optimizer
work with recorded objective costs. Live quadratics include evaluation.

| Workload | D | 64 calls | 128 calls | 256 calls |
| --- | ---: | ---: | ---: | ---: |
| Replay | 320 | 0.9555 | 0.9206 | 0.8854 |
| Replay | 640 | 0.9692 | 0.9216 | 0.8784 |
| Live quadratic | 320 | 0.9775 | 0.9797 | 0.9670 |
| Live quadratic | 640 | 0.9841 | 0.9866 | 0.9813 |

We also ran 128 calls through the complete Python adapter and COCO
objective. Each study used one worker, alternating the solver order
over 12 pairs per case on the 100 fresh problems. The first three
columns use the median across cases of each case's ratio of median
durations. Pooling takes all 24 runs per solver before computing those
ratios. The last column takes the median of the adjacent ratios directly.

| Objective and D | First | Repeat | Pooled | Cases faster | Adjacent pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weierstrass 320 | 1.0157 | 1.1192 | 0.9900 | 27/50 | 0.9989 |
| Weierstrass 640 | 0.9533 | 0.9603 | 0.9092 | 32/50 | 0.9992 |
| Weierstrass both | [0.9742](short.csv.gz) | [1.0202](short-repeat.csv.gz) | 0.9559 | 59/100 | 0.9990 |
| Sphere both | [0.9971](sphere.csv.gz) | [0.9937](sphere-repeat.csv.gz) | 0.9957 | 74/100 | 0.9949 |

The 640D Weierstrass median across cases improved by 9.1% after
pooling. The adjacent runs were within 0.1% of even. The shared
Apple M2 Ultra was heavily loaded, and the cost of the objective
dominates the full run. The native speedup is more consistent than
the end-to-end timing estimates.

## Six-solver comparison

We repeated the [fixed](fixed.csv.gz), [scaled](scaled.csv.gz) and
[single-worker](serial.csv.gz) studies. All 9,504 trials matched the
[previous study](../README.md) on every non-time field. Learn reached
the 50% goal on half of the 120 problems at each dimension first in
elapsed time in both plans. At 640D the 60th fixed hit took 37.94 ms.
No competitor reached 60 fixed hits there.

| Solver | Fixed successes / 720 | Scaled successes / 720 |
| --- | ---: | ---: |
| Makoto Learn | 670 | 623 |
| Diagonal CMA-ES | 486 | 318 |
| AMM | 441 | 326 |
| Subplex | 404 | 175 |
| L-SRTDE | 275 | 113 |
| Uniform random | 86 | 53 |

In [four alternating pairs per fixed case](main.csv.gz), median time
to target or cap was unchanged overall and fell 1.8% on the 100
high-dimensional multimodal cases. Full durations fell 0.8% overall
but rose 1.4% on those 100 and 2.6% on the ten high-dimensional
Weierstrass cases in the main suite. All 737,280 best costs tied.
The [80 Griewank–Rosenbrock and Lunacek cases](family.csv.gz)
also tied at every call. These groups overlap the main study or use
different functions and are reported separately.

## Reproduce

Run from `examples/learn-minimize/scaling`. The archived comparison
uses Kamotsu, gzip and shell utilities. Rebuilding and replaying the optimizer
requires Rust and the [pinned packages](../requirements.txt). We used
Python 3.12 and rustc 1.95.0. The search and callback timers exclude
problem construction, compilation and imports. For long selections,
the runner can now ask COCO to enumerate just the dimensions and
functions under test. The checks compare previous trials against the
original starting values, optima, seeds, costs and hit counts.

```sh
./study.sh wide
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r requirements.txt
./test_scaling.sh --live
# Stage this historical version in a disposable tree for the replay and reruns.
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
patch -d "$src" -p1 < continuation/previous.patch
cd "$tree/examples/learn-minimize/scaling"
old="$work/previous"
mkdir -p "$old/minimize"
cp ../../../crates/makoto-learn/src/minimize.rs "$old/"
cp ../../../crates/makoto-learn/src/minimize/block.rs "$old/minimize/"
patch -d "$old" -p1 < wide/previous.patch
./study.sh wide --replay "$old"
```

[The reverse patch](previous.patch) reconstructs the previous optimizer.
The SHA-256 hashes of the measured sources are listed below.

| File | Previous | Current |
| --- | --- | --- |
| minimize.rs | `95bd57fff76eb26c03d06df1f7a0ee0b5ccdad1ef7ea8f87df87e43126687e85` | `948408e376c24f7ef8ce6241ef69fb45c4709a1e966bc0609ea4abf394302def` |
| minimize/block.rs | `176ef3a16024e822b588b30d82865725d374cb6191fc0e83bb6a849361272b6a` | `4519e39449525fa836e191a1a52949499b9c1145ba99022810c49516bb094ded` |

To regenerate the trials, continue in the same shell. Use fresh
output paths on each run. The archived studies ran on a shared host.
Timings will vary with scheduling and machine load.

```sh
./benchmark.sh --workers 4 --out "$work/fixed.csv"
./benchmark.sh --workers 4 --scaled --out "$work/scaled.csv"
./benchmark.sh --workers 1 --instances 10 --out "$work/serial.csv"
./paired.sh --previous "$old" --workers 4 --repeats 4 --out "$work/main.csv"
./paired.sh --previous "$old" --workers 1 --repeats 16 --dimensions 640 --functions 16 --instances 440 446 468 472 476 1038 1040 --out "$work/replay.csv"
./paired.sh --previous "$old" --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 525) --out "$work/weier-a.csv"
./paired.sh --previous "$old" --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 526 1050) --out "$work/weier-b.csv"
./paired.sh --previous "$old" --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85) --out "$work/family.csv"
./paired.sh --previous "$old" --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1051 1100) --out "$work/fresh.csv"
for suffix in "" "-repeat"
do
    ./paired.sh --previous "$old" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1051 1100) --out "$work/short$suffix.csv"
    ./paired.sh --previous "$old" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1051 1100) --out "$work/sphere$suffix.csv"
    ./overhead.sh --previous retraced --current wide --short-batches --out "$work/overhead$suffix.csv"
done
./study.sh wide "$work" --replay "$old"
```

For the [42 delayed starts](delayed.txt), remove just the
[slowdown check](unconditional.patch) in a disposable copy.

```sh
pilot="$work/pilot"
src="$pilot/crates/makoto-learn/src"
runner="$pilot/examples/learn-minimize/scaling"
mkdir -p "$src/minimize" "$runner"
cp ../../../crates/makoto-learn/src/minimize.rs "$src/"
cp ../../../crates/makoto-learn/src/minimize/block.rs "$src/minimize/"
patch -d "$src" -p1 < wide/unconditional.patch
cp bridge.rs "$runner/"
./stage-results.sh "$runner"
"$runner/paired.sh" --previous "$old" --workers 3 --dimensions 640 --functions 16 --scaled --instances $(cat wide/delayed.txt) --out "$work/unconditional.csv"
./study.sh wide "$work" --pilot "$work/unconditional.csv"
```
