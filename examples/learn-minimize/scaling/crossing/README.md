# Four 640D Weierstrass misses at 1,024 calls

**All four reached the target in 698–945 calls.** Stopping at the first
hit or 1,024 calls saved 19.1% of evaluations and reduced the median
paired time to return by 21.0%. Across 5,400 cases, four improved and
the other 5,396 tied at every measured call. Neither fresh sample
showed any change in success rate. We found no clear overall change
in wall time on the full Weierstrass set.

A hit closes at least half the gap between the cost at the box midpoint
and the known optimum. The benchmark scores this gap. Learn chooses
points using the box and measurements alone. First hits above 1,024
come from extended runs.

| Instance | Calls to hit before → after | Gap closed at 1,024 | First changed input | First lower best cost | Better / worse through 2,048 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2506 | 1,149 → **945** | 47.57% → 53.09% | 385 | 588 | 1,461 / 0 |
| 2527 | 1,098 → **911** | 47.75% → 54.15% | 385 | 554 | 1,495 / 0 |
| 2550 | 1,098 → **698** | 47.87% → 58.35% | 257 | 277 | 1,772 / 0 |
| 2554 | 1,084 → **761** | 48.33% → 55.64% | 235 | 268 | 1,781 / 0 |

![Best measured progress on all four cases relative to the 50% target](progress.svg)

Mean calls charged at the fixed cap fell from 1,024 to 828.75.
Allowing both versions to continue until success changed the comparison
to 1,107.25 versus 828.75 calls, a 25.2% reduction.

## Why the four runs fell short

The [search](../../../../crates/makoto-learn/src/minimize/block.rs)
can move from local changes to probing many coordinates together. It
uses batches of 16 probes to fit a new center. The timing of the switch,
how much of the best point to retain, and the choice of probe directions
all mattered. A record means a new lowest measured cost. We measure
gains in units of P, the largest absolute change on calls 4–11 from
the best cost of the first three calls.

* **2506** started improving rapidly again. After just two records on
  calls 65–128, it set nine on calls 257–320 and ten on 321–384. The
  fifth window gained 3.10P. The old search started joint probes three
  quarters of the way from the midpoint to the winner. With this
  acceleration Learn now starts halfway, giving the probes more room
  to explore.
* **2527** kept setting records but gained little. Calls 65–128 gained
  7.14P. The next two 128-call spans gained 1.97P and 1.89P, with five
  records in each of the last two 64-call windows. Starting joint
  probes back at the box midpoint discarded the useful displacement.
  Learn now keeps three quarters of it and refreshes the balanced signs
  after 32 batches.
* **2550** ran out of local progress. Eight records on calls 65–128
  gave way to three gaining just 0.87P and a full window with none.
  Call 146 remained best at call 256. Learn now starts balanced probes
  halfway to that winner after 256 calls, saving the remaining 128 calls
  of the planned local search.
* **2554** had already switched at call 64. Only the probe at call 70
  beat the initial midpoint in the first batch. It also beat the local
  winner and every probe in batch two. The ninth and tenth fitted
  centers then set consecutive records at calls 217 and 234. Learn
  keeps the latest center and switches from random signs to eight
  positive and eight negative probes per coordinate. The check comes
  after the dimension divided by 64, rounded up, in complete batches.

These decisions reuse paid measurements. They apply to wide searches
with over 512 movable coordinates. No rule reads a function or instance
identifier. We designed them after inspecting these four cases, which
limits what the four recoveries establish about new problems.

Two alternatives illustrate why we checked the best cost at **every**
budget. A [64-batch cycle](long.patch) on [2527](long.csv.gz) also hit
on call 911 but gave a worse best cost than the previous version at
755 budgets through 4,096. [Dropping the second-batch check](loose.patch)
helped [572](loose.csv.gz) hit at 744 instead of 914, but lost ground
at 21 budgets through 2,048. Both variants were rejected.

## Coverage and remaining misses

The two budgets are 1,024 calls and 3.2 times the dimension, or 1,024
at 320D and 2,048 at 640D. A miss uses the entire cap. Each row pairs
the previous optimizer with the updated one.

| Weierstrass sample | Fixed hits | Mean fixed calls | Scaled hits | Mean scaled calls |
| --- | ---: | ---: | ---: | ---: |
| Earlier 5,200 | 5,196 → 5,200 | 628.954 → 628.804 | 5,200 → 5,200 | 629.018 → 628.804 |
| New 200 | 198 → 198 | 632.250 → 632.250 | 200 → 200 | 632.650 → 632.650 |
| Combined 5,400 | **5,394 → 5,398** | 629.076 → 628.931 | **5,400 → 5,400** | 629.153 → 628.946 |
| Separate 200 | 191 → 191 | 651.125 → 651.125 | 197 → 197 | 657.440 → 657.440 |

[Instances 1–1,300](weier-a.csv.gz), [1,301–2,600](weier-b.csv.gz),
[2,601–2,650](fresh.csv.gz) and [2,651–2,700](extra.csv.gz) cover
both dimensions. Of **8,294,400** comparisons of best costs after each
call, 6,509 improved and none worsened. No previous 50%, 90% or 99%
hit was delayed or lost. Both 640D misses at 1,024 persisted unchanged
in the new sample. [2622 and 2631](held.csv.gz) reached the target at
1,030 and 1,098 calls respectively.

| Calls | 320D hits out of 2,700 | 640D hits out of 2,700 |
| ---: | ---: | ---: |
| 256 | 2 → 2 | 0 → 0 |
| 512 | 2,033 → 2,033 | 3 → 3 |
| 640 | 2,492 → 2,492 | 112 → 112 |
| 768 | 2,670 → 2,670 | 1,138 → 1,140 |
| 896 | 2,700 → 2,700 | 2,264 → 2,266 |
| 960 | 2,700 → 2,700 | 2,562 → 2,566 |
| 1,024 | 2,700 → 2,700 | 2,694 → 2,698 |

Through [4,096 calls on the four cases](extension.csv.gz), 14,701 of
16,384 best costs improved and none worsened. The same extension tied
throughout on [1916, 2000 and 2068](extension320.csv.gz),
[2126](extension640.csv.gz), [2347](prior.csv.gz) and the
[previous four misses](previous.csv.gz).

The [separate sample](unseen.csv.gz) uses instances 20101–20200 at both
dimensions. All best costs tied. Six 640D cases passed between calls
1,030 and 1,149. Three more difficult cases still fell short after
4,096 calls in both versions. At [320D](unseen320.csv.gz), 20107 and
20187 closed 28.08% and 35.12% of the gap. At [640D](unseen640.csv.gz),
20112 closed 20.81%. The [earlier independent sample](independent.csv.gz)
and [30 cases selected by the earlier screen](follow.csv.gz) also tied.

## Time to return

The archived timings used Rust. The [timing script](../target_time.sh)
now collects new measurements with the [Makoto solver](../coco/solver.mkt)
and `--study crossing --previous fourlate --current crossing`.

The [first trial](target.csv.gz) and [repeat](target-repeat.csv.gz) each
warmed up both versions and then alternated their order in 16 pairs per
case. Timing ended on actual return at the first hit or 1,024 calls.
All ratios in this report divide updated time by previous time. We
report median milliseconds for each version separately from the median
of the paired ratios. Intervals are 95% sign-test intervals.

| Instance | Previous ms | Updated ms | Faster pairs | Paired ratio | 95% interval |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2506 | 804.9 | 748.2 | 22/32 | 0.9000 | 0.7962–1.0014 |
| 2527 | 788.0 | 666.5 | 24/32 | 0.8697 | 0.7911–0.9507 |
| 2550 | 846.6 | 543.8 | 31/32 | 0.6771 | 0.5645–0.7760 |
| 2554 | 699.9 | 533.9 | 25/32 | 0.6667 | 0.6320–0.8329 |

The update returned sooner in **102 of 128 pairs**. The pooled median
ratio was 0.7902, with 0.7822 when the previous version ran first and
0.7937 in reverse order. The improvement for 2506 is uncertain. In
[16 extra pairs per case](replay640.csv.gz) that always ran 1,024 calls,
all four full-run intervals included one. Earlier stopping accounts for
most of the observed savings.

Across 5,400 cases the median ratio of per-case median timestamps at the
first hit or scaled cap was 0.9918 (0.9813–1.0032). The intervals describe
sampling variability. Concurrent workloads on this shared machine can
also affect timing.

## Short-budget wall time

[Learn](../../../../crates/makoto-learn/src/minimize.rs) checks for
equal spans in groups of 32. Its visited-point table uses zero-filled
links and reuses the slot found during lookup unless the table grows.
[Block search](../../../../crates/makoto-learn/src/minimize/block.rs)
weights each changed coordinate's difference once, using modular
arithmetic. For equal spans fitting in 64 bits, flipping the sign bit
lets a signed saturating addition and a clamp implement the same bounds.
The [input check](../check_inputs.mkt) matched all 869,120 proposals,
including mixed spans and full-width coordinates.

The [initial build](initial.patch) slowed down when ten dimensions
cycled through six cached shuffles. At 640–694 dimensions and 256
calls, the [initial replay](initial-pressure.csv.gz) and its repeats
gave a ratio of 1.0388. The final version retains the twelve most
recent small shuffles and one larger shuffle. Packed indices can now
use up to **28 KiB per thread**, up from 16 KiB. It caches no objective
data. The same test gave 0.9668. Cycling twenty dimensions also checks
performance when neither cache can retain the full set.

The tables report the original Rust timings. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.

The benchmark checked inputs and costs before timing. Replaying
recorded costs isolated search overhead. A shifted quadratic
included objective time. Each configuration used 2,400
searches per version per run. The order alternated every five, ten
or twenty searches, covering one pass over the sizes in each range.
Fixed sizes used five searches per batch. We pooled six runs per Rust
module order at fixed dimensions and three per order otherwise.

**58 of 60** median paired ratios favored the update. The median
reduction across configurations was 0.78%. Replay improved in all
30 configurations, with median reductions of 0.95%, 2.36% and 3.11%
at 64, 128 and 256 calls. The quadratic improved in 28 of 30, with a
median reduction of 0.32%. Two 128-call cells were about 0.06% slower.

| Workload | Dimensions | 64 calls | 128 calls | 256 calls |
| --- | --- | ---: | ---: | ---: |
| Replay | 320 | 0.9937 | 0.9736 | 0.9665 |
| Replay | 640 | 0.9919 | 0.9758 | 0.9741 |
| Replay | 320–324 | 0.9895 | 0.9698 | 0.9701 |
| Replay | 640–644 | 0.9896 | 0.9802 | 0.9701 |
| Replay | 320–344 by 6 | 0.9878 | 0.9807 | 0.9738 |
| Replay | 640–664 by 6 | 0.9914 | 0.9770 | 0.9678 |
| Replay | 320–374 by 6 | 0.9548 | 0.9554 | 0.9637 |
| Replay | 640–694 by 6 | 0.9643 | 0.9605 | 0.9668 |
| Replay | 320–434 by 6 | 0.9936 | 0.9774 | 0.9699 |
| Replay | 640–754 by 6 | 0.9924 | 0.9810 | 0.9665 |
| Quadratic | 320 | 0.9978 | 1.0006 | 0.9990 |
| Quadratic | 640 | 0.9972 | 0.9976 | 0.9984 |
| Quadratic | 320–324 | 0.9951 | 0.9961 | 0.9966 |
| Quadratic | 640–644 | 0.9960 | 0.9966 | 0.9975 |
| Quadratic | 320–344 by 6 | 0.9957 | 0.9970 | 0.9977 |
| Quadratic | 640–664 by 6 | 0.9955 | 0.9968 | 0.9971 |
| Quadratic | 320–374 by 6 | 0.9878 | 0.9918 | 0.9966 |
| Quadratic | 640–694 by 6 | 0.9889 | 0.9925 | 0.9952 |
| Quadratic | 320–434 by 6 | 0.9971 | 0.9968 | 0.9961 |
| Quadratic | 640–754 by 6 | 0.9988 | 1.0006 | 0.9977 |

For complete 128-call searches, [Weierstrass](short.csv.gz), its
[repeat](short-repeat.csv.gz) and [additional cases](short-extra.csv.gz)
gave 24 pairs per case over 200 cases. The median ratio of per-case
medians was 0.9607 (0.9117–1.0454). Taking the median across the 4,800
adjacent pairs gave 0.9996. A speedup on this objective remains
uncertain. The [Sphere](sphere.csv.gz) [repeat](sphere-repeat.csv.gz)
and [extension](sphere-extra.csv.gz) gave a combined ratio of 0.9973
(0.9958–0.9991), with 0.9943 at 320D and 1.0009 at 640D.

## Six-optimizer comparison

The [fixed](fixed.csv.gz), [scaled](scaled.csv.gz) and
[single-worker](serial.csv.gz) suites matched all 9,504 prior trials
on every non-timing field. Each full suite crosses 24 COCO BBOB
large-scale functions with six dimensions and five instances. The
single-worker control uses one separate instance for each function
and dimension. A miss contributes the full budget to mean calls.

| Solver | Fixed hits / 720 | Mean fixed calls | Scaled hits / 720 | Mean scaled calls | Single-worker hits / 144 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Makoto Learn | 670 | 267.85 | 623 | 239.23 | 135 |
| Diagonal CMA-ES | 486 | 544.95 | 318 | 485.20 | 97 |
| AMM | 441 | 578.02 | 326 | 586.72 | 94 |
| Subplex | 404 | 619.04 | 175 | 632.03 | 84 |
| L-SRTDE | 275 | 720.78 | 113 | 713.03 | 59 |
| Uniform random | 86 | 923.17 | 53 | 652.86 | 20 |

Time in milliseconds to reach 60 of 120 targets at each dimension
includes the solver interfaces. A dash means no competing solver
reached 60. These measurements depend on settings, interface overhead,
budget, problem mix and host load.

| D | Fixed Learn | Next fastest | Scaled Learn | Next fastest |
| ---: | ---: | --- | ---: | --- |
| 20 | 0.119 | 0.645 Subplex | 0.077 | 54.713 diagonal CMA-ES |
| 40 | 0.237 | 1.602 Subplex | 0.195 | 9.749 AMM |
| 80 | 0.603 | 4.817 Subplex | 0.450 | — |
| 160 | 3.213 | 359.932 AMM | 2.945 | — |
| 320 | 11.948 | 405.321 diagonal CMA-ES | 13.938 | 339.322 diagonal CMA-ES |
| 640 | 104.899 | — | 96.839 | 1,004.066 diagonal CMA-ES |

The [four-repeat Makoto comparison](main.csv.gz) on 720 cases gave a
median ratio of 0.9999 for full runs and 1.0000 to hit or cap. On
100 high-dimensional multimodal cases (functions 15–24), the first
measurement indicated slower time to hit or cap at 1.0988
(1.0028–1.1530). Pooling the [additional four repeats](multimodal.csv.gz)
with the first four for each case gave 1.0120 (0.9876–1.0697) to hit or
cap and 0.9928 (0.9534–1.0351) for full runs. A small slowdown on that
subset remains possible.

All 122,880 best costs tied on [80 Griewank–Rosenbrock and Lunacek
cases](family.csv.gz), with 70 fixed and 77 scaled hits. All 942,080
best costs tied on the other 23 functions at 640D across
[instances 2501–2510](other.csv.gz) and [2601–2610](other-new.csv.gz).

## Reproduce

Run from `examples/learn-minimize/scaling`. The [archive audit](../study.sh)
needs Kamotsu, gzip and shell utilities. Live replay rebuilds both
versions, verifies the history behind each change and the first
changed probes, and compares every best cost through 4,096 calls on
the four instances. These measurements used Python 3.12.16 and rustc
1.95.0 on an Apple M2 Ultra.

```sh
./study.sh crossing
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
cp -R "$src" "$old"
patch -d "$old" -p1 < crossing/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R crossing fourlate ninth "$runner/"
"$runner/study.sh" crossing --replay "$old"
```

For the input control, run
`"$runner/overhead.sh" --previous fourlate --check-inputs`.
To regenerate the 76 data files, run `bash crossing/reproduce.sh`
from the same directory with the environment active. The
[script](reproduce.sh) creates temporary copies and applies the
[baseline patch](previous.patch) and the two live pilot patches separately.
The ten-size timing control uses the Makoto policy `crossing-initial`.
It runs the studies sequentially. Some archived jobs overlapped in
time, so timings will vary.

| Optimizer source | SHA-256 |
| --- | --- |
| Previous minimize.rs | `7acc0669eec8763b802839bbfff2f6e954c723aa4df1523c95345a7f90b711f4` |
| Updated minimize.rs | `07acc3d79d0bff0ac986936365cbe21da754db9e6facb7867ea34709b4f87a11` |
| Previous minimize/block.rs | `e3b70b98b69d8f3ef84eb5707b5289676c4084eb920c386bc8aca0d140cf140f` |
| Updated minimize/block.rs | `f3de981a614d6b3063a9e34550605fc207525c89303c8b590c5b004758541f2e` |
