# A 320D plateau and three late 640D hits

**All four searches closed half the initial gap in 455–744 calls.**
The biggest gain was on 320D Weierstrass instance 1297. The previous
optimizer closed only 21.25% even after 4,096 calls. The new one
closed 50% on call 455 and 77.45% by call 4,096.

| Dimension | Instance | First hit, previous → updated | Gap closed at call 1,024 | First changed call | First improvement over previous |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 320 | 1297 | Miss through 4,096 → 455 | 20.48% → 64.84% | 65 | 82 |
| 640 | 1202 | 1,033 → 744 | 49.997% → 57.02% | 133 | 137 |
| 640 | 1203 | 1,033 → 743 | 49.50% → 56.50% | 132 | 165 |
| 640 | 1209 | 1,033 → 625 | 49.68% → 59.39% | 133 | 143 |

![Best gap closure after each evaluation on all four cases](progress.svg)

The four cases came from the [previous study](../stalls/README.md).
We used their trajectories to develop the new checks and select
existing probe scales. The [optimizer](../../../../crates/makoto-learn/src/minimize/block.rs)
uses the search history and input ranges. It receives no instance
numbers, function names or benchmark optima. Changing the budget
preserves the prefix of the search.

## Why 1297 stalled

**One good probe masked a rough search landscape.** The midpoint beat
both corners. Call four, a change to a single coordinate, closed 5.26%
of the initial gap. The other seven single-coordinate probes moved
the cost by at most 2.14% of that gap. The winner from call four
stood until call 201.

Learn normally tries joint directions when the cost range on calls
14–64 exceeds four times the largest absolute probe response. On
1297 the range was 20.16% of the initial gap, just **3.83 times**
that response. The 256-call review also declined to switch. Only
one of the 243 calls in that window set a record, below the 4%
minimum. Local steps kept getting smaller.

Now Learn checks whether that first probe was exceptional. It must
beat both joint trials and all remaining observations through call
64. Its gain must exceed twice the second-largest response, and
there must be a setback above the midpoint. Learn then checks the
range against four times the second-largest response, which must be
nonzero. On 1297 the range was 9.44 times that response. Learn
started a balanced search around the winning input on call 65.
The [extended comparison](extension.csv.gz) improved the running
minimum on 4,015 calls out of 4,096 and tied on the rest.

## Why the 640D cases all crossed on call 1,033

Each started a joint search after 64 calls. A normal batch uses 16
probes and one center measurement. All three crossed at the 57th
fitted center, on call `64 + 57 × 17 = 1,033`. Learn can defer
measurements, but in these runs each saved call had been spent by
this point. At the fixed cap the final batch was still incomplete.

**The first four batches already showed a problem.** At most two
of the first 16 probes beat the midpoint. The best second-batch
probe lost to the first batch's best, and the third center lost to
its own best probe. The table gives percentages of the initial gap
closed by the best probe in each batch. A negative value means that
even the best probe cost more than the midpoint.

| Instance | First | Second | Third | What confirmed the switch after batch four |
| ---: | ---: | ---: | ---: | --- |
| 1202 | 6.65% | 4.06% | 2.55% | The first center was skipped. The old winner still stood after three worsening probe winners. |
| 1203 | 1.18% | −0.88% | 6.01% | Both initial centers were skipped. Every second-batch probe lost to the midpoint, and the old winner still stood. |
| 1209 | 5.13% | 4.18% | 6.66% | All centers were measured. The second lost to both neighbors, then the fourth set a new record. |

On 1202 Learn restarted halfway between the latest center and the
incumbent. On 1203 it kept the latest center, increased the radius
and retained a scheduled interpolation. On 1209 it kept the winning
fourth center. All three switched to balanced directions without
adding calls. The [algorithm description](../../../../docs/learn-minimize.md#how-the-search-works)
gives the full conditions. The [live replay](../study.sh) checks
the observed costs, the first new center and the offsets of all 16
probes including clipping at the boundaries.

## Could simpler switches work?

In a [separate build](broad.patch) we tried two less selective
alternatives on earlier cases chosen by the observed responses.
At 320D we lowered the usual range threshold from four to three
times the largest response on [38 borderline cases](pilot320.txt).
At 640D we switched on sparse first-batch wins, a weaker second
probe winner and a losing third center, dropping the remaining
confirmation checks on [33 cases](pilot640.txt).

| Alternative | Cases | Cases with worse best costs | Evaluations with worse best costs | Delayed first hits | Fixed misses |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Lower threshold](pilot320.csv.gz) | 38 | 34 | 12,495 | 14 | 0 |
| [Fewer checks](pilot640.csv.gz) | 33 | 30 | 27,388 | 12 | 1 |

Both alternatives recovered the intended cases. They also delayed
26 other hits, including 640D instance 1141 from call 897 to 1,135.
The final rules preserved the previous hit times on those 26 cases.

## How much sooner did the four searches reach the target?

With misses charged 1,024 calls, the average fell from 1,024 to
641.75 calls, a **37.3% reduction**. We ran 24 alternating pairs on
each case using a single worker per study. Times measure the first
hit or the entire run on a miss. Compilation, imports and problem
construction are outside the timer.

| Case | Median time, previous → updated | Reduction | Pairs faster | Median paired ratio | 95% interval |
| --- | ---: | ---: | ---: | ---: | ---: |
| [320D 1297](replay320.csv.gz) | 406.02 → 203.37 ms | 49.9% | 22/24 | 0.457 | 0.370–0.648 |
| [640D 1202](replay640.csv.gz) | 874.30 → 629.76 ms | 28.0% | 19/24 | 0.756 | 0.654–0.872 |
| [640D 1203](replay640.csv.gz) | 857.77 → 600.35 ms | 30.0% | 24/24 | 0.706 | 0.659–0.786 |
| [640D 1209](replay640.csv.gz) | 822.18 → 530.16 ms | 35.5% | 24/24 | 0.631 | 0.535–0.721 |

The reduction compares two medians. The paired ratio takes the
median after dividing updated time by previous time in each adjacent
pair. The intervals treat pairs as independent. Other work on this
shared Apple M2 Ultra may correlate timings. Continuing through all
1,024 calls after a hit changed median full duration by +5.7%, +2.0%,
−2.2% and −1.0%, respectively. All four paired full-duration
intervals included 1. The useful time saving comes from stopping
when the cost is satisfactory.

### Did returning the model cost much of the saving?

The archived experiment passed an explicit cost ceiling to the Rust
optimizer and timed the complete call. The [timing script](../target_time.sh)
now runs the [Makoto solver](../coco/solver.mkt) with
`--study plateau --previous stalls --current plateau`. Live reruns
produce new measurements.

The [Makoto driver](../timing/src/main.mkt) schedules the pairs, computes
the ceiling and checks the charged calls, return value and first hit
against the replay. With the self-hosted seed available, run
`sh ../target_time.sh --archive target.csv.gz`
from this directory to check the saved timings and report median return
times, ratios and faster pairs. Run `sh ../timing/check.sh` to check all
16 archived study schedules and 32 timing reports without installing COCO.
The ceiling is halfway between the recorded starting cost and the
continuous optimum, rounded down to the Q48 grid. This tests early
return on a known ceiling. It does not estimate that ceiling for an
unknown objective. The timer includes callback setup, the return of
the model and its destruction. The benchmark retains only the count
and stop reason.

After one warm-up pair per case, we reversed order on each of
[16 measured pairs](target.csv.gz). All 64 calls to the updated solver
returned the target stop reason at the expected count. Every previous
run exhausted its 1,024-call cap. The CSV uses negative counts for
budget exhaustion. Compare versions within each experiment because
machine load varied between experiments.

| Case | Median full return, previous → updated | Reduction | Pairs faster |
| --- | ---: | ---: | ---: |
| 320D 1297 | 458.24 → 235.26 ms | 48.7% | 14/16 |
| 640D 1202 | 850.41 → 680.85 ms | 19.9% | 12/16 |
| 640D 1203 | 836.86 → 638.35 ms | 23.7% | 13/16 |
| 640D 1209 | 919.88 → 504.84 ms | 45.1% | 16/16 |

## Evaluation efficiency across dimensions

The [COCO study](../benchmark.sh) uses the Learn library directly
on a grid with 48 bits per axis. The CLI still accepts up to 256
inputs. The midpoint costs one evaluation. The scorer uses the
continuous optimum to compute the initial gap. We kept the fixed cap
at 1,024 and used 1,024 calls at 320D and 2,048 at 640D for the scaled
schedule. We charged misses the applicable cap.

| Weierstrass sample | Cases | Fixed hits | Mean charged calls, fixed | Scaled hits |
| --- | ---: | ---: | ---: | ---: |
| Known, 320D | 1,300 | 1,299 → 1,300 | 469.505 → 469.067 | 1,299 → 1,300 |
| Known, 640D | 1,300 | 1,297 → 1,300 | 791.245 → 790.507 | 1,300 → 1,300 |
| Unseen, both sizes | 200 | 195 → 195 | 631.640 → 631.640 | 200 → 200 |
| All | 2,800 | 2,791 → 2,795 | 630.465 → 629.919 | 2,799 → 2,800 |

The [first 650](weier-a.csv.gz) and [next 650](weier-b.csv.gz)
instances at each dimension reproduce the previous sample. The two
new groups extend it to 1,400 instances per dimension. Across
**4,300,800 comparisons after individual calls**, the running best
cost improved 6,645 times and never worsened. We counted repeated
trials once. The four recoveries account for all improvements, with
943, 1,912, 1,884 and 1,906 better results in the order shown above.
Every previous 50%, 90% and 99% hit came at the same call or earlier.

| Calls available | 320D hits out of 1,400 | 640D hits out of 1,400 |
| ---: | ---: | ---: |
| 128 | 0 → 0 | 0 → 0 |
| 256 | 1 → 1 | 0 → 0 |
| 512 | 1,041 → 1,042 | 0 → 0 |
| 640 | 1,286 → 1,287 | 66 → 67 |
| 768 | 1,381 → 1,382 | 588 → 591 |
| 896 | 1,399 → 1,400 | 1,175 → 1,178 |
| 960 | 1,399 → 1,400 | 1,325 → 1,328 |
| 1,024 | 1,399 → 1,400 | 1,392 → 1,395 |

The median ratio of times to hit or reach the scaled cap was 0.9817
across the 2,800 cases, with a 95% sign-test interval of 0.9609–1.0029.
The corresponding ratios were 0.9544 at 320D and 0.9898 at 640D. Each
case contributes once, using the median duration on each version when
there were repeats. The pooled result is consistent with no change.

### Unseen problems

We froze the implementation before adding [instances 1301–1350](fresh.csv.gz)
and [1351–1400](extra.csv.gz). The first group used two pairs per case
and the second used one. **All 307,200 comparisons on new problems
tied.** There is no measured success-rate gain on unseen problems.
Both versions had the following five 640D misses at 1,024 evaluations.

| Instance | Gap closed by call 1,024 | First hit, both versions |
| ---: | ---: | ---: |
| 1312 | 47.01% | 1,098 |
| 1370 | 47.10% | 1,118 |
| 1372 | 47.54% | 1,084 |
| 1379 | 46.78% | 1,149 |
| 1398 | 49.24% | 1,050 |

## Short-budget wall time

### Native optimizer cost

For equal spans within a machine word, each axis now needs 16 bytes
of probe choices instead of 32. Learn stores the upper offset and its
bitwise XOR with the lower offset. A sign bit selects the coordinate
for each row, without a variable index into the pair. Mixed or larger
spans retain the full-width path. Observations, costs and keys remain
128-bit values.

The table reports the original Rust timings. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.

The benchmark replayed ten recorded Weierstrass cost streams and
evaluated ten live shifted quadratics. Before timing it checked
identical proposals and costs through call 256. We pooled
[six](overhead.csv.gz) [runs](overhead-repeat.csv.gz)
([3](overhead-3.csv.gz), [4](overhead-4.csv.gz), [5](overhead-5.csv.gz),
[6](overhead-6.csv.gz)). Each entry is the median updated-to-previous
time ratio from 2,880 alternating pairs of five searches. A ratio
below 1 favors the update.

| Workload | D | 64 calls | 128 calls | 256 calls |
| --- | ---: | ---: | ---: | ---: |
| Recorded costs | 320 | 0.9956 | 0.9673 | 0.9530 |
| Recorded costs | 640 | 1.0026 | 0.9745 | 0.9397 |
| Live quadratic | 320 | 0.9982 | 0.9983 | 0.9994 |
| Live quadratic | 640 | 0.9984 | 1.0007 | 0.9998 |

Replay was faster at 128 and 256 calls in all six runs at both
dimensions. At 128 calls, the run medians ranged from 0.9566 to
0.9776 at 320D and 0.9576 to 0.9960 at 640D. The projection table
first comes into play after 64 evaluations. As expected, 64-call
timings were mixed. Live quadratic times changed by less than 0.2%.

### Complete 128-call searches

Here the runner includes the real objective, Python callback, grid
conversion and timing. No search reached 50% closure by call 128.
Each of the 200 fresh problems had 24 alternating pairs on a single
worker per study. For the first 100 we used two groups of 12 pairs.
A case ratio divides the median updated duration by the previous median
on one problem. An adjacent ratio divides the durations in one pair.
The 95% interval uses a sign test on the case ratios and assumes
independence across cases.

| Objective | D | Median case ratio | 95% interval | Faster cases | Median adjacent ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weierstrass | 320 | 0.9331 | 0.8308–1.0728 | 56/100 | 1.0005 |
| Weierstrass | 640 | 0.9918 | 0.9232–1.0589 | 52/100 | 1.0000 |
| Weierstrass | Both | 0.9698 | 0.9129–1.0333 | 108/200 | 1.0002 |
| Sphere | 320 | 0.9971 | 0.9971–0.9986 | 63/100 | 0.9971 |
| Sphere | 640 | 1.0030 | 1.0008–1.0051 | 32/100 | 1.0017 |
| Sphere | Both | 1.0000 | 0.9986–1.0000 | 95/200 | 1.0000 |

**A consistent end-to-end speedup at 128 calls remains unproven.**
The median case ratio on Weierstrass was 3.0% lower, with the
interval ranging from 8.7% faster to 3.3% slower. The median adjacent
ratio was essentially flat. Sphere showed a small difference in each
direction depending on dimension. See the [Weierstrass trials](short.csv.gz),
[repeat](short-repeat.csv.gz), [extension](short-extra.csv.gz),
[Sphere trials](sphere.csv.gz), [repeat](sphere-repeat.csv.gz)
and [extension](sphere-extra.csv.gz).

## Six-optimizer comparison

The [fixed](fixed.csv.gz), [scaled](scaled.csv.gz) and
[single-worker](serial.csv.gz) controls matched the previous study on
all non-timing fields in 9,504 trials. The first two used COCO
large-scale BBOB instances 11–15 at six dimensions on 24 functions.
The single-worker control used instance 10. The scaled budget is
3.2 calls per dimension, so it allows fewer calls than the fixed
budget through 160D.

| Solver | Fixed hits / 720 | Scaled hits / 720 | Single-worker fixed hits / 144 |
| --- | ---: | ---: | ---: |
| Makoto Learn | 670 | 623 | 135 |
| Diagonal CMA-ES | 486 | 318 | 97 |
| AMM | 441 | 326 | 94 |
| Subplex | 404 | 175 | 84 |
| L-SRTDE | 275 | 113 | 59 |
| Uniform random | 86 | 53 | 20 |

Time in milliseconds to the 60th hit among 120 problems at each
dimension. A dash means no competitor reached 60 targets.

| D | Fixed Learn | Next fastest | Scaled Learn | Next fastest |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 0.113 | 0.627 Subplex | 0.076 | 68.609 diagonal CMA-ES |
| 40 | 0.218 | 1.759 Subplex | 0.199 | 21.255 AMM |
| 80 | 0.498 | 6.316 Subplex | 0.625 | — |
| 160 | 2.312 | 341.676 AMM | 2.736 | — |
| 320 | 21.603 | 594.076 diagonal CMA-ES | 15.214 | 492.736 diagonal CMA-ES |
| 640 | 101.418 | — | 132.898 | 1,182.085 diagonal CMA-ES |

Learn reached half of the targets first at every dimension under both
budgets. The timings include each solver's interface to the benchmark.
The longer scaled time at 640D illustrates the variability between
separate runs, even for an unchanged search prefix.

The [previous and updated versions](main.csv.gz) also ran in four
alternating pairs on every fixed problem. All 737,280 best costs
matched. The median case ratio for time to hit or cap was 0.9998
overall, 1.0290 on 100 high-dimensional multimodal cases and 1.0269
on the ten high-dimensional Weierstrass cases. Full-duration ratios
were 0.9947, 0.9819 and 0.9279. These subsets show why the times on
the four recovered problems should not be extrapolated to other cases.

In a [separate Griewank–Rosenbrock and Lunacek check](family.csv.gz),
all 122,880 best costs matched, with 70 of 80 fixed hits and 77 of 80
scaled hits on each version.

## Reproduce

Start in `examples/learn-minimize/scaling`. The [archive audit](../study.sh)
uses Kamotsu, gzip and shell utilities. Live measurements used Python 3.12,
rustc 1.95.0 and the [pinned dependencies](../requirements.txt).
The [reverse patch](previous.patch) restores the baseline optimizer
from the version measured here.

```sh
./study.sh plateau
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r requirements.txt
./test_scaling.sh --live
# Restore the optimizer and its baseline in a disposable tree.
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
patch -d "$src" -p1 < recall/previous.patch
patch -d "$src" -p1 < turns/previous.patch
cp -R "$src" "$old"
patch -d "$old" -p1 < plateau/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R plateau stalls "$runner/"
"$runner/study.sh" plateau --replay "$old"
```

| Optimizer source | SHA-256 |
| --- | --- |
| Both versions of minimize.rs | `1fc66f31810c51936a649c1a13fe37b7c4c403713c8b06b3e0754cc698b923cf` |
| Previous minimize/block.rs | `262530daea8f0e9d81e2d0e07031ec21e115c63a5f0caf6595ea4c0578b9e23d` |
| Updated minimize/block.rs | `d6ca0ff16cd2dff94a8529d0497effc2f4f57a5545ae89da5fb3d06088dc4d37` |

To regenerate all trials, run `bash plateau/reproduce.sh` from the same
directory and environment. The [script](reproduce.sh) stages both optimizer
versions and the two broader experimental rules in a temporary directory.
It runs the studies sequentially. Some of the archived studies ran
concurrently, so load and absolute times will differ.
