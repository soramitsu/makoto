# Two 640D Weierstrass recoveries

Both [previous misses](../sweep/README.md#coverage-and-remaining-misses)
now reach the 50% target within 1,024 evaluations. At the fixed cap,
the mean cost of a search on these two problems fell from 1,024 to
**761 evaluations** (25.7% fewer). Median paired wall time to return
fell **26.7%**. The two changes account for every improvement on the
4,800 Weierstrass cases. They had no effect on 200 new cases.

![640D Weierstrass convergence through 1,280 calls on instances 2271 and 2277](progress.svg)

| Instance | First hit, previous → updated | Gap closed by 256 | By 512 | By 1,024 | By 2,048 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2271 | 1,118 → **693** | 22.74% → 26.94% | 34.05% → 43.62% | 48.93% → 57.94% | 66.39% → 70.61% |
| 2277 | 1,101 → **829** | 13.97% → 24.86% | 31.25% → 38.14% | 49.72% → 55.02% | 64.56% → 65.82% |

The target is halfway from the cost at the box midpoint to COCO's
known optimum on BBOB large-scale function 16. The optimizer sees the
box, the measured costs and an optional stopping ceiling. It receives
no problem identifier or known optimum. When comparing solutions, we
keep going after a target hit and check the best cost after every call.

## Why the two runs missed

Both runs were still improving when they switched to joint probes on
call 65. The first two groups of 16 probes were poor in both cases.
None beat the previous winner, and the number beating the box midpoint
remained at zero on 2271 and one on 2277. Yet the second fitted center
beat the midpoint and all 32 probes. The third beat the second center
and every probe in its own batch. The previous check for sparse
responses required the second fitted center to lose to a probe, so
it retained the random directions here.

| Instance | Best call through 64 | Probes beating midpoint in batches 1 and 2 | Measured full centers | Restart from call | First new input | First lower best cost |
| ---: | ---: | --- | --- | ---: | ---: | ---: |
| 2271 | 61 | 0 and 0 | 81, 98, 115 | 61 | 116 | 149 |
| 2277 | 60 | 1 and 1 | 97, 114, 132 | 132 | 133 | 149 |

On 2271 the local winner still led after three batches. On 2277 the
first fit had been used without measuring it. The search spent that
call on a partial fit at 128, so the third fully measured center came
at 132. It beat the preceding center and held the record.

The [new review](../../../../crates/makoto-learn/src/minimize/block.rs)
requires a new low in the last eight calls before the switch and
equally sparse responses in both batches. It waits for three measured
full centers and checks their progress as described above. It reuses
the best measured point and the existing balanced 64-batch sign cycle.
No extra evaluations are needed. Both runs strictly improved the
incumbent on **every call from 149 through 2,048**, with 148 ties beforehand.
See the [algorithm](../../../../docs/learn-minimize.md) and
[boundary tests](../../../../crates/makoto-learn/src/minimize/tests.rs).

## Rejected alternatives

* [Switching after the second fit](early.patch) from the midpoint
  between that fit and the best measurement led to hits at 710 and
  761. It worsened the best cost on [52 calls on 2277](early.csv.gz).
* [Dropping the recency and equal-count checks](broad.patch) also
  selected 2059 and 2089. On [2059](broad.csv.gz) it reached the target
  102 calls earlier but worsened 709 best values. On 2089 it delayed the
  hit from 744 to 846 and worsened 1,717 best values. The final rule
  preserved every best value on both controls.

## Coverage and remaining miss

Each instance was measured at both 320 and 640 dimensions. The fixed
cap is 1,024, and the scaled cap is 1,024 at 320D and 2,048 at 640D.
Each problem counts once. A miss costs the full budget.

| Sample | Fixed hits, previous → updated | Scaled hits | Best costs improved | Worse |
| --- | ---: | ---: | ---: | ---: |
| Prior [1–1150](weier-a.csv.gz) and [1151–2300](weier-b.csv.gz) | 4,598 → 4,600 | 4,600 → 4,600 | 3,800 | 0 |
| Held out [2301–2350](fresh.csv.gz) and [2351–2400](extra.csv.gz) | 199 → 199 | 199 → 199 | 0 | 0 |
| All 4,800 | 4,797 → 4,799 | 4,799 → 4,799 | 3,800 | 0 |

Of 7,372,800 best-so-far values, 7,369,000 tied. No previous 50%, 90%
or 99% target was lost or delayed. Mean calls to hit or cap fell from
628.757 to 628.648 fixed and from 629.006 to 628.861 scaled. At 640D,
1,025 of 2,400 cases hit by 768 calls, up from 1,024. By 896 calls
the count rose from 2,023 to 2,025. At 320D all 2,400 hit by 896 calls
in both versions. Neither version reached the target by 128 calls on
any of the 4,800 cases.

The [320D](extension320.csv.gz) and [640D](extension640.csv.gz)
4,096-call checks on 1916, 2000, 2068 and 2126 reproduced the previous
hits on 551, 498, 583 and 508, with all 16,384 best values tied.

**640D instance 2347** was the sole miss, shared by both versions.
It closed 27.54% by 1,024, 27.86% by 2,048 and 27.89% in a separate
[4,096-call extension](pending640.csv.gz). The range on calls 14–64
was 3.544 times the largest single-axis response, below the required
factor of four. At call 256 the factor had risen to 6.113 but the
search had set only nine new lows since call 13. The existing 4% rule
requires ten. The joint search reviewed here never started. This case
remains held out. The extensions do not contribute to the success totals.

## Short-budget wall time

### Time to return

The archived experiment passed the 50% ceiling to the Rust optimizer.
The [timing script](../target_time.sh) now collects new measurements
with the [Makoto solver](../coco/solver.mkt) and
`--study twins --previous sweep --current twins`.

The benchmark timed the full call including model destruction.
The [first](target.csv.gz) and [second](target-repeat.csv.gz) runs
each warmed both versions, then alternated the order for 16 pairs
per problem. The table shows the median time for each version and
the median of the updated/previous
ratios within pairs. The intervals use a 95% sign test over repeats.

| Instance | Previous ms | Updated ms | Faster pairs / 32 | Median ratio | 95% interval |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2271 | 1,068.81 | 693.28 | 25 | 0.7141 | 0.5854–0.8654 |
| 2277 | 1,114.40 | 828.83 | 24 | 0.8178 | 0.6540–0.9193 |

The updated search returned sooner in **49 of 64 pairs** with a median
ratio of **0.7330**. The ratio was 0.6944 when the previous version ran
first and 0.7588 in the other order. These repetitions measure two
selected problems on a heavily shared machine. Absolute times varied
substantially. Across all 4,800 cases, the median ratio of times to
first hit or scaled cap was 0.9926 (95% interval 0.9785–1.0054).

The [24-pair fixed replays](replay640.csv.gz) continued through 1,024
calls. Time to the first hit or cap fell to 0.6630 and 0.8253 of the
previous time by median paired ratio. Ratios for all 1,024 calls were
0.9956 and 1.0635, with wide intervals spanning one. The main wall-clock
gain comes from ending the search sooner.

### Optimizer overhead

The [implementation](../../../../crates/makoto-learn/src/minimize/block.rs)
stores initial permutations as 16-bit indices. It can retain six sizes
through 1,024 axes and one larger size through 2,048 in the same 16 KiB
per-thread index budget. Nearby sizes now reuse the shuffle. A hit
advances the random stream exactly as a new shuffle would. The search
also combines span differences in one reduction when checking whether
a projection can use word-sized offsets. Full-width boxes and fixed
axes remain supported.

The table reports the original Rust timings. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.

The benchmark verified proposed inputs and costs before timing.
Recorded costs isolated optimizer work. A second workload included
a live shifted quadratic. Each adjacent pair times five searches
per version. There are 2,880 pairs per cell for repeated dimensions and
1,440 for each changing-dimension workload. The table reports median
updated/previous ratios. Lower is faster.

| Workload | Sizes | 64 calls | 128 calls | 256 calls |
| --- | --- | ---: | ---: | ---: |
| Recorded | 320 | 0.9894 | 0.9981 | 1.0007 |
| Recorded | 640 | 0.9962 | 1.0004 | 0.9999 |
| Recorded | 320–324 | 0.9522 | 0.9752 | 0.9916 |
| Recorded | 640–644 | 0.9556 | 0.9788 | 0.9953 |
| Recorded | 320–344 by 6 | 0.9883 | 1.0135 | 1.0087 |
| Recorded | 640–664 by 6 | 1.0004 | 1.0044 | 1.0122 |
| Quadratic | 320 | 0.9991 | 1.0010 | 1.0018 |
| Quadratic | 640 | 1.0000 | 1.0019 | 1.0010 |
| Quadratic | 320–324 | 0.9902 | 0.9951 | 0.9958 |
| Quadratic | 640–644 | 0.9914 | 0.9945 | 0.9990 |
| Quadratic | 320–344 by 6 | 0.9979 | 1.0002 | 1.0001 |
| Quadratic | 640–664 by 6 | 0.9991 | 1.0009 | 1.0018 |

At 64 calls, neighboring sizes saved **4.8% and 4.4%** on recorded
costs. Repeating a dimension saved 1.1% and 0.4%. Using sizes six apart
deliberately makes every shuffle evict the preceding one. This exposed
a cost of up to 1.35% at 128 and 256 calls. The live quadratic showed
smaller differences.

Repeated sizes are in runs [1](overhead.csv.gz), [2](overhead-repeat.csv.gz),
[3](overhead-3.csv.gz), [4](overhead-4.csv.gz), [5](overhead-5.csv.gz)
and [6](overhead-6.csv.gz). See neighboring sizes [1](vary.csv.gz),
[2](vary-repeat.csv.gz), [3](vary-3.csv.gz) and forced evictions
[1](cold.csv.gz), [2](cold-repeat.csv.gz), [3](cold-3.csv.gz).

The [input check](../check_inputs.mkt) feeds the same sequence of
recorded costs to both versions. It compares each proposal, including
the coordinates of fixed axes, and checks the evaluation count on
boxes spanning the 48-bit, 64-bit and full 128-bit limits. This
control matched 869,120 proposals across 19 dimensions from 7 to 2,049.
Other observations can trigger the new strategy.

### Complete 128-call searches

The full search includes grid conversion, the Python callback and the
COCO objective. The first run used 24 pairs per fresh case. A separate
single-worker Weierstrass run used 12 pairs per case after the other
timing jobs finished. Each row takes the median paired ratio within
each problem, then the median across 100 problems. Order columns pool
individual ratios by execution order.

| Objective | D | Median ratio | 95% interval | Previous first | Updated first |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weierstrass | 320 | 1.0011 | 0.9989–1.0105 | 0.9972 | 1.0045 |
| Weierstrass | 640 | 0.9881 | 0.9158–1.0018 | 0.9248 | 1.0022 |
| Sphere | 320 | 0.9986 | 0.9971–1.0000 | 1.0000 | 0.9971 |
| Sphere | 640 | 0.9961 | 0.9957–0.9992 | 0.9983 | 0.9931 |
| Weierstrass, separate run | 320 | 0.9993 | 0.9916–1.0019 | 0.9958 | 1.0026 |
| Weierstrass, separate run | 640 | 0.9954 | 0.9023–1.0481 | 0.9433 | 1.0049 |

Neither run established an end-to-end Weierstrass speedup at 128 calls.
All four intervals include one, and the 640D estimate varied with order.
See the [first run](short.csv.gz), [repeat](short-repeat.csv.gz),
[remaining cases](short-extra.csv.gz), and [separate check](short-serial.csv.gz).
The three corresponding Sphere measurements are
[1](sphere.csv.gz), [2](sphere-repeat.csv.gz) and [3](sphere-extra.csv.gz).

## Six-optimizer comparison

The [fixed](fixed.csv.gz), [scaled](scaled.csv.gz) and
[single-worker](serial.csv.gz) trials reproduced every non-timing field
across 9,504 rows. There are 24 BBOB large-scale functions, six
dimensions and five instances in each full suite. The single-worker
control uses one instance per function and dimension. All comparisons
here use the 50% target and charge the full budget on a miss.

| Solver | Fixed hits / 720 | Mean fixed calls | Scaled hits / 720 | Mean scaled calls | Single-worker fixed hits / 144 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Makoto Learn | 670 | 267.85 | 623 | 239.23 | 135 |
| Diagonal CMA-ES | 486 | 544.95 | 318 | 485.20 | 97 |
| AMM | 441 | 578.02 | 326 | 586.72 | 94 |
| Subplex | 404 | 619.04 | 175 | 632.03 | 84 |
| L-SRTDE | 275 | 720.78 | 113 | 713.03 | 59 |
| Uniform random | 86 | 923.17 | 53 | 652.86 | 20 |

Times in milliseconds to reach 60 of 120 targets at each dimension
include the solver interfaces. A dash means the other solvers never
reached 60. These results depend on solver settings, implementation,
target, budget and host load.

| D | Fixed Learn | Next fastest | Scaled Learn | Next fastest |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 0.100 | 0.704 Subplex | 0.083 | 65.208 diagonal CMA-ES |
| 40 | 0.228 | 1.654 Subplex | 0.211 | 33.753 AMM |
| 80 | 0.488 | 10.281 Subplex | 0.696 | — |
| 160 | 3.557 | 413.888 AMM | 4.314 | — |
| 320 | 19.676 | 576.884 diagonal CMA-ES | 19.397 | 524.017 diagonal CMA-ES |
| 640 | 98.877 | — | 130.677 | 1,071.667 diagonal CMA-ES |

In the [four-repeat comparison](main.csv.gz), median time ratios for
full runs and time to target or cap were 1.0015 and 1.0003. On 100
high-dimensional multimodal cases they were 0.9887 and 1.0079.
The [80 Griewank–Rosenbrock and Lunacek controls](family.csv.gz) tied
on 122,880 best values with 70 fixed and 77 scaled hits. Another
[230 fresh 640D controls](other.csv.gz) covered all 23 functions other
than Weierstrass on instances 2301–2310. Both versions reached 205
fixed and 214 scaled targets and tied on all 471,040 best values.

## Reproduce

Start in `examples/learn-minimize/scaling`. The [archive audit](../study.sh)
needs Kamotsu, gzip and shell utilities. Live replay uses Rust and the
[pinned dependencies](../requirements.txt). It checks the first changed
batch on both recovered cases, every best cost through 2,048 calls
and the previous search on 2347 through 4,096 calls. The original
environment used Python 3.12.16 and rustc 1.95.0 on an Apple M2 Ultra.

```sh
./study.sh twins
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
cp -R "$src" "$old"
patch -d "$old" -p1 < twins/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R twins sweep "$runner/"
"$runner/study.sh" twins --replay "$old"
```

For the input control, run
`"$runner/overhead.sh" --previous sweep --check-inputs`
in the same environment to compare the sweep and twins policies in Makoto.
To regenerate all 37 trial files and replay them, run
`bash twins/reproduce.sh`. The [script](reproduce.sh) stages both optimizer
sources and the rejected pilots in a temporary tree. The archived
experiments shared a busy host and many ran concurrently. The script
schedules experiments sequentially, so absolute times may vary.
The [reverse patch](previous.patch) restores
the [previous optimizer](../sweep/README.md).

| Optimizer source | SHA-256 |
| --- | --- |
| Both versions of minimize.rs | `bd879cf743a5529b39a37952eed5b3eb4e3f7b378e824294c58078aa83044676` |
| Previous minimize/block.rs | `8ca69bf59b169d11f8795b2ff35a22e8c6e54323ba4190a519a944f29f10d581` |
| Updated minimize/block.rs | `bf93d887f802fbb10c763d146695ec7151102a31a3e8b1e653463ee594fb6274` |
