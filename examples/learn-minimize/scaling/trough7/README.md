# Seven 640D Weierstrass recoveries

Learn now reaches the 50% target on all seven [previous misses](../horizon5/README.md)
in **472–860 calls**. With early stopping and a 1,024-call cap, the
seven searches used **32.8% fewer evaluations** and the median paired
wall time fell **29.9%**. Most other searches behaved identically.
The change in live time at a fixed 64, 128 or 256 calls was inconclusive.
The [timings](#short-budget-timing) include a small 640D slowdown in
the optimizer alone.

## Why 20445 stalled

![Gap closed at each evaluation from call 64 to 4,096 for both versions of Learn](closure.svg)

At the midpoint the cost was 134.047. The lower corner reached 116.551
against an optimum of 43.21, closing 19.26% of the gap. None of the
eight axis probes or the two joint trials beat that corner. The largest
absolute change on an axis was 2.857. Between calls 14 and 64, costs
ranged from 112.923 to 122.171. Both directions moved by more than
2.857 from the corner. The total range was only 3.24 times that initial
response, below the old threshold of four. The next 64 calls produced
no new best. Local search never switched to joint probes.

For more than 512 movable axes, Learn now recognizes this two-sided
movement after an initially unbeaten corner. At call 65 it starts
balanced joint probes around the midpoint. They first beat the old
incumbent at call 114. At call **472** they closed **50.19%** of the
gap. The old search had closed 25.16% then and only 27.32% after
4,096 calls. The new one finished at 79.86%. The solver only sees
the measured costs, box and search history. The known optimum is used
to score progress and set the stopping target.

## What changed on the other six

The [implementation](../../../../crates/makoto-learn/src/minimize/block.rs)
compares the best probe in each batch with the measured cost of its
fitted center. A full batch probes 16 directions. On some paths a
provisional fit uses a call saved by skipping an earlier center.
These decisions change where future evaluations go, without adding
calls or extending a budget.

* **2919** kept a local winner from call 376 through three batches
  after the delayed switch at 384. The fits kept improving as the
  best probes weakened. The third fit beat the first batch's best
  probe but lost to its own. Learn changes the directions around
  that third center.
* **20414** had 16 uphill probes. The first fit confirmed the early
  joint improvement but gained less than half as much as the local
  winner. Learn returns to the winner measured at call 54.
* **20433 and 2986** had two probes below the midpoint in each of
  their first two batches. Their best probes improved but trailed the
  local winner. On 20433 both the third fit and the probes deteriorated.
  Learn changes directions immediately and keeps the provisional fit
  at call 128 separate from the probe rows. On 2986 the second fit
  had beaten its probes. Learn waits for the record center at 268.
* **2956** had one useful first probe, a second-batch record and a
  provisional fit that beat every other joint trial through batch four.
  The sixth fit lost ground. Learn moves halfway from it to the winner.
* **20487** had nine useful first probes. Through batch four the
  fitted costs kept falling as probe winners weakened. The record
  fit at 319 survived the next batch. Learn changes directions around
  the latest center at 337.

| Instance | First changed input | First lower best cost | Previous first hit | Updated first hit | Gap closed at 1,024, previous → updated |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2919 | 436 | 588 | 1,030 | 860 | 49.47% → 55.62% |
| 2956 | 167 | 182 | 1,033 | 642 | 49.99% → 59.68% |
| 2986 | 269 | 285 | 1,084 | 710 | 49.99% → 59.51% |
| 20414 | 82 | 83 | 1,033 | 642 | 49.97% → 61.26% |
| 20433 | 115 | 132 | 1,067 | 778 | 49.33% → 56.73% |
| **20445** | **65** | **114** | **Miss at 4,096** | **472** | **26.77% → 63.73%** |
| 20487 | 337 | 353 | 1,067 | 710 | 49.13% → 57.09% |

The target is half the initial gap from midpoint cost to optimum.
The mean gap closed on the seven rose from 46.38% to 59.09% at
[1,024 calls](replay640.csv.gz) and from 68.98% to 77.98% at
[4,096](extension640.csv.gz). At the fixed cap there were 5,438
strictly better best costs and zero worse ones over 7,168 evaluations.

## Regression checks

The [paired replay](paths.csv.gz) covers 7,000 previous cases at
320D and 640D. We checked cached cost histories against their final
best, checkpoints and first hit times. We reused an observation only
while the two searches proposed exactly the same input. All 6,993
prior fixed-budget hits matched throughout. We ran both solvers live
on all seven changed paths at the fixed and [scaled](scaled640.csv.gz)
limits. Scaling allows 3.2 times the dimension, or 1,024 and 2,048
evaluations respectively.

We used the first 400 additional cases to check the candidate,
[3001–3100](fresh.csv.gz) and [20501–20600](independent.csv.gz)
at both dimensions. The [rejected pilot](pilot.csv.gz) had a worse best cost at
89 checkpoints on 3038 despite hitting earlier and at 1,475
checkpoints on 3056 despite hitting at the same time. On 3038 the first fit failed
to confirm the early joint gain. On 3056 the fits had already
reversed before the later switch. We added both checks and retested.
Both cases now match the previous best cost at every call through
4,096. The [320D](extension320.csv.gz) and [640D](extension640.csv.gz)
extensions cover 30 cases and 122,880 comparisons, with 26,942
improvements and zero losses.

We reserved another 400 cases, [3101–3200](holdout.csv.gz) and
[20601–20700](separate.csv.gz), for validation after the change.
Both solvers reached 395 of 400 by 1,024 and 399 at the scaled limit.
The gains are concentrated in the seven investigated cases. This
test found no increase in success rate on unseen instances.

| 640D budget | Previous hits out of 3,900 | Updated hits out of 3,900 |
| ---: | ---: | ---: |
| 512 | 3 | 4 |
| 640 | 162 | 163 |
| 768 | 1,635 | 1,640 |
| 896 | 3,248 | 3,255 |
| 960 | 3,685 | 3,692 |
| 1,024 | 3,886 | 3,893 |
| 2,048 | 3,899 | 3,900 |

At 320D both versions hit 3,899 of 3,900. Across all 7,800 cases,
fixed hits increased from 7,785 to **7,792** and scaled hits from
7,798 to **7,799**. Mean calls charged to a first hit or the 1,024
cap fell from 629.314 to 629.012. No 50%, 90% or 99% hit was delayed.
At each evaluation we compared the two best costs so far. Across
11,980,800 comparisons, 12,606 improved and none worsened.

Both solvers missed the same eight additional cases by 1,024. The
[seven at 640D](extra640.csv.gz) first hit at 1,118 (3117), 1,033
(3134), 1,030 (3182), 1,033 (20509), 1,050 (20527), 1,030 (20571)
and 1,067 (20648). At [320D, 20670](extra320.csv.gz) both closed
22.24% of the gap by 1,024 and just 25.38% by 4,096. We kept these
misses out of subsequent tuning.

## Time to return

The archived timings used Rust. The [timing script](../target_time.sh)
now collects new measurements with the [Makoto solver](../coco/solver.mkt)
and `--study trough7 --previous horizon5 --current trough7`.

We timed the call with a real cost ceiling, live COCO callbacks and
a 1,024-call cap. One pass on the seven used
**4,814 calls instead of 7,168**. After warm-up we alternated which
solver ran first over [24 pairs per instance](target.csv.gz).
Learn returned faster in 143 of 168 pairs. Median elapsed time fell
on all seven. On **20445** the median fell from **740 to 390 ms**
and all 24 pairs favored the change.

The median updated/previous time ratio across pairs was **0.7012**.
It was 0.7026 with the previous solver first and 0.6996 in the reverse
order. Taking the median ratio within each case first gave 0.6803
across cases. These timings apply to stopping on the seven recoveries.
The machine was a shared Apple M2 Ultra and absolute times varied.

## Short-budget timing

We reused the short-step conversion for coordinate and joint steps.
When the magnitude is below 2⁶⁴ it converts through a single word.
At and above the boundary the original full-width conversion applies.
The rounding rule at each call site stays the same. This preserves
the full numeric range. With the same new search rules, the conversion
[reduced native replay time](policy-overhead-normal-1.csv.gz) by
0.05–1.47% across the six cells. That saving did not consistently
offset the cost of the other changes.

The archived timings used Rust. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.
For the code generation control, `--single-unit` now enables link-time
optimization of the generated C.

The benchmark checked every proposal and cost before timing.
It replayed recorded costs from instances 11–15 to isolate search
overhead and separately evaluated a shifted quadratic.
Each primary measurement uses 2,400 searches per version per
cell, timed in alternating groups of five. We ran three repetitions
in each of [two](overhead-normal-1.csv.gz) [module orders](overhead-swap-1.csv.gz).
The times below are medians in microseconds per search. The ratios
are medians of paired updated/previous times, so lower is faster.

| Dimension | Calls | Replay previous | Replay updated | Replay ratio | [Repeat](retry-overhead-normal-1.csv.gz) | Quadratic ratio |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 320 | 64 | 11.908 | 11.800 | 0.9928 | 0.9936 | 0.9979 |
| 320 | 128 | 26.333 | 26.517 | 1.0047 | 1.0039 | 0.9991 |
| 320 | 256 | 54.283 | 54.550 | 1.0051 | 1.0022 | 1.0011 |
| 640 | 64 | 17.825 | 17.808 | 0.9995 | 1.0025 | 0.9986 |
| 640 | 128 | 43.804 | 44.383 | 1.0044 | 1.0059 | 1.0003 |
| 640 | 256 | 95.650 | 96.596 | 1.0093 | 1.0179 | 0.9992 |

At 320D and 64 calls the improvement held on repeat. At **640D and
256 calls** replay slowed by **0.93%** and **1.79%**. This is the
clearest remaining timing regression. The ratio was 1.0009 with
[one code generation unit](single-normal-1.csv.gz), 1.0054 for
[adjacent sizes](vary-normal-1.csv.gz) and 0.9971, 0.9675 and
0.9750 for [five](cold-normal-1.csv.gz), [ten](pressure-normal-1.csv.gz)
and [twenty](overflow-normal-1.csv.gz) sizes spaced six axes apart.
Against [the version before the previous study](prior-overhead-normal-1.csv.gz)
the same fixed-size ratio was 1.0004. We also tried selecting four
packed offsets together. A faster isolated loop failed to carry over
to the full harness, so we kept the original eight.

### Live Weierstrass runs

The main runs used 50 cases per dimension from 3001–3050, with 16
pairs each. The single-worker runs used 20 per dimension from
3051–3070 and eight pairs each. Both include objective and callback
costs. For each case we divided the median updated time by the median
previous time. The table gives the median across both dimensions and
a 95% sign interval across cases. The last column takes the median of
individual paired ratios.

| Budget and sample | Pairs | Median ratio | 95% interval | Adjacent pairs |
| --- | ---: | ---: | ---: | ---: |
| [64](live64.csv.gz) | 1,600 | 0.9299 | 0.7772–1.0055 | 0.9980 |
| [64, one worker](serial64.csv.gz) | 320 | 0.9928 | 0.7452–1.0000 | 0.9983 |
| [128](short.csv.gz) | 1,600 | 1.0102 | 0.8802–1.1845 | 1.0004 |
| [128, one worker](serial128.csv.gz) | 320 | 0.9338 | 0.7580–1.0617 | 0.9955 |
| [256](live256.csv.gz) | 1,600 | 0.9764 | 0.9062–1.0557 | 0.9933 |
| [256, one worker](serial256.csv.gz) | 320 | 1.0534 | 0.9740–1.1012 | 1.0194 |

All six pooled intervals include parity. The 256-call result changed
direction on repeat. [Sphere at 64 calls](sphere64.csv.gz) had a
median ratio of 1.0000 across 100 cases. We cannot establish a
general short-budget speedup from these measurements.

## Other functions

The [fixed](fixed.csv.gz) and [scaled](scaled.csv.gz) suites each
cover all 24 functions at six dimensions from 20 to 640 on instances
11–15. Both versions hit 670 of 720 fixed and 623 of 720 scaled.
Median paired times to first hit or cap had ratios of 0.9983
and 0.9988. Both intervals included parity. The best costs matched
at every evaluation in those suites, in 80 additional
[Griewank–Rosenbrock and Lunacek](family.csv.gz) cases and in
[230 other 640D cases](other.csv.gz). This comparison uses previous
Makoto builds. We did not retime third-party optimizers.

## Reproduce

### Path replay

From `examples/learn-minimize/scaling`, follow the
[Makoto setup](../studies/README.md#historical-path-replay) and select
`horizon5` as the previous policy. To reuse measured cost vectors,
add `--cache DIR` to the path command.

```sh
work=$(mktemp -d)
./reconsider_paths.sh --study trough7 --previous horizon5 --out "$work/paths.csv"
gzip -dc trough7/paths.csv.gz | cmp - "$work/paths.csv"
```

### Archive checks and legacy experiments

From `examples/learn-minimize/scaling`, the first command checks the
[archive](../study.sh) using Kamotsu, gzip and shell utilities. The
remaining commands use Python 3.12, [pinned dependencies](../requirements.txt)
and Rust 1.95.0. The replay checks the incumbent at every call on
the seven changes and reconstructs the first changed batch, including
its origin, step radius and balanced signs. The separate integer
control matched all 869,120 proposals.

```sh
./study.sh trough7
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
patch -d "$src" -F0 -p1 < ridge6/previous.patch
patch -d "$src" -F0 -p1 < bend8/previous.patch
cp -R "$src" "$old"
patch -d "$old" -F0 -p1 < trough7/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R trough7 horizon5 range14 reconsider crossing "$runner/"
"$runner/study.sh" trough7 --replay "$old"
"$runner/overhead.sh" --previous horizon5 --check-inputs
```

Run `bash trough7/reproduce.sh` to regenerate all 64 CSVs. The
[script](reproduce.sh) restores [this version](../bend8/previous.patch),
the [previous solver](previous.patch) and the [rejected pilot](pilot.patch)
in temporary storage. The Makoto benchmark selects `range14` as the
earlier reference and `trough7-policy` for the historical
[conversion control](policy.patch). The script regenerates
the 7,000 reference cost histories from COCO. The archived runs
reused validated histories and ran independent workloads concurrently.
Host load and build layout affect timings.

| Source | SHA-256 |
| --- | --- |
| Both versions of `minimize.rs` | `ef3b278dbd6080f34ff462ad791c7fb4e774c424abe0874934eb2085360ca21e` |
| Previous `minimize/block.rs` | `8194c196fb5351d13d5af13928ab00b5f6cde71125207cf248cd8261849cdcd5` |
| Updated `minimize/block.rs` | `9163067df5f771de557128200faec5cec63b9a10d446d5c951e783589584acfb` |
