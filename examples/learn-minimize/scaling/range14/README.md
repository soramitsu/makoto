# Fourteen 640D Weierstrass recoveries and the 256-call slowdown

Learn reached **all 14 previous misses in 608–931 calls**. With a
1,024-call limit, stopping on success used 20.6% fewer evaluations on
those cases. Median paired time to return fell 18.0%. At 256 calls
the optimizer alone was 3.4% faster than the previous version and
1.3% faster than the version from before the slowdown. The full
Weierstrass timing showed no clear change at 256 calls.

We developed the rules on the earlier 6,200 cases. On **400 new cases**
both versions reached 395 targets by 1,024 calls and 400 at the scaled
limit. The new rules have yet to show an advantage on unseen instances.

![First hit on all 14 cases, grouped by when joint probes began](targets.svg)

A hit closes half the gap from the initial box midpoint cost to the
known optimum. The optimizer sees measured costs. The benchmark uses
the optimum for scoring and for setting the ceiling in the separate
stopping experiment. We tested COCO BBOB large-scale function 16 on
the same 48-bit grid as the [previous study](../reconsider/README.md).

## Why the searches ran late

All 14 missed by 6–145 calls. At 1,024 evaluations they had closed
47.39–49.97% of the gap. Their [longer runs](extension640.csv.gz)
showed continuing progress. The useful change was to respond earlier
to what the first joint probes and the preceding sweep had measured.
The [optimizer](../../../../crates/makoto-learn/src/minimize/block.rs)
uses no problem identifiers or target information for these choices.

**Seven started joint probes after 64 calls.** A batch normally tests
16 directions, then measures a center fitted from their costs. A few
probes could beat the midpoint without supporting a good fitted center.
Others improved several times before their centers stalled. The new
review compares these two sources of progress separately, counting
how many probes beat the midpoint and tracking the local winner.

* On 2761 and 20144 the first batch lost throughout. The second found
  a record with few useful probes. Learn keeps a record center or moves
  halfway back toward the best measurement when the fit lost to its
  probes. Both searches first changed on call 99.
* On 20167 and 20248 the fourth fit lost to both its preview and the
  preceding fit. The sixth fit improved enough to try more evenly
  distributed directions. One search had skipped its second center,
  so the first changed inputs came at 167 and 166.
* On 20220, 20256 and 20266 the first three batches had progressively
  better probe minima. A confirmed fourth fit, three stalled batches
  at the twelfth review, or a late record after a sparse start led to
  a switch at 133, 269 or 337 respectively.

**Two started after 256 calls.** Instance 20177 set 6, 6, 9 and 5
records in consecutive 64-call windows, yet their total gain was small
relative to the first block's variation. Keeping the signs for a
32-batch cycle instead of 16 first changed call 529. On 20187, only
one record in window two preceded two productive windows. A smaller
radius and step worked from call 257. In a control with offsets 0–15
the smaller radius rounded to zero by the second batch at eight sizes.
The solver now keeps the wider schedule when that would happen on
every axis. All 869,120 [integer control proposals](../check_inputs.mkt)
then matched, including mixed spans and full-width endpoints.

**Five started after 384 calls.** Both 20088 and 20239 had two
consecutive windows without a record. Both 2723 and 20287 later set more
records for less total gain. These four benefited from starting halfway
from the midpoint to the best input. On 20287 only the fitted step
changed initially, so the first 16 probes still agreed. On 20147 a
stall, recovery and falling record count favored the best input itself.
The [decision rules](../../../../docs/learn-minimize.md) use the
existing log and spend no additional evaluations.

| Instance | First changed input | First lower best cost | Calls to hit, before → after | Gap closed at 1,024, before → after |
| ---: | ---: | ---: | ---: | ---: |
| 2723 | 385 | 554 | 1,047 → 843 | 48.64% → 55.85% |
| 2761 | 99 | 102 | 1,033 → 727 | 49.44% → 57.87% |
| 20088 | 385 | 499 | 1,047 → 911 | 49.60% → 52.47% |
| 20144 | 99 | 101 | 1,084 → 659 | 48.85% → 57.24% |
| 20147 | 385 | 475 | 1,030 → 843 | 49.73% → 54.67% |
| 20167 | 167 | 183 | 1,033 → 931 | 49.62% → 53.43% |
| 20177 | 529 | 545 | 1,049 → 817 | 49.97% → 54.49% |
| 20187 | 257 | 494 | 1,038 → 834 | 49.62% → 55.12% |
| 20220 | 133 | 155 | 1,033 → 608 | 49.77% → 62.85% |
| 20239 | 385 | 520 | 1,081 → 911 | 49.34% → 53.52% |
| 20248 | 166 | 182 | 1,050 → 743 | 49.48% → 58.12% |
| 20256 | 269 | 285 | 1,169 → 778 | 47.39% → 55.61% |
| 20266 | 337 | 353 | 1,033 → 897 | 49.42% → 54.72% |
| 20287 | 401 | 571 | 1,064 → 877 | 48.95% → 54.00% |

Mean gap closed across the 14 rose from 49.27% to 55.71% at 1,024
and from 74.92% to 77.30% at 4,096. Every one finished ahead at
4,096. Across the 14 and [six earlier recoveries](../reconsider/README.md),
52,339 best costs improved at individual calls and none worsened in
81,920 comparisons at [320D](extension320.csv.gz) and
[640D](extension640.csv.gz).

## Coverage and remaining misses

The earlier sample covers instances 1–2800 and 20001–20300 at both
dimensions. We [compared the inputs](paths.csv.gz) proposed by the
two solvers against the earlier measured cost histories. Each cost
history was checked against the earlier checkpoints, first hits and
final cost. The [comparison](../reconsider/path.mkt) stops at the first
different input. All 6,186 earlier successes matched throughout. We ran
the 14 changed paths live in pairs at [1,024](replay640.csv.gz) and
[2,048](scaled640.csv.gz) calls.

The held-out pairs cover [2801–2900](fresh.csv.gz) and
[20301–20400](independent.csv.gz) at 320D and 640D. Neither sample
had any change in best cost at any call. At 320D all 3,300 instances
reached the target within 1,024 calls. The table shows the **640D**
results across 3,300 instances.

| Calls | Previous hits | Updated hits |
| ---: | ---: | ---: |
| 512 | 3 | 3 |
| 640 | 131 | 132 |
| 768 | 1,376 | 1,380 |
| 896 | 2,758 | 2,768 |
| 960 | 3,116 | 3,130 |
| 1,024 | 3,281 | 3,295 |
| 2,048 | 3,300 | 3,300 |

The five remaining fixed-budget misses were shared. Instances **2806,
2807, 2869, 20328 and 20363** first hit at 1,033, 1,033, 1,098, 1,106
and 1,030 calls respectively. We left these cases out of tuning.

Across both dimensions, 23,667 best costs improved and zero worsened
over **10,137,600** evaluations through 3.2 times the dimension.
No previous 50%, 90% or 99% hit was lost or delayed. With a fixed
1,024-call limit, mean evaluations charged to the first target over
all 6,600 cases fell from 629.659 to 629.211. The large savings are
concentrated in the 14 cases.

## Time to return

The archived timings used Rust. The [timing script](../target_time.sh)
now collects new measurements with the [Makoto solver](../coco/solver.mkt)
and `--study range14 --previous reconsider --current range14`.

We set the cost ceiling and timed the call through its return,
including live COCO evaluations and the callback.
Each case had a warm-up and [16 measured pairs](target.csv.gz) with
alternating order. Misses paid the full 1,024 calls.

* The 14 cases used **11,379 evaluations instead of 14,336** for one pass.
  With more budget the earlier search first hit at a mean of 1,056.5
  calls, compared with 812.8 after the change.
* The update finished first in 184 of 224 pairs. The median updated
  time divided by previous time was **0.8204**, or 18.0% less time.
  It was 0.8133 when the previous solver ran first and 0.8355 when the
  update ran first.
* Taking each case's median paired ratio first gave 0.8340 across the
  14 cases. Each case's median time fell. This is a targeted retest of
  known misses.

## The 256-call slowdown

The [previous study](../reconsider/README.md#short-budget-wall-time)
saw a 4.76% slowdown at 640D and 256 calls on recorded Weierstrass
costs. We rebuilt both reference versions alongside this update.
The table gives median paired ratios, with smaller values faster.
Absolute times are medians per search in microseconds. Each row
uses its own paired comparison.

| 640D replay at 256 calls | Reference µs | Updated µs | Paired ratio |
| --- | ---: | ---: | ---: |
| [Previous version](overhead-normal-1.csv.gz) | 96.79 | 93.87 | **0.9663** |
| [Version before the slowdown](prior-overhead-normal-1.csv.gz) | 93.89 | 92.13 | **0.9875** |
| [Repeat against previous](retry-overhead-normal-1.csv.gz) | 99.48 | 97.70 | 0.9760 |
| [One code generation unit](codegen-overhead-normal-1.csv.gz) | 98.14 | 95.17 | 0.9661 |

**Why it sped up.** The uniform 48-bit probe path again appends
coordinates from one flattened iterator. Fitted centers also use a
cheaper weighted sum to check for duplicates. At most 2,048 equal
spans below 2⁴⁸ give weights below 2¹². A group of 16 products
therefore fits in 64 bits, and the solver adds group sums in 128
bits. The general key still handles other boxes. The duplicate check
still compares complete inputs.

We also kept the new search decisions fixed while undoing each
implementation change in isolation. Restoring [group copies](copy.patch)
gave an updated/reference ratio of 0.9720. Restoring the
[general key](no-groups.patch) gave 0.9896. Restoring both gave
[0.9617](policy-only-overhead-normal-1.csv.gz). Both changes helped
in both module orders.

The archived timings used Rust. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.
For the code generation control, `--single-unit` now enables link-time
optimization of the generated C.

The benchmark checked the complete input and cost sequences before
timing. It replayed five measured cost streams per dimension from
instances 11–15 or evaluated a shifted quadratic. We alternated
versions after each pass through the sizes and
reversed which Rust module contained each version. Each file covers
2,400 searches per version per cell. The primary fixed comparisons
use three files per module order, the rest two. Both module orders
favored the update for 640D replay at 256 calls against each baseline.

| Dimension | Replay 64 | Replay 128 | Replay 256 | Quadratic 64 | Quadratic 128 | Quadratic 256 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 320 | 1.0103 | 0.9867 | 0.9804 | 1.0031 | 1.0020 | 1.0017 |
| 640 | 0.9924 | 0.9817 | **0.9663** | 1.0012 | 1.0008 | 1.0017 |

The 256-call replay also improved for all four varying-size series
starting at 640D. The ratios were [0.9708](vary-normal-1.csv.gz)
for five adjacent sizes and [0.9554](cold-normal-1.csv.gz),
[0.9761](pressure-normal-1.csv.gz) and [0.9417](overflow-normal-1.csv.gz)
for five, ten and twenty sizes spaced six axes apart.

Some shorter controls slowed. Fixed 320D replay at 64 calls took
1.03% longer, and fixed quadratic times rose 0.08–0.31%. At 640D
and 256 calls the quadratic went from 0.17% slower to 0.12% faster
with one code generation unit. Small differences depend on layout.

### Live objective times

These trials measure the full search at a fixed call count. For each
case we divide the median updated time by the median previous time.
The interval is a 95% sign interval for the median across cases.
The last column instead takes the median ratio over adjacent pairs.
The timings include callback and objective costs on a shared Apple
M2 Ultra. Scheduling varied substantially during these runs.

| Workload | Cases | Pairs | Median ratio | 95% interval | Adjacent pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| 640D Weierstrass, 256 calls, [new sample](live256.csv.gz) and [earlier sample](repeat256.csv.gz) | 100 | 2,400 | **0.9914** | 0.9682–1.0148 | 0.9982 |
| Same cases vs. the version before the slowdown, [new](prior-live256.csv.gz) and [earlier](prior-repeat256.csv.gz) | 100 | 2,400 | 0.9941 | 0.9401–1.0252 | 0.9875 |
| 320D and 640D Weierstrass, 128 calls, [first](short.csv.gz) and [repeat](short-repeat.csv.gz) | 100 | 2,400 | 1.0835 | 0.9577–1.2063 | 1.0009 |
| 320D and 640D [Sphere](sphere.csv.gz), 128 calls | 100 | 1,200 | 0.9991 | 0.9983–1.0009 | 1.0000 |

The 256-call samples cover instances 2801–2850 and 2701–2750.
All intervals include parity. The 128-call Weierstrass case medians
looked worse, particularly at 320D, while adjacent pairs were close
to even. The evidence supports a reduction in optimizer overhead and
does not resolve small end-to-end differences on these short runs.

## Other functions

We reran Makoto against its previous version. The [fixed](fixed.csv.gz)
and [scaled](scaled.csv.gz) suites cover 24 functions, six dimensions
from 20 to 640 and five instances. All 720 cases per suite matched
the previous objective results, including 670 fixed and 623 scaled
hits. The [Griewank–Rosenbrock and Lunacek controls](family.csv.gz)
matched on 80 cases. The [23 other functions](other.csv.gz) at
640D matched on 230 additional cases. No best value changed at any
call in those controls. This experiment did not retime third-party
optimizers.

## Reproduce

### Path replay

From `examples/learn-minimize/scaling`, follow the
[Makoto setup](../studies/README.md#historical-path-replay) and select
`reconsider` as the previous policy. To reuse measured cost vectors,
add `--cache DIR` to the path command.

```sh
work=$(mktemp -d)
./reconsider_paths.sh --study range14 --previous reconsider --out "$work/paths.csv"
gzip -dc range14/paths.csv.gz | cmp - "$work/paths.csv"
```

### Archive checks and legacy experiments

Run from `examples/learn-minimize/scaling`. The [audit](../study.sh)
checks the archived results with Kamotsu, gzip and shell utilities. To replay
the fourteen changed paths and check the proposed inputs, restore both
versions of the optimizer in a temporary directory.

```sh
./study.sh range14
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
patch -d "$src" -F0 -p1 < trough7/previous.patch
patch -d "$src" -F0 -p1 < horizon5/previous.patch
cp -R "$src" "$old"
patch -d "$old" -F0 -p1 < range14/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R range14 reconsider crossing "$runner/"
"$runner/study.sh" range14 --replay "$old"
"$runner/overhead.sh" --previous reconsider --check-inputs
```

To regenerate all 67 data files, run `bash range14/reproduce.sh` from
the same directory with the environment active. The [script](reproduce.sh)
restores [this version](../horizon5/previous.patch), the
[previous version](previous.patch) and the
[earlier version](../reconsider/previous.patch) in temporary storage.
It regenerates the old histories live. We used cached measurements
checked against archived results, then ran live pairs for every
changed history and all new cases. The final replay independently
checks the first changed input, first improvement and balanced
probe offsets through a 4,096-call run. The [audit](../study.sh)
also validates all repeated objective results and timing coverage.

The recorded runs used Python 3.12.16, COCO 2.8.4 and Rust 1.95.0
with `rustc -O --edition=2021` on arm64 macOS. The recorded timing
runs reused each native executable for consecutive repeats. The
script now rebuilds the Makoto benchmark per output file, including the
`range14-copy`, `range14-no-groups` and `range14-policy-only` controls.
Absolute times vary with system load.

| Source | SHA-256 |
| --- | --- |
| Shared `minimize.rs` | `07acc3d79d0bff0ac986936365cbe21da754db9e6facb7867ea34709b4f87a11` |
| Updated `minimize/block.rs` | `7641eb282c5d48ef7742720a759fd12094c1e478a462427be98fbfc43f262cc7` |
| Previous `minimize/block.rs` | `b578ffd7c30c8b050c746abadf87f453e42b10a49526d1c73464e8ec71704aa2` |
| Before the slowdown `minimize/block.rs` | `f3de981a614d6b3063a9e34550605fc207525c89303c8b590c5b004758541f2e` |
