# Six 640D Weierstrass recoveries

All [six previous misses](../bend8/README.md#regression-checks)
reached the 50% target in **536–877 calls**. With a 1,024-call
ceiling the six searches used 4,029 evaluations instead of 6,144
and [median paired time to return](#time-to-return) fell **33.2%**.
Instance **20776** previously missed through 4,096 calls.

These six informed the changes. On [400 fresh cases](#regression-checks)
both solvers hit 393 targets by 1,024 calls and all 400 by the
dimension-scaled limit. [Fixed-budget timings](#short-budget-timing)
depend on the build and the host load. This comparison uses the
previous Makoto solver. It does not retime third-party optimizers.

## Why 20776 stalled

![Share of the initial gap closed on 640D instance 20776](closure.svg)

The better corner cost 31.327, well below the midpoint cost of 46.989.
The largest absolute response to one of the first eight axis probes,
P, was 1.520. A joint step on call 12 lowered the cost to 29.020,
a gain of 1.52P. Calls 14–64 spanned only 2.86P, below the 4P
threshold for switching to joint probes across the box. The best
cost reached 27.052 on call 52 and 25.988 on call 98. There was no
further record through call 256. The previous solver continued
searching small groups of axes through call 4,096.

The useful clue was a pair of **large setbacks while the best
cost was still improving**. Calls 108 and 126 cost 37.836 and
41.001, both more than 4P above the corner. The new check at
call 128 looks for a better corner than midpoint, an initial
joint gain above P and at most 8P, a narrow first window, a
new low in the next window and at least two such setbacks.
It retains the existing dimension and response checks. Using a
single outlier would also interrupt 2045 and 2205. Both are
included in the extended comparison.

The next batch uses balanced signs around the point halfway
from the midpoint to the measured winner. Inputs first differ
at **129**, the best cost first improves over the previous
search at **188**, and the target is reached at **536**.
Only the benchmark needs the known optimum to score progress
and set the stopping threshold.

| Calls | Previous gap closed | Updated gap closed |
| ---: | ---: | ---: |
| 128 | 23.19% | 23.19% |
| 256 | 23.19% | 31.18% |
| 512 | 26.65% | 48.10% |
| 1,024 | 29.54% | 60.24% |
| 2,048 | 31.38% | 72.19% |
| 4,096 | 32.72% | 78.10% |

## What changed on the other five

The [search rules](../../../../toolchain/learn/early.mkt)
use observations already in the log. Each switch keeps the batch
count for step decay. No extra objective calls are needed to decide.

* **20799** lost to the midpoint and both corners on both joint
  trials. The first fitted center beat all 16 probes but still lost
  to the midpoint. The search returns to the recent winner at call 51.
* **3297** skipped measuring its first fit. The number of probes
  beating the midpoint rose from two to five, but the best probe’s
  gain fell from 2.78 to 2.42. The next fit recovered only part of
  this loss. The search returns to the point that gained 10.68 at
  call 56.
* **20763** beat the local winner on the second fit, then lost
  ground on both the third fit and the best probe. The partial
  fit at 128 still led when the fourth full fit beat the second.
  The search starts the next batch halfway between the partial
  and full fits.
* **3202 and 3237** both set a record shortly before the delayed
  switch at 384. Two improving fits retained only 7.71% and 4.15%
  of the local winner’s gain, respectively, by call 418. With
  at most eight first probes beating the midpoint, the search
  moves halfway from the midpoint to that winner.

| Instance | First changed input | First lower best cost | First hit, previous → updated | Gap closed at 1,024, previous → updated |
| ---: | ---: | ---: | ---: | ---: |
| 3202 | 419 | 588 | 1,081 → 826 | 46.16% → 54.00% |
| 3237 | 419 | 605 | 1,234 → 877 | 47.39% → 54.00% |
| 3297 | 98 | 105 | 1,033 → 557 | 49.57% → 64.64% |
| 20763 | 133 | 149 | 1,084 → 659 | 49.81% → 58.33% |
| 20776 | 129 | 188 | Miss at 4,096 → 536 | 29.54% → 60.24% |
| 20799 | 82 | 98 | 1,101 → 574 | 48.67% → 61.33% |

Across the [six fixed runs](replay640.csv.gz), mean progress rose
from 45.19% to 58.76%. The best cost improved at 4,417 of 6,144
prefixes and never worsened. The [scaled runs](scaled640.csv.gz)
also check first hits after 1,024.

## Regression checks

We replayed the recorded costs of [8,200 earlier cases](paths.csv.gz)
and compared the proposed inputs at every call until a difference
or the scaled limit. All 8,194 previous successes kept exactly the
same inputs throughout. We reused costs only on unchanged paths,
measured both versions live on all six changed paths and verified
the previous results against the archive.

We ran both versions to 4,096 calls on [four 320D](extension320.csv.gz)
and [44 640D](extension640.csv.gz) cases. These include the six
recoveries, 40 previous checks and the two additional controls.
Of 196,608 best costs, 22,849 improved and none worsened.

The new [3301–3400](fresh.csv.gz) and [20801–20900](independent.csv.gz)
cases at both dimensions were kept out of tuning. Both solvers
produced the same best cost at every call. The seven [new misses](extra640.csv.gz)
by 1,024 were all at 640D. The first hits on both versions were
1,030 (3302), 1,118 (3313), 1,421 (3357), 1,098 (3365), 1,050
(20823), 1,098 (20835) and 1,217 (20850). Their best costs matched
through 4,096. The fresh cases provide no evidence of a higher
success rate on unseen instances.

| 640D budget | Previous hits out of 4,300 | Updated hits out of 4,300 |
| ---: | ---: | ---: |
| 256 | 0 | 0 |
| 512 | 4 | 4 |
| 576 | 41 | 44 |
| 640 | 178 | 181 |
| 768 | 1,803 | 1,807 |
| 896 | 3,582 | 3,588 |
| 1,024 | 4,287 | 4,293 |
| 2,048 | 4,299 | 4,300 |

Across both dimensions, 1,024-call hits rose from **8,587 to
8,593 of 8,600**. With 1,024 calls at 320D and 2,048 at 640D,
hits rose from 8,599 to **8,600**. No previous 50%, 90% or 99%
hit was delayed. Of 13,209,600 best costs, 10,561 improved and
none worsened.

The [fixed](fixed.csv.gz) and [scaled](scaled.csv.gz) suites span
24 functions at six dimensions from 20 to 640. Hits stayed at
670/720 and 623/720 respectively. Both versions hit 77/80
additional [Griewank–Rosenbrock and Lunacek cases](family.csv.gz)
and 209/230 [other 640D cases](other.csv.gz). All 1,815,040 best
costs and the recorded target counts matched in these four runs.

## Time to return

The archived timings used Rust. The [timing script](../target_time.sh)
now collects new measurements with the [Makoto solver](../coco/solver.mkt)
and `--study ridge6 --previous bend8 --current ridge6`.

We used live COCO costs. Each version stopped as soon as it closed
half the gap from midpoint cost to optimum or exhausted its budget. Each case
had a warm-up and 12 alternating pairs per cap, increased to 24
at 1,024. The previous solver missed all six at each cap. The
calls column gives totals for one pass over the six cases.

| Cap | Updated hits | Calls, previous → updated | Fewer calls | Median paired time saved | Faster pairs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| [640](target640.csv.gz) | 3/6 | 3,840 → 3,587 | 6.6% | 6.1% | 39/72 |
| [768](target768.csv.gz) | 4/6 | 4,608 → 3,862 | 16.2% | 21.9% | 52/72 |
| [896](target896.csv.gz) | 6/6 | 5,376 → 4,029 | 25.1% | 31.9% | 57/72 |
| [1,024](target.csv.gz) | 6/6 | 6,144 → 4,029 | 34.4% | 33.2% | 131/144 |

The 640-call result was sensitive to order. The median updated/previous
time ratio was 1.0454 when the previous solver ran first and 0.8615
in reverse. At 768, 896 and 1,024 both orders favored the update.
At 1,024 the two ratios were 0.6239 and 0.7157. Taking a median of
the paired ratios per case first gave 0.6508 across the six. The
host was heavily shared. Compare within each pair, since host load
changed between runs at different caps.

| Instance at 1,024 | Previous median, ms | Updated median, ms | Faster pairs of 24 |
| ---: | ---: | ---: | ---: |
| 3202 | 1,565 | 1,269 | 18 |
| 3237 | 1,388 | 1,311 | 18 |
| 3297 | 1,645 | 928 | 24 |
| 20763 | 1,647 | 1,088 | 24 |
| 20776 | 1,315 | 742 | 24 |
| 20799 | 1,832 | 1,065 | 23 |

## Short-budget timing

The optimizer now leaves the initial axis buffer empty on uniform
boxes with at least eight movable axes. A cached permutation fills
it directly. A cache miss, earlier generator draw or oversized box
still starts the shuffle in the original order. When fitted steps
fit in signed words and the common span M is at most 2⁶² − 1,
each signed step is clipped once per column to [−M, M]. The sum
with a coordinate fits in a signed word and clips to the same
endpoint. Larger spans retain the previous arithmetic. The
[integer checks](../check_inputs.mkt) matched **869,120 proposals**
including mixed, fixed and full-width axes.

The archived timings used Rust. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.
For the code generation control, `--single-unit` now enables link-time
optimization of the generated C.

The benchmark checked the inputs and costs, then measured replay
of Weierstrass costs from instances 11–15 and a live shifted
quadratic. Each repetition alternated groups of five searches,
with 2,400 searches per version per cell.
We ran three repetitions in each of [two](overhead-normal-1.csv.gz)
[module orders](overhead-swap-1.csv.gz) and two more per order on
repeat. Times are medians per search in microseconds. Ratios are
medians of paired updated/previous times, so they can differ from
the ratio of the two medians. Lower is faster.

| Dimension | Calls | Replay previous | Replay updated | Replay ratio | [Repeat](retry-overhead-normal-1.csv.gz) | Quadratic ratio |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 320 | 64 | 11.642 | 11.633 | 1.0014 | 1.0015 | 0.9961 |
| 320 | 128 | 25.771 | 25.763 | 0.9961 | 1.0010 | 0.9960 |
| 320 | 256 | 53.675 | 53.629 | 0.9976 | 0.9969 | 0.9941 |
| 640 | 64 | 18.008 | 17.975 | 0.9990 | 0.9966 | 0.9990 |
| 640 | 128 | 44.192 | 44.042 | 0.9961 | 0.9984 | 0.9993 |
| 640 | 256 | 98.175 | 97.858 | 0.9876 | 0.9882 | 0.9988 |

At 640D the pooled 256-call replay was 1.24% faster and 1.18%
faster on repeat. **This did not hold across builds.** The two
module orders gave 1.0373 and 0.9610, then 1.0424 and 0.9650.
With [one code generation unit](single-normal-1.csv.gz) the ratio
was 0.9975. At 320D and 64 calls the primary and repeat ratios
showed a small slowdown of 0.14% and 0.15%.

[Three separately compiled libraries](isolated.csv.gz) took
93.292, 92.642 and 98.542 µs per search at the median for the older
reference, the previous solver and this update, respectively.
Each library ran 7,200 searches at 640D and 256 calls, cycling
through all six execution orders. The paired ratio of 1.0464
showed a 4.64% slowdown. To check sensitivity, we rebuilt the three
libraries once and [loaded those binaries](../ridge6_layout.sh)
in every order in fresh processes. All six execution orders
were still timed in every process.

| Load order | Updated / previous |
| --- | ---: |
| [Older, previous, updated](load-1.csv.gz) | 0.9835 |
| [Older, updated, previous](load-2.csv.gz) | 0.9960 |
| [Previous, older, updated](load-3.csv.gz) | 1.0353 |
| [Previous, updated, older](load-4.csv.gz) | 1.0011 |
| [Updated, older, previous](load-5.csv.gz) | 0.9887 |
| [Updated, previous, older](load-6.csv.gz) | 1.0382 |
| All 8,640 paired groups | 1.0065 |

Additional 640D, 256-call replays with [varying](vary-normal-1.csv.gz),
[colliding](cold-normal-1.csv.gz) and [two](pressure-normal-1.csv.gz)
[larger](overflow-normal-1.csv.gz) dimension sets gave ratios of
1.0027, 0.9962, 1.0267 and 1.0039. With the new search rules
alone[^source-ridge6-policy] as baseline, the ratio was 0.9979. An earlier
version with just the axis change and those rules[^source-ridge6-axes]
took 1.64% longer than the previous solver. Against the older
[horizon5 reference](../horizon5/README.md) the final ratio was
0.9892. These small effects are sensitive to compilation and order.

The live fixed-budget runs include Weierstrass evaluation. We took
16 alternating pairs at 64 calls and 12 at 128 and 256, on 50
instances per dimension. A [second set](repeat256.csv.gz) added 50
different 640D cases at 256 calls. The case ratio compares the
two median times within each instance. The interval estimates the
median across instances with a sign test. Every interval includes
parity, and the raw timings are noisy.

| Dimension | Calls | Median case ratio | 95% interval | Median adjacent pair ratio |
| ---: | ---: | ---: | ---: | ---: |
| 320 | [64](live64.csv.gz) | 1.0315 | 0.9881–1.6681 | 1.0005 |
| 320 | [128](short.csv.gz) | 1.2574 | 0.9732–1.6019 | 1.0011 |
| 320 | [256](live256.csv.gz) | 0.9549 | 0.8439–1.0041 | 0.9635 |
| 640 | 64 | 1.0639 | 0.9856–1.3854 | 1.0105 |
| 640 | 128 | 1.0412 | 0.9163–1.3008 | 1.0524 |
| 640 | 256 | 1.0123 | 0.9777–1.0519 | 1.0389 |

The [live 64-call sphere control](sphere64.csv.gz) yielded case
ratios of 1.0000 and 0.9983. All live fixed-budget runs above
matched on best cost throughout. The clearest time saving comes
from reaching the target earlier on the six recovered cases.

## Reproduce

### Path replay and isolated timings

From `examples/learn-minimize/scaling`, follow the
[Makoto setup](../studies/README.md#historical-path-replay) and select
`bend8` as the previous policy. To reuse measured cost vectors,
add `--cache DIR` to the path command. The [timing commands](../studies/README.md#isolated-timings)
use live COCO costs.

```sh
work=$(mktemp -d)
./reconsider_paths.sh --study ridge6 --previous bend8 --out "$work/paths.csv"
gzip -dc ridge6/paths.csv.gz | cmp - "$work/paths.csv"
./bend8_isolate.sh --prior horizon5 --previous bend8 --out "$work/isolated.csv"
./ridge6_layout.sh --prior horizon5 --previous bend8 --out "$work"
```

### Archive checks and live experiments

Run from `examples/learn-minimize/scaling` with the
[study tools](../studies/README.md) and a
[self-hosted seed](../../../../toolchain/README.md#start-without-rust).
The first command checks the archive. Live replay uses the
[pinned packages](../requirements.txt) and the named Makoto policies
`bend8` and `ridge6`.

```sh
./study.sh ridge6
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
. "$work/venv/bin/activate"
unset PYTHONPATH
python -m pip install -r requirements.txt
./test_scaling.sh --live
./study.sh ridge6 --replay bend8
./overhead.sh --previous bend8 --check-inputs
```

Live replay checks the first changed input on the six changed paths,
the center, the radius and the balance of the next 16 probes. It also
checks every best cost and first hit against the live runs.

To regenerate all 74 CSVs, run [`bash ridge6/reproduce.sh`](reproduce.sh)
in that environment. It compares `ridge6` with `bend8`.
The Makoto benchmark selects `horizon5` as the older reference
and `ridge6-policy` and `ridge6-axes` for the diagnostic runs.
The script regenerates the 8,200 reference histories with COCO.
The archived runs used validated cost histories
and ran independent workloads concurrently, including two groups of
three cases for time to target at 1,024 calls. The three shorter
return-time caps ran concurrently. They used Python 3.12.16 and Rust
1.95.0 on a shared Apple M2 Ultra. Absolute timings vary with host
load, execution order and how the code is compiled.

The reverse patch[^source-ridge6-previous] and hashes below identify the
original Rust sources. Makoto reruns produce new timings.

| Archived Rust source | SHA-256 |
| --- | --- |
| Previous `minimize.rs` | `ef3b278dbd6080f34ff462ad791c7fb4e774c424abe0874934eb2085360ca21e` |
| Updated `minimize.rs` | `2c512168253487a3ceae30206e1c301daced076b1cc218ab27765de7cf4c5247` |
| Previous `minimize/block.rs` | `1f5e1aac2b13a8d1abc52c28171324e4b977dfe2796719e1ca0bd8f1aeae3a15` |
| Updated `minimize/block.rs` | `f988c91bc39705ada0d3b723c0f812b6c3456d07e781891d739d7f90c588622c` |

[^source-ridge6-policy]: `git show 955093ddf:examples/learn-minimize/scaling/ridge6/policy.patch`

[^source-ridge6-axes]: `git show 955093ddf:examples/learn-minimize/scaling/ridge6/axes.patch`

[^source-ridge6-previous]: `git show 955093ddf:examples/learn-minimize/scaling/ridge6/previous.patch`
