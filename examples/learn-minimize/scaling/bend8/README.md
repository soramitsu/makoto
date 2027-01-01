# Eight Weierstrass recoveries and 640D search time

All [eight previous misses](../trough7/README.md#regression-checks)
now close half the gap from midpoint cost to optimum in **315–894
evaluations**. With a 1,024-call ceiling the eight searches used
**5,857 calls instead of 8,192**, a reduction of **28.5%**. The
largest difference was on 320D instance 20670, where the old solver
missed even with four times that budget.

[Median paired time to return](#time-to-return) fell **30.3%**
on the eight cases. At [640D and 256 calls](#short-budget-timing)
the search itself took **3.1% less time**. Including live objective
costs left the fixed-budget timing inconclusive. Both versions hit
394 of 400 [fresh cases](#regression-checks) by 1,024 calls.

## Why 20670 stalled

![Best measured progress on 320D instance 20670 from 64 to 4,096 calls](closure.svg)

The midpoint cost was −27.509 and the best corner cost was −32.560.
The largest absolute axis response was 2.017. The first joint trial
gained 4.055 from the corner. The next 51 trials spanned only 3.74
times the axis response, just under the threshold of four for an
early switch. The best cost reached −40.670 at call 64.

At call 128 the old solver asked how many measurements had beaten
that earlier low. **Four beat it, but only the first set a record.**

| Call | Cost | New best |
| ---: | ---: | :--- |
| 83 | −41.256 | Yes |
| 89 | −41.189 | No |
| 91 | −40.804 | No |
| 127 | −40.761 | No |

The old rule allowed at most one such measurement, so the search
continued locally. It improved once at 145 and then saw no further
record until 389. The new rule recognizes a single record with
several confirming observations when the first window ended at its
low. It retains the existing checks for a strong joint gain, a narrow
first window and a large subsequent setback.

We tried starting balanced probes at the midpoint, at the winner
and halfway between them. With the selected step schedule, both
endpoints lost ground at 145 in development. The halfway start
changed the first input at **129**, pulled ahead at **134** and
reached the target at **315**. It closed 73.71% of the gap at 1,024
calls, compared with 22.24% previously. The optimizer uses the
observations and box bounds. Only the benchmark uses the known
optimum to set and score the target.

## The seven 640D cases

The [search rules](../../../../toolchain/learn/early.mkt)
reuse measured points and the existing 16-probe schedule. No extra
evaluations are reserved for deciding when to change direction.

* **3117 and 3134** began with only three and two probes below
  the midpoint, respectively. More probes beat the midpoint in each
  of the next two batches. The second batch beat the local winner,
  but its fitted center still trailed it. The third center caught up.
  On 3117 the third probes weakened and the fit beat them. Learn
  refreshes signs sooner. On 3134 the third probes continued to
  improve and still led the fit, so Learn uses a longer cycle. Both
  keep the partial fit at call 128 separate from the probe rows.
* **20509** set a local record on the last trial before joint search.
  All 16 first probes were uphill and the first fitted center retained
  less than half the earlier gain. Learn restarts halfway from the
  fitted center to the local winner.
* **20527** had just two useful probes in each of the first two
  batches. The best probe weakened while the fits improved. Learn
  keeps the record fourth center after confirming the third center
  strictly beat its probes, the partial fit improved on it and the
  full fourth fit improved again. The strict comparison protects
  [an existing test](../../../../toolchain/learn/early.mkt)
  where the third center ties its probe.
* **20648** had no probe below the midpoint in the first three
  batches, even as its second and third fitted centers set records.
  When the sixth fit lost to the fifth, Learn returned to the
  measured winner at call 149.
* **3182 and 20571** slowed before the delayed switch at 384. The
  last three windows set 4, 3, 0 and 6, 4, 0 records respectively.
  In windows four and five one gain exceeded the largest initial
  axis response and the other was less than half that response.
  Learn retains half the winning displacement. When the larger gain
  comes first, it refreshes signs after 16 batches. On 20571 this
  preserves the first 656 inputs. A looser rule also affected 1830
  and delayed its first hit from 911 to 1,047 in a pilot. The final
  rule requires the smaller gain and retains 1830 as a control.

| Dimension | Instance | First changed input | First lower best cost | First hit, previous → updated | Gap closed at 1,024, previous → updated |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 320 | 20670 | 129 | 134 | Miss at 4,096 → 315 | 22.24% → 73.71% |
| 640 | 3117 | 115 | 128 | 1,118 → 710 | 48.40% → 60.55% |
| 640 | 3134 | 115 | 116 | 1,033 → 693 | 49.95% → 57.92% |
| 640 | 3182 | 385 | 476 | 1,030 → 809 | 49.15% → 56.92% |
| 640 | 20509 | 82 | 115 | 1,033 → 761 | 49.97% → 57.85% |
| 640 | 20527 | 133 | 183 | 1,050 → 812 | 49.57% → 56.21% |
| 640 | 20571 | 657 | 690 | 1,030 → 894 | 49.95% → 54.44% |
| 640 | 20648 | 167 | 183 | 1,067 → 863 | 48.86% → 55.71% |

In the [320D](replay320.csv.gz) and [640D](replay640.csv.gz) fixed
runs, average progress rose from 46.01% to 59.17%. Across 8,192
best-cost comparisons, 6,175 improved and none worsened. The
[longer 640D runs](scaled640.csv.gz) establish the previous hit times.

## Regression checks

The eight cases above informed the rules, so their hit rate is a
development result. On the [7,800 earlier cases](paths.csv.gz),
we replayed the previous measured costs, comparing inputs at every
call up to the first difference. All **7,792 previous successes**
kept exactly the same sequence through the scaled budget. We reused
an old cost history only for an identical path. We evaluated both
versions live on every changed path and verified the previous
solver against the archive.

The [320D](extension320.csv.gz) and [640D](extension640.csv.gz)
extensions through 4,096 include these eight, 30 earlier checks
and two controls, 861 and 1830. They improved 30,751 of 163,840
best costs with no losses. On 20670 the updated search closed
84.10% by call 4,096, up from 25.38%.

We then ran [3201–3300](fresh.csv.gz) and [20701–20800](independent.csv.gz)
at both dimensions, keeping those cases out of search tuning.
**Both solvers achieved 394 of 400** by 1,024 and 399 by the scaled
limit. The eight recoveries did not translate into extra hits on
these fresh cases. Across the combined 8,200 searches, **13,343 of
12,595,200** best costs improved, none worsened and no previous 50%,
90% or 99% hit was delayed.

| Budget | Previous hits | Updated hits |
| ---: | ---: | ---: |
| 256 | 3 | 3 |
| 320 | 139 | 140 |
| 512 | 3,113 | 3,114 |
| 640 | 3,969 | 3,970 |
| 768 | 5,766 | 5,770 |
| 896 | 7,515 | 7,523 |
| 1,024 | 8,186 | 8,194 |
| 1,024 at 320D and 2,048 at 640D | 8,198 | 8,199 |

The [six new fixed-budget misses](extra640.csv.gz) were all at 640D.
Both solvers had the same best cost at every call through 4,096.
First hits were 1,033 (3297), 1,081 (3202), 1,084 (20763), 1,101
(20799) and 1,234 (3237). **20776** closed 29.54% by call 1,024
and 32.72% by 4,096.

The [fixed](fixed.csv.gz) and [scaled](scaled.csv.gz) suites cover
24 functions in six dimensions from 20 to 640, with five instances
per combination. Both versions hit 670 of 720 and 623 of 720,
respectively. The scaled suite gives smaller dimensions fewer calls.
Both versions also hit 77 of 80 additional
[Griewank–Rosenbrock and Lunacek cases](family.csv.gz) and 208 of
230 [other 640D cases](other.csv.gz). Across these four runs,
all 1,815,040 best costs and all recorded target counts matched.

## Time to return

The archived timings used Rust. The [timing script](../target_time.sh)
now collects new measurements with the [Makoto solver](../coco/solver.mkt)
and `--study bend8 --previous trough7 --current bend8`.

We used live COCO measurements, a 50% target and a 1,024-call cap.
Each case had a warm-up followed by [24 timed pairs](target.csv.gz)
with alternating order. The previous solver exhausted the cap on
all eight. Total
calls for one pass fell from 8,192 to 5,857. Median time fell on
every case.

| Instance | Previous median, ms | Updated median, ms | Faster pairs of 24 |
| ---: | ---: | ---: | ---: |
| 20670 | 756 | 243 | 23 |
| 3117 | 1,113 | 776 | 16 |
| 3134 | 1,075 | 745 | 24 |
| 3182 | 926 | 579 | 20 |
| 20509 | 1,235 | 978 | 18 |
| 20527 | 1,060 | 839 | 19 |
| 20571 | 988 | 831 | 15 |
| 20648 | 783 | 626 | 15 |

The update returned faster in **150 of 192 pairs**. The median
paired time ratio was 0.6970, a **30.3% reduction**. The ratio was
0.6762 with the previous version first and 0.7252 with the update
first. Taking the median within each case first gave 0.7439 across
the eight cases. These timings measure the benefit of stopping on
the eight recoveries.

## Short-budget timing

Previously the [640D replay at 256 calls](../trough7/README.md#short-budget-timing)
had slowed by 0.9%, then by 1.8% on repeat. We separated the cost
of generating candidate inputs from the time spent evaluating
Weierstrass.

The [probe code](../../../../toolchain/learn/projection.mkt)
uses the existing packed representation on eligible equal-span boxes.
At the original midpoint, every coordinate has the same high and
low endpoint. We compute both once. For the key that identifies an
input, the first D odd weights sum to D². The all-high key is
therefore `high × D²`. We sum the weights for each signed column
and multiply by `high − low` once per column. The existing bound on
`2 × step × D²` keeps each product within one word. The all-high key
uses two words. Outside the fast path the previous arithmetic applies.

The loop still selects eight coordinates at a time. Both closures
capture the probe row mask by value. The
[integer checks](../check_inputs.mkt) matched 869,120 proposals over
uneven dimensions, fixed coordinates, mixed widths, packing limits
and the full unsigned 128-bit range.

The archived timings used Rust. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.
For the code generation control, `--single-unit` now enables link-time
optimization of the generated C.

The benchmark verified the input and cost on every call before timing.
It replayed stored costs from Weierstrass instances 11–15, then
measured a live shifted quadratic.
Each repetition uses 2,400 searches per version per cell, alternating
the order in groups of five. The primary comparison uses three
repetitions in each of [two](overhead-normal-1.csv.gz)
[module orders](overhead-swap-1.csv.gz). The repeat uses two per order.
The times below are medians in microseconds per search. Ratios are
medians of paired updated/previous times. Lower is faster.

| Dimension | Calls | Replay previous | Replay updated | Replay ratio | [Repeat](retry-overhead-normal-1.csv.gz) | Quadratic ratio |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 320 | 64 | 11.617 | 11.558 | 0.9978 | 0.9957 | 0.9998 |
| 320 | 128 | 26.350 | 25.767 | 0.9826 | 0.9824 | 1.0000 |
| 320 | 256 | 54.058 | 53.000 | 0.9808 | 0.9793 | 1.0011 |
| 640 | 64 | 17.600 | 17.617 | 1.0009 | 0.9972 | 0.9998 |
| 640 | 128 | 43.879 | 43.329 | 0.9851 | 0.9798 | 1.0013 |
| 640 | 256 | 97.550 | 94.433 | 0.9689 | 0.9661 | 1.0010 |

At **640D and 256 calls**, paired search time fell **3.11%** and
**3.39%** on repeat. The two module orders gave ratios of 0.9610
and 0.9820 in the main run. With
[one code generation unit](single-normal-1.csv.gz) the ratio was
0.9927. The [varying](vary-normal-1.csv.gz),
[colliding](cold-normal-1.csv.gz) and
[two](pressure-normal-1.csv.gz) [larger](overflow-normal-1.csv.gz)
dimension sets ranged from 0.9749 to 0.9904. At 640D and 64 calls,
the small difference reversed on repeat. The quadratic ratios in
the main run were within 0.13% of parity.

To check the earlier slowdown independently, we timed
[three separate libraries](isolated.csv.gz) in all six orders.
Each library ran 7,200 searches at 640D and 256 calls. The version
before the slowdown, the previous solver and this update took
96.242, 99.529 and 96.350 µs per search, respectively. The previous
solver had taken 3.30% longer than the older reference in paired
timings. The update was **3.01% faster than the previous solver**
and within **0.07%** of the older reference. Against that older
version, running earlier or later gave ratios of 0.9791 and
1.0204. The [joint binary](prior-overhead-normal-1.csv.gz) gave
0.9812. The evidence supports recovery of the earlier loss. A
further advantage over that older version depends on the build.

### Which changes mattered

All these comparisons use replay at 640D and 256 calls. We recompiled
each control, so the differences include code layout effects and
cannot be added together.

| Change | Reference | Ratio |
| --- | --- | ---: |
| [Capture mask by value](move-overhead-normal-1.csv.gz)[^source-bend8-move] | Previous solver | 0.9898 |
| [New decisions and mask capture](eight-overhead-normal-1.csv.gz)[^source-bend8-eight] | Previous solver | 1.0044 |
| [Same with four coordinates per group](four-overhead-normal-1.csv.gz)[^source-bend8-four] | Previous solver | 0.9752 |
| [Four per group, one code generation unit](four-single-normal-1.csv.gz) | Previous solver, same build flags | 1.0432 |
| [Mask capture and shared midpoint endpoints](policy-overhead-normal-1.csv.gz)[^source-bend8-policy] | New decisions alone | 0.9625 |

The four-coordinate trial improved the default build but regressed
with one code generation unit. We kept groups of eight and reused
the common midpoint endpoints. A separate experiment moving the
batch review to its own function did not reliably improve timings.

### Live Weierstrass costs

These runs include the COCO objective. Each cell uses 50 cases and
12 pairs per case at [64](live64.csv.gz) and [128](short.csv.gz)
calls. At [256](live256.csv.gz), each case has 16 pairs, with
[50 more 640D cases](repeat256.csv.gz). The case ratio is the median
across cases of each case's ratio of median times. The interval
uses a two-sided sign test across cases. The last column is the
median of the individual adjacent time ratios.

| Dimension | Calls | Case ratio | 95% interval | Paired ratio |
| ---: | ---: | ---: | ---: | ---: |
| 320 | 64 | 1.0004 | 0.9852–1.0090 | 0.9995 |
| 320 | 128 | 1.0006 | 0.9057–1.3366 | 0.9995 |
| 320 | 256 | 0.9100 | 0.7545–1.2580 | 1.0001 |
| 640 | 64 | 0.9555 | 0.5587–1.5063 | 0.9980 |
| 640 | 128 | 1.0335 | 0.8749–1.2910 | 1.0016 |
| 640 | 256 | 1.0051 | 0.8988–1.0630 | 0.9985 |

**The live fixed-budget results are inconclusive.** At 640D and
256 calls the first 50 cases gave a case ratio of 1.0064 and the
next 50 gave 0.9888. All six intervals include parity. The
[64-call sphere control](sphere64.csv.gz) had a paired ratio of
1.0000 at both dimensions. We found no reliable live speedup at a
fixed call count. Earlier stopping on the recovered cases saves
objective evaluations as well as search time.

## Reproduce

### Path replay and isolated timings

From `examples/learn-minimize/scaling`, follow the
[Makoto setup](../studies/README.md#historical-path-replay) and select
`trough7` as the previous policy. To reuse measured cost vectors,
add `--cache DIR` to the path command. The [timing commands](../studies/README.md#isolated-timings)
use live COCO costs.

```sh
work=$(mktemp -d)
./reconsider_paths.sh --study bend8 --previous trough7 --out "$work/paths.csv"
gzip -dc bend8/paths.csv.gz | cmp - "$work/paths.csv"
./bend8_isolate.sh --prior horizon5 --previous trough7 --out "$work/isolated.csv"
```

### Archive checks and live experiments

Run from `examples/learn-minimize/scaling` with the
[study tools](../studies/README.md) and a
[self-hosted seed](../../../../toolchain/README.md#start-without-rust).
The first command checks the archive. Live replay uses the
[pinned packages](../requirements.txt) and the named Makoto policies
`trough7` and `bend8`.

```sh
./study.sh bend8
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
. "$work/venv/bin/activate"
unset PYTHONPATH
python -m pip install -r requirements.txt
./test_scaling.sh --live
./study.sh bend8 --replay trough7
./overhead.sh --previous trough7 --check-inputs
```

Live replay checks the first changed input on the eight changed paths,
the center, the radius and the balance of the next 16 probes. It also
checks every best cost and first hit against the live runs.

To regenerate all 80 CSVs, run [`bash bend8/reproduce.sh`](reproduce.sh)
in that environment. It compares `bend8` with `trough7`.
The Makoto benchmark selects `horizon5` as the older reference and
`bend8-policy`, `bend8-eight`, `bend8-four` and `bend8-move` for the
diagnostic runs. The script regenerates all 7,800 reference histories
with COCO. The archived runs used validated cost histories
and ran independent workloads concurrently, including two groups of
four cases for time to target. They used Python 3.12.16 and Rust
1.95.0 on a shared Apple M2 Ultra. Absolute timings vary with host
load, execution order and how the code is compiled.

The reverse patch[^source-bend8-previous] and hashes below identify the
original Rust sources. Makoto reruns produce new timings.

| Archived Rust source | SHA-256 |
| --- | --- |
| Both versions of `minimize.rs` | `ef3b278dbd6080f34ff462ad791c7fb4e774c424abe0874934eb2085360ca21e` |
| Previous `minimize/block.rs` | `9163067df5f771de557128200faec5cec63b9a10d446d5c951e783589584acfb` |
| Updated `minimize/block.rs` | `1f5e1aac2b13a8d1abc52c28171324e4b977dfe2796719e1ca0bd8f1aeae3a15` |

[^source-bend8-move]: `git show 955093ddf:examples/learn-minimize/scaling/bend8/move.patch`

[^source-bend8-eight]: `git show 955093ddf:examples/learn-minimize/scaling/bend8/eight.patch`

[^source-bend8-four]: `git show 955093ddf:examples/learn-minimize/scaling/bend8/four.patch`

[^source-bend8-policy]: `git show 955093ddf:examples/learn-minimize/scaling/bend8/policy.patch`

[^source-bend8-previous]: `git show 955093ddf:examples/learn-minimize/scaling/bend8/previous.patch`
