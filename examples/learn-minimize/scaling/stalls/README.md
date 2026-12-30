# Recovering 640D Weierstrass instances 1101 and 1129

**Both searches reached 50% gap closure within 1,024 calls.** Learn now
reaches the target on all 2,400 previous problems. It used 853 calls
on average for these two recoveries, down 16.7% from charging misses
the fixed cap. Their median times to target or cap fell 19.8% and 23.4%.

| 640D instance | First different proposal | First better result | First hit, old → new | Gap closed at 1,024 | Best costs improved out of 2,048 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1101 | 405 | 421 | 1,067 → 846 | 49.21% → 55.95% | 1,628 |
| 1129 | 385 | 486 | 1,030 → 860 | 48.97% → 54.45% | 1,563 |

The original misses came from the [previous holdout](../continuation/README.md).
We used them to choose the new rules and probe scales, then froze the
solver for the benchmark. On 200 new problems, both solvers reached
196 targets by the fixed cap and 199 by the scaled cap. Every best
cost on those new problems tied. We have **no evidence of a change in
the hit rate on unseen problems**.

## Why the two searches missed

The [optimizer](../../../../crates/makoto-learn/src/minimize/block.rs)
uses only the input ranges and measured feedback. The changes reuse two
existing decision points. They add no objective calls and require no
knowledge of function identity, instance number, optimum or budget.

**1101 reversed after improving.** The initial joint step gained
0.86 times the largest individual probe response. Two of the first 16
simultaneous probes beat the midpoint. The next two fitted centers
improved, yet the winner from call 57 held until call 200. The search
eventually made good progress. Then the centers measured on calls
353, 370, 387 and 404 closed 30.13%, 29.53%, 28.39% and 27.93% of the
gap. The previous rule required a stronger initial joint step before
regrouping. After a weak initial step with sparse probe gains, Learn
now accepts three consecutive strict center losses as evidence to
regroup. At the existing half-probe-per-axis review it kept the latest
center, balanced the groups and refreshed their signs.

**1129 lost useful local progress.** The first six windows of 64 calls
set 16, 0, 3, 7, 2 and 0 new lows. The old slowdown check required
four in the third window. It missed the seven in the next window,
so the joint search went back to the box midpoint. Calls 129–256
had closed another 7.72 percentage points, then calls 257–384 added
only 0.46. Call 319 remained the winner until call 537. Learn now
recognizes a later burst if the gain slows and the last window sets
no records. It keeps three quarters of the displacement toward the
winner, starts with probes at 3.5% of the span and varies the signs
over 32 batches. Earlier recovery rules take priority.

The [algorithm description](../../../../docs/learn-minimize.md#how-the-search-works)
gives the thresholds. The [diagnostic replay](../study.sh) reconstructs
the measured centers and record counts, checks the first changed batch
of 16 probes against its expected center, radius and clipping, then
compares best costs after each call.

### Why keep the two stall checks?

We [removed the checks](broad.patch) in a separate copy. This allowed
regrouping without the three strict center losses, and later restarts
without a final window free of records. We tested [83 early](early.txt)
and [eight delayed](late.txt) searches selected from the previous
640D sample using the remaining conditions. The [broader rule](broad.csv.gz)
also reached all 91 fixed targets, but the hit count concealed delays.

| Group | Cases | Cases with a worse best cost | Evaluations with a worse best cost | Later first hits |
| --- | ---: | ---: | ---: | ---: |
| Early | 83 | 77 | 38,259 | 16 |
| Delayed | 8 | 2 | 305 | 0 |
| Final rules on both groups | 91 | 0 | 0 | 0 |

## Does evaluation efficiency hold as the search grows?

The [COCO runner](../benchmark.sh) uses the direct Learn library on a
48-bit grid per axis. The CLI remains limited to 256 inputs. The
starting point is the box midpoint and counts as call one. The scorer
uses the known continuous optimum to measure gap closure. The solver
sees the measured cost. The scaled cap is 1,024 calls at 320D and
2,048 at 640D. The first 1,024 calls also give the fixed score.

| Weierstrass sample | Cases | Fixed hits | Mean charged calls, fixed | Scaled hits |
| --- | ---: | ---: | ---: | ---: |
| Known, 320D | 1,200 | 1,200 → 1,200 | 468.745 → 468.745 | 1,200 → 1,200 |
| Known, 640D | 1,200 | 1,198 → 1,200 | 791.149 → 790.864 | 1,200 → 1,200 |
| Fresh, both sizes | 200 | 196 → 196 | 637.220 → 637.220 | 199 → 199 |
| All | 2,600 | 2,594 → 2,596 | 630.507 → 630.375 | 2,599 → 2,599 |

Across [1–600](weier-a.csv.gz), [601–1,200](weier-b.csv.gz),
[1,201–1,250](fresh.csv.gz) and [1,251–1,300](extra.csv.gz), only the
two recoveries changed any best-so-far result. Of 3,993,600 comparisons,
3,191 improved and none worsened. Every previous 50%, 90% and 99%
hit was preserved or reached earlier. Repeats count once.

| Evaluations | 320D hits out of 1,300 | 640D hits out of 1,300 |
| ---: | ---: | ---: |
| 128 | 0 → 0 | 0 → 0 |
| 256 | 1 → 1 | 0 → 0 |
| 512 | 968 → 968 | 0 → 0 |
| 640 | 1,193 → 1,193 | 63 → 63 |
| 768 | 1,284 → 1,284 | 542 → 542 |
| 896 | 1,299 → 1,299 | 1,090 → 1,092 |
| 960 | 1,299 → 1,299 | 1,229 → 1,231 |
| 1,024 | 1,299 → 1,299 | 1,295 → 1,297 |

The four fresh misses were common to both versions. At 640D,
1202, 1203 and 1209 reached 49.997%, 49.503% and 49.684% at the cap.
All three hit at call 1,033. At 320D, **1297** reached only 20.48%
by call 1,024. A [separate extension](extension.csv.gz) reached
21.25% by call 4,096 on both versions. A few more evaluations would
have resolved the 640D cases. The much larger deficit on 1297 merits
a separate investigation.

## Wall time

### Time to a satisfactory answer

The [fixed trials](replay640.csv.gz) used 24 alternating pairs per case
on one worker. A miss pays the entire 1,024-call duration. A hit uses
the first qualifying observation's timestamp. Times exclude compilation,
imports and problem construction. The host was a heavily shared Apple
M2 Ultra. Absolute durations are sensitive to unrelated work on the host.

| Case | Median old, ms | Median new, ms | Change | Pairs faster | Median adjacent ratio | 95% interval |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1101 | 1,384.07 | 1,110.51 | −19.8% | 20/24 | 0.8048 | 0.7449–0.9023 |
| 1129 | 1,611.32 | 1,233.88 | −23.4% | 16/24 | 0.7511 | 0.6846–1.0276 |

The percentage change compares the two median durations. The last
columns instead divide new by previous within each adjacent pair
before taking the median. Intervals use the sign test and assume
independent observations. Correlated machine load can affect them.
For 1129 the timing interval includes no change. Continuing through
all 1,024 evaluations even after a hit raised median duration 2.5% on
1101 and reduced it 8.7% on 1129.

### How much faster is the optimizer itself?

When all spans match and fit in a machine word, Learn now uses
saturating 64-bit probe arithmetic. It checks the rounded magnitudes
before using signed 64-bit steps and falls back to full-width
arithmetic for large steps and mixed spans. The public API, costs,
stored coordinates and visited keys retain their original widths.
There is no state shared between searches.

The table reports the original Rust timings. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.

The benchmark replayed recorded costs from ten Weierstrass trajectories
and ran ten live shifted quadratics. It verified identical inputs and
costs through 256 calls on each trajectory before measuring.
Each entry is the median ratio of new to previous wall time in
2,880 matched pairs of five searches.
We pooled [six](overhead.csv.gz) [runs](overhead-repeat.csv.gz)
([3](overhead-3.csv.gz), [4](overhead-4.csv.gz), [5](overhead-5.csv.gz),
[6](overhead-6.csv.gz)). Smaller ratios are faster.

| Workload | D | 64 calls | 128 calls | 256 calls |
| --- | ---: | ---: | ---: | ---: |
| Recorded costs | 320 | 1.0071 | 0.9532 | 0.9263 |
| Recorded costs | 640 | 0.9979 | 0.9306 | 0.9163 |
| Live quadratic | 320 | 1.0020 | 1.0004 | 0.9977 |
| Live quadratic | 640 | 0.9990 | 0.9960 | 0.9993 |

At 128 calls the recorded-cost replay was faster in all six runs.
Run medians ranged from 0.9463 to 0.9591 at 320D and 0.9214 to
0.9346 at 640D. The 64-call result was mixed. Projection changes
can first affect call 65. The live quadratic changed by at most
0.4% in either direction.

### What does a complete 128-call search cost?

**We did not establish an end-to-end speedup at 128 calls.** A full
search includes the real objective, grid conversion, Python callback,
timing and setup. The result is sensitive to host scheduling. Across
the 200 fresh Weierstrass problems the median case ratio rose 5.5%
while the median adjacent pair rose 0.2%. The interval for the former
includes no change. No case reached the goal in 128 calls.

| Objective | D | Median case ratio | 95% interval | Faster cases | Median adjacent ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weierstrass | 320 | 1.0694 | 0.9857–1.1511 | 43/100 | 1.0008 |
| Weierstrass | 640 | 1.0174 | 0.9615–1.0948 | 47/100 | 1.0092 |
| Weierstrass | Both | 1.0554 | 0.9863–1.0948 | 90/200 | 1.0017 |
| Sphere | 320 | 1.0029 | 1.0029–1.0043 | 16/100 | 1.0029 |
| Sphere | 640 | 0.9975 | 0.9957–0.9991 | 63/100 | 0.9983 |
| Sphere | Both | 1.0000 | 1.0000–1.0015 | 79/200 | 1.0000 |

A case ratio divides the current median duration by the previous
median on that problem. We alternated order over 24 pairs per case
with one worker per study. Intervals here use cases as independent
observations, subject to the same shared-host caveat. The first 100
cases had two groups of 12 pairs. The second 100 had 24 pairs each.
See [Weierstrass](short.csv.gz), [repeat](short-repeat.csv.gz),
[additional](short-extra.csv.gz) and [Sphere](sphere.csv.gz),
[repeat](sphere-repeat.csv.gz), [additional](sphere-extra.csv.gz).

We also ran [96 extra pairs on each original miss](short-two.csv.gz)
at 128 calls. The ratios of median durations were 1.0003 on 1101
and 1.1226 on 1129. The medians of adjacent ratios were 0.9907
(95% interval 0.6793–1.2804) and 1.1936 (0.8335–1.7492).
The wide intervals illustrate the noise in complete searches.
The new projection arithmetic first runs after call 384 on 1129.

## Other optimizers and regression controls

The [main paired study](main.csv.gz) used four alternating pairs
on each of 720 fixed-budget problems across 24 functions and six
dimensions. All 737,280 best costs matched. Median paired time to
target or cap fell 0.14% overall, 1.38% on the 100 high-dimensional
multimodal problems and 1.64% on the ten high-dimensional Weierstrass
problems. The corresponding changes in full-run duration were
−0.15%, −5.84% and −13.40%. Absolute times depend on machine load.
In the [additional Griewank–Rosenbrock and Lunacek comparison](family.csv.gz),
all 122,880 best costs tied, with 70 of 80 fixed hits and 77 scaled
hits on both versions.

The [fixed](fixed.csv.gz), [scaled](scaled.csv.gz) and [single-worker](serial.csv.gz)
comparisons matched all non-timing fields from the [previous study](../continuation/README.md)
across 9,504 trials. The first two used instances 11–15, the last used
instance 10. Each hit means the solver closed at least half the gap.

| Solver | Fixed hits / 720 | Scaled hits / 720 | Single-worker fixed hits / 144 |
| --- | ---: | ---: | ---: |
| Makoto Learn | 670 | 623 | 135 |
| Diagonal CMA-ES | 486 | 318 | 97 |
| AMM | 441 | 326 | 94 |
| Subplex | 404 | 175 | 84 |
| L-SRTDE | 275 | 113 | 59 |
| Uniform random | 86 | 53 | 20 |

Learn was fastest to reach the target on half of the 120 problems at
each dimension under both schedules. The table gives the 60th earliest
hit time in milliseconds, counting missed targets as unreached. A dash
means no other solver reached 60 hits.

| D | Fixed, Learn | Fixed, next fastest | Scaled, Learn | Scaled, next fastest |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 0.114 | 0.673 Subplex | 0.099 | 44.111 diagonal CMA-ES |
| 40 | 0.241 | 1.494 Subplex | 0.217 | 10.638 AMM |
| 80 | 0.509 | 8.711 Subplex | 0.585 | — |
| 160 | 3.916 | 621.142 AMM | 3.001 | — |
| 320 | 11.641 | 796.407 diagonal CMA-ES | 7.146 | 345.391 diagonal CMA-ES |
| 640 | 94.223 | — | 78.168 | 994.918 diagonal CMA-ES |

At 640D, Learn reached 101 fixed targets and 112 scaled targets.
Diagonal CMA-ES reached 49 and 63. These comparisons use the mixed
24-function suite. The Weierstrass-only times above measure a different
workload.

## Reproduce

Run from `examples/learn-minimize/scaling`. The [archive checker](../study.sh)
uses Kamotsu, gzip and shell utilities. For live trials we used Python 3.12,
the [pinned dependencies](../requirements.txt) and rustc 1.95.0.

```sh
./study.sh stalls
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
patch -d "$src" -p1 < plateau/previous.patch
cp -R "$src" "$old"
patch -d "$old" -p1 < stalls/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R stalls continuation "$runner/"
"$runner/study.sh" stalls --replay "$old"
```

The [reverse patch](previous.patch) reconstructs the previous optimizer.
The replay compiles both versions and checks each of the two 2,048-call
trajectories against the archive.

| Source | SHA-256 |
| --- | --- |
| Both versions of minimize.rs | `1fc66f31810c51936a649c1a13fe37b7c4c403713c8b06b3e0754cc698b923cf` |
| Previous minimize/block.rs | `f6777e49f641f94b7ef112f2c2a6ed430070924e244f9538bae7b8673230df7d` |
| Current minimize/block.rs | `262530daea8f0e9d81e2d0e07031ec21e115c63a5f0caf6595ea4c0578b9e23d` |

To regenerate all trials, run `bash stalls/reproduce.sh` from the same
directory and environment. The [script](reproduce.sh) freezes the optimizer
sources in a temporary directory, runs the comparisons, builds a separate
copy for the experiment without the stall checks and audits the results.
