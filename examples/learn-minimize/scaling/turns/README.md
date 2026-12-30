# Five late hits on 640D Weierstrass

**All five problems reached 50% gap closure within 894 evaluations.**
The [previous version](../plateau/README.md) exhausted the 1,024-call
budget on each. With that cap, mean evaluations charged fell from
1,024 to 793.8, a 22.5% reduction. Continuing both searches to 2,048
calls showed that the best cost improved at 8,746 evaluations and
tied at the other 1,494.

| Instance | First hit, previous → updated | Gap closed at 1,024 | First changed call | First lower best cost |
| ---: | ---: | ---: | ---: | ---: |
| 1312 | 1,098 → 860 | 47.01% → 52.97% | 453 | 588 |
| 1370 | 1,118 → 812 | 47.10% → 56.78% | 99 | 124 |
| 1372 | 1,084 → 710 | 47.54% → 58.04% | 99 | 132 |
| 1379 | 1,149 → 894 | 46.78% → 56.65% | 453 | 554 |
| 1398 | 1,050 → 693 | 49.24% → 58.44% | 98 | 101 |

![Gap closed at each objective evaluation on the five cases and an additional development case](progress.svg)

The target is halfway from the cost of the box midpoint to the COCO
optimum. Only the benchmark knows that optimum. The
[optimizer](../../../../crates/makoto-learn/src/minimize/block.rs)
uses observed costs and the input box. Its decisions are independent
of the budget, problem name and instance. We selected these rules and
step sizes using the cases above and subsequent development runs.
The results on them measure recovery of known failures.

## Why the searches were late

A joint search changes many coordinates at once. Each batch measures
16 probes and uses the cost differences to fit a new center. A probe
can be useful even if the fit misses. The following two checks apply
above 512 movable axes and spend no extra evaluations.

### Three weak starts after 64 calls

On 1370, 1372 and 1398 the second center lost to its best probe.
At most two of 32 probes beat the initial midpoint.

| Instance | Probes beating midpoint in batches 1 and 2 | Best second probe, gap closed | Second center | Decision |
| ---: | ---: | ---: | ---: | --- |
| 1370 | 0, 0 | −2.62% | −2.77% | Return to the earlier winner |
| 1372 | 0, 2 | 6.48% | 3.13% | Move halfway from the fit to the winner |
| 1398 | 1, 1 | 6.58% | 5.06% | Keep the measured fit |

On 1370 **every** trial since the switch was worse than the midpoint.
Learn discards that displacement and uses a 64-batch cycle of balanced
signs around the best observed point. On the other two, the second
batch set a record, a second probe corroborated the improvement over
the midpoint and the fit retained some gain. Here Learn uses a
32-batch cycle. Instance 1398 had an unmeasured first center because
its best probe closed 4.37% against an earlier 4.74%. Keeping the
second center preserves the first measured fit. This case switches
one evaluation earlier.

### Two strong local searches followed by a reversal

On 1312 and 1379 an initial coordinate search closed 28.07% and 28.80%
by calls 346 and 350. The joint search began on call 385 and took
hundreds of evaluations to catch up. Three of its first 16 probes
beat the midpoint in each case. The best probe improved in each of
the next two batches. Then the fourth fit improved while its best
probe got worse.

| Instance | Best probe in batches 1 → 2 → 3 → 4, gap closed | Centers 3 → 4 | Next center |
| ---: | --- | --- | --- |
| 1312 | 4.69% → 6.10% → 10.08% → 7.92% | 5.51% → 6.91% | Earlier winner |
| 1379 | 6.12% → 6.56% → 12.60% → 9.86% | 9.94% → 12.54% | Fourth fit |

Learn checks this reversal only when one to three first probes beat
the midpoint, all four centers were measured and the earlier winner
still leads. It keeps a fourth fit that beat all its probes. Otherwise
it starts the new cycle at the earlier winner. Both cases use a
64-batch cycle. The [algorithm notes](../../../../docs/learn-minimize.md)
give the step sizes, rounding rules and subsequent reviews.

## Rejected alternatives

A [broader switch](broad.patch) based on a weak second fit and at
most two probe wins worsened 4,240 interim best costs on 10 of
[16 selected cases](pilot.csv.gz) and delayed two hits. This
[selection](pilot.txt) screened sparse starts on the earlier sample.

Two successive candidates exposed additional problems. We kept all
400 problems at 320D and 640D from [instances 1401–1600](review.csv.gz)
in development and froze the final implementation before testing the
next 200 problems.

| Instance | Calls before → candidate → final | Worse incumbent values, candidate → final | What changed |
| ---: | ---: | ---: | --- |
| 1446 | 931 → 880 → 931 | 428 → 0 | One marginal record lacked a second probe win |
| 1493 | 1,067 → 931 → 795 | 370 → 0 | When every trial lost, the earlier winner was a better restart point |
| 1535 | 979 → 1,032 → 979 | 611 → 0 | Probe winners fluctuated before the reversal |

The [first candidate](first.patch) reached the target earlier in
[both trials](first.csv.gz), but each search had setbacks. The
[second candidate](delayed.patch) still [lost a hit](delayed.csv.gz)
on 1535. The best probes closed 6.39%, 5.68%, 7.40% and 6.68%.
Requiring three successive batches with strictly improving probe
winners preserved the original search there. Only comparisons for
the rejected alternatives allow worse incumbent values.

## Coverage and remaining misses

The [comparison](../study.sh) counts each problem once. It checks the
best cost after every evaluation, all recorded gap fractions, final
cost and the calls needed to close 50%, 90% and 99% of the gap. A
miss is charged the entire budget. Fixed results use the first 1,024
evaluations of the scaled run, which allows 1,024 calls at 320D and
2,048 at 640D. We also ran the five reported cases independently at
the fixed budget and checked agreement through that cap.

| Sample | Fixed hits, previous → updated | Scaled hits on both | Improved best costs | Worse |
| --- | ---: | ---: | ---: | ---: |
| [1–700](weier-a.csv.gz) and [701–1400](weier-b.csv.gz) | 2,795 → 2,800 | 2,800 | 8,746 | 0 |
| [Additional development cases](review.csv.gz) | 397 → 398 | 400 | 1,911 | 0 |
| [1601–1650](fresh.csv.gz) and [1651–1700](extra.csv.gz), held out | 194 → 194 | 200 | 0 | 0 |
| All 3,400 | 3,386 → 3,392 | 3,400 | 10,657 | 0 |

Across 5,222,400 comparisons, the changes were concentrated on six
development problems. **All 307,200 best costs on the held-out
set tied.** This study shows no improvement in the success rate on
unseen problems. The first 100 held-out cases had two pairs and
the second 100 had one. Both versions charged a mean of 639.39
evaluations on that set with the fixed cap.

Eight shared misses remained at 640D. All crossed the threshold with
the scaled allowance. This table includes the two development misses
so they can be tracked separately from the six on unseen cases.

| Sample | Instance | Gap closed by 1,024 | First hit, both versions |
| --- | ---: | ---: | ---: |
| Development | 1425 | 49.54% | 1,030 |
| Development | 1505 | 49.56% | 1,033 |
| Held out | 1631 | 48.38% | 1,050 |
| Held out | 1633 | 47.87% | 1,084 |
| Held out | 1669 | 49.33% | 1,047 |
| Held out | 1682 | 49.22% | 1,081 |
| Held out | 1695 | 48.58% | 1,067 |
| Held out | 1696 | 45.29% | 1,200 |

## Time to return a solution

The archived experiment passed the 50% ceiling to the Rust optimizer.
The [timing script](../target_time.sh) now collects new measurements
with the [Makoto solver](../coco/solver.mkt) and
`--study turns --previous plateau --current turns`.

The test checked the exact termination count and timed objective
evaluation, return and model destruction. Each version warmed up once
per case, then ran 16 pairs in alternating order. The [first run](target.csv.gz)
was nearly tied on 1379, so we [repeated the entire test](target-repeat.csv.gz).
The two blocks ran under different loads on the shared host. The
columns in milliseconds show the median for each version in each
block. The ratio divides updated time by previous time within each
pair, then takes the median over both blocks.

| Instance | First block, ms | Second block, ms | Pairs faster | Median ratio | 95% interval |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1312 | 953.76 → 799.60 | 371.58 → 303.59 | 25/32 | 0.8490 | 0.706–0.897 |
| 1370 | 952.85 → 711.54 | 225.43 → 212.24 | 26/32 | 0.7924 | 0.729–0.865 |
| 1372 | 1,015.51 → 608.61 | 249.32 → 146.86 | 30/32 | 0.6182 | 0.472–0.737 |
| 1379 | 740.83 → 742.25 | 145.17 → 121.57 | 21/32 | 0.8983 | 0.810–1.048 |
| 1398 | 312.59 → 274.02 | 263.95 → 202.20 | 23/32 | 0.7247 | 0.481–0.963 |

Across all 160 pairs, **the median time reduction was 19.8%**.
The updated version returned sooner in 59/80 pairs in the first block
and 66/80 in the second. Most of this benefit comes from stopping
earlier. The previous version returned without a hit at the cap in
every case. The intervals use a sign test on the repeats of each
instance. Shared machine load can correlate repeats, and the interval
for 1379 still includes a tie.

A [separate fixed-budget replay](replay640.csv.gz) recorded the
first crossing while continuing to 1,024 calls. The first column
below compares elapsed time through that crossing or exhaustion.
The second measures the whole search even after a hit. Each entry
is the median of 24 paired ratios with its 95% interval.

| Instance | Time to hit or cap | Full 1,024 calls |
| ---: | ---: | ---: |
| 1312 | 0.786 (0.708–0.888) | 0.964 (0.795–1.123) |
| 1370 | 0.800 (0.748–0.907) | 1.048 (0.954–1.221) |
| 1372 | 0.623 (0.518–0.822) | 0.956 (0.709–1.137) |
| 1379 | 0.789 (0.689–1.053) | 0.912 (0.792–1.181) |
| 1398 | 0.810 (0.625–1.077) | 1.206 (0.877–1.623) |

Across **all 3,400** Weierstrass cases, the median case ratio for
time to hit or scaled cap was 1.0070 (95% interval 0.9915–1.0204).
The ratios were 1.0005 at 320D and 1.0106 at 640D. These results
give no clear evidence of an overall wall-clock improvement.

## Short-budget wall time

For equal spans that fit in a machine word, the fitted step now
stores both signed offsets for each projection column. Each axis
uses its existing column and sign as one index. This avoids repeating
the sign decision across hundreds of axes. A strict magnitude check
keeps both signs representable. The wider arithmetic path, 128-bit
coordinates and costs, and objective calls are unchanged.

The table reports the original Rust timings. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.

The benchmark verified identical proposals and costs through 256 calls
on ten recorded cost streams and ten live shifted quadratics.
It alternated versions every five searches. Each cell below is
the median of 2,880 paired time ratios across
[six](overhead.csv.gz) [runs](overhead-repeat.csv.gz)
([3](overhead-3.csv.gz), [4](overhead-4.csv.gz), [5](overhead-5.csv.gz),
[6](overhead-6.csv.gz)). Ratios below one favor the update.

| Workload | D | 64 calls | 128 calls | 256 calls |
| --- | ---: | ---: | ---: | ---: |
| Recorded costs | 320 | 0.9908 | 0.9874 | 0.9899 |
| Recorded costs | 640 | 1.0009 | 0.9918 | 0.9762 |
| Live quadratic | 320 | 0.9964 | 0.9987 | 0.9996 |
| Live quadratic | 640 | 1.0017 | 1.0017 | 1.0009 |

At 128 calls the native replay saved 1.26% at 320D and 0.82% at
640D. The six run medians ranged from 0.9793 to 0.9977 and from
0.9785 to 1.0024 respectively. At 256 calls all six runs were faster
at both dimensions. The lookup starts after call 64. Changes at 64
calls illustrate timing variation. Live quadratic results were mixed.

For complete 128-call searches, each of the 200 held-out problems
had 24 alternating pairs per objective, including grid conversion
and the Python callback. The case ratio compares median durations
on the same problem. The adjacent ratio compares durations within
each pair. The intervals use a sign test across case ratios.

| Objective | D | Median case ratio | 95% interval | Cases faster | Median adjacent ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weierstrass | 320 | 1.0002 | 0.9737–1.0807 | 50/100 | 1.0004 |
| Weierstrass | 640 | 1.0034 | 0.9205–1.0918 | 50/100 | 1.0005 |
| Weierstrass | Both | 1.0002 | 0.9723–1.0527 | 100/200 | 1.0004 |
| Sphere | 320 | 0.9972 | 0.9957–0.9986 | 65/100 | 0.9972 |
| Sphere | 640 | 1.0030 | 1.0000–1.0052 | 39/100 | 1.0034 |
| Sphere | Both | 0.9991 | 0.9983–1.0000 | 104/200 | 1.0000 |

**Full 128-call Weierstrass time was effectively flat.** The interval
allows about 2.8% faster to 5.3% slower. The much cheaper Sphere
objective showed small changes in both directions. See the
[Weierstrass trials](short.csv.gz), [repeat](short-repeat.csv.gz),
[extension](short-extra.csv.gz), [Sphere trials](sphere.csv.gz),
[repeat](sphere-repeat.csv.gz) and [extension](sphere-extra.csv.gz).

## Six-optimizer comparison

All 9,504 trials in the [fixed](fixed.csv.gz), [scaled](scaled.csv.gz)
and [single-worker](serial.csv.gz) controls matched the previous
study on every non-timing field. The first two use COCO large-scale
BBOB instances 11–15 with 24 functions at six dimensions. The
single-worker control uses instance 10. The scaled budget is 3.2
evaluations per dimension.

| Solver | Fixed hits / 720 | Scaled hits / 720 | Single-worker fixed hits / 144 |
| --- | ---: | ---: | ---: |
| Makoto Learn | 670 | 623 | 135 |
| Diagonal CMA-ES | 486 | 318 | 97 |
| AMM | 441 | 326 | 94 |
| Subplex | 404 | 175 | 84 |
| L-SRTDE | 275 | 113 | 59 |
| Uniform random | 86 | 53 | 20 |

Learn was first to reach 60 of 120 targets at every dimension under
both budgets in this harness. The table shows milliseconds to that
60th hit, including the cost of each solver interface. A dash means
no competitor reached 60 targets.

| D | Fixed Learn | Next fastest | Scaled Learn | Next fastest |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 0.096 | 0.530 Subplex | 0.078 | 37.036 diagonal CMA-ES |
| 40 | 0.287 | 1.699 Subplex | 0.185 | 11.929 AMM |
| 80 | 0.472 | 8.196 Subplex | 0.431 | — |
| 160 | 3.060 | 444.770 AMM | 2.686 | — |
| 320 | 21.283 | 531.747 diagonal CMA-ES | 7.955 | 438.420 diagonal CMA-ES |
| 640 | 144.468 | — | 106.203 | 1,489.959 diagonal CMA-ES |

On the [720 fixed problems](main.csv.gz), four alternating pairs
per case confirmed equality at all 737,280 distinct evaluation
positions. The median case ratio for time to hit or cap was 1.0063
overall, 1.0238 on 100 high-dimensional multimodal problems and
0.9413 on ten high-dimensional Weierstrass problems. Full-duration
ratios were 1.0037, 1.0056 and 0.9726.

The [Griewank–Rosenbrock and Lunacek comparison](family.csv.gz)
matched all 122,880 best costs. Each version hit 70 of 80 targets
at the fixed cap and 77 with the scaled budget.

## Reproduce

Start in `examples/learn-minimize/scaling`. The [archive audit](../study.sh)
uses Kamotsu, gzip and shell utilities. To verify the actual trajectories,
build both solvers from source with the [pinned packages](../requirements.txt).
The live replay reconstructs each changed probe batch from the common
history, checks that each axis has eight steps in each direction and
compares every incumbent. These runs used Python 3.12.16 and rustc 1.95.0
on an Apple M2 Ultra.

```sh
./study.sh turns
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r requirements.txt
./test_scaling.sh --live
# Restore both versions in a temporary source tree.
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
cp -R "$src" "$old"
patch -d "$old" -p1 < turns/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R turns plateau "$runner/"
"$runner/study.sh" turns --replay "$old"
```

The [reverse patch](previous.patch) restores the optimizer measured by
the preceding study. To regenerate the trials, run
`bash turns/reproduce.sh` in the same environment. The [script](reproduce.sh)
copies the source to a temporary tree and builds each candidate separately.
It runs the studies sequentially. The archived studies ran concurrently
on a shared machine, so absolute timings can vary substantially.

| Optimizer source | SHA-256 |
| --- | --- |
| Both versions of minimize.rs | `1fc66f31810c51936a649c1a13fe37b7c4c403713c8b06b3e0754cc698b923cf` |
| Previous minimize/block.rs | `d6ca0ff16cd2dff94a8529d0497effc2f4f57a5545ae89da5fb3d06088dc4d37` |
| Updated minimize/block.rs | `c748ec659fdc53b36dce0875e3696b836dcba5af1d85e48a68bcc9586f331a41` |
