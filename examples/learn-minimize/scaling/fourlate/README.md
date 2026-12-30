# Four 640D Weierstrass misses within 1,024 calls

All four [previous misses](../ninth/README.md#coverage-and-remaining-misses)
reached the halfway target in **709–928 evaluations**. A caller that
returns at the target or at 1,024 calls used 19.2% fewer evaluations
and took 21.2% less time by the median of 128 paired time ratios.
Across all 5,200 problems the time difference was inconclusive.
The [short native tests](#short-budget-wall-time) show small gains on
most workloads and some slowdowns.

A hit closes half the gap from the first measurement at the box midpoint
to the known optimum. The benchmark uses the optimum for scoring. The
optimizer sees only the box and measured values when choosing proposals.
First hits beyond 1,024 are measured in longer runs.

| Instance | First hit before → after | Gap closed at 1,024 | First changed input | First lower best cost | Better / worse through 2,048 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2409 | 1,101 → **709** | 47.83% → 57.71% | 132 | 135 | 1,914 / 0 |
| 2454 | 1,115 → **928** | 48.71% → 53.87% | 521 | 588 | 1,461 / 0 |
| 2457 | 1,118 → **778** | 49.20% → 57.42% | 201 | 217 | 1,832 / 0 |
| 2459 | 1,047 → **894** | 48.03% → 54.02% | 521 | 588 | 1,461 / 0 |

![Best measured gap closure through 1,280 calls on all four instances](progress.svg)

## Why the four runs fell short

After local search, Learn can probe many coordinates together. A batch
uses 16 probes to fit a new center. A provisional center can guide the
next batch before Learn spends a call measuring it. The new
[reviews](../../../../crates/makoto-learn/src/minimize/block.rs) use the
ordering of costs already paid for. They change the next proposals
without adding a measurement. Each new set of directions uses eight
positive and eight negative signs per coordinate.

* **2409** kept its best measurement from call 37. After the switch at
  64, the number of probes beating the box midpoint fell from three
  to one. Learn deferred both centers. The best probe kept improving
  through batch three. The third fit beat the second batch's probes
  but lost to its own, and the fourth fit got worse. The old rule
  required the second probe winner to worsen. Learn now splits the
  distance from the fourth fit to the local winner in this case.
* **2457** had one provisional center. The second fit beat its probes
  but lost to the local winner. Fewer third-batch probes beat the
  midpoint, yet their fit set a record. Learn waits until the eighth
  fit also sets a record, then keeps it and changes the probe signs.
  A [pilot](early.csv.gz) switched after four batches without requiring
  a new record and used a [different probe radius and cycle](early.patch).
  It reached the target in 693 calls but made the best value worse
  at nine budgets.
* **2454 and 2459** still had their best measurements from calls 378
  and 382 after 136 more evaluations. The first three probe winners
  after the switch at 384 improved, with only the third recovering
  over half of the local gain from the midpoint. All three fitted
  centers lost to their probes. When the seventh and eighth fits both
  won, Learn kept the eighth and changed directions. Removing the
  halfway condition [hurt seven of nine cases](broad.csv.gz) at one
  or more budgets. That [broader rule](broad.patch) also lost fixed
  hits on 1312 and 1379.

On [4,096-call replays](extension.csv.gz) the new best cost was lower
on 14,860 of 16,384 comparisons and tied on the rest. Longer controls
on [2347](previous.csv.gz), [2126](extension640.csv.gz) and
[1916, 2000 and 2068](extension320.csv.gz) tied throughout.

## Coverage and remaining misses

Each problem counts once. A miss costs the entire budget. The fixed
budget is 1,024, and the scaled budget is 3.2 times the dimension
(1,024 at 320D and 2,048 at 640D).

| Weierstrass cases | Fixed hits | Mean fixed calls | Scaled hits | Mean scaled calls |
| --- | ---: | ---: | ---: | ---: |
| Four reported misses | 0 → 4 | 1,024 → 827.25 | 4 → 4 | 1,095.25 → 827.25 |
| Earlier 5,000 including those four | 4,996 → 5,000 | 629.020 → 628.863 | 5,000 → 5,000 | 629.077 → 628.863 |
| 200 new cases | 196 → 196 | 631.235 → 631.235 | 200 → 200 | 632.900 → 632.900 |
| Combined 5,200 | **5,192 → 5,196** | 629.105 → 628.954 | **5,200 → 5,200** | 629.224 → 629.018 |

[Instances 1–1250](weier-a.csv.gz) and [1251–2500](weier-b.csv.gz)
reproduced the previous results before applying the update. Across
the combined set, **6,668 of 7,987,200** best costs improved and none
worsened. No previous 50%, 90% or 99% hit was lost or delayed. Among
2,600 cases at 640D, the hit count rose from 1,097 to 1,098 by call 768,
from 2,183 to 2,186 by 896 and from 2,468 to 2,472 by 960.

The new blocks [2501–2550](fresh.csv.gz) and [2551–2600](extra.csv.gz)
had identical results in both versions. Four 640D cases exceeded the
fixed budget in both. **2506** needed 1,149 calls, **2527** and
**2550** needed 1,098, and **2554** needed 1,084. The four recoveries
came from known cases used in development. The new sample provides
no evidence yet of an improved hit rate on unseen instances.

The [separate 200 cases](independent.csv.gz) and [30 cases from the
previous screen](follow.csv.gz) also tied throughout. Both versions
missed 640D instances 20088 and 15393 at the fixed budget and hit both
at the scaled budget.

## Time to return

The archived timings used Rust. The [timing script](../target_time.sh)
now collects new measurements with the [Makoto solver](../coco/solver.mkt)
and `--study fourlate --previous ninth --current fourlate`.

The [first run](target.csv.gz) and [repeat](target-repeat.csv.gz) each
timed 16 alternating pairs per case through actual return at the first
hit or the 1,024-call cap. The table reports each version's median milliseconds and, separately,
the median of the 32 paired ratios with a 95% sign interval. Throughout
this report, a ratio below one favors the update.

| Instance | Previous ms | Updated ms | Faster pairs | Paired ratio | 95% interval |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2409 | 1,182.8 | 889.1 | 24/32 | 0.7092 | 0.5848–0.9115 |
| 2454 | 1,247.7 | 1,177.2 | 18/32 | 0.9624 | 0.7459–1.0609 |
| 2457 | 1,212.0 | 821.2 | 29/32 | 0.7241 | 0.5735–0.7820 |
| 2459 | 1,109.5 | 1,016.2 | 19/32 | 0.9381 | 0.7610–1.0526 |

The update returned sooner in **90 of 128 pairs**. The pooled median
ratio was 0.7879, with 0.8460 when the previous version went first
and 0.7590 when the update went first. Evidence of a speedup is strongest
for 2409 and 2457. In [16 more pairs per case](replay640.csv.gz) that
continued through 1,024 calls, full-run paired ratios ranged from
0.9856 to 1.0553. All four intervals included one.

Across the 5,200 cases, the median ratio of per-case median timestamps
at the first hit or scaled cap was **1.0034** (95% interval 0.9911–1.0163).
Only four cases saved calls. Many timing experiments overlapped on a
busy shared machine, so small differences need caution.

## Short-budget wall time

The [visited-point index](../../../../crates/makoto-learn/src/minimize.rs)
starts with four buckets per reserved point, rounded up to a power
of two, to reduce collisions. It reserves for at most 256 points, using
up to 4 KiB more initial storage on a 64-bit host. It still grows at half
load and compares complete inputs for equality. The [input check](../check_inputs.mkt)
matched 869,120 proposals, including full-width and mixed spans.

The tables report the original Rust timings. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.

The benchmark verified every input and cost before timing.
It replayed recorded costs to isolate search time and evaluated
a shifted quadratic to include objective time. Each cell has 2,400
searches per version per run. Batches alternate order and contain
one pass over the sizes, five searches for fixed sizes or ten for the
widest range. We pooled equal numbers of runs in both Rust module
orders, six per order for fixed dimensions and three each otherwise.

| Workload | Dimensions | 64 calls | 128 calls | 256 calls |
| --- | --- | ---: | ---: | ---: |
| Replay | 320 | 0.9927 | 0.9960 | 0.9968 |
| Replay | 640 | 0.9935 | 0.9957 | 1.0031 |
| Replay | 320–324 | 0.9916 | 0.9886 | 0.9914 |
| Replay | 640–644 | 0.9953 | 0.9959 | 1.0002 |
| Replay | 320–344 by 6 | 0.9916 | 0.9928 | 0.9943 |
| Replay | 640–664 by 6 | 0.9930 | 0.9951 | 0.9965 |
| Replay | 320–374 by 6 | 0.9873 | 0.9993 | 1.0019 |
| Replay | 640–694 by 6 | 0.9919 | 1.0150 | 1.0422 |
| Quadratic | 320 | 0.9966 | 0.9953 | 0.9953 |
| Quadratic | 640 | 0.9978 | 0.9959 | 0.9973 |
| Quadratic | 320–324 | 0.9985 | 0.9988 | 0.9977 |
| Quadratic | 640–644 | 0.9995 | 0.9998 | 1.0037 |
| Quadratic | 320–344 by 6 | 0.9977 | 0.9979 | 0.9961 |
| Quadratic | 640–664 by 6 | 0.9987 | 0.9978 | 0.9970 |
| Quadratic | 320–374 by 6 | 0.9970 | 0.9967 | 0.9977 |
| Quadratic | 640–694 by 6 | 0.9987 | 0.9992 | 1.0007 |

The median of these 48 paired ratios was 0.9969. The update was
faster in 16 of 16 cells at 64 calls, 15 of 16 at 128 and 10 of 16
at 256. The largest slowdown, 4.22%, occurred on the 256-call replay
cycling through ten large dimensions. These exceed the six small
shuffle-cache slots. We repeated that test three times with the original
module order and included three diagnostic variants.

| Replay on 640–694 by 6 | 64 calls | 128 calls | 256 calls |
| --- | ---: | ---: | ---: |
| Update, original two orders | 0.9919 | 1.0150 | 1.0422 |
| Update, follow-up | 0.9994 | 0.9733 | 0.9631 |
| Search changes alone | 1.0088 | 0.9609 | 0.9403 |
| Larger visited index alone | 1.0102 | 0.9623 | 0.9372 |
| Update with [12 small shuffle slots](cache.patch) | 0.9495 | 0.9781 | 0.9848 |

The direction reversed on repeat. These measurements do not isolate
a stable slowdown from either change. Doubling the small shuffle cache
helped most at 64 calls but cost up to 12 KiB more per thread and did
less well at 128 and 256 in the follow-up. We retained six small slots.

On complete 128-call searches over instances 2501–2600 at each dimension,
24 alternating pairs per case yielded a median ratio of per-case medians
of 1.0367 (0.9784–1.0952) on Weierstrass and 1.0000 (0.9986–1.0014)
on Sphere. Medians over the 4,800 adjacent ratios were 1.0008 and
1.0017. A [12-pair repeat](short-serial.csv.gz) on Weierstrass yielded
1.0021 (0.9176–1.1339) across cases. The native savings did not translate
to a reliable wall-time gain for these complete 128-call runs.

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
| 20 | 0.107 | 0.636 Subplex | 0.079 | 91.209 diagonal CMA-ES |
| 40 | 0.217 | 1.574 Subplex | 0.327 | 40.911 AMM |
| 80 | 0.616 | 17.937 Subplex | 0.606 | — |
| 160 | 2.900 | 334.854 AMM | 3.601 | — |
| 320 | 31.152 | 621.944 diagonal CMA-ES | 23.854 | 720.943 diagonal CMA-ES |
| 640 | 174.341 | — | 163.664 | 1,576.594 diagonal CMA-ES |

The [four-repeat comparison](main.csv.gz) of 720 Makoto cases gave a
median ratio of 0.9983 for full runs and 0.9995 to hit or cap. Among
the 100 cases on functions 15–24 at 320D and 640D, time to hit or cap
measured 1.0644 (0.9986–1.1017). A [separate repeat](multimodal.csv.gz)
gave 1.0198 (0.9988–1.0751). Pooling all eight observations per
version before taking each case's ratio gave 0.9969 (0.9363–1.0841)
to hit or cap and 1.0287 (0.9849–1.0732) for full runs. A separate
[16-pair check](focus.csv.gz) on the ten high-dimensional Weierstrass
cases gave 1.0891 (0.8760–1.2591) to hit or cap.

All 122,880 best costs on [80 Griewank–Rosenbrock and Lunacek
cases](family.csv.gz) tied, with 70 fixed and 77 scaled hits.
Across the other 23 functions at 640D, all 942,080 best costs tied.
[Instances 2401–2410](other.csv.gz) reached 197 fixed and 207 scaled
targets. [Instances 2501–2510](other-new.csv.gz) reached 190 and 209.

## Reproduce

Run from `examples/learn-minimize/scaling`. The [archive audit](../study.sh)
uses Kamotsu, gzip and shell utilities. The live replay rebuilds both
versions, checks the costs leading to the changed proposals, validates
the first new batch and compares every best cost through 4,096 calls
on all four cases. These measurements used Python 3.12.16 and rustc
1.95.0 on an Apple M2 Ultra.

```sh
./study.sh fourlate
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
cp -R "$src" "$old"
patch -d "$old" -p1 < fourlate/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R fourlate ninth "$runner/"
"$runner/study.sh" fourlate --replay "$old"
```

For the input control, run
`"$runner/overhead.sh" --previous ninth --check-inputs`.
To regenerate all 73 files, run `bash fourlate/reproduce.sh` from the
same directory with the environment active. The [script](reproduce.sh)
copies the optimizer and restores the [previous version](previous.patch)
for the live trials. Each ten-size follow-up run now rebuilds the
Makoto variants `fourlate-search`, `fourlate-table` and `fourlate-cache`.
The archived follow-up reused one executable per variant
across its three runs. Some archived jobs overlapped in time, while
the script runs studies sequentially.

| Optimizer source | SHA-256 |
| --- | --- |
| Previous minimize.rs | `f7f3f8d425eec71e78bd866be2c6854f8aaf6e6cbc9ba411f828a483ffc114e5` |
| Updated minimize.rs | `7acc0669eec8763b802839bbfff2f6e954c723aa4df1523c95345a7f90b711f4` |
| Previous minimize/block.rs | `04fd04b571743bd27b98994c6b9c1c973c57b06d796742213358b0196c3c6fca` |
| Updated minimize/block.rs | `e3b70b98b69d8f3ef84eb5707b5289676c4084eb920c386bc8aca0d140cf140f` |
