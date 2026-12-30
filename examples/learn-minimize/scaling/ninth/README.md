# Recovering 640D Weierstrass instance 2347

Makoto Learn reached the halfway target at **570 evaluations**. The
[previous search](../twins/README.md#coverage-and-remaining-miss)
was still short at 4,096. Compared with stopping at a 1,024-call cap,
this saves 454 calls (44.3%). The median paired reduction in wall time
to return was **40.9%** across 64 trials.

![Gap closed on instance 2347 by 1,024 and 4,096 evaluations](progress.svg)

The target is halfway from the value at the box midpoint to COCO's
known optimum on BBOB large-scale function 16. The optimizer receives
the box, observed costs and an optional ceiling. Its decisions are
independent of the problem identity, optimum and remaining budget.
The [full replay](extension.csv.gz) continued past the first hit to
check the best cost at every call.

| Evaluations | Previous gap closed | Updated gap closed |
| ---: | ---: | ---: |
| 128 | 12.48% | 12.48% |
| 256 | 17.96% | 27.19% |
| 512 | 23.69% | 47.17% |
| 570 | 25.30% | **51.96%** |
| 1,024 | 27.54% | 62.98% |
| 2,048 | 27.86% | 73.78% |
| 4,096 | 27.89% | 79.79% |

## Why the search stalled

On call 3 the upper corner beat the box midpoint. On call 8 a single
coordinate improved the corner by more than either joint trial could
manage. This improvement was also the largest absolute response among
the eight coordinate probes. Call that magnitude P.

* The first review needed a range above 4P on calls 14–64. It saw
  3.544P. The probe still led, despite a trial worse than the midpoint.
* Calls 68 and 98 set new records. The range reached 4.159P by 96 and
  4.395P by 128. Both earlier reviews for this dimension assumed the
  midpoint was at least as good as either corner.
* By 256 the range reached 6.113P. The fallback needed new records on
  at least 4% of calls 14–256. The search made nine, one short.
  Continuing along that path gave a final record on call 2,560.

The [updated rule](../../../../crates/makoto-learn/src/minimize/block.rs)
uses the existing 128-call review above 512 movable axes when no switch
is active or pending. It checks that a corner won, a probe gained P
and beat both joint trials, and its record held through 64 despite a
setback above the midpoint cost. A new low on calls 65–128 and the
usual spread and range tests must also pass. The search then starts
halfway between the box midpoint and the measured winner, using the
existing 64-batch cycle of balanced signs. No additional objective
calls are used for the decision. See the [algorithm](../../../../docs/learn-minimize.md)
and [synthetic boundary tests](../../../../crates/makoto-learn/src/minimize/tests.rs).

On 2347 the first changed input was call 129. The best cost tied
through 130 and improved on every call from 131 through 4,096.
That gives 894 better values through 1,024, 1,918 through 2,048
and 3,966 through 4,096. These counts overlap.

## Rejected alternatives and wider screen

| Trial | First hit on 2347 | Calls with a worse best cost through 4,096 |
| --- | ---: | ---: |
| [Allow nine records at 256](threshold.patch) · [results](threshold.csv.gz) | 885 | 169 |
| [Review the corner at 96](early.patch) · [results](early.csv.gz) | 589 | 22 |
| [Review at 128 with a downhill peak](extension.csv.gz) | **570** | **0** |

The first 128-call candidate allowed another axis to move the cost
farther uphill than the best probe moved it downhill. Only 2347
improved in the main sample, so we [screened](../screen_corner.sh)
10,000 more 640D instances, 10001–20000. The screen used only the
previous search's first 128 evaluations. The [recorded cost summaries](screen.csv.gz)
select all 30 matches for this broader rule, even if a switch was
already active. We ran both versions for 2,048 calls on all 30.

The [broader rule](broad.patch) reached the target on 13788 at 876
instead of 987. Its [replay](broad.csv.gz) exposed **410 worse best
values**. The best probe gained only about 0.36P. Requiring a gain
of P preserves the previous trajectory on 13788 and retains both
other improvements. We used this screen for development.

| Instance | Previous first hit | Final first hit | First lower best cost | Gap closed by 1,024 | Better / worse through 2,048 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 12850 | 987 | 740 | 138 | 54.26% → 59.41% | 1,911 / 0 |
| 13788 | 987 | 987 | — | 51.09% → 51.09% | 0 / 0 |
| 13950 | Miss | 825 | 129 | 12.93% → 54.91% | 1,920 / 0 |

In the [final follow-up](follow.csv.gz), fixed hits rose from 28 to
29 and scaled hits from 29 to 30. Instance 15393 needed 1,067 calls
in both versions. The other 9,970 screened cases have no full-budget
measurement in this experiment. The selected subset cannot estimate
the overall success rate.

## Coverage and remaining misses

The fixed cap was 1,024. The scaled cap was 3.2 times the dimension,
giving 1,024 calls at 320D and 2,048 at 640D. Means charge the full cap
for a miss. Each problem counts once regardless of timing repeats.

| Weierstrass sample | Fixed hits | Mean fixed calls | Scaled hits | Mean scaled calls |
| --- | ---: | ---: | ---: | ---: |
| Earlier 4,800 cases | 4,799 → 4,800 | 628.648 → 628.553 | 4,799 → 4,800 | 628.861 → 628.553 |
| 200 new cases | 196 → 196 | 640.230 → 640.230 | 200 → 200 | 641.655 → 641.655 |
| Main 5,000 cases | **4,995 → 4,996** | 629.111 → 629.020 | **4,999 → 5,000** | 629.373 → 629.077 |
| Separate 200 after refinement | 199 → 199 | 637.730 → 637.730 | 200 → 200 | 637.845 → 637.845 |

The main comparison matched [instances 1–1200](weier-a.csv.gz) and
[1201–2400](weier-b.csv.gz) to the previous archive. The two new blocks
cover [2401–2450](fresh.csv.gz) and [2451–2500](extra.csv.gz).
Only 2347 changed the best value at any budget. Across **7,680,000**
comparisons, 1,918 improved and none worsened. Every prior 50%, 90%
and 99% hit was retained without delay. The four fixed misses were
shared by both versions, all at 640D.

| 640D instance | Gap closed by 1,024 | First hit |
| ---: | ---: | ---: |
| 2409 | 47.83% | 1,101 |
| 2454 | 48.71% | 1,115 |
| 2457 | 49.20% | 1,118 |
| 2459 | 48.03% | 1,047 |

The [separate sample](independent.csv.gz) used instances 20001–20100
at both dimensions after the final adjustment. Both versions agreed
at all 307,200 checkpoints. The one fixed miss was 640D instance 20088,
with 49.60% closed and a first hit at 1,047. Neither sample of
new cases showed a success-rate gain. These results support a recovery
on a rare pattern, with limited evidence about its prevalence.

Additional 4,096-call controls preserved every best value on
[320D instances 1916, 2000, 2068](extension320.csv.gz) and
[640D instance 2126](extension640.csv.gz).

## Time to return on 2347

The archived experiment passed the stopping ceiling to the Rust
optimizer and timed the call through return. The [timing script](../target_time.sh)
now collects new measurements with the [Makoto solver](../coco/solver.mkt)
and `--study ninth --previous twins --current ninth`.

We alternated the order of the two versions.
The [first block](target.csv.gz) and [repeat](target-repeat.csv.gz)
each have 32 pairs. Each previous search exhausted 1,024 calls and
each updated search returned at 570.

| 32-pair block | Previous median | Updated median | Updated faster |
| --- | ---: | ---: | ---: |
| First | 1,295.16 ms | 697.80 ms | 30/32 |
| Second | 1,239.98 ms | 717.71 ms | 31/32 |
| Pooled | **1,263.57 ms** | **710.26 ms** | **61/64** |

The median of the paired updated/previous time ratios was 0.5906
(95% sign interval 0.5317–0.6401). The ratio of the pooled medians
was 0.5621. The paired median was 0.5790 with the old version first
and 0.6225 with the new version first. Timing varied on the shared host. Repeat intervals
describe noise on this instance and give no estimate of how often
other instances will improve.

In [24 additional replays](replay640.csv.gz) the timestamp at the
first hit or cap favored the update in every pair. The paired median
ratio was 0.5527. When both versions continued to 1,024, the ratio
was 0.9818 (interval 0.8379–1.0933). The clearest wall-time saving
comes from stopping sooner.

Across all 5,000 main cases, the median per-case time ratio to hit
or scaled cap was 1.0005 (95% sign interval 0.9865–1.0126). At 320D it
was 1.0093 and at 640D it was 0.9961. Each case contributed one ratio
of median times. The gain on 2347 has little effect on this statistic.

## Short-budget wall time

The optimizer now reuses the equal-span check from initialization
when preparing joint probes. For fully movable boxes up to 1,024
axes, the initial shuffle cache keeps the six most recently used
sizes. Previously, sizes six apart repeatedly overwrote the same
slot. The seventh slot for 1,025–2,048 axes and the 16 KiB limit
on packed axis indices per thread are unchanged. The shuffle uses
the same random draws and preserves the generator state.

The [input comparison](../check_inputs.mkt) reproduced **869,120**
proposals exactly on its recorded cost streams. These cover cache
boundaries, equal and mixed spans, fixed axes and full-width arithmetic.
The original Rust benchmark also checked the measured inputs and costs
before each timing experiment. The table reports those archived timings.
Reruns with the [Makoto harness](../overhead/measure.mkt) produce new
measurements.

The numbers below are median paired wall-time ratios, updated divided
by previous. A ratio below one favors the update. Each cell uses
2,400 searches per version per run. Fixed sizes have six runs. All
other rows have three. The versions alternate order after each pair
of batches. Each batch contains five searches, or ten for the
over-capacity test. Recorded Weierstrass costs isolate optimizer time.
The live shifted quadratic includes objective evaluation.

| Workload | Dimensions | 64 calls | 128 calls | 256 calls |
| --- | --- | ---: | ---: | ---: |
| Replay | 320 | 1.0014 | 1.0003 | 1.0051 |
| Replay | 640 | 1.0015 | 0.9962 | 0.9960 |
| Replay | 320–324 | 1.0118 | 1.0172 | 1.0074 |
| Replay | 640–644 | 1.0002 | 1.0110 | 1.0133 |
| Replay | 320–344 by 6 | 0.9758 | 0.9767 | 0.9845 |
| Replay | 640–664 by 6 | 0.9684 | 0.9773 | 0.9846 |
| Replay | 320–374 by 6 | 1.0037 | 0.9832 | 0.9817 |
| Replay | 640–694 by 6 | 1.0146 | 0.9663 | 0.9580 |
| Quadratic | 320 | 1.0022 | 1.0008 | 0.9998 |
| Quadratic | 640 | 1.0002 | 0.9999 | 0.9996 |
| Quadratic | 320–324 | 1.0018 | 1.0006 | 0.9998 |
| Quadratic | 640–644 | 0.9996 | 0.9992 | 0.9988 |
| Quadratic | 320–344 by 6 | 0.9934 | 0.9950 | 0.9965 |
| Quadratic | 640–664 by 6 | 0.9919 | 0.9956 | 0.9970 |
| Quadratic | 320–374 by 6 | 1.0032 | 1.0014 | 0.9998 |
| Quadratic | 640–694 by 6 | 1.0023 | 1.0014 | 1.0077 |

The largest consistent benefit was on [five sizes spaced six apart](cold.csv.gz).
They gained 1.5–3.2% on replay and 0.3–0.8% with the live quadratic.
[Repeated sizes](overhead.csv.gz) were within 0.6% of the baseline.
[Adjacent sizes](vary.csv.gz) slowed by up to 1.7% on replay. When
[ten sizes](pressure.csv.gz) exceeded the cache, replay ranged from
1.5% slower at 64 calls to 4.2% faster at 256. These results do not
support a general reduction in per-call overhead.

### Complete 128-call searches

For each dimension, 100 problems had 24 alternating pairs, followed
by a separate Weierstrass run with 12 pairs per problem. Each table
entry takes the median paired ratio per problem, then the median over
problems. Intervals use the sign test over the 100 cases. The two
order columns pool individual pairs, split by which version ran first.

| Problem | D | Ratio | 95% interval | Previous first | Updated first |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weierstrass | 320 | 0.9965 | 0.9661–1.0045 | 0.9956 | 1.0018 |
| Weierstrass | 640 | 0.9965 | 0.9600–1.0122 | 1.0068 | 1.0020 |
| Sphere | 320 | 1.0058 | 1.0057–1.0073 | 1.0058 | 1.0059 |
| Sphere | 640 | 1.0017 | 1.0008–1.0026 | 1.0017 | 1.0017 |
| Weierstrass, separate run | 320 | 0.9975 | 0.9555–1.0049 | 0.9775 | 1.0047 |
| Weierstrass, separate run | 640 | 1.0354 | 0.9389–1.1153 | 0.8994 | 1.0776 |

Pooling all 4,800 pairs gave ratios of 0.9998 for Weierstrass and
1.0035 for Sphere. Relative to the previous version, the complete
128-call searches showed no clear Weierstrass improvement and a
small Sphere slowdown. Neither search can save evaluations from
the new review before call 129.

The [first Weierstrass block](short.csv.gz), [repeat](short-repeat.csv.gz),
[second block](short-extra.csv.gz) and [separate check](short-serial.csv.gz)
use one worker per job. The [first Sphere block](sphere.csv.gz),
[repeat](sphere-repeat.csv.gz) and [second block](sphere-extra.csv.gz)
use the same instances and budgets.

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
| 20 | 0.100 | 0.651 Subplex | 0.082 | 97.364 diagonal CMA-ES |
| 40 | 0.218 | 1.614 Subplex | 0.215 | 57.015 AMM |
| 80 | 0.618 | 10.998 Subplex | 0.511 | — |
| 160 | 4.164 | 559.855 AMM | 4.279 | — |
| 320 | 22.748 | 654.116 diagonal CMA-ES | 44.667 | 877.654 diagonal CMA-ES |
| 640 | 126.889 | — | 216.661 | 1,678.553 diagonal CMA-ES |

The [four-repeat comparison](main.csv.gz) across 720 problems
had a median per-case time ratio of 1.0023 for full runs and 1.0000
to hit or cap. On 100 high-dimensional multimodal cases these ratios
were 0.9729 and 0.9980. The ten high-dimensional Weierstrass controls
measured 1.0563 and 1.0920, despite identical best values and hit counts.

In a [separate single-worker check](focus.csv.gz) with 16 alternating
pairs per case, the corresponding ratios were 1.0452 for full runs
(95% sign interval 0.9561–1.1031) and 1.0276 to hit or cap
(0.9297–1.5468). Five cases reached the target faster and five slower.
The point estimates still favor the previous version. With ten cases
and substantial timing variation, the size and direction of the
difference remain uncertain.

All 122,880 best costs tied on [80 Griewank–Rosenbrock and Lunacek
controls](family.csv.gz), with 70 fixed and 77 scaled hits. On the
other 23 functions at 640D, both versions tied on 942,080 best costs.
[Instances 2301–2310](other.csv.gz) reached 205 fixed and 214 scaled
targets. [Instances 2401–2410](other-new.csv.gz) reached 197 and 207.

## Reproduce

Run from `examples/learn-minimize/scaling`. The [archive audit](../study.sh)
uses Kamotsu, gzip and shell utilities. The live check rebuilds both
versions in a temporary directory and verifies the changed trajectories,
first balanced batches and every best cost on the three improved
cases. It also replays the original 4,096-call stall. The measurements
used Python 3.12.16 and rustc 1.95.0 on an Apple M2 Ultra.

```sh
./study.sh ninth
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
cp -R "$src" "$old"
patch -d "$old" -p1 < ninth/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner"
cp -R ninth twins "$runner/"
"$runner/study.sh" ninth --replay "$old"
```

For the input control, run
`"$runner/overhead.sh" --previous twins --check-inputs`.
To regenerate all 46 files, run `bash ninth/reproduce.sh`. The
[script](reproduce.sh) stages the optimizer, the [previous version](previous.patch)
and three rejected candidates. It runs studies sequentially. The
archived runs shared a busy host and overlapped, so absolute timings
can differ substantially.

| Optimizer source | SHA-256 |
| --- | --- |
| Previous minimize.rs | `bd879cf743a5529b39a37952eed5b3eb4e3f7b378e824294c58078aa83044676` |
| Updated minimize.rs | `f7f3f8d425eec71e78bd866be2c6854f8aaf6e6cbc9ba411f828a483ffc114e5` |
| Previous minimize/block.rs | `bf93d887f802fbb10c763d146695ec7151102a31a3e8b1e653463ee594fb6274` |
| Updated minimize/block.rs | `04fd04b571743bd27b98994c6b9c1c973c57b06d796742213358b0196c3c6fca` |
