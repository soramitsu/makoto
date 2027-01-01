# Reconsidering the switch to joint probes

Learn recovered **all six cases** in 468–962 calls. Three previously
missed even at 4,096 calls. A caller stopping at the target or 1,024
calls used 28.3% fewer evaluations across the six, and the median
paired time to return fell 24.4%. All 5,400 cases in the original
series now hit within 1,024 calls. On 400 new cases both versions
hit 392 by then. There was no clear general speedup on short
Weierstrass searches. Some isolated optimizer timings got worse.

A hit closes half the gap from the first cost at the box midpoint to
the known optimum. The optimum enters scoring only. A miss costs the
full budget. The first-hit column includes hits from longer runs.

| D | Instance | Calls to hit before → after | Gap closed at 1,024 | Gap closed at 4,096 | First changed input | First better best cost |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 640 | 2622 | 1,030 → **826** | 49.22% → 55.56% | 76.23% → 78.09% | 385 | 458 |
| 640 | 2631 | 1,098 → **962** | 48.23% → 52.92% | 73.38% → 79.45% | 385 | 604 |
| 320 | 20107 | >4,096 → **509** | 25.86% → 64.47% | 28.08% → 74.46% | 129 | 196 |
| 320 | 20187 | >4,096 → **468** | 34.71% → 68.77% | 35.12% → 80.59% | 129 | 145 |
| 640 | 20112 | >4,096 → **800** | 20.01% → 54.75% | 20.81% → 75.78% | 257 | 288 |
| 640 | 20132 | 1,149 → **843** | 47.07% → 55.59% | 69.94% → 78.36% | 385 | 452 |

![Measured progress to the 50% target on the six recovered instances](progress.svg)

## What held the search back

The [optimizer](../../../../toolchain/learn/later.mkt)
chooses when to probe many coordinates together. It estimates the
scale P from the largest absolute difference on calls 4–11 from
the best cost of the first three calls. A record is a new low. The
[review rules](../../../../docs/learn-minimize.md) use measurements
already in the log and reuse existing probe scales. No rule reads a
benchmark identifier.

**The three long stalls never tried joint probes.** At call 64 the
range of local costs since call 14 was only 3.61P, 3.77P and 3.58P
for 20107, 20187 and 20112 respectively. The usual test requires
more than 4P. A longer window showed much greater variation.

* On 320D instances 20107 and 20187, the early joint trials gained
  2.09P and 3.19P. At most one measurement on calls 65–128 beat the
  first window's best, and both runs saw a setback above P. The
  range had expanded to 6.02P and 4.41P. Learn now switches at 128
  around the best measured point. One earlier attempt[^source-reconsider-retry]
  also restarted already-exhausted probes on six coarse integer
  grids. Requiring the first window to have failed the range test
  prevented those retries.
* On 640D instance 20112 the initial gain was just 0.28P. Only five
  records on calls 14–256 failed the usual 4% progress test. Yet
  there was a 2.98P improvement and a 4.49P setback from the midpoint,
  followed by 64 calls without a record. Learn now starts halfway to
  the winner at call 257 with a 32-batch sign cycle.

**The other three runs switched at 384, then took too long to beat
the local winner.** The updated search keeps the midpoint as its
starting point and balances each coordinate's signs across 16 probes.

* On 2622 and 20132 there were no records on calls 129–192. The
  entire 129–256 span gained at most half of P, then several small
  records gained less than 2P through 384. Learn refreshes the signs
  after 32 batches.
* On 2631 each 64-call window after the first set at least four
  records. For that sustained progress Learn uses a wider radius
  and a 64-batch cycle.

A broader rule[^source-reconsider-broad] allowed any middle gain below P. It
reached the target on [20088](broad.csv.gz) in 996 calls instead of
1,047, but the best cost was worse at **1,335** budgets through 4,096.
The final rule leaves its trajectory unchanged. This is why we check
every budget in addition to the first target.

## Coverage and remaining misses

The previous release is [crossing](../crossing/README.md). We used the
six recovered cases to develop the changes and 20088 to reject a
regression. The last two groups were held out. Each range includes
320D and 640D. The fixed cap is 1,024 calls. The scaled cap is 3.2
times the dimension, giving 1,024 and 2,048 calls.

| Weierstrass sample | Fixed hits | Scaled hits |
| --- | ---: | ---: |
| 1–2700, 5,400 cases | 5,398 → **5,400** | 5,400 → 5,400 |
| 20001–20100, 200 cases | 199 → 199 | 200 → 200 |
| 20101–20200, 200 cases | 191 → **195** | 197 → **200** |
| [2701–2800](fresh.csv.gz), 200 new cases | 198 → 198 | 200 → 200 |
| [20201–20300](independent.csv.gz), 200 new cases | 194 → 194 | 200 → 200 |
| **All 6,200** | **6,180 → 6,186** | **6,197 → 6,200** |

Mean charged calls across all cases fell from 630.097 to 629.817
at the fixed cap and from 630.369 to 629.890 at the scaled cap.
Of **9,523,200** best costs after individual calls, 8,103 improved
and none worsened. No 50%, 90% or 99% hit was delayed or lost.
Across 25 extended runs at [320D](extension320.csv.gz) and
[640D](extension640.csv.gz), 22,439 of 102,400 best costs improved
and the rest tied.

| Calls | 320D hits / 3,100 | 640D hits / 3,100 |
| ---: | ---: | ---: |
| 512 | 2,339 → 2,341 | 3 → 3 |
| 640 | 2,861 → 2,863 | 122 → 122 |
| 768 | 3,061 → 3,063 | 1,290 → 1,290 |
| 896 | 3,098 → 3,100 | 2,585 → 2,588 |
| 960 | 3,098 → 3,100 | 2,931 → 2,934 |
| 1,024 | 3,098 → 3,100 | 3,082 → 3,086 |

All 14 fixed misses are at 640D. Both versions reach them by 1,169
calls. The previous samples still miss 20088, 20144, 20147, 20167,
20177 and 20187. The new ranges miss **2723, 2761, 20220, 20239,
20248, 20256, 20266 and 20287**. The 320D success on 20187 is a
separate problem from 640D 20187.

## Time to return

The archived timings used Rust. The [timing script](../target_time.sh)
now collects new measurements with the [Makoto solver](../coco/solver.mkt)
and `--study reconsider --previous crossing --current reconsider`.

[Two](target.csv.gz) [blocks](target-repeat.csv.gz) each warmed up
both builds and alternated their order in 12 pairs per case.
The clock stopped on actual return at the first hit or 1,024 calls.
All ratios divide updated time by previous time. The table gives each
build's median milliseconds and the median of paired ratios separately.
Intervals are 95% sign-test intervals. Shared machine load can affect
nearby runs, so the intervals are indicative.

| D | Instance | Previous ms | Updated ms | Faster pairs | Paired ratio | Interval |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 640 | 2622 | 395.42 | 331.35 | 18/24 | 0.8101 | 0.7398–0.9712 |
| 640 | 2631 | 391.75 | 449.75 | 11/24 | 1.0449 | 0.8248–1.2526 |
| 320 | 20107 | 252.49 | 143.46 | 18/24 | 0.4993 | 0.3116–0.9905 |
| 320 | 20187 | 210.50 | 104.70 | 23/24 | 0.5285 | 0.3824–0.7065 |
| 640 | 20112 | 394.00 | 308.31 | 20/24 | 0.7095 | 0.6047–0.8782 |
| 640 | 20132 | 470.72 | 378.96 | 21/24 | 0.8152 | 0.7440–0.9204 |

The update returned sooner in **111 of 144 pairs**. The median ratio
was 0.7563, with 0.7522 when the previous version ran first and 0.7590
in reverse order. Mean calls fell from 1,024 to 734.67.

An extra 24 pairs each for [2622](focus2622.csv.gz) and
[2631](focus2631.csv.gz) brought their combined result to **68 of 96**
faster and a median ratio of 0.8655. The individual 48-pair ratios were
0.8156 (0.7650–0.8672) and 0.9665 (0.8248–1.0699). The wall-time
change for 2631 remains inconclusive. Mean calls for these two alone
fell from 1,024 to 894.

## Short-budget wall time

The implementation computes default steps with word arithmetic where
the span fits. It clips signed shifts directly when the entire span
fits in a positive signed word. It copies each group of eight
coordinates into a reserved vector when constructing tagged probes.
The [input control](../check_inputs.mkt) matched all 869,120 proposals
across mixed, tiny, single-word and full-width spans.

The table reports the original Rust timings. Reruns with the
[Makoto harness](../overhead/measure.mkt) produce new measurements.

The benchmark checked inputs and costs, then timed the search on
recorded costs or with a live shifted quadratic.
Each cell has four runs of 2,400 searches per build, two in each Rust
module order. We alternated build order every five searches for
fixed sizes and after a pass over the sizes for varying dimensions.
The table gives median ratios over paired batches, in order of
increasing budget. Values above one indicate a slowdown.

| Dimensions | Replay 64 | Replay 128 | Replay 256 | Quadratic 64 | Quadratic 128 | Quadratic 256 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 320 | 0.9873 | 1.0074 | 1.0119 | 0.9944 | 0.9941 | 0.9942 |
| 640 | 0.9906 | 1.0200 | 1.0476 | 0.9989 | 0.9989 | 0.9986 |
| 320–324 | 1.0039 | 1.0181 | 1.0184 | 0.9961 | 0.9957 | 0.9939 |
| 640–644 | 0.9886 | 1.0141 | 1.0278 | 0.9973 | 0.9966 | 0.9976 |
| 320–344 by 6 | 0.9969 | 0.9945 | 0.9912 | 0.9972 | 0.9964 | 0.9959 |
| 640–664 by 6 | 0.9996 | 1.0072 | 0.9980 | 0.9979 | 0.9993 | 0.9967 |
| 320–374 by 6 | 1.0006 | 1.0060 | 1.0066 | 0.9992 | 0.9993 | 0.9970 |
| 640–694 by 6 | 0.9966 | 1.0028 | 0.9956 | 1.0014 | 1.0014 | 1.0034 |
| 320–434 by 6 | 0.9943 | 0.9926 | 0.9784 | 0.9991 | 0.9990 | 0.9959 |
| 640–754 by 6 | 0.9953 | 1.0004 | 0.9879 | 0.9976 | 0.9974 | 0.9974 |

**42 of 60** cells favored the update. The median across cells fell
0.25%. The quadratic improved in 27 of 30 cells. Replay improved in
15 of 30 and its median was essentially unchanged. Fixed 640D replay
at 256 calls was **4.76% slower**. A [separate repeat](fixed-normal.csv.gz)
with [reversed layout](fixed-swap.csv.gz) measured a 6.38% slowdown.
This is a real limitation for very cheap objectives.

The group copy helped when cycling through 20 dimensions, which
exceeds the shuffle cache. In separate repeats at 256 calls the
earlier iterator[^source-reconsider-flat] gave ratios of 1.0373 and 1.0310
for the two size ranges. The [final build](serial-normal.csv.gz)
and [reverse layout](serial-swap.csv.gz) gave 0.9908 and 1.0157.
The archive keeps these follow-ups separate from the 60 original
comparisons.

The full objective timings include the callback interface. Each case
had 12 pairs. The table uses the median of per-case ratios of median
times. Adjacent ratios use every pair directly.

| Full search | Cases | Ratio | 95% interval | Adjacent ratio |
| --- | ---: | ---: | ---: | ---: |
| [128-call Weierstrass, 320D and 640D](short.csv.gz) | 100 | 0.9386 | 0.8066–1.0225 | 0.9976 |
| [128-call Sphere, 320D and 640D](sphere.csv.gz) | 100 | 0.9988 | 0.9983–1.0009 | 1.0000 |
| [256-call Weierstrass, 640D](live256.csv.gz) | 50 | 1.0376 | 0.9401–1.1250 | 1.0352 |

These samples do not establish a general reduction in time at the
same evaluation count. The main observed saving comes from earlier
success.

## Other functions

The [fixed](fixed.csv.gz) and [scaled](scaled.csv.gz) comparisons
reran Makoto on 24 COCO BBOB large-scale functions at 20, 40, 80, 160,
320 and 640 dimensions. Both builds matched all 1,440 archived Makoto
results on every non-time field. The fixed suite reached 670 of 720
targets, the scaled suite 623. The median ratio for time to hit or cap
was 1.0000 in each suite. The [previous six-solver study](../crossing/README.md#six-optimizer-comparison)
provides the other solvers' results. We did not retime those solvers.

All 122,880 best costs tied on [80 Griewank–Rosenbrock and Lunacek
cases](family.csv.gz), with 70 fixed and 77 scaled hits. All 471,040
best costs tied on [230 further 640D cases](other.csv.gz) covering
the other 23 functions. Both builds hit 196 fixed and 206 scaled targets.

## Reproduce

### Path replay

From `examples/learn-minimize/scaling`, follow the
[Makoto setup](../studies/README.md#historical-path-replay) and select
`crossing` as the previous policy. To reuse measured cost vectors,
add `--cache DIR` to the path command.

```sh
work=$(mktemp -d)
./reconsider_paths.sh --study reconsider --previous crossing --out "$work/paths.csv"
gzip -dc reconsider/paths.csv.gz | cmp - "$work/paths.csv"
```

### Archive checks and live experiments

Run from `examples/learn-minimize/scaling` with the
[study tools](../studies/README.md) and a
[self-hosted seed](../../../../toolchain/README.md#start-without-rust).
The first command checks the archive. Live replay uses the
[pinned packages](../requirements.txt) and the named Makoto policies
`crossing` and `reconsider`.

```sh
./study.sh reconsider
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
. "$work/venv/bin/activate"
unset PYTHONPATH
python -m pip install -r requirements.txt
./test_scaling.sh --live
./study.sh reconsider --replay crossing
./overhead.sh --previous crossing --check-inputs
```

The live replay rebuilds both versions, reconstructs the decision
at the first altered input, checks the next 16 probes against the
expected center and radius and compares the running minimum on all
six cases through 4,096 calls.

For the 5,800 earlier problems, [the recorder](../reconsider_paths.sh)
checks the old cost sequence against the previous archive and records
a [digest and first differing call](paths.csv.gz) for each case. The
[Makoto comparison](path.mkt) regenerates the old inputs and compares
the new inputs coordinate by coordinate. It stops before assigning
a recorded cost to a different point. Identical paths have identical
costs on these deterministic objectives. We ran both versions against
COCO directly on all differing paths at [320D](replay320.csv.gz)
and [640D](replay640.csv.gz), including the [640D scaled cap](scaled640.csv.gz),
and on all new cases. This avoids billing an unchanged path twice
when checking the history. Path comparison does not measure wall time.

Run `bash reconsider/reproduce.sh` from the same directory with the
environment active to generate all 46 data files in temporary storage.
The [script](reproduce.sh) selects `crossing` and `reconsider`,
including the separate `reconsider-broad` pilot. It captures previous
costs live. During development we cached the previous costs to reuse them across builds. The original
timings used the same executable for repeated runs of each layout.
The script now rebuilds the Makoto benchmark per file, including the
`reconsider-flat` control. The archived measurements used
Python 3.12.16 and rustc 1.95.0 on an Apple M2 Ultra. Jobs overlapped on
a heavily loaded shared host. The script schedules the studies sequentially.

The reverse patch[^source-reconsider-previous] and hashes below identify the
original Rust sources. Makoto reruns produce new timings.

| Archived Rust source | SHA-256 |
| --- | --- |
| Both minimize.rs | `07acc3d79d0bff0ac986936365cbe21da754db9e6facb7867ea34709b4f87a11` |
| Previous minimize/block.rs | `f3de981a614d6b3063a9e34550605fc207525c89303c8b590c5b004758541f2e` |
| Updated minimize/block.rs | `b578ffd7c30c8b050c746abadf87f453e42b10a49526d1c73464e8ec71704aa2` |

[^source-reconsider-retry]: `git show 955093ddf:examples/learn-minimize/scaling/reconsider/retry.patch`

[^source-reconsider-broad]: `git show 955093ddf:examples/learn-minimize/scaling/reconsider/broad.patch`

[^source-reconsider-flat]: `git show 955093ddf:examples/learn-minimize/scaling/reconsider/flat.patch`

[^source-reconsider-previous]: `git show 955093ddf:examples/learn-minimize/scaling/reconsider/previous.patch`
