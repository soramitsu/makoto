# How quickly does Learn reach a target as dimension grows?

To vary **integer width** at fixed dimension, see the
[8 to 128-bit benchmark](ranges/README.md). It runs six objectives
on paired shifts, including a ridge, terraces, competing wells and a
hidden point. With 256 calls Learn now closes 90% of the gap on 2,042 of
2,496 cases, up from 1,668. Uniform random search does so on 753. The
dimensional studies below use a 48-bit grid.

**[Learn now leaves local minima on boxes of 2 to 287 axes](regions/README.md)**

On eight new landscapes, run once after the last change, it closed 90%
of the gap on 1,046 of 1,296 cases by 1,024 calls. The previous solver
hit 970 and random search 346. [Some searches got worse](regions/README.md#what-got-worse),
including early calls on smooth costs with 9–16 axes. The search for 288
or more movable axes is unchanged, so the 320D and 640D results below
still hold. Their rows at 20–160D describe the previous solver.
Run `./landscapes.sh` and `./regions.sh` to check the archives.

For arbitrary-precision integers and fitted guides, see the
[measurement instructions](../../../docs/learn-minimize.md).
`./big_trials.sh` and `./fitted.sh --summary` reproduce the archived
tables without a solver installation.

## Previous study of six recoveries across 8,600 cases

**[Six 640D Weierstrass misses now hit in 536–877 calls](ridge6/README.md)**

[Instance 20776](ridge6/README.md#why-20776-stalled) hit in 536
calls after missing through 4,096. With a 1,024-call cap the six
searches used 34.4% fewer calls and [median paired time to
return](ridge6/README.md#time-to-return) fell 33.2%. All six also
hit with an 896-call cap. Across 8,600 cases, 8,593 hit by 1,024
and all hit by the scaled limit. No best cost worsened in 13,209,600
comparisons. Both versions hit 393 of 400 fresh cases by 1,024.

[Fixed-budget timing](ridge6/README.md#short-budget-timing) was
mixed. At 640D and 256 calls the pooled native replay was 1.2%
faster on both runs, but independent libraries across six load orders
were 0.65% slower overall. Live Weierstrass timing was inconclusive.
Run `./study.sh ridge6` to check the archive or follow the
[reproduction steps](ridge6/README.md#reproduce).

## Previous study of eight recoveries across 8,200 cases

**[All eight earlier Weierstrass misses now hit in 315–894 calls](bend8/README.md)**

[320D instance 20670](bend8/README.md#why-20670-stalled) hit at
315 after missing through 4,096. Across the eight cases, stopping
at the 50% target or 1,024 calls used 28.5% fewer evaluations and
cut median paired time by 30.3%. Across 8,200 cases, 8,194 hit by
1,024 and 8,199 by the scaled limit. No best cost worsened in
12,595,200 comparisons. Both versions hit 394 of 400 fresh cases by
1,024.

At [640D and 256 calls](bend8/README.md#short-budget-timing),
native search replay was 3.1% faster and 3.4% faster on repeat.
With live Weierstrass evaluations the fixed-budget result was
inconclusive. Run `./study.sh bend8` to check the archive or
follow the [reproduction steps](bend8/README.md#reproduce).

## Previous study of seven recoveries across 7,800 cases

**[All seven earlier 640D Weierstrass misses now hit in 472–860 calls](trough7/README.md)**

[Instance 20445](trough7/README.md#why-20445-stalled) reached the
50% target in 472 calls after previously missing through 4,096.
Stopping on success or at 1,024 used 32.8% fewer evaluations and
reduced median paired time by 29.9% on the seven. Across 7,800
cases, 7,792 hit by 1,024 and 7,799 by the scaled limit. No best
cost worsened in 11,980,800 comparisons. Both solvers hit 395 of
400 held-out cases by 1,024.

At [fixed short budgets](trough7/README.md#short-budget-timing),
live Weierstrass times were inconclusive. Optimizer replay was 0.7%
faster at 320D and 64 calls and 0.9% slower at 640D and 256 calls.
Run `./study.sh trough7` to check the archive or follow the
[reproduction steps](trough7/README.md#reproduce).

## Previous study of five recoveries across 7,000 cases

**[All five earlier 640D Weierstrass misses now hit in 608–877 calls](horizon5/README.md)**

On those five cases, stopping on success or at 1,024 calls used
22.1% fewer evaluations and reduced median paired time by 19.6%.
Across 7,000 cases at 320D and 640D, 6,993 reached the target by
1,024 calls and 6,999 reached it by the scaled limit. Best cost
never worsened in 10,752,000 comparisons. Both versions had the
same seven fixed-budget misses in 400 new cases.

The [320D replay at 64 calls](horizon5/README.md#the-64-call-slowdown)
was 1.8% faster than the previous version and 1.5% faster than the
one before the slowdown. Live Weierstrass times at 64 calls were
effectively unchanged. See the [report](horizon5/README.md#reproduce)
or run `./study.sh horizon5` to check the archive.

## Previous study of fourteen recoveries across 6,600 cases

**[All 14 earlier 640D Weierstrass misses now hit in 608–931 calls](range14/README.md)**

Stopping on the target or the 1,024-call limit used 20.6% fewer
evaluations on those 14 cases. Median paired time to return fell
18.0%. Across 6,600 cases at 320D and 640D, 6,595 reached the target
by 1,024 calls and all 6,600 reached it by the scaled limit. Both
versions hit 395 of 400 new cases within the fixed limit. No best
cost worsened in 10,137,600 comparisons.

The [640D replay at 256 calls](range14/README.md#the-256-call-slowdown)
was 3.4% faster than the previous version and 1.3% faster than the
one before the slowdown. Full Weierstrass timing at 256 calls was
inconclusive. Fixed 320D replay at 64 calls slowed by 1.0%.
See the [results and reproduction steps](range14/README.md#reproduce)
or run `./study.sh range14` to check the archive.

## Previous study of six recoveries through instance 2800

**[Six Weierstrass misses now reach the target in 468–962 calls](reconsider/README.md)**

The two previous 640D misses, 2622 and 2631, now hit at 826 and
962 calls. Three cases that missed even at 4,096 now succeed by 800.
Across all six recoveries, stopping at the target or 1,024 calls
used 28.3% fewer evaluations and reduced median paired time to
return by 24.4%.

Learn reached 6,186 of 6,200 targets at 1,024 calls and all 6,200
at the scaled cap. [Both versions reached 392 of 400 new targets](reconsider/README.md#coverage-and-remaining-misses)
by 1,024. No best cost worsened in 9,523,200 comparisons.
[Short-budget timings](reconsider/README.md#short-budget-wall-time)
were mixed. Fixed 640D replay was slower at 256 calls. See the
[reproduction steps](reconsider/README.md#reproduce) or run
`./study.sh reconsider` to check the archive.

## Previous study of four misses through instance 2600

**[All four 640D Weierstrass misses now reach the target in 698–945 calls](crossing/README.md)**

On 2506, 2527, 2550 and 2554, stopping at the target or 1,024 calls
saved 19.1% of evaluations. Median paired time to return fell 21.0%.
Across 5,400 cases at 320D and 640D, 6,509 best costs improved and
none worsened in 8,294,400 comparisons. Learn hit 5,398 targets by
1,024 calls and all 5,400 at the scaled budget. The [two new
misses and a separate sample](crossing/README.md#coverage-and-remaining-misses)
show where both versions still fall short.

[Native timings](crossing/README.md#short-budget-wall-time) favored
the update in 58 of 60 configurations. Full 128-call Weierstrass
searches showed no clear speedup. See the [six-optimizer
comparison](crossing/README.md#six-optimizer-comparison) and
[reproduction steps](crossing/README.md#reproduce). Run
`./study.sh crossing` to audit the archive.

## Previous study of four misses through instance 2500

**[All four 640D Weierstrass misses now reach the target in 709–928 calls](fourlate/README.md)**

On instances 2409, 2454, 2457 and 2459, a caller stopping at the target
or 1,024 calls used 19.2% fewer evaluations. The median paired time to
return fell 21.2%. Learn reached all 5,000 earlier targets within 1,024
calls. Both versions hit 196 of 200 new targets by then. Across all
5,200 cases, 6,668 best costs improved and none worsened in 7,987,200
comparisons. All 5,200 hit at the scaled budget.

The [short native tests](fourlate/README.md#short-budget-wall-time)
favored the update in 41 of 48 configurations. Complete 128-call
Weierstrass searches showed no clear speedup. See the [six-optimizer
results](fourlate/README.md#six-optimizer-comparison) and
[reproduction steps](fourlate/README.md#reproduce). Run
`./study.sh fourlate` to audit the archive.

## Previous study of instance 2347

**[640D Weierstrass instance 2347 reached the target in 570 calls](ninth/README.md)**

Previously, 2347 missed even at 4,096 calls. The new search used
44.3% fewer evaluations than the fixed cap of 1,024. Its median
paired time to return fell 40.9%. The update preserved all earlier
targets and best values across 7,680,000 comparisons. It reached
4,996 of 5,000 targets by 1,024 and all 5,000 at the scaled budget.
Both versions had the same [four fixed misses](ninth/README.md#coverage-and-remaining-misses)
in the 200 new cases.

A [wider screen](ninth/README.md#rejected-alternatives-and-wider-screen)
exposed a regression in a candidate and two more improvements in
the final version. The [short-budget timings](ninth/README.md#short-budget-wall-time)
show faster searches for sizes six apart and small slowdowns on
some other workloads. Overall time to target or cap was unchanged.
See the [six-optimizer comparison](ninth/README.md#six-optimizer-comparison)
and [reproduction steps](ninth/README.md#reproduce). Run
`./study.sh ninth` to audit the results.

## Previous study of two misses

**[Both remaining 640D Weierstrass cases recovered](twins/README.md)**

Instances 2271 and 2277 hit on calls 693 and 829, down from 1,118
and 1,101. With a fixed cap of 1,024, they used 25.7% fewer calls
and median paired time to return fell 26.7%. All 4,600 historical
cases hit by 1,024. On 200 fresh cases both versions hit 199. No
best value worsened in 7,372,800 comparisons.

At 64 calls, changing among nearby dimensions reduced optimizer
time by 4.4–4.8%. Repeated sizes gained 0.4–1.1%. Sizes sharing
the same shuffle slot slowed some longer runs. See the
[wall times](twins/README.md#short-budget-wall-time),
[six-optimizer comparison](twins/README.md#six-optimizer-comparison)
and [reproduction steps](twins/README.md#reproduce).
Run `./study.sh twins` to audit the archives.

## Previous study of fourteen misses

**[Fourteen Weierstrass misses recovered in 498–979 calls](sweep/README.md)**

The [four cases that still missed after 4,096 calls](sweep/README.md#the-four-misses-at-4096-calls)
now hit by call 583. On all 14 the mean fixed charge fell from
1,024 to 758.86 calls and median paired time to return fell 23.0%.
Learn reached all 4,400 historical fixed targets and 198 of 200
fresh ones. No best cost worsened in 7,065,600 comparisons.

At 64 calls, optimizer time fell about 1% in both dimensions.
Complete 128-call Weierstrass searches showed no clear change.
The [timings](sweep/README.md#short-budget-wall-time) include a
separate check of the one slower case. See the [six-optimizer
comparison](sweep/README.md#six-optimizer-comparison) and
[reproduction steps](sweep/README.md#reproduce).
Run `./study.sh sweep` to audit the archives.

## Previous study of six misses

**[Six Weierstrass misses recovered in 485–911 calls](rescue/README.md)**

At 320D, 1822 and 1845 reached the 50% target on calls 485 and 519.
Previously both missed even at 4,096. Across the six reported misses
the fixed-budget mean fell from 1,024 to 743.5 evaluations. Median
paired time to return fell 23.1%. The updated search hit all 3,800
previous fixed targets. With 600 more cases, the total rose from
4,379 to 4,386 of 4,400. No best value worsened in 6,758,400 comparisons.

At 128 calls, native optimizer time fell 6.7% at 320D and 5.7% at
640D. Complete Weierstrass searches at 128 calls showed no clear
speedup. On the final 200 held-out cases both versions hit 197
fixed and 199 scaled targets. See the [timing details](rescue/README.md#short-budget-wall-time),
[six-optimizer comparison](rescue/README.md#six-optimizer-comparison)
and [reproduction steps](rescue/README.md#reproduce).
Run `./study.sh rescue` to check the archives.

## Previous study of four late 640D misses

**[All four late 640D Weierstrass cases reached the target in 809–979 calls](rebound/README.md)**

On instances 1707, 1708, 1781 and 1792 the mean fixed charge fell
from 1,024 to 877 evaluations. Median time to return fell 14.64%
over 128 pairs. Learn reached 3,794 of 3,800 fixed targets, up from
3,790. No best cost worsened across 5,836,800 comparisons. All gains
came from the four development cases. On 200 new cases both versions
hit 194 fixed targets and 198 with the scaled budget.

At 640D, recorded-cost replay took 3.67%, 5.75% and 6.73% less time
at 64, 128 and 256 calls. Changing dimension every search slowed
64-call replay by 1–2%. Complete 128-call Weierstrass timings were
effectively flat. See the [timings](rebound/README.md#short-budget-wall-time),
[six-optimizer results](rebound/README.md#six-optimizer-comparison)
and [reproduction steps](rebound/README.md#reproduce).
Run `./study.sh rebound` to check the archives.

## Previous study of eight misses

**[All eight late 640D Weierstrass cases reached the target in 761–948 calls](recall/README.md)**

At a 1,024-call cap, the eight cases used 15.25% fewer evaluations
on average. Median paired time to return fell 15.61% across 256 pairs.
Learn reached 3,596 of 3,600 fixed targets, up from 3,588, with
no worse best cost at any of 5,529,600 evaluations. All gains came
from the eight known problems. On the 200 new cases both versions
hit 196 fixed targets and all 200 with the scaled allowance.

At 128 calls, recorded-cost replay took 2.86% less time at 320D and
4.62% less at 640D. Complete 128-call searches showed no clear
speedup. See the [short-budget timings](recall/README.md#short-budget-wall-time),
[six-optimizer comparison](recall/README.md#six-optimizer-comparison)
and [reproduction steps](recall/README.md#reproduce).
Run `./study.sh recall` to audit the archives.

## Previous study of five misses

**[All five late 640D Weierstrass cases recovered in 693–894 calls](turns/README.md)**

With a 1,024-call cap the mean cost on these five fell to 793.8
evaluations. Median paired time to return fell 19.8% across 160 pairs.
Learn reached 3,392 of 3,400 targets within the fixed cap, up from
3,386, with no worse best cost at any of 5,222,400 evaluation positions.
Both versions hit 194 of 200 held-out targets and all 200 with the
scaled allowance.

At 128 calls recorded-cost replay took 1.26% less time at 320D and
0.82% less at 640D. Complete 128-call Weierstrass searches were
effectively tied. See the [timing results](turns/README.md#short-budget-wall-time)
and [six-optimizer comparison](turns/README.md#six-optimizer-comparison).
Run `./study.sh turns` to check the archives.

## Previous study of four misses

**[All four Weierstrass misses recovered in 455–744 calls](plateau/README.md)**

On 320D instance 1297, Learn now closes half the initial gap by call
455. The previous solver closed only 21.25% in 4,096 evaluations.
The three 640D cases reached the target in 625–744 calls. Median time
to hit or cap fell by 28–50% across the four. Across 2,800 problems,
6,645 best-so-far costs improved and none worsened. Both versions hit
195 of 200 new targets in 1,024 calls and all 200 with the scaled cap.

At 128 calls the native optimizer used 3.3% less time at 320D and
2.6% less at 640D when replaying recorded costs. For
[complete Weierstrass searches](plateau/README.md#short-budget-wall-time),
the median case ratio fell 3.0%, with uncertainty spanning no change.
Run `./study.sh plateau` to check the archived comparisons.

## Previous study of two misses

**[640D Weierstrass 1101 and 1129 reach the target in 846 and 860 calls](stalls/README.md)**

Learn closed half the initial gap by call 1,024 on all 2,400
previous cases. Median time to the target or cap fell by 19.8% and
23.4% on the two recoveries. Both solvers reached 196 of 200 fresh
targets by the fixed cap. Across 3,993,600 comparisons after individual
evaluations, the best cost improved 3,191 times and never worsened.
At 128 calls, replaying recorded costs reduced optimizer time by 4.7%
at 320D and 6.9% at 640D. Full Weierstrass searches had a 5.5% higher
median case time ratio, with uncertainty spanning no change.
Run `./study.sh stalls` to audit the archived comparisons.

## Previous study of 24 misses

[All 24 previous Weierstrass misses recovered](continuation/README.md)

Learn reached 50% gap closure on all 2,200 earlier problems by call 1,024.
The 24 recoveries took 455–962 calls and a median 13.2% less time to
target or cap. On 200 fresh problems both versions hit 198 within the
cap and all 200 with the scaled budget. At 128 calls the median paired
time on fresh Weierstrass cases fell 1.5%, with uncertainty spanning
no change. Run `./study.sh continuation` to check these comparisons.

The [preceding study](wide/README.md) recovered seven earlier 640D
misses and extended the original sample to 2,200 problems.

## Previous study of instances 400 and 416

The rest of this page records the earlier solver and its measurements.
The archived reverse patches identify the original changes. The
reproduction commands use the corresponding Makoto policies.

**640D Weierstrass instances 400 and 416 now reach 50% gap closure
at calls 795 and 829.** The previous solver needed 1,067 and 1,033.
All 870 Weierstrass problems through instance 435 now reach the target
within 1,024 calls. After adding 100 further development problems,
the fixed count is 965/970. Both solvers hit 98/100 on the independent
test and all 100 with the scaled budget.

At 128 calls on Weierstrass, complete runs were 1.5% faster at 640D
and 3.6% slower at 320D. Across both sizes the median time rose 0.4%.
On the 720-case fixed suite, the median paired time to target or cap
rose 0.5%. The [short runs](#wall-time-at-128-calls) show how much
the result varies with the workload and timing method.

Build the [self-hosted seed](../../../toolchain/README.md#start-without-rust)
in this checkout or set `MAKOTO_SEED` to its absolute path. The case
planner, worker planner and result writer use this seed. The older
report packages still use Kamotsu.
The [Makoto driver](bench/src/main.mkt) schedules each selected case once
and shuffles its six solvers. The [COCO adapter](coco/record.cc) runs the
Python bindings and passes raw binary64 values, timestamps and COCO counts
to the [Makoto scorer](results/src/main.mkt) after timing. It checks the
counts, computes the best cost, normalized gaps and first hits, then emits
CSV. The retraced launcher uses the original callback rounding and loader.

The [paired runner](paired.sh) uses the same scorer to compare best costs
at every evaluation. The [study runner](reconsider_trials.sh) reads the
[batch selections](results/studies.txt), with inclusive ranges, for six
historical studies. Both reuse the worker pool across cases. A worker
returns a complete validated case before its rows are appended to the file.

Select the two policies by name for a live comparison. The default
current policy is the regional search. With `--legacy-previous`, the
[Makoto solver](coco/solver.mkt) passes unsigned Q48 coordinates to the
previous callback. The host converts them to the box. The other solver
sends binary64 coordinates directly. Both receive signed objective
values on the same grid. Use the [pinned environment](requirements.txt)
and the self-hosted seed for these commands.

```sh
work=$(mktemp -d)
./paired.sh --previous recovery --current blended --legacy-previous \
    --dimensions 640 --functions 16 --instances 230 302 --scaled --out "$work/pair.csv"
sh coco/abi.sh
sh coco/test.sh --paired
sh coco/test.sh --benchmark
sh trace/test.sh
sh studies/original-check.sh
sh studies/pilot-check.sh
```

The [callback test](coco/abi.mkt) exercises the actual exported entry
points without COCO and checks midpoint and corner coordinates, signed
Q48 boundaries, nonfinite values and evaluation counts. The live checks
compare both callback paths to archived measurements.

For the six studies from Reconsider through Ridge6, the
[path and timing drivers](studies/README.md#historical-path-replay)
select the historical search policies by name. They use the self-hosted
Makoto compiler. Path replay can read cached cost vectors or collect
fresh COCO measurements.

The [target timer](studies/README.md#timing-searches-with-a-cost-ceiling)
builds two Makoto search libraries from named policies. It checks the
signed evaluation counts against each study's recorded first hits.

The [runner](benchmark.sh) compiles the [Learn solver](../../../toolchain/learn/minimize.mkt)
with the [Makoto adapter](coco/solver.mkt). A [C binding](coco/solver.c)
connects the shared library to the external objectives.
The CLI still limits numeric inputs to 256 coordinates and the budget
to 1,024 calls. The [small examples](../../../docs/learn-minimize.md)
measure checked Makoto programs.

## What counted as satisfactory?

Each solver paid for the same midpoint as call one. We recorded the
first call that closed 50%, 90% or 99% of the gap between the midpoint
cost and the known continuous optimum. The primary target is
`(best − fopt) / (f0 − fopt) ≤ 0.5`. Only the scorer used the optimum.
We charge a miss the full call budget. In applications, choose an
acceptable cost in the units of the problem. The search provides no
guarantee of global optimality.

We ran all 24 [large-scale BBOB functions](https://arxiv.org/abs/1903.06396)
at 20, 40, 80, 160, 320 and 640 dimensions, instances 11–15. Each
dimension contributes 120 problems, including 50 multimodal cases
(functions 15–24). One plan gives every solver 1,024 calls. The other
gives 3.2 calls per dimension. Both plans cover the same problems.

## What changed on instances 400 and 416?

The [previous solver](retraced/fresh.csv.gz) moved many axes together
from call 65. In each of the first three batches, the best probe
improved. Yet the third fitted center gave back more than half the
gain from the midpoint to the better of the second center and the
best probe in the third batch. The old solver kept drawing new random
groups of axes and made slow progress toward the target.

[Learn](../../../toolchain/learn/projection.mkt) now checks
for that disagreement on early starts with more than 512 movable axes.
It finishes the batch spanning call 256, keeps the latest center,
then balances the groups and varies the signs within each group.
It also takes longer steps at first and shrinks the probes more
quickly. The [search specification](../../../docs/learn-minimize.md#how-the-search-works)
gives the full conditions. They use measured costs and search state.
The solver receives no problem identifier or known optimum.

| 640D Weierstrass | Instance 400 | Instance 416 |
| --- | ---: | ---: |
| First 50% hit | 1,067 → **795** | 1,033 → **829** |
| Gap closed at 1,024 | 48.25% → **57.30%** | 49.92% → **54.75%** |
| Gap closed at 2,048 | 64.72% → **68.17%** | 65.43% → **67.11%** |
| Median ms to hit or 1,024-call cap | 677.50 → **582.82** | 507.27 → **472.21** |

The [diagnostic replay](diagnose.sh) checks the first 268 proposals,
all 16 offsets in the first changed batch and the incumbent at every
call through 2,048. Both previous searches used the full fixed budget
without reaching the target. The [timing comparison](replay-times.csv.gz)
used 24 alternating pairs on one worker. The median time to target
or cap fell 14.0% on 400 and 6.9% on 416. The new search ran faster
in 15 of 24 pairs on 400 and 19 of 24 on 416.

**Why require a large reversal?** We [screened](screen.sh) another
515 instances at 640D, comparing each proposed point through call 269.
The [pilot](screening-pilot.csv) changed six paths. Full replays found
temporary losses on five and later hits on two. Each of those six
third centers retained at least half of the early gain. Requiring a
larger loss [preserved the early proposals](screening.csv) on all
515. The [full replays](protected.csv.gz) of the six affected cases
tied after every call through 2,048. We gave up the pilot's earlier
hit on 875. The [regression ledger](regressions.md) records these
tradeoffs and the earlier recoveries, including instance 385.

## Weierstrass results

The [paired runner](paired.sh) compares best costs after every call
outside the timed region. Each problem counts once. The scaled study
gave 320D problems 1,024 calls and 640D problems 2,048. The fixed
comparison uses the first 1,024 calls. Independent fixed runs on
[400 and 416](replay-times.csv.gz) and the [fresh set](fresh-fixed.csv.gz)
agree at shared checkpoints and targets.

| Instances at both sizes | Cases | 50% hits by 1,024 | Hits by scaled cap |
| --- | ---: | ---: | ---: |
| [1–65](weierstrass.csv.gz) | 130 | 130 → 130 | 130 → 130 |
| [66–85](validation.csv.gz) | 40 | 40 → 40 | 40 → 40 |
| [86–135](holdout.csv.gz) | 100 | 100 → 100 | 100 → 100 |
| [136–485](audit.csv.gz) | 700 | 693 → 695 | 699 → 699 |
| All development cases | 970 | 963 → 965 | 969 → 969 |
| [Fresh 1,001–1,050](fresh.csv.gz) | 100 | 98 → 98 | 100 → 100 |

The 515 screened problems informed the decision rule and are excluded
from the table. Most of those runs stopped at 269. We froze the
revised solver before testing instances 1,001–1,050. On that independent
set, both versions hit at 1,115 calls on instance 1,038 and 1,064
on 1,040. All best costs tied. **The only observed gains were on the
two cases used to develop the rule.** On instances 1–435 at both sizes,
the fixed count rose from 868 to 870 of 870. Of the next 100 problems
(instances 436–485), both versions missed five fixed targets and one
scaled target, 640D instance 476.

| Cases | Mean fixed calls | Mean scaled calls | Better best costs / comparisons | Worse |
| --- | ---: | ---: | ---: | ---: |
| Development | 631.20 → 630.77 | 632.55 → 632.06 | 3,548 / 1,489,920 | 0 |
| Fresh | 647.37 → 647.37 | 648.68 → 648.68 | 0 / 153,600 | 0 |
| Combined | 632.71 → 632.32 | 634.06 → 633.62 | 3,548 / 1,643,520 | 0 |

## Wall time at 128 calls

The search rule leaves the first 128 proposals untouched. Learn now
uses a shortcut for boxes with equal spans. It computes the weighted
sums for the first three queries using the fact that the first N odd
integers sum to N². The all-zero corner always has key zero. The hash
table still checks full inputs before rejecting duplicates.

**Paired timing.** [The launcher](overhead.sh) builds a [Makoto driver](overhead/src/main.mkt)
that schedules ten COCO searches and packs their 2,560 objectives into
little-endian Q48 costs. The [callback](coco/trial.hpp) loads the previous
solver and records the raw observations. Before publishing a CSV the driver
checks every workload, budget, batch size, repeat number and measured time.
[The standalone test](overhead/test.sh) exercises the conversion and archived
trials without COCO.

The [Makoto benchmark](overhead/measure.mkt) checks every
proposal and measured cost through call 256 against the previous
solver before timing. Recorded costs come from Weierstrass instances
11–15 at each size. The live quadratic uses a weighted sum of squared
differences from five fixed shifts on the same 48-bit grid. The timer
includes model construction and destruction. Run the [paired checks](studies/README.md#paired-timings)
directly from this checkout. Fresh Makoto measurements have their own
baseline. The following ratios describe the original Rust builds.

Each cell gives two median ratios of new time to previous time.
The first pools 48 alternating pairs of 50 searches from the
[first study](overhead.csv) and 48 from its [repeat](overhead-repeat.csv).
The second uses [480 alternating pairs of five searches](overhead-short.csv)
to shorten the wait between versions. These studies include time
waiting for the CPU on a heavily shared machine. Ratios below one
favor the new version.

| Workload | D | 64 calls | 128 calls | 256 calls |
| --- | ---: | ---: | ---: | ---: |
| Recorded costs | 320 | 0.9489 / 0.9589 | 0.9765 / 1.0043 | 0.9428 / 1.0050 |
| Recorded costs | 640 | 0.9964 / 0.9441 | 0.9465 / 0.9988 | 0.7622 / 1.0244 |
| Live quadratic | 320 | 0.9922 / 0.9884 | 1.0014 / 0.9917 | 1.2017 / 1.0096 |
| Live quadratic | 640 | 0.9858 / 0.9940 | 0.9980 / 0.9989 | 1.0311 / 1.0010 |

On the recorded costs, 128-call wall time fell 2.4% and 5.4% at
320D and 640D with batches of 50. With batches of five, the same
comparisons were within 0.5% of even. The 256-call ratios were
particularly sensitive to timing. For example, the 320D quadratic
was 20.2% slower at 50 searches per sample and 1.0% slower at five.

**COCO callback timing.** Both versions call the same COCO function once per
measurement. The [recorder](coco/trial.hpp) avoids rounding work
when a finite binary64 value is already a multiple of 2⁻⁴⁸. This change
applies to all six solvers. During each synchronous search the
worker also keeps Python's interpreter lock across callbacks. Parallel
workers run in separate processes.

We timed 128 calls including setup, coordinate conversion, callbacks and
the objective. The matched rows use the updated recorder for both
optimizers. The complete comparisons give the previous optimizer its
[previous recorder and loader](retraced/benchmark.sh). Each
study ran 24 alternating pairs per problem on one worker. The first
three ratios below use per-case medians and then the median over all
100 new problems. Pooling uses 48 repeats per case. The last column
takes the median of the 4,800 adjacent time ratios directly.

| Workload | First | Repeat | Pooled | Cases faster | Adjacent pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weierstrass, matched | [1.0274](short.csv.gz) | [1.0098](short-repeat.csv.gz) | 1.0186 | 43/100 | 1.0013 |
| Weierstrass, complete | [1.0134](runtime-short.csv.gz) | [0.9978](runtime-short-repeat.csv.gz) | 1.0036 | 50/100 | 0.9985 |
| Sphere, matched | [0.9959](sphere.csv.gz) | [0.9978](sphere-repeat.csv.gz) | 0.9949 | 62/100 | 0.9986 |
| Sphere, complete | [0.9508](runtime-sphere.csv.gz) | [0.9558](runtime-sphere-repeat.csv.gz) | 0.9550 | 98/100 | 0.9539 |

With the complete runtime, 128 calls on Weierstrass took 1.5% less
time at 640D and 3.6% more at 320D. Pooling both sizes gave a median
ratio of 1.0036, with 50 wins in 100 cases. On sphere, the median
fell 4.5% and 98 cases ran faster. The short runs show a consistent
gain on the cheaper objective. They give no clear evidence of a
general speedup on Weierstrass.

## Multimodal problems and the full suite

Across both 720-case plans, no previous 50%, 90% or 99% hit was
lost or delayed. All recorded final costs tied. In the paired fixed
runs, best costs tied on all 737,280 calls. The main test cases
overlap the development instances, so we report these separately.

| Cases | Plan | 50% hits | Mean calls to hit or cap |
| --- | --- | ---: | ---: |
| 320D multimodal / 50 | Fixed | 45 | 496.78 |
| 640D multimodal / 50 | Fixed | 37 | 756.06 |
| 640D multimodal / 50 | Scaled | 43 | 934.16 |
| All / 720 | Fixed | 670 | 267.85 |
| All / 720 | Scaled | 623 | 239.23 |

The 300 multimodal problems retained 257 fixed hits and 214 scaled.
Weierstrass, Griewank–Rosenbrock and Lunacek at 320 and 640 dimensions
retained 28 of 30 hits fixed and 29 scaled. None of the reference
solvers reached 50% on those 30 fixed cases. On the [three-family
regression set](validation.csv.gz) both versions hit 110 of 120 fixed
and 117 scaled. The full 90% and 99% counts stayed at 391 and 280 fixed,
365 and 211 scaled.

### Paired time to target

These comparisons used the same adapter for both versions.
We randomized the first version per problem and reversed order
on alternate repeats. The [720 fixed pairs](paired.csv.gz) used
six repeats and three workers. The fresh fixed runs used four repeats
and two workers, the scaled runs two repeats and three workers.
Time to target charges misses the full duration. The last column
uses full duration on successes as well.

| Cases | Mean ms to hit or cap | Median time ratio | Faster | Median full-duration ratio |
| --- | ---: | ---: | ---: | ---: |
| All fixed | 53.87 → 53.89 | 1.0048 | 327/720 | 1.0077 |
| Multimodal | 117.68 → 117.95 | 1.0079 | 137/300 | 1.0142 |
| 320–640D multimodal | 324.87 → 329.75 | 1.0456 | 43/100 | 1.0381 |
| 320–640D Weierstrass in main suite | 237.14 → 303.50 | 1.2448 | 3/10 | 1.1495 |
| Same ten Weierstrass cases, one worker | 133.01 → 122.90 | 0.9749 | 5/10 | 0.9440 |
| Fresh 100 fixed | 339.19 → 336.87 | 1.0089 | 47/100 | 0.9741 |
| Fresh 100 scaled | 311.40 → 315.53 | 1.0288 | 45/100 | 1.0364 |

The median paired time to target or cap rose 0.5% on the full suite.
The 100 high-dimensional multimodal cases were 4.6% slower. The fresh
fixed and scaled medians rose 0.9% and 2.9% respectively. All these
groups had identical evaluation counts across versions.

The ten high-dimensional Weierstrass cases in the main suite
(instances 11–15) were 24.5% slower with three workers. In a
[repeat with one worker](weierstrass-serial.csv.gz) and 16 pairs
per case, the median time to target fell 2.5%. Five cases were
faster and five slower. Neither run includes instances 400 and 416.
The change of direction, host contention and small sample limit
the conclusions we can draw from these times.

## Speed against other solvers

The 60th first hit marks the point where half of **all 120 problems**
at one dimension reached 50% closure. We rank calls and times separately.
Learn reached that coverage first in elapsed time at every size in both
plans. The table uses the fixed runs, timed separately from the pairs.

| Dimensions | Learn calls | Learn time | Fastest other time | Learn hits |
| ---: | ---: | ---: | --- | ---: |
| 20 | 22 | 0.112 ms | Subplex 0.617 ms | 113 |
| 40 | 42 | 0.174 ms | Subplex 1.626 ms | 114 |
| 80 | 73 | 0.565 ms | Subplex 5.786 ms | 115 |
| 160 | 162 | 3.479 ms | AMM 322.255 ms | 113 |
| 320 | 282 | 7.995 ms | Diagonal CMA-ES 291.365 ms | 114 |
| 640 | 553 | 76.863 ms | None reached 60 | 101 |

The first three columns below count 50% hits by deadline, including
solver setup. The last column counts 50% hits on the 100 multimodal
problems at 320 and 640 dimensions. Other columns cover all 720 cases.

| Solver | 1 ms | 10 ms | 100 ms | 50% by cap | 90% by cap | 99% by cap | 320–640 multimodal |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Makoto Learn | **317** | **479** | **604** | **670** | **391** | **280** | **82** |
| AMM | 38 | 206 | 318 | 441 | 289 | 189 | 5 |
| L-SRTDE | 59 | 212 | 263 | 275 | 84 | 41 | 0 |
| Diagonal CMA-ES | 0 | 145 | 307 | 486 | 199 | 99 | 13 |
| Subplex | 137 | 283 | 381 | 404 | 258 | 155 | 0 |
| Uniform random | 44 | 75 | 83 | 86 | 20 | 14 | 0 |

Learn reached 50% earlier on 472 of 482 successes shared with
diagonal CMA-ES and 367 of 404 shared with Subplex. AMM had one
more hit at 20 dimensions. When spending the whole fixed budget,
Subplex had the shortest median duration at 320D. Learn had the
shortest medians at the other five sizes.

### Scaling the budget with dimension

The second study gave each method the limit in advance. Entries count
50% hits out of 120 problems. At 640 dimensions Learn reached 60 hits
in 94.941 ms against 1,079.771 ms for diagonal CMA-ES. Learn's 60th hit
took 553 calls in both plans. The difference in elapsed times illustrates
the variability on this shared host.

| Dimensions | 20 | 40 | 80 | 160 | 320 | 640 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Call cap | 64 | 128 | 256 | 512 | 1,024 | 2,048 |
| Makoto Learn | **93** | **100** | **99** | **105** | **114** | **112** |
| AMM | 58 | 71 | 49 | 55 | 49 | 44 |
| L-SRTDE | 28 | 26 | 30 | 16 | 7 | 6 |
| Diagonal CMA-ES | 65 | 51 | 42 | 33 | 64 | 63 |
| Subplex | 49 | 46 | 25 | 19 | 20 | 16 |
| Uniform random | 20 | 14 | 7 | 5 | 5 | 2 |

### Single-worker check

[Instance 10](serial.csv.gz) adds 144 problems outside the main tables.
At 1,024 calls Learn matched the [previous version](retraced/serial.csv.gz)
with 135 hits and 17 hits on 20 multimodal cases at 320 and 640
dimensions. Both versions averaged 245.65 calls to target or cap.
The 640D Weierstrass hit stayed at call 760. The 90% and 99% hit
counts remained at 81 and 57.

## Protocol and competitors

Each coordinate has 2⁴⁸ levels in [−5, 5], for a Cartesian product of
size 2^(48D). Changing dimension tests growth in the number of variables
at fixed resolution. The [full-width example](../../../docs/learn-minimize.md)
separately tests a single 128-bit coordinate. We clipped and rounded
continuous proposals to the nearest grid point, choosing the upper midpoint
for zero. All methods saw the same COCO value rounded to a multiple of
2⁻⁴⁸. Learn received that value as a fixed-point integer after adding
1,024 to keep it positive. Targets used the original COCO measurements.
The shared grid and relative thresholds are specific to this study.

* **AMM** used the public [0.7.0 package](https://pypi.org/project/amm-optimizer/0.7.0/)
  and default c46 portfolio. Its [2026 preprint](https://arxiv.org/abs/2611.06879)
  describes development on BBOB and tests on standard BBOB at 2–40
  dimensions with 10–1,000 calls per dimension. The largest problems here
  are outside those conditions. At 640 dimensions the default spends
  641 calls on initialization, leaving 383 of 1,024 for adaptation.
* **L-SRTDE** is a [CEC 2024 differential evolution method](https://github.com/VladimirStanovov/L-SRTDE_CEC-2024)
  that ranked highly in a [2025 comparison](https://www.mdpi.com/2227-7390/13/10/1556).
  We used [MinionPy](https://minion-py.readthedocs.io/en/latest/Algorithms.html)
  with population 32 for all dimensions so that initialization fits the
  short budgets. This is a budget-specific variant.
* **Diagonal CMA-ES** used [pycma](https://github.com/CMA-ES/pycma)
  with `CMA_diagonal=True`, initial standard deviation 2, default
  population and box bounds. [Diagonal adaptation](https://doi.org/10.1007/978-3-540-87700-4_30)
  keeps the covariance model small at high dimension.
* **Subplex** used [NLopt's bounded subspace simplex search](https://nlopt.readthedocs.io/en/latest/NLopt_Algorithms/#sbplx-based-on-subplex)
  with initial step 2. **Random** sampled each grid coordinate uniformly
  with replacement after the common start.

Every actual evaluation counted, including duplicate points. Partial
batches ended at the cap. For methods that stopped early, the last
incumbent carried forward with no further evaluations. The fixed study
used 4,419,773 calls across 4,320 trials. L-SRTDE stopped early in 38
trials and Subplex in five. The scaled study used 2,898,381 calls over
another 4,320 trials with 74 early L-SRTDE stops. The same 720 problems
appear in both studies. Earlier checkpoints describe prefixes of
each planned run. Budget-aware solvers may behave differently if started
with shorter limits.

We seeded stochastic solvers with `100000 * dimension + 100 * function + instance`
and shuffled solver order deterministically per problem. Learn has its
own fixed stream. Timers include solver setup, proposals, adapters and
sequential objective calls within batches. They exclude imports, compiling
the bridge, constructing problems, package checks and the interpreter.
First-hit timestamps are taken when a value is observed, before any
remaining batch or final solver bookkeeping. Five single-threaded workers
ran separate problems on a shared Apple M2 Ultra. Recheck latency locally
with one worker before setting a deadline.

## Reproduce

The [fixed trials](trials.csv.gz) and [scaled trials](scaled.csv.gz)
are gzipped CSV files. Each row contains a problem, solver, seed, budget,
actual calls, initial cost, optimum, best cost, duration, remaining gap
at each applicable checkpoint and the first call and elapsed microseconds
for each target. Empty first-hit fields mean the target was missed.
Paired archives also give counts of calls where the current best
cost improved or worsened relative to the previous solver. Those
counts repeat on both rows of each pair. The Makoto summaries read CSV
files up to 64 MiB after decompression. Decimal inputs to the summary
reader must fit its [bounded converter](../../../std/float_parse.spec.mkt).
The historical reports run in Makoto. Use [the study runner](studies/README.md)
for archived or freshly measured trials.

The result, target and paired timing checks use the self-hosted seed,
gzip and shell utilities. The other report checks also need a current
Kamotsu. These commands use retained inputs and synthetic observations.
With the [pinned COCO environment](studies/README.md#historical-path-replay),
`sh coco/test.sh --paired` additionally checks two live regional cases
on two workers against all archived non-time fields.

```sh
cd examples/learn-minimize/scaling
./results/check.sh
./test_scaling.sh
./timing/check.sh
./test_landscapes.sh
./regions/test.sh
./overhead/test.sh
```

For individual reports, run the following from the repository root.

```sh
cd examples/learn-minimize/scaling
./summarize.sh
./summarize.sh --scaled
./summarize.sh --functions 15 16 17 18 19 20 21 22 23 24
./compare.sh
./study.sh wide --pilot wide/unconditional.csv.gz
./study.sh ridge6
./summarize.sh retraced/trials.csv.gz
./summarize.sh --scaled retraced/scaled.csv.gz
./summarize.sh blended/trials.csv.gz
./summarize.sh --scaled blended/scaled.csv.gz
./summarize.sh recovery/trials.csv.gz
./summarize.sh --scaled recovery/scaled.csv.gz
./summarize.sh projected/trials.csv.gz
./summarize.sh --scaled projected/scaled.csv.gz
./summarize.sh ray/trials.csv.gz
./summarize.sh --scaled ray/scaled.csv.gz
./summarize.sh walsh/trials.csv.gz
./summarize.sh --scaled walsh/scaled.csv.gz
./summarize.sh adaptive/trials.csv.gz
./summarize.sh --scaled adaptive/scaled.csv.gz
./summarize.sh blocks/trials.csv.gz
./summarize.sh --scaled blocks/scaled.csv.gz
./summarize.sh baseline/trials.csv.gz
./summarize.sh --scaled baseline/scaled.csv.gz
./summarize.sh --partial serial.csv.gz
```

Run the following commands from `examples/learn-minimize/scaling`.
Build the [self-hosted compiler](../../../toolchain/README.md) first or set
`MAKOTO_SEED` to its absolute path. Live trials require a C11 compiler, a
C++17 compiler, Python 3.12 with development headers and the
[pinned packages](requirements.txt). Use the named `review` policy for this
study. The default `current` policy includes later changes. The benchmark
reports SHA-256 digests of the assembled Makoto input and callback binding.
Historical times refer to the original binaries and will differ on reruns.

The original Line source is in commit `5d3738a7`. The measured Review
`minimize.rs` digest was
`95bd57fff76eb26c03d06df1f7a0ee0b5ccdad1ef7ea8f87df87e43126687e85`
and `minimize/block.rs` was
`176ef3a16024e822b588b30d82865725d374cb6191fc0e83bb6a849361272b6a`.
The runner writes to a new file and refuses to overwrite an existing one.

```sh
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r requirements.txt
./benchmark.sh --policy review --dimensions 20 --functions 9 15 --instances 11 --out "$work/smoke.csv"
./summarize.sh --partial "$work/smoke.csv"
./benchmark.sh --policy review --workers 5 --out "$work/fixed.csv"
./benchmark.sh --policy review --workers 5 --scaled --out "$work/scaled.csv"
./benchmark.sh --policy review --workers 1 --instances 10 --out "$work/serial.csv"
./summarize.sh "$work/fixed.csv"
./summarize.sh --scaled "$work/scaled.csv"
```

The `retraced` policy implements the previous search[^source-retraced-previous].
Its source hashes for `minimize.rs` and `minimize/block.rs` are
`10b90156cf787b924338d112bc426ad88be96ab83b416ed55b0f94f3d7b2c326`
and `f564f3f9b86ac8620e2340ecbb39ebc17dcd2943f8a2aa2babe1ab3393dcc2de`.
The earlier center exchange[^source-blended-previous] has hashes
`8dc235a0cc15a4cd6161719ff404bf2ccf6de33d2acce2345ceb971625905019`
and `37ee1f427d78c0f667caa0ad48b2a60dd98958cb14c8307662ab8ca16a411a5d`.
The earlier recovery search[^source-recovery-previous] has hashes
`379d473273d9f23f048a6bfb0fd672b968db55fe821e080003a123f5d155453d`
and `716fa2429c5f9c31a93805fd131fd204ab34d14599580752e0298a2314c740dd`.
The earlier projected search[^source-projected-previous] has block hash
`36e9e89b7bede34752c9b8699793da9ae65d31c4cb62790962f1d9c6f9ee0d88`.
The earlier ray search[^source-ray-previous] has hash
`7d3a9252caa2fd1f32d9faae85213fa1b945d6905b704086aac947c66788976e`.
The earlier Walsh version[^source-walsh-previous] has hash
`d3b8a06e1200fd2f4450f15aead14cf25d254e6c921bf3d0d171ee4559a44d19`.
The adaptive[^source-adaptive-previous] and block[^source-blocks-previous]
policies have block hashes
`5529aba09deecc88f1819644ab55998d0de46e52a4201d0942a4b75ee8c39784`
and `0d6d138559061fbe9849a89e422871c81d43b01d8f3eaf15f9d449bd6ed347c9`.
The diagnostic runner selects the matching policy for each archive.
The historical diffs and hashes record the original inputs.

```sh
old=retraced
./diagnose.sh --retraced "$old"
./diagnose.sh --blended blended
./diagnose.sh --recovery recovery
./diagnose.sh --projected projected
./diagnose.sh --ray ray
./diagnose.sh --walsh walsh
./diagnose.sh --adaptive adaptive
./diagnose.sh --previous blocks

./paired.sh --previous "$old" --current review --workers 3 --repeats 6 --out "$work/paired.csv"
./paired.sh --previous "$old" --current review --workers 1 --repeats 16 --dimensions 320 640 --functions 16 --out "$work/weierstrass-serial.csv"
./paired.sh --previous "$old" --current review --workers 1 --repeats 24 --dimensions 640 --functions 16 --instances 400 416 --out "$work/replay-times.csv"
./paired.sh --previous "$old" --current review --workers 2 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 65) --out "$work/weierstrass.csv"
./paired.sh --previous "$old" --current review --workers 2 --repeats 2 --scaled --dimensions 320 640 --functions 16 19 24 --instances $(seq 66 85) --out "$work/validation.csv"
./paired.sh --previous "$old" --current review --workers 2 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 86 135) --out "$work/holdout.csv"
./paired.sh --previous "$old" --current review --workers 3 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 136 310) --out "$work/audit1.csv"
./paired.sh --previous "$old" --current review --workers 3 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 311 485) --out "$work/audit2.csv"
{ cat "$work/audit1.csv"; tail -n +2 "$work/audit2.csv"; } > "$work/audit.csv"
./paired.sh --previous "$old" --current review --workers 3 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1001 1050) --out "$work/fresh.csv"
./paired.sh --previous "$old" --current review --workers 2 --repeats 4 --dimensions 320 640 --functions 16 --instances $(seq 1001 1050) --out "$work/fresh-fixed.csv"
./paired.sh --previous "$old" --current review --workers 1 --repeats 2 --scaled --dimensions 640 --functions 16 --instances 524 558 642 866 875 953 --out "$work/protected.csv"
./screen.sh --previous "$old" --out "$work/screening.csv"
for suffix in "" "-repeat"
do
    for objective in short sphere
    do
        function_id=16
        if [ "$objective" = sphere ]; then function_id=1; fi
        ./paired.sh --previous "$old" --current review --workers 1 --budget 128 --repeats 24 --dimensions 320 640 --functions "$function_id" --instances $(seq 1001 1050) --out "$work/$objective$suffix.csv"
        ./paired.sh --previous "$old" --current review --previous-runtime --workers 1 --budget 128 --repeats 24 --dimensions 320 640 --functions "$function_id" --instances $(seq 1001 1050) --out "$work/runtime-$objective$suffix.csv"
    done
    ./overhead.sh --previous retraced --current review --out "$work/overhead$suffix.csv"
done
./overhead.sh --previous retraced --current review --short-batches --out "$work/overhead-short.csv"
./compare.sh --replay-times "$work/replay-times.csv" --paired "$work/paired.csv" --weierstrass "$work/weierstrass.csv" --validation "$work/validation.csv" --holdout "$work/holdout.csv" --audit "$work/audit.csv" --fresh "$work/fresh.csv" --fresh-fixed "$work/fresh-fixed.csv" \
    --weierstrass-serial "$work/weierstrass-serial.csv" \
    --short "$work/short.csv" --short-repeat "$work/short-repeat.csv" --sphere "$work/sphere.csv" --sphere-repeat "$work/sphere-repeat.csv" \
    --runtime-short "$work/runtime-short.csv" --runtime-short-repeat "$work/runtime-short-repeat.csv" --runtime-sphere "$work/runtime-sphere.csv" --runtime-sphere-repeat "$work/runtime-sphere-repeat.csv" \
    --overhead "$work/overhead.csv" --overhead-repeat "$work/overhead-repeat.csv" --overhead-short "$work/overhead-short.csv"
```

Use the `review-screening` policy to reproduce the [pilot](screening-pilot.csv)
with the single guard removed[^source-screening-pilot].
The screen reports the first changed proposal and replays changes through
2,048 calls. A cap of 269 means only the early proposals were compared.

```sh
./screen.sh --previous "$old" --candidate review-screening --out "$work/screening-pilot.csv"
```

The tests check the archived losses and recoveries, lost or delayed
hits at all three targets, common prefixes across budgets, reference
solvers and every paired replay. Timings vary between runs.

[^source-retraced-previous]: `git show 955093ddf:examples/learn-minimize/scaling/retraced/previous.patch`

[^source-blended-previous]: `git show 955093ddf:examples/learn-minimize/scaling/blended/previous.patch`

[^source-recovery-previous]: `git show 955093ddf:examples/learn-minimize/scaling/recovery/previous.patch`

[^source-projected-previous]: `git show 955093ddf:examples/learn-minimize/scaling/projected/previous.patch`

[^source-ray-previous]: `git show 955093ddf:examples/learn-minimize/scaling/ray/previous.patch`

[^source-walsh-previous]: `git show 955093ddf:examples/learn-minimize/scaling/walsh/previous.patch`

[^source-adaptive-previous]: `git show 955093ddf:examples/learn-minimize/scaling/adaptive/previous.patch`

[^source-blocks-previous]: `git show 955093ddf:examples/learn-minimize/scaling/blocks/previous.patch`

[^source-screening-pilot]: `git show 955093ddf:examples/learn-minimize/scaling/screening-pilot.patch`
