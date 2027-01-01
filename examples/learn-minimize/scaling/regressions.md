# Which regressions remain?

The [comparison](compare.sh) matches dimension, function and instance.
A hit closes at least 50% of the gap from the midpoint cost to the
known optimum. We check every previous 50%, 90% and 99% hit for a
delay, every recorded checkpoint for lost progress, and each final
cost even on misses. See the [main report](README.md) for timings.

## Six recoveries across 8,600 Weierstrass cases

All [six previous 640D misses](ridge6/README.md) reached the target
in 536–877 calls. On [20776](ridge6/README.md#why-20776-stalled)
two large setbacks after a productive start led to a change at
call 129. The first hit came at 536 after previously missing through
4,096. Across 13,209,600 best costs, 10,561 improved and none
worsened. No previous 50%, 90% or 99% hit was delayed.

Both versions missed [seven of 400 fresh cases](ridge6/extra640.csv.gz)
by 1,024 calls, all at 640D. Instances 3302, 3313, 3357, 3365,
20823, 20835 and 20850 hit in 1,030–1,421 calls. Their best costs
matched through 4,096.

On the six recoveries, [median paired time to return](ridge6/README.md#time-to-return)
fell 31.9% at an 896-call cap and 33.2% at 1,024. The [fixed-budget
comparison](ridge6/README.md#short-budget-timing) was mixed. At
320D and 64 calls native replay slowed by about 0.15%. At 640D
and 256 calls the main replay improved by 1.2% but the independently
built libraries were slower overall. No live short-budget interval
excluded parity.

## Eight recoveries across 8,200 Weierstrass cases

All [eight earlier misses](bend8/README.md) hit in 315–894 calls.
[320D instance 20670](bend8/README.md#why-20670-stalled) had four
measurements below the previous low but just one record. Starting
halfway back toward the midpoint at call 129 led to a hit at 315.
No prior 50%, 90% or 99% hit was delayed. Across 12,595,200
best-cost comparisons, 13,343 improved and none worsened.

Both versions missed [six of 400 fresh cases](bend8/extra640.csv.gz)
by 1,024 calls, all at 640D. Instances 3202, 3237, 3297, 20763 and
20799 hit in 1,033–1,234 calls. **20776** reached only 32.72% of the
gap by call 4,096. The best costs matched through 4,096 on all six.

On the eight recoveries, [median paired time to return](bend8/README.md#time-to-return)
fell 30.3%. At 640D and 256 calls [native replay](bend8/README.md#short-budget-timing)
was 3.1% faster and 3.4% faster on repeat. The live fixed-budget
timing was inconclusive. At 640D and 64 calls the 0.09% slowdown in
native replay reversed on repeat.

## Seven recoveries across 7,800 Weierstrass cases

All [seven earlier misses](trough7/README.md#what-changed-on-the-other-six)
hit in 472–860 evaluations. [20445](trough7/README.md#why-20445-stalled)
previously missed through 4,096. No previous 50%, 90% or 99% hit was
delayed. No best cost worsened in 11,980,800 comparisons. The
[rejected pilot](trough7/pilot.csv.gz) lost ground on 3038 and 3056.
The final version matched both previous histories through 4,096.

Both versions missed eight of the 800 additional cases by 1,024.
[640D instances 3117, 3134, 3182, 20509, 20527, 20571 and 20648](trough7/extra640.csv.gz)
first hit in 1,030–1,118 evaluations. **[320D instance 20670](trough7/extra320.csv.gz)**
closed 25.38% of the gap after 4,096 calls on both versions.

On the seven recoveries [median paired return time](trough7/README.md#time-to-return)
fell 29.9%. Fixed-budget live timings were inconclusive.
[Native replay](trough7/README.md#short-budget-timing) was 0.7% faster
at 320D and 64 calls. It slowed by 0.4–0.5% at 128 calls and by
0.5% at 320D and 0.9% at 640D at 256 calls. The 640D slowdown
repeated at 1.8%.

## Five recoveries across 7,000 Weierstrass cases

All [five earlier 640D misses](horizon5/README.md#why-the-five-searches-ran-late)
hit within 608–877 calls. The other 6,595 earlier cases retained the
same input sequences. No best cost worsened in 10,752,000 comparisons
and no earlier 50%, 90% or 99% hit was delayed. The [4,096-call checks](horizon5/README.md#evaluation-efficiency-and-coverage)
on 28 cases also showed no worse best costs.

Both versions missed 640D instances [2919, 2956 and 2986](horizon5/fresh.csv.gz)
and [20414, 20433, 20445 and 20487](horizon5/independent.csv.gz)
by 1,024 calls. Six reached the target by 1,084 calls. **20445**
closed only 27.32% of the gap [after 4,096 calls](horizon5/extension-fresh.csv.gz).

At 320D and 64 calls [native replay time](horizon5/README.md#the-64-call-slowdown)
fell 1.8% and live Weierstrass time was effectively unchanged.
Fixed 320D quadratic time rose 0.16–0.19% at 128 and 256 calls.
At 640D and 256 calls replay was 2.4% faster in the primary run
and 1.4% slower with a single code generation unit.

## Fourteen recoveries across 6,600 Weierstrass cases

All [14 earlier 640D misses](range14/README.md#why-the-searches-ran-late)
reached the target in 608–931 calls. The new solver preserved every
earlier 50%, 90% and 99% hit. No best-so-far value worsened in
10,137,600 comparisons, or in the separate 4,096-call runs on 20
previously difficult cases. On 400 new cases, both versions missed
640D instances [2806, 2807 and 2869](range14/fresh.csv.gz) and
[20328 and 20363](range14/independent.csv.gz) at the fixed limit.
All five reached the target by call 1,106.

At 256 calls, [640D replay time](range14/README.md#the-256-call-slowdown)
fell 3.4% against the previous version and 1.3% against the version
before the slowdown. Full Weierstrass times showed no clear change.
The 64-call replay at 320D slowed 1.0%. The fixed-size quadratic
controls slowed 0.08–0.31%.

## Six recoveries across 6,200 Weierstrass cases

The [new reviews](reconsider/README.md#what-held-the-search-back)
preserved every earlier hit and running minimum through the scaled cap.
The two previous 640D misses and four other cases now reach the target
by 962 calls. We rejected [a broader rule](reconsider/broad.csv.gz)
that hit sooner on 20088 but gave up progress at 1,335 budgets.
The final build ties on 20088 through 4,096 calls.

[Fourteen 640D cases](reconsider/README.md#coverage-and-remaining-misses)
still need more than 1,024 calls. Eight are from 400 new cases. Both
versions hit all 400 new targets by the scaled cap.
The [fixed 640D replay](reconsider/README.md#short-budget-wall-time)
was 4.76% slower at 256 calls and 6.38% slower in a separate repeat.
We observed no clear change on the full 256-call Weierstrass objective.

## Four misses in 5,200 Weierstrass cases

The [updated search](crossing/README.md#why-the-four-runs-fell-short)
recovered 640D instances 2506, 2527, 2550 and 2554 by 1,024 calls.
It preserved every prior 50%, 90% and 99% hit and best cost through
the scaled cap across 5,400 cases. All four improved through 4,096
calls. We rejected [a longer sign cycle](crossing/long.csv.gz) and
[a looser probe check](crossing/loose.csv.gz) because each gave up
progress at some budgets.

The [new cases](crossing/README.md#coverage-and-remaining-misses) tied.
At 640D, 2622 and 2631 reached the target in 1,030 and 1,098 calls
in both versions. In a separate 200 cases, both versions missed nine
at 1,024 calls. Even after 4,096 calls, 320D instances 20107 and 20187
and 640D instance 20112 fell short.

## Four misses in 5,000 Weierstrass cases

The [new reviews](fourlate/README.md#why-the-four-runs-fell-short)
recovered 640D instances 2409, 2454, 2457 and 2459 with no loss or
delay at any previous target. All four improved through 4,096 calls.
The [earlier switch](fourlate/early.csv.gz) and [broader condition](fourlate/broad.csv.gz)
both worsened best costs at some budgets and were rejected.

Among [200 new cases](fourlate/README.md#coverage-and-remaining-misses),
both versions missed four fixed targets at 640D. Instances 2506,
2527, 2550 and 2554 needed 1,149, 1,098, 1,098 and 1,084 calls
respectively. All 5,200 reached the scaled target. Check the
[timing results](fourlate/README.md#short-budget-wall-time) separately.

## The miss in 4,800 Weierstrass cases

The [128-call review](ninth/README.md#why-the-search-stalled) recovered
640D instance 2347 on call 570. All previous 50%, 90% and 99% hits
survived without delay. No best value worsened on the main 5,000
cases. Four new 640D cases missed the fixed cap in **both versions**.
Instances 2409, 2454, 2457 and 2459 needed 1,101, 1,115, 1,118
and 1,047 calls respectively. All 5,000 hit at the scaled cap.

A [screen of 10,000 additional starts](ninth/README.md#rejected-alternatives-and-wider-screen)
found 30 candidates. The broad pilot lost ground at 410 checkpoints
on 13788. Requiring the largest probe response to be downhill
eliminated that loss. The final rule kept the gains on 12850 and
13950. Only 15393 missed at 1,024 in the selected group. A separate
200-case check after refinement had one shared fixed miss on
640D instance 20088. These two reached the target at 1,067 and
1,047 calls. See the [timing tradeoffs](ninth/README.md#short-budget-wall-time).

## The two misses in 4,600 Weierstrass cases

The [new study](twins/README.md) recovered 640D instances 2271
and 2277 by calls 693 and 829. Both improved on every call from
149 through 2,048. The [pilots](twins/README.md#rejected-alternatives)
show why switching earlier or on weaker evidence can lose progress.
The final change preserved every previous hit and best value on
the measured problems.

Both versions missed [one fresh case](twins/README.md#coverage-and-remaining-miss).
640D instance 2347 closed 27.54% of the gap by 1,024 calls and
27.89% in the [4,096-call extension](twins/pending640.csv.gz).
Its first window missed the range check. The later review required
ten improvements and counted nine.

## The fourteen misses in 4,400 Weierstrass cases

The [four long stalls](sweep/README.md#the-four-misses-at-4096-calls)
now hit on calls 551, 498, 583 and 508. The other ten hit by call 979.
The [rejected alternatives](sweep/README.md#rejected-alternatives)
delayed earlier successes and lost two linear-slope hits. The final
change preserved every prior target and every measured best value.
The [timing study](sweep/README.md#short-budget-wall-time) includes
both measurements of the slower initial result on 1969.

On 200 [fresh cases](sweep/README.md#coverage-and-remaining-misses),
640D instance 2286 improved from 1,030 calls to 826. Two fixed misses
remain, both at 640D. The [runs](sweep/extra.csv.gz) match on every
best cost for 2271 and 2277, which hit at 1,118 and 1,101 calls.

## The six misses in 3,800 Weierstrass cases

The [previous study](rescue/README.md) recovered 320D cases 1822 and 1845
on calls 485 and 519. The four 640D cases reached the target between
809 and 911 calls. The [pilots](rescue/README.md#rejected-alternatives)
caught short-lived losses on 1906 and 2013 even though each reached
the target earlier. The final rules preserve every prior hit and
every best value through the measured budgets.

Of 600 additional cases, 14 still [miss at 1,024 calls](rescue/README.md#coverage-and-remaining-misses)
on both versions. Ten hit by 1,166. The remaining four still miss at
4,096 calls. They are [1916, 2000 and 2068 at 320D](rescue/pending320.csv.gz)
and [2126 at 640D](rescue/pending640.csv.gz).

## The four misses in 3,600 Weierstrass cases

The [previous study](rebound/README.md) recovered 640D cases 1707,
1708, 1781 and 1792 by calls 826, 809, 894 and 979. The
[rejected alternative](rebound/README.md#rejected-alternative)
would have lost a fixed hit on 230 and worsened 3,190 best values.
The final change preserved every prior success and improved 6,018
of the 5,836,800 best values compared.

Both versions missed [six new fixed targets](rebound/README.md#coverage-and-remaining-misses).
At 640D, cases 1830, 1849, 1850 and 1858 reached the target by
calls 1,098, 1,098, 1,081 and 1,047. At 320D the scaled cap is also
1,024 calls. Cases 1822 and 1845 still missed after a separate
[4,096-call extension](rebound/extended.csv.gz).

## The eight misses in 3,400 Weierstrass cases

The [earlier study](recall/README.md) recovered 640D instances 1425,
1505, 1631, 1633, 1669, 1682, 1695 and 1696. A broader rule[^source-recall-broad]
delayed the hit on 674 and hurt interim best values on 13 of 21
screened cases. The final version preserved all 5,529,600 best
values or improved them.

Both versions missed [four new targets](recall/README.md#coverage-and-remaining-misses)
at the fixed cap. Instances 1707, 1708, 1781 and 1792 at 640D reached
the target on calls 1,149, 1,132, 1,047 and 1,081 respectively.

## The five misses in 2,800 Weierstrass cases

The [new study](turns/README.md) recovered all five 640D misses.
Instances 1312, 1370, 1372, 1379 and 1398 hit on calls 860, 812, 710,
894 and 693. The [rejected candidates](turns/README.md#rejected-alternatives)
lost ground on 1446, 1493 and 1535. The final version matched every
best cost on 1446 and 1535 and moved 1493 from 1,067 to 795 calls.

The [audit](study.sh) found no lost or delayed hit across 3,400
Weierstrass problems. Both versions still missed the fixed cap on
640D development instances 1425 and 1505 and on held-out instances
1631, 1633, 1669, 1682, 1695 and 1696. All eight crossed by call
1,200. See [coverage and remaining misses](turns/README.md#coverage-and-remaining-misses).

## The four misses in 2,600 Weierstrass cases

The [plateau study](plateau/README.md) recovered instance 1297 at
320D and instances 1202, 1203 and 1209 at 640D. The 320D search
reached the target on call 455 after a single unusually good probe
had kept the previous version in local search through call 4,096.
The three 640D searches needed 625–744 calls.

On [200 fresh problems](plateau/README.md#unseen-problems), both
versions had five fixed-budget misses, all at 640D. Instances 1312,
1370, 1372, 1379 and 1398 reached the target by call 1,149. The
[comparison](study.sh) keeps these cases separate from the four
used to develop the changes.

## The two misses in 2,400 Weierstrass cases

The [earlier study](stalls/README.md) recovered 640D instances 1101
and 1129. Both versions missed the fixed cap on four of 200 new
problems. At 640D, 1202, 1203 and 1209 hit on call 1,033. At 320D,
1297 reached only 21.25% gap closure with a separate 4,096-call
budget. The [comparison](study.sh) includes a version without the
two stall checks. It worsened at least one best-so-far cost on 79
of 91 cases and delayed 16 first hits. The final optimizer retained
every earlier success without any such delay.

## The 24 misses in 2,200 Weierstrass cases

The [preceding comparison](continuation/README.md) recovered both 320D
misses and all 22 at 640D. The updated search improved 36,015
best-so-far costs across those cases and worsened none. On 200 new
problems both versions missed the fixed cap on 640D instances 1101
and 1129. They crossed the threshold on calls 1,067 and 1,030.
The [archive check](study.sh) tests earlier hits, prefix
counts, timing repeats and the other 23 functions.

## Seven fixed-budget misses in the previous 1,070 cases

The [preceding study](wide/README.md) recovered all seven by call 979.
It also completed the previously partial screen, adding 1,030 full cases
at both sizes, and tested 100 new cases. The 24 fixed-budget misses in
that expanded study also missed with the previous optimizer. The
[comparison script](study.sh) lists them by dimension and instance.
No earlier hit moved later and no best cost worsened.

The sections below document earlier versions, including the measurements
that identified the seven misses.

## Recovering the two 640D misses on instances 400 and 416

Both [previous runs](retraced/fresh.csv.gz) switched from local
search to joint probes at call 65. The best probe in each of the
first three batches improved. The fitted centers told a different
story. Each second center beat the best point from calls 1–64.
Each third center lost to the second center, the winner from before
the second center, and even the best probe in its own batch.

The table gives **gap closure by individual points**. A higher
percentage means a lower measured cost.

| Instance | Best through 64 | Best probes in batches 1, 2, 3 | Center 2 | Center 3 |
| ---: | ---: | --- | --- | --- |
| 400 | 2.36% | 5.95%, 6.72%, 8.01% | 4.74% at 98 | 2.37% at 115 |
| 416 | 5.98% | 0.06%, 3.17%, 3.67% | 8.07% at 97 | 3.32% at 114 |

On 416, the first center was provisional. Learn used the saved
evaluation at call 128. The two runs still completed 12 batches by
call 268. The [new search](../../../toolchain/learn/projection.mkt)
then kept the latest center and changed which axes moved together.
It balanced the 15 groups, varied signs within each group, and used
a larger initial step with faster decay. See the
[search specification](../../../docs/learn-minimize.md#how-the-search-works)
for the exact conditions and scales.

| 640D instance | First lower best cost | Closure at 512 | Closure at 1,024 | Closure at 2,048 | First 50% hit |
| ---: | ---: | --- | --- | --- | --- |
| 400 | 272 | 36.03% → 40.97% | 48.25% → 57.30% | 64.72% → 68.17% | 1,067 → 795 |
| 416 | 278 | 35.77% → 37.55% | 49.92% → 54.75% | 65.43% → 67.11% | 1,033 → 829 |

The [diagnosis](diagnose.sh) reconstructs the early measurements and
checks that both searches use the same first 268 proposals. It verifies
the center and all 16 offsets at the switch, then compares every
incumbent through 2,048 calls. The best cost improved after 1,777 calls
on 400 and 1,771 on 416. Every other comparison tied.

**Why wait for the batch containing call 256?** Immediately resuming
from the second center with the delayed search's recovery schedule
hit at 778 and 846. It fell behind the previous search after 213 calls
on 416. The later switch kept the early gains on both. We also tried
a weaker test for the reversal. It delayed 640D instance 388 from 744
to 812 and worsened 1,177 comparisons. The third center on that case
still beat the winner from before the second center. Keeping the
earlier winner in the test preserved the original proposals.

We selected the switch and step using these development cases. The
[next 100 problems](audit.csv.gz), instances 436–485 at both sizes,
had identical best costs at every call. All five fixed misses were at 640D. Both searches reached 50%
on 440, 446, 468 and 472 in 1,084, 1,132, 1,081 and 1,033 calls,
respectively. Instance 472 reached 49.99574% at the fixed cap. On 476
the initial joint step gained 8.68 times the largest individual probe
response. That exceeded the 8× limit for switching to the projection.
Both searches closed 23.68% at 1,024 calls and 33.64% at 2,048.

### Protecting productive fits

On 515 further 640D problems (486–1,000), the [first version](screening-pilot.csv)
changed six searches. Five had temporary losses. The first-hit counts
alone would have missed three of them.

| Instance | Earlier search, 50% call | Pilot, 50% call | Calls with worse best cost out of 2,048 |
| ---: | ---: | ---: | ---: |
| 524 | 727 | 778 | 829 |
| 558 | 727 | 676 | 1,220 |
| 642 | 880 | 812 | 92 |
| 866 | 710 | 778 | 951 |
| 875 | 727 | 659 | 0 |
| 953 | 914 | 727 | 397 |

The additional check compares the third center's improvement from
the initial midpoint to the larger gain from the second center or
best third-batch probe. On 400 and 416, the third center retained
only 30% and 41% of that gain. Each of the six cases above retained
more than half. The final rule requires a strict loss of more than
half. It compares integer costs using an overflow-safe midpoint.

The [second screen](screening.csv) checks every proposal through
call 269. The [full replay](protected.csv.gz) checks the six cases
through 2,048 calls. Retaining the prior path also gave up the
pilot's gain on 875. These cases informed the rule, so the next
independent set starts at instance 1,001.

## Earlier recovery of 640D instance 385

The [previous solver](blended/fresh.csv.gz) held off on joint probes
until call 385. Even the worst cost on calls 14–64 beat the midpoint by
52% of that window’s range. The early joint trials gained 2.80 times
the largest individual probe response, above the threshold for
shortening the wait to 256. The best point at the switch came from
call 360 and had closed 29.06% of the initial gap.

Six of the first 16 joint probes beat the midpoint. In the second
batch, 11 did. That increase kept the earlier center exchange off.
But the three fitted centers closed just 2.76%, 6.70% and 5.43% of the
gap, respectively. None of the first 51 measurements after the switch
beat the incumbent. Continuing from the third center took until call
571 to improve the incumbent, then until call 1,081 to reach 50%.

The [updated projection](../../../toolchain/learn/early.mkt)
returns to the better middle center when this reversal occurs after an
incomplete sweep. All three centers must have been measured, with
the pre-switch winner still best. The fourth batch distributes the
axes evenly across the signed directions and uses the faster decay of
the recovery search with the narrower initial radius. It reuses the
second center's measurement. The [replay](diagnose.sh) checks the
first changed call, the center and offsets of all 16 probes, and the
incumbent after every call.

| 640D instance 385 | Previous | Current |
| --- | ---: | ---: |
| Fourth batch centered on call | 435 | 418 |
| First improvement after the switch | 571 | 554 |
| First 50% hit | 1,081 | **911** |
| Gap closed by 512 | 29.06% | 29.06% |
| Gap closed by 1,024 | 47.04% | 52.69% |
| Gap closed by 2,048 | 64.56% | 68.43% |

Calls 1–435 were identical. The new best cost was lower after 1,495
of 2,048 calls and tied after the rest. In the [24 paired fixed runs](retraced/replay-times.csv.gz)
median time to hit or cap fell from 478.34 to 453.05 ms.
The old search spent the full budget on the miss.

Two simpler variants illustrate why we checked every call. Using
only the second center reached 50% at call 996 but fell behind on
136 calls. Regrouping axes while retaining the prior step schedule
hit at 1,013 but fell behind on 170. Relaxing the incomplete-sweep
condition delayed the 320D hit on instance 133 from call 707 to 780.

Of the 385 development instances at 640D, seven delayed the switch
to call 385. Instances 20, 23, 87, 204, 230 and 242 stayed on their
prior paths. **One positive case informed this rule.** On the
[100 fresh cases](retraced/fresh.csv.gz) all best costs tied at every call.
Both versions needed 1,067 and 1,033 calls on 640D instances 400
and 416. Neither problem informed the change.

## Earlier recovery of two fixed-budget misses

The [previous search](recovery/audit.csv.gz) missed 640D instance 230
by six evaluations. [Instance 302](recovery/fresh.csv.gz) needed 60
more. Both were still making occasional gains but spent long stretches
moving between fitted points without improving the best measured cost.

| Instance | Joint probes began | Last gain before cap | First 50% hit | Gap closed by 1,024 |
| ---: | ---: | ---: | ---: | ---: |
| 230 | 385 | 894 | 1,030 → 1,013 | 48.4895% → 50.2972% |
| 302 | 65 | 982 | 1,084 → 1,016 | 49.8422% → 50.1537% |

The [replay](diagnose.sh) compares every proposal in the two 1,024-call
runs. In each, the best point before the switch beat all 32 probes
from the first two batches. The number of probes beating the midpoint
declined from 15 to 14 on instance 230 and from four to three on 302.
We therefore kept the second fitted point for proposing trials and
saved its evaluation for a midpoint between two later centers.

| Instance | Skipped call | Centers in previous sequence | Midpoint measured | Calls with improved best cost | Worse |
| ---: | ---: | --- | ---: | ---: | ---: |
| 230 | 418 | 945 and 1,013 | 1,013 | 27 | 0 |
| 302 | 97 | 948 and 1,016 | 1,016 | 49 | 0 |

Every intervening proposal advanced by one call. After the midpoint,
the proposal streams aligned again. Both new points won. In the
[12-repeat timing study](blended/replay-times.csv.gz), median time to target
or cap fell from 1,010.13 to 833.78 ms on 230 and 538.73 to 528.70 ms
on 302. The shared host was heavily loaded. The two recovered targets
are the reliable part of this comparison.

A looser rule had temporary losses after the second batch, invisible
by call 128. The declining count and two-batch test guard against
discarding useful measurements. The [paired runner](paired.sh) now
counts improvements and losses at **every evaluation**, outside the
timed region. The archive tests require no losses on these runs.
This is an empirical check. A skipped center could win on a different
problem. The extra trial is independent of any stopping threshold.

At that stage, the [next 100 cases](blended/fresh.csv.gz) revealed
one fixed miss, 640D instance 385. Both versions tested then needed
1,081 evaluations. The latest search retains the gains on 230 and 302.

## Earlier recovery of three Weierstrass misses and one late hit

The [previous search](projected/holdout.csv.gz) missed three problems
in the scaled study of instances 86–135 and a fourth with the fixed
cap. The [replay](diagnose.sh) checks the archived results against both
implementations. All four pairs of runs proposed exactly the same
first 256 points. The new search began joint probes on call 257.

Let P be the largest absolute response on calls 4–11 relative to the
best of calls 1–3. R is the range of costs from call 14 through the
specified call. Wins count strict improvements over the running best
during calls 14–256. Closure is the percentage of the gap closed.

| D | Instance | R/P at 64 | R/P at 256 | Wins | Closure at 512 | Closure at 1,024 | First 50% hit |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 320 | 89 | 2.837 | 4.340 | 17 | 32.92 → 41.28 | 36.52 → 64.19 | Miss → 613 |
| 320 | 132 | 3.387 | 5.253 | 18 | 34.61 → 46.43 | 37.70 → 65.14 | Miss → 647 |
| 640 | 105 | 3.953 | 13.868 | 37 | 29.47 → 33.30 | 32.50 → 54.99 | Miss → 868 |
| 640 | 127 | 7.496 | 14.747 | 23 | 35.16 → 36.82 | 47.83 → 56.67 | 1,098 → 817 |

The first three failed the original one-time test R > 4P. Each passed
it when checked again after 256 calls and made at least ten strict
improvements. Instance 105 was still at 34.58% after 2,048 calls in
the previous search. It now closes 70.33%. Instance 127 passed the
test at call 64 but had a productive start. The worst trial in that
window beat the midpoint by 54% of R. It had been scheduled to switch
on call 385. With more than 384 axes and an initial joint gain of at
most 2P, Learn now shortens that wait by 128 calls.

## Short budgets and controls

An early experiment lowered the first threshold. It recovered the
three misses but moved a 295-call success to call 370. The later check
keeps that 295-call hit. A second experiment skipped a fitted center
too freely and lost progress at call 128 on 320D instance 139. The
final rule requires the best probe to beat the midpoint and lose to
the incumbent before reallocating the measurement.

A prototype restarted from the midpoint after 256 calls and shortened
the wait for initial gains up to 3P. It lost ground at 512 calls on
320D instances 212 and 253 and 640D instance 242. Retaining half the
incumbent displacement after most of a sweep fixed the 320D cases.
Keeping the longer wait when the initial gain exceeds 2P preserved the
640D case. Requiring improvements on 4% of the extended window also
admits 320D instance 277 with ten improvements. That case now hits at
627 calls. All these instances informed development.

These changes left the two 640D fixed misses discussed above. The
[earlier results](recovery/holdout.csv.gz) and the [archived changes](README.md)
document the intermediate versions used for replay.

## Earlier recovery of all five fixed-budget losses

This section compares the [Walsh search](walsh/trials.csv.gz) with
its [successor](ray/trials.csv.gz). Those five recoveries remain
unchanged in the new search.

The initial winner was a corner in all five cases. The cost changes on
the first eight probes were large relative to the difference between
corners. Multiplying the largest change by the dimension and dividing by
the largest corner response gave ratios from 20.16 to 225.34. All
exceeded the cutoff of 16 for considering greedy coordinate steps.

| Function | D | Instance | Start | Adaptive hit | Walsh last improvement | Walsh closed | Successor hit | Successor closed |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| Weierstrass | 80 | 11 | Upper | 188 | 402 | 49.02% | 581 | 56.42% |
| Weierstrass | 80 | 13 | Lower | 239 | 552 | 47.00% | 632 | 58.19% |
| Weierstrass | 80 | 14 | Lower | 432 | 248 | 41.35% | 835 | 50.98% |
| Weierstrass | 80 | 15 | Lower | 486 | 261 | 48.52% | 889 | 51.34% |
| Katsuura | 160 | 14 | Lower | 602 | 613 | 49.91% | 649 | 51.33% |

Hit columns give first calls. Percentages include all 1,024 calls.
The Walsh version spent 411–776 calls without a further improvement.
It kept taking small steps from the best point found by the greedy search.
The [solver](../../../toolchain/learn/blocks.mkt)
can resume the interrupted local search from its own earlier incumbent.

At 80 dimensions this happens after 416 calls. Each Weierstrass hit
came 393 calls later than in the earlier adaptive search. That delay
is the cost of first trying the greedy path, which solved 80D instance
12 on call 100. At 160 dimensions the switch comes after 848 calls.
Katsuura reached its target before that switch, using a finer step.

All 632 fixed 50% hits of the Walsh version retained their exact
call counts. All 473 original line search hits now succeed, including
the 18 lost in the first switch to block fitting. At 90% the new search
also recovers Katsuura at 40D on instance 13, reaching the target on
call 726. Two older 90% misses remain on functions 3 and 7.

## Three earlier scaled-budget losses remain

The shorter limits stop the search before the new recovery steps.
The same three cases missed in the Walsh search and both successors.

| Function | D | Instance | Cap | Adaptive hit | Current closed |
| --- | ---: | ---: | ---: | ---: | ---: |
| Schaffers F7 | 40 | 12 | 128 | 126 | 41.32% |
| Weierstrass | 80 | 11 | 256 | 188 | 48.13% |
| Weierstrass | 80 | 13 | 256 | 239 | 45.86% |

The successor retained every Walsh scaled hit and gained 24
at 50%. The joint probes added another nine. The [full report](README.md)
includes the other families, both budgets and timing measurements.

## Earlier comparisons

The original line search reached 50% gap closure on each problem in
the recovery tables below. The first block search and adaptive probes
both missed it. A dash indicates a miss.

### 1,024 calls

Recovered **all eight remaining misses**. All 18 original losses now
reach the target.

| Function | Dimensions | Instance | Line hit call | Adaptive closed | Walsh closed | Walsh hit call |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| f15 | 40 | 15 | 363 | 43.71% | 66.43% | 176 |
| f15 | 80 | 15 | 280 | 42.13% | 75.84% | 149 |
| f16 | 80 | 12 | 264 | 33.39% | 59.16% | 100 |
| f16 | 160 | 15 | 759 | 46.60% | 60.82% | 178 |
| f17 | 80 | 11 | 68 | 46.13% | 79.21% | 39 |
| f18 | 40 | 11 | 212 | 44.13% | 64.64% | 161 |
| f18 | 40 | 14 | 282 | 43.91% | 69.35% | 125 |
| f18 | 40 | 15 | 103 | 37.05% | 54.88% | 758 |

#### Walsh losses relative to adaptive probing

| Target | Function | Dimensions | Instance | Adaptive hit call | Walsh closed |
| ---: | --- | ---: | ---: | ---: | ---: |
| 50% | f16 | 80 | 11 | 188 | 49.02% |
| 50% | f16 | 80 | 13 | 239 | 47.00% |
| 50% | f16 | 80 | 14 | 432 | 41.35% |
| 50% | f16 | 80 | 15 | 486 | 48.52% |
| 50% | f23 | 160 | 14 | 602 | 49.91% |
| 90% | f3 | 40 | 13 | 999 | 88.56% |
| 90% | f7 | 40 | 12 | 997 | 81.88% |
| 90% | f23 | 40 | 13 | 483 | 84.91% |

Seven of the eight recoveries beat the original line search in calls.
The exception was f18 at 40 dimensions on instance 15. Four new misses
were on Weierstrass (f16) and one was on Katsuura (f23). The original
line search also solved f16 at 80 dimensions on instance 11. This is
the one fixed Walsh miss among the original line search's 473 hits.

### 3.2 calls per dimension

Recovered **4 of 12 remaining misses**. That brings the total
recovered from the original 18 to 10.

| Function | Dimensions | Instance | Line hit call | Adaptive closed | Walsh closed | Walsh hit call |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| f7 | 20 | 15 | 32 | 49.93% | 49.93% | – |
| f7 | 160 | 15 | 264 | 48.79% | 87.74% | 153 |
| f15 | 20 | 11 | 40 | 40.06% | 40.06% | – |
| f15 | 20 | 12 | 36 | 48.33% | 48.33% | – |
| f15 | 20 | 14 | 63 | 49.50% | 49.50% | – |
| f15 | 40 | 11 | 95 | 41.35% | 52.84% | 116 |
| f16 | 20 | 14 | 30 | 38.64% | 38.64% | – |
| f17 | 20 | 15 | 7 | 45.51% | 45.51% | – |
| f17 | 40 | 11 | 54 | 41.21% | 50.71% | 82 |
| f17 | 80 | 11 | 68 | 39.21% | 74.59% | 39 |
| f18 | 20 | 12 | 27 | 47.19% | 47.19% | – |
| f18 | 40 | 15 | 103 | 22.40% | 28.98% | – |

#### Walsh losses relative to adaptive probing

| Target | Function | Dimensions | Instance | Adaptive hit call | Walsh closed |
| ---: | --- | ---: | ---: | ---: | ---: |
| 50% | f17 | 40 | 12 | 126 | 41.32% |
| 50% | f16 | 80 | 11 | 188 | 48.13% |
| 50% | f16 | 80 | 13 | 239 | 45.86% |

The scaled plan stops at 64 calls in 20 dimensions and 128 in 40.
Of the eight scaled cases still open, one also appeared in the original
list of eight fixed-budget misses. It was f18 at 40 dimensions
on instance 15, which now reaches the target on call 758.

[^source-recall-broad]: `git show 955093ddf:examples/learn-minimize/scaling/recall/broad.patch`
