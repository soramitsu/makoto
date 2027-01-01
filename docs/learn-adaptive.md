# Adaptive expression search and generated counterexamples

For [whole-value induction](learn.md#induce-an-expression-from-whole-values),
`--ranking adaptive` compares the progress of two search orders.
`--counterexamples auto` asks the teacher for more labels after a candidate
fits. They can be used separately. The defaults remain `--ranking size`
and `--counterexamples off`.

Adaptive ranking with automatic probes produced **22/22 correct programs**
on the byte-pair suite, up from 21/22. The new search finds both operands
of `xor_half` even with probes off. On the original 32 wide
stress cases, automatic probes raised the number of fully correct
targeted panels from 24 to 32. On the expanded suite, automatic probes
passed 48/56. **Guided probes passed 56/56** by using comparisons in
the checked teacher to choose inputs for the eight full-width exceptions.

For a teacher available only through label queries,
[opaque probes](#black-box-probes-for-opaque-teachers)
passed **84/96** panels at the default limit and **88/96** with twice
the allowance. Both include all 40 structured cases. The eight remaining
singletons were recovered only with extra information. With the higher
limit and a supplied list containing the relevant scalar IDs, the
learner passed **96/96**.

With [runtime comparison feedback](#runtime-comparison-feedback) the learner
also passed **96/96** at the default limit, with no list or teacher source.
This requires a teacher that can tell the learner how the operands of
executed equality tests compare. These suites measure deliberately hidden
effects. Their pass rates depend on the mix of teachers.
On [32 teachers with multiple exceptions](#multiple-isolated-exceptions),
continuing past the first disagreement raised feedback from **0/32 to
32/32** and label-only probing from **0/32 to 8/32**.

[One comparison bit on selected queries](#one-bit-of-comparison-feedback)
also recovered **all 24** teachers missed by label-only probing, with no
input values supplied. It passed 32/32 multiple-exception panels and
96/96 wide panels. [Retrying flat sweeps](#when-parity-changes-cancel)
raised parity from 511/512 to **512/512** on a separate set of teachers.
[Further subdivision](#resolving-the-remaining-cancellations) raised it
from 51/64 to **64/64** on a cancellation stress test and from
1,023/1,024 to **1,024/1,024** on the next set. [Choosing the search
depth from the first sweep](#choosing-how-far-to-look-for-another-pair)
raised parity from 126/128 to **128/128** on another stress test and
cut calls by **45.8%** on 64 teachers with two exceptions.
[Staggered probes](#staggered-probes-for-hidden-pairs) fixed the next
two misses and cut calls by a further **42.2%** on the same 64 teachers
and **40.5%** on 256 with independent guards. [Refining shared guards
and stopping flat sweeps](#shared-guards-and-flat-sweeps) recovered the
next three misses and cut calls by **23.2%** on the 96 wide teachers.
[Staggered retries and shorter sweeps](#staggered-retries-and-shorter-sweeps)
fixed three later misses and reduced calls by **8.3%** across their
2,816 teachers and **17.25%** on the 320 two-exception controls.
[Shorter sweeps and alternating cuts](#shorter-sweeps-and-alternating-cuts)
recovered the three misses from `--unseen` with **16.0% fewer calls**
on those teachers.
The revised search also passed all **12,800** existing panels with
**4.13% fewer calls**. Full ordering feedback took fewer teacher calls.
[Refining the inner sweep](#finding-the-hidden-pair-at-seed-38125)
found all three exceptions at seed 38125 with **37.08% fewer calls**
and **56.73% fewer parity requests**. It passed the **17,024** earlier
panels with **6.10% fewer calls**.
[Three kinds of parity cancellation](#three-kinds-of-parity-cancellation)
explains how the learner recovered six more exceptions at seeds 40055,
41008 and 44085. Calls fell **6.63%** across those teachers and
**5.63%** on the new holdout. The learner passed all **19,840** earlier
panels with **5.84% fewer calls**. Both parity versions missed the same
six teachers on the holdout.
[Six missed pairs on the wide holdout](#six-missed-pairs-on-the-wide-holdout)
shows how the next search recovered all 24 exceptions on those six
teachers with **48.67% fewer calls**. It passed all **21,248**
earlier panels with **9.23% fewer calls**. Both versions missed
the same three teachers on a separate set of 1,408.
[Flat sweeps and a shared guard](#flat-sweeps-and-a-shared-guard)
explains how the learner found all nine exceptions on those three
teachers with **65.45% fewer calls**. It passed the full 1,408 with
**7.75% fewer calls** and all **22,656** existing panels with
**5.13% fewer calls**. Both parity versions missed the same seven
teachers on two further sets of 1,408.
[Seven hidden pairs](#seven-hidden-pairs) shows how the revised
sweep recovered all 28 exceptions on those seven teachers with
**45.05% fewer calls** and **43.42% fewer bit requests**. It passed
both sets in full with **7.34% fewer calls** and all **25,472**
earlier panels with **6.40% fewer calls**.
[Eight parity replays](#eight-parity-replays) recovered the next
eight teachers, finding all 30 exceptions with **52.51% fewer calls**.
Both original holdouts passed in full with **4.81% fewer calls**.
Across all **28,288** earlier panels the learner passed every one
with **2.69% fewer calls**. On two new sets both versions passed
**2,815 of 2,816** panels.
[Shared guard at seed 65042](#shared-guard-at-seed-65042) shows how
the next sweep found all three exceptions with **28.76% fewer calls**.
It passed all **31,104** earlier panels. Across **33,920** panels it
saved **305,164 calls (0.56%)**. Both versions missed the same six
teachers on the two new sets.
[Six cancelling pairs](#six-cancelling-pairs) shows how the next
sweep found all 24 exceptions on those teachers with **58.91% fewer
calls**. All **33,920** earlier panels passed. Across **36,736**
panels it saved **1,186,619 calls (2.00%)**. Both versions missed
the same eight teachers on two more sets.
[Eight parity misses on wide and shared guards](#eight-parity-misses-on-wide-and-shared-guards)
shows how the next sweep recovered all 26 exceptions with **63.17%
fewer calls**. It passed all **36,736** earlier panels and saved
**460,767 calls (0.74%)** across **39,552** panels. It passed
**2,811 of 2,816** on two new sets, up from 2,810.
[Ten cancelling pairs and four outer guards](#ten-cancelling-pairs-and-four-outer-guards)
shows how the next sweep recovered all 34 exceptions on those five
misses and five more with **18.28% fewer calls**. It passed all
**42,368** earlier panels. Across **45,184** panels it saved
**442,272 calls (0.62%)**. Both versions missed the same three
teachers on two untouched sets.

[Three cancelling pairs and deferred outer probes](#three-cancelling-pairs-and-deferred-outer-probes)
shows how the revised sweep recovered all 11 exceptions on those
three teachers with **42.89% fewer calls**. It passed all **45,184**
earlier panels and saved **538,719 calls (0.71%)** across **48,000**
panels. Both parity versions missed the same five teachers on the
two new sets.

[Adaptive interval subdivision](#adaptive-interval-subdivision)
recovered all 17 exceptions on those five teachers. It passed all
**48,000** earlier panels and used **5.59% fewer calls**
on their 8,256 two-exception teachers. Both parity versions missed
the same two teachers on 2,816 new panels.

[Shorter parity sweeps](#shorter-parity-sweeps) recovered all eight
exceptions on those two teachers. Parity passed **50,816/50,816**
earlier panels and used **1.18% fewer calls** on the 8,768
two-exception teachers. On 2,816 new panels the revised search
missed five, down from six.

[Staggered intervals and shared guards](#staggered-intervals-and-shared-guards)
recovered all 18 exceptions on those five teachers. Parity passed
**53,632/53,632** earlier panels and used **1.44% fewer calls**
on the 9,280 two-exception teachers. Both parity versions missed
the same five teachers on 2,816 new panels.

[Fewer probes after two visible changes](#fewer-probes-after-two-visible-changes)
recovered the five misses and retained all 56,443 earlier passes.
On 9,792 two-exception teachers the learner used **1.94%
fewer calls**. Both parity versions missed the same eleven teachers
on 2,816 new panels.

[Recovering eleven hidden pairs](#recovering-eleven-hidden-pairs)
retained all 59,253 previous passes and fixed all eleven misses.
On 10,304 two-exception teachers, the learner used **1.12%
fewer calls**. Both parity versions missed the same three teachers
on 2,816 new panels.

[Staggered probes for three hidden pairs](#staggered-probes-for-three-hidden-pairs)
recovered all three misses and retained all 62,077 earlier passes.
On 10,816 two-exception teachers the learner used **2.00%
fewer calls**. Both parity versions missed the same three teachers
on 2,816 new panels.

[A shorter sweep for two-exception teachers](#a-shorter-sweep-for-two-exception-teachers)
recovered the three parity misses and retained all 64,893 earlier
passes. On 11,328 two-exception teachers the learner used **2.30%
fewer calls**. The previous sweep missed seven teachers on 2,816
new panels. The revised sweep missed six.

[Six hidden pairs and a shorter sweep](#six-hidden-pairs-and-a-shorter-sweep)
recovered the six misses from the previous two sets. The learner
kept every earlier pass and saved **2.36%** of calls on
11,840 two-exception teachers. On 2,816 further teachers, misses
fell from eight to seven.

## Using the Makoto implementation

For a package, pass `--induce --ranking adaptive` to `kamotsu learn`.
The [training command](../toolchain/learn/training/ltrain_command.mkt)
calls [`lwide_fit::train`](../toolchain/learn/wide_command/lwide_fit.mkt)
for whole-value induction. [`lwide_program::learn`](../toolchain/learn/wide_command/lwide_program.mkt)
fits the expression and handles requests for more observations.
The [option parser](../toolchain/learn/package/lpkg_options.mkt) accepts
`off`, `auto`, `boundary`, `exhaustive`, `guided`, `opaque`, `feedback`
and `bit` for `--counterexamples`. The last three accept `--probe-limit`
from 65,536 through 131,072 calls. Only `opaque` accepts `--probe-values`
with a JSON file of 1 to 64 distinct `u64` values.

For an [external teacher](learn-ranking.md#checking-a-fit-with-an-external-teacher),
start a [Makoto session](../toolchain/learn/induction/checked.mkt) with
`checked::start`, `checked::guided`, `checked::opaque`, `checked::feedback`
or `checked::bit`. Whenever `checked::next` returns `bank::OPEN`, answer
the proposed row once. Use `checked::answer` for a label,
`checked::answer_orders` for a label with comparison orderings, or
`checked::answer_bit` with `Some(bit)` when `checked::requested` is true.
If the teacher cannot supply an answer, call `checked::reject`.
Only `bank::FOUND` permits `checked::publish` to return the program.

The implementation links below point to the current Makoto code. The
measurements retain the build identifiers and search schedules used
for each comparison.

## Search at equal budgets

The [Makoto study](../toolchain/learn/induction/study.mkt)
includes the [original twelve tasks](learn-ranking.md#equal-budget-search),
three guarded byte functions, five 32-bit or 64-bit compositions and
`xor_half`. It uses identical 64-row observations with counterexample
generation off. Each policy makes the same 98 intervention calls across
the suite. Every successful fit agrees with the entire unseen test grid.
The driver checks deterministic counters across three rotated runs.
The previous adaptive results are historical. The current check reproduces
the size, learned and adaptive rows at both budgets.

| Work limit per task | Ranking | Solved | Candidates | Peak classes | Total work | Exact unseen predictions |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 65,536 | Size | 15/21 | 160,460 | 2,452 | 585,653 | 982,488 |
| 65,536 | Learned | 17/21 | 94,505 | 1,523 | 384,814 | 1,113,490 |
| 65,536 | Previous adaptive | 16/21 | 125,384 | 1,231 | 475,150 | 1,047,959 |
| 65,536 | Adaptive | **19/21** | 90,862 | 855 | 365,400 | 1,244,493 |
| 16,777,216 | Size | 19/21 | 2,618,505 | 109,888 | 50,961,124 | 1,244,492 |
| 16,777,216 | Learned | 19/21 | 1,369,177 | 46,348 | 40,742,371 | 1,244,492 |
| 16,777,216 | Previous adaptive | 19/21 | 1,225,793 | 122,176 | 40,161,839 | 1,244,492 |
| 16,777,216 | Adaptive | **20/21** | 284,176 | 8,671 | 17,660,608 | 1,309,963 |

Totals include failed searches. Peak classes counts the most representatives
retained in one search attempt. The shared Apple M2 Ultra was heavily
loaded. Use the deterministic work counts for comparisons.

At full budget adaptive search reduced work by 65.3% versus size, 56.7%
versus learned and 56.0% versus previous adaptive. Two cases accounted for
almost all the improvement. Work on `bit_blend` fell from 6,022,052 to
147,662 and `xor_half` went from exhaustion to a fit in 145,970 units.
The guarded half quotient cost 467,090, up from 462,681. The smaller
budget also recovered masked XOR and bit blending. Both suites informed
development.

### How the lookup works

The two operands in `(x ^ (x >> 1u32)) +% (y ^ (y >> 1u32))` each use
five syntax nodes. Ordinary search has to reach the full eleven-node
expression in size order. After both adaptive trials stall, the
[operand lookup](../toolchain/learn/induction/search.mkt) can use the
values of one operand to look up the other. For a wrapping sum, subtract
the known operand from each target answer modulo the output width.
Look up that entire vector in the table for the output type. XOR and
both orders of wrapping subtraction have similar inverses.

The lookup starts after the conditional check in layer three. Each new
operand costs one unit per witness per attempted inverse. A fault rules
out the operand. A matching pair runs through the ordinary interpreter
and witness refinement. The fixed rankings and short trials keep their
previous traversal. No extra teacher calls are needed.

All policies exhausted the full budget on the guarded quotient XOR
remainder in this driver. The CLI uses a different stream of 128 records,
which changes the separating witnesses. Both streams are retained to
show the dependence on examples.

The test grids exhaust the two-byte domains. They sample combinations
for three bytes and mixed widths. The 32-bit and 64-bit grids cross
256 values of each input, including powers of two, neighbors, extrema
and independently seeded values. The driver removes training and
intervention rows before scoring. Counts differ when different tasks
fit.

## Generated counterexamples on wide inputs

The [external teacher interface](learn-ranking.md#checking-a-fit-with-an-external-teacher)
also works with small, mixed-width training sets. The [grid tests](../toolchain/learn/induction/grid_tests.mkt)
start one fit with four byte pairs, including a duplicate. The learner
asks for 65,533 new labels, corrects two points and agrees on all 65,536
pairs. A separate 32-bit and 64-bit pair test finds the exception at
`(83, 169)` and misses the one at `(8123, 9654)` outside its grid.
That fit reports partial coverage.

The [wide stress test](../toolchain/learn/induction/wide.mkt)
hides effects from 64 training rows. It holds adaptive ranking fixed
and runs each teacher on two widths (32 and 64) and four seeds. The
driver evaluates a [checked graph](../toolchain/learn/induction/comparisons.mkt)
for each teacher. It compares every training, probe and panel label with
both the typed Makoto teacher and an [independent reference](../toolchain/learn/induction/pairs.mkt).
Only guided mode can inspect static comparison operands.
The independent panel is never supplied to the learner. The
original panel has 5,123 targeted pairs including equal values, neighbors,
extrema, an interior point and independently generated pairs. Two new
teachers add a single exceptional pair from an independent stream. The
shift test adds 1,024 matching pairs and 1,024 neighbors. These panels can
overlap probes and measure behavior on the named cases.

| Teacher effect | Probes off | Boundary | Auto | Guided |
| --- | ---: | ---: | ---: | ---: |
| Return zero on equal inputs | 0/8 | 8/8 | 8/8 | 8/8 |
| Detect a second input of one | 0/8 | 8/8 | 8/8 | 8/8 |
| Return zero at the maximum first input | 0/8 | 8/8 | 8/8 | 8/8 |
| Change XOR only at (137, 91) | 0/8 | 0/8 | 8/8 | 8/8 |
| **Original panel total** | **0/32** | **24/32** | **32/32** | **32/32** |
| Flip one bit at a pair drawn from 1 through 255 | 0/8 | 0/8 | 8/8 | 8/8 |
| Return y when y equals x shifted right by two, otherwise zero | 0/8 | 0/8 | 8/8 | 8/8 |
| Flip one bit at a pair drawn from the full word range | 0/8 | 0/8 | 0/8 | 8/8 |
| **Expanded panel total** | **0/56** | **24/56** | **48/56** | **56/56** |

| Probe mode | Panel mistakes | Additional teacher calls | Search work | Refits | Individual corrections |
| --- | ---: | ---: | ---: | ---: | ---: |
| Off | 32,808 | 2,192 | 2,600 | 0 | 0 |
| Boundary | 8,216 | 34,496 | 1,516,877 | 24 | 0 |
| Auto | 8 | 1,596,304 | 28,660,361 | 32 | 16 |
| Guided | 0 | 49,216 | 28,660,361 | 32 | 24 |

Calls include interventions. The search counter excludes teacher calls,
coverage checks and guard construction. All 168 off, boundary and auto
runs reproduced the previous benchmark's work, queries and outcomes.

The [probe generator](../toolchain/learn/induction/probes.mkt) in the two-word study
first tries word boundaries and related fields. The latter copy or
transform a value from another field while preserving the rest of a
training row. Shift distances that reveal mistakes can become u32 literal
seeds in the resumed adaptive search. This fixed the shift case on all
eight targeted panels. The 32 runs with an early discrepancy refitted
after 792 additional calls for 32-bit pairs or 952 for 64-bit pairs.

If those probes agree with the first expression, auto checks
a complete grid of small values. On these inputs it covers 0 through 253
on both axes. These 24 runs cost 65,270 or 65,430 additional calls each.
The learner corrected 16 isolated exceptions using full-record equality
guards. In auto mode on a wide domain, guards require at most four disagreements,
strictly inside the completed grid, with all immediate neighbors correct.
The learner rechecks every cached answer. Its report keeps
`exhaustive` false. Arbitrary full-width exceptions remain a limitation
of bounded black-box testing. Use `--counterexamples boundary` when the
extra coverage does not justify the calls.

### How guided probes find a full-width pair

One teacher flips the low bit of XOR at a single pair among 2⁶⁴ or 2¹²⁸
inputs. Until that pair is queried, a black-box learner gets exactly
the same answers as it would for ordinary XOR. Increasing the sampling
budget by a small factor cannot reliably distinguish the two.

With `--counterexamples guided`, Kamotsu passes the checked Core image
and the teacher’s function index to [`operands::values`](../toolchain/learn/induction/operands.mkt).
It extracts the two comparison values in this example. The same collector
can [read a stored Core image](learn-ranking.md#reading-comparison-values-from-stored-core).
The [proposal stream](../toolchain/learn/induction/panels.mkt) first checks
boundaries and related fields. Then the guided search
tries each compatible value and zero on both axes. Every label still comes
from executing the teacher. The generator checks all eight neighbors
around the exceptional point before allowing a full-record equality
guard. It rechecks every known prediction. The validation panels and the
targeted test point play no part in constructing the probes.

For each of the eight cases this took 16 new calls after the boundary
and relationship passes, including the neighborhood checks. Across
those cases, calls fell from 522,800 to 7,104 with the same 856 units
of expression search work. Across all 56 cases guided mode saved 96.9%
of auto's additional calls by skipping the small-value grid when it
already had a discrepancy.

These results depend on visible comparison constants. The
[guidance limits](learn.md#ask-the-teacher-for-counterexamples) leave
room for missed branches and unrelated exceptions. Every wide report
retains `exhaustive: false`. Passing the panels establishes agreement
on the tested inputs only.

### Native comparison on the eight full-width cases

The [CLI driver](../examples/learn-general/adaptive.py) with `--wide`
uses the same eight exceptional pairs and the same 5,124 checks per
case. Each CLI task begins with 128 generated records. The ordinary
benchmark contract constrains only the origin. After fitting, the driver
compiles each distinct output to native code through C and compares
both the teacher and preview at full width against a Python reference.
Every published mismatch below missed exactly one pair.

| CLI mode | Published | Exact panels | Additional calls | Sum of CLI medians |
| --- | ---: | ---: | ---: | ---: |
| Previous adaptive + auto | 8/8 | 0/8 | 521,816 | 3.14 s |
| Adaptive + boundary | 8/8 | 0/8 | 8,000 | 0.75 s |
| Size + auto | 8/8 | 0/8 | 521,816 | 2.91 s |
| Learned + auto | 8/8 | 0/8 | 521,816 | 3.25 s |
| Adaptive + auto | 8/8 | 0/8 | 521,816 | 2.72 s |
| Size + guided | 8/8 | **8/8** | 10,176 | 0.83 s |
| Learned + guided | 8/8 | **8/8** | 10,176 | 0.82 s |
| Adaptive + guided | 8/8 | **8/8** | 10,176 | 0.87 s |

With probes off, all three rankings and the previous adaptive build
published ordinary XOR on all eight cases. Response memory and numeric
representation also published eight programs each and missed the same
point in each case. Graph discovery rejected all eight. Bit trees left
proof obligations open on four and rejected the other four. These
learners use their own search and query limits.

The 320 learning commands cover 12 induction configurations with three
rotated trials each and four other learners once per case. Timings are
the sums of per-case medians with six teachers in parallel, excluding
the independent native panel. The previous build was `afde3bc1` and
the guided build was `70d5f90c`. The two builds agreed on all ordinary
adaptive outputs, counts and proof results. In a separate regression
run, all 137 original byte-pair fits and failures reproduced their
previous outcomes, including 22/22 with adaptive ranking and auto.

## Black-box probes for opaque teachers

The [exploration stream](../toolchain/learn/induction/exploration.mkt)
proposes shifts, stratified samples and pairs of values near the word
limits and powers of two. Each proposal consumes allowance even when
the caller already has its label. The [neighbor checks](../toolchain/learn/induction/hints.mkt)
cross up to 64 suggested values per axis, then check the immediate
neighbors of each discrepancy. A disagreement at a diagonal neighbor
also rules out a point repair.

The [Makoto benchmark](../toolchain/learn/induction/multiple.mkt)
runs ten configurations on the same 96 tasks. It retains the original 56
and adds five families at two widths and four seeds, with independent
random streams. The learner starts with 64 training rows and uses a
[query cache](../toolchain/learn/induction/queries.mkt) for further observations.
Only guided probes can inspect the teacher's comparison constants. The list
experiments supply an unlabelled vocabulary. Feedback gets runtime comparison
orderings along with labels. A discovery means
the first expression disagreed with at least one additional observation.
A pass requires a returned program with no errors on that case's panel.
An exhausted search counts as a failure.

| Mode | Discovered | Original 56 passed | New 40 passed | All 96 passed | Additional calls | Exhausted |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Off | 0 | 0 | 0 | 0 | 2,280 | 0 |
| Boundary | 32 | 24 | 0 | 24 | 59,136 | 0 |
| Auto | 58 | 48 | 0 | 48 | 3,565,524 | 2 |
| Guided, with Core | 88 | 56 | 16 | 72 | 600,196 | 8 |
| Previous opaque | 83 | 43 | 40 | 83 | 1,814,031 | 0 |
| Opaque | 84 | 44 | 40 | **84** | 1,819,146 | 0 |
| Opaque, 131,072 limit | 88 | 48 | 40 | **88** | 3,385,071 | 0 |
| Opaque, unrelated IDs | 82 | 42 | 40 | 82 | 1,941,472 | 0 |
| Opaque, relevant IDs | 90 | 50 | 40 | 90 | 1,460,559 | 0 |
| Opaque, relevant IDs and 131,072 limit | 96 | 56 | 40 | **96** | 2,505,453 | 0 |
| Feedback, runtime orderings | 96 | 56 | 40 | **96** | 99,347 | 0 |

The previous opaque row comes from build `8f695dbe`. The other rows
describe build `bf5d612f`, before the [multiple-exception change](#multiple-isolated-exceptions).
Each fit allows 65,536 additional calls unless
marked otherwise. All have the same 16,777,216-unit enumeration limit.
Default opaque used 49.0% fewer additional calls than auto overall. On the 40
new cases it used 228,523 calls against 1,969,220 for auto, since an
early hit avoids the dense small-value grid. Guided used the fewest
calls of those three across the full suite and detected four more cases
than opaque, but failed to fit 16 of the cases it detected.

Each new family has eight cases. The panel includes the original 5,123
pairs plus targeted inputs and neighboring negatives. The threshold and
interval locations are drawn subject to being absent from training.
No case is selected using probe or test results. The learner never sees
the panel, though a probing strategy can independently query a test input.

| Hidden effect | Checks per case | Auto discovered | Guided discovered | Opaque discovered and passed |
| --- | ---: | ---: | ---: | ---: |
| Right shift by a non-power of two, with a matching second field | 6,659 | 0 | 0 | 8 |
| Single pair with each field at or one step from a power of two | 5,132 | 0 | 8 | 8 |
| Single pair near both word maxima | 5,132 | 0 | 8 | 8 |
| Threshold near the maximum | 6,147 | 8 | 8 | 8 |
| Interior interval covering 1/1,024 of one axis | 6,403 | 2 | 8 | 8 |

Auto and guided both discovered every threshold. Their fits missed
the actual transition on all eight panels. Guided also found every
interior interval but exhausted its refit budget. Opaque used 16
full-record corrections, 16 single-field interval guards and eight
conditional shifts on the new cases. It matched all 235,784 checks.
The [probe passes](learn.md#ask-the-teacher-for-counterexamples) and
the construction and testing of guards consume time outside the
expression enumeration counter.

### What resolved the 13 misses

The previous opaque build missed five small pairs and eight arbitrary
full-width pairs. No previously passing panel failed at the new default
or at the higher limit without a list. The 384 off, boundary, auto and
guided runs reproduced their previous outcomes, counts and work.

| Opaque configuration | Small pairs | Full-width pairs | Other 80 | Small grid side on u32 / u64 pairs |
| --- | ---: | ---: | ---: | ---: |
| Previous | 3/8 | 0/8 | 80/80 | 217 / 141 |
| Default | 4/8 | 0/8 | 80/80 | 217 / 161 |
| Higher limit | 8/8 | 0/8 | 80/80 | 336 / 292 |
| Unrelated IDs | 2/8 | 0/8 | 80/80 | 208 / 155 |
| Relevant IDs | 2/8 | 8/8 | 80/80 | 208 / 155 |
| Relevant IDs and higher limit | 8/8 | 8/8 | 80/80 | 330 / 285 |

**Five small pairs.** The generator reserves at least two fifths of
the calls remaining after early passes for the compact grid on pairs
of words wider than a byte. At the default limit this found one more
case. It can displace some late power-pair probes. The optional
`--probe-limit 131072` fit all eight small pairs without any input
hints. The maximum observed call count was 130,349 for this setting.
A grid side describes the completed square starting at zero when no
early probe found a discrepancy.

**Eight full-width pairs.** Ordinary XOR and XOR with a single hidden
exception give identical answers until a query hits the exception.
For a uniformly random hidden pair in a domain of size N, q distinct
queries hit it with probability q/N. Even the larger allowance found
zero of eight. Sampling provides no general way around this bound.

The assisted experiment simulates a known set of possible input IDs.
It pools the eight individual full-width values used to define the
four teachers of each width with 56 unrelated values, sorts them and
supplies the same list to all 48 tasks of that width. This deliberately
gives the learner the relevant scalar values. It gets no pairings,
field assignments, labels, source code or test panel. Each full-width
exception took 4,096 combinations plus eight neighbor checks beyond
the shared early passes. The teacher supplied every new answer.
The negative control replaced the eight IDs with other unrelated
values and kept the 56 distractors. It resolved none of these pairs.

The list costs part of the shared allowance. At the default limit both
lists displaced two small pairs relative to blind sampling. At the
higher limit with the relevant IDs, all 539,072 panel checks passed.
This result depends on obtaining useful IDs independently in deployment.
Every wide fit retains `exhaustive: false`.

### Runtime comparison feedback

Run `--induce --ranking adaptive --counterexamples feedback` for a teacher
that can expose operand orderings. The learner gets the ordinary result
plus less, equal or greater for each of the first 32 executed integer
`==` and `!=` tests, in execution order. It receives no comparison
operands, input IDs, pairing information, source or test rows. A caller
can infer comparison constants through repeated queries. Keep `opaque`
for a strictly label-only teacher.

For example, take a guard `x == a && y == b` with two unknown 64-bit
values. Hold `y` at zero and compare the ordering traces at both ends
of the `x` range. A change in direction lets the learner bisect the
range. Holding `x` at the discovered equality can make the second test
observable. A second bisection can then find `b`. Only a discrepancy
between the prediction and the teacher’s answer triggers a repair.
The learner checks immediate neighbors before
adding a point correction and checks the resulting expression against
all training and probe labels. It uses the ordinary opaque search if
the [comparison pass](../toolchain/learn/induction/ordered.mkt) finds no
disagreement. The [two-word study](../toolchain/learn/induction/feedback.mkt)
uses the same sweep through `ordered::next` and `ordered::answer`.

On the eight arbitrary pairs, the learner used **7,772** additional
calls with 64 training rows per teacher. Of these, **722** were new
calls during bisection, ranging from 47 to 124 per case. The total
includes interventions, initial probes and follow-up checks. Any call
can supply a trace. Across the full suite, bisection found 40 isolated
exceptions with 2,630 new calls. The other 56 cases used the existing
probe and repair paths. All 539,072 targeted checks passed. The largest
fit used 2,606 additional calls against the unchanged 65,536 limit.
These panels do not establish whole-domain equivalence. Execution order
can change across calls and a nonmonotone expression can hide an
equality entirely.

All 864 runs of the nine existing configurations reproduced their
previous outcomes and counters. In a separate control on the eight
full-width pairs at both query limits, ordinary XOR and the hidden
exception gave identical sequences of inputs and labels across
1,563,105 additional queries. Returning empty comparison traces also
reproduced those sequences. In a second control, 64 fresh teachers
with reversed operands or nested `!=` guards passed all 33,408 targeted
checks with comparison feedback.

### Multiple isolated exceptions

The [Makoto driver](../toolchain/learn/induction/multiple.mkt) runs
`--multiple`, `--multiple --bit`, `--fresh` and `--parity-case`. It builds
a [typed graph](../toolchain/learn/induction/comparisons.mkt) for each
teacher and checks the word widths, guard operands and branch types.
Guided search collects constants from comparisons in this graph.
Full feedback records operand orderings only at comparisons reached
during execution. For a one-bit request the teacher reduces those
orderings before caching the answer. The scoring panel also checks
the graph against separate typed functions and a coordinate lookup.

The original `--multiple` study compared builds `bf5d612f` and `49d20d88` on 32
additional teachers. Each agrees with XOR on the 64 training rows
and changes a different output bit at each of three or
four isolated pairs. The four families run at two widths on four seeds.
One family has four unrelated full-width pairs. A second uses three
pairs with the same first coordinate. A third puts one pair on a
boundary and two at arbitrary wide coordinates. The last places three
pairs within 64 steps of both unsigned maxima.

Every panel includes the original 5,123 checks, the complete three-by-three
neighborhood of each exception, reversed pairs and combinations of
coordinates from different exceptions. Success requires every prediction
on that panel to match. No mode receives an input vocabulary. Guided
search receives checked Core, feedback receives runtime comparison
orderings and the other modes receive only labels.

| Adaptive search | Previous passes | Updated passes | Previous calls | Updated calls |
| --- | ---: | ---: | ---: | ---: |
| Off | 0/32 | 0/32 | 128 | 128 |
| Boundary | 0/32 | 0/32 | 19,712 | 19,712 |
| Auto | 0/32 | 0/32 | 1,575,376 | 1,575,376 |
| Opaque | 0/32 | 8/32 | 1,100,637 | 1,126,854 |
| Opaque, 131,072 limit | 0/32 | 8/32 | 2,144,587 | 2,170,804 |
| Guided | 24/32 | **32/32** | 29,760 | 30,248 |
| Feedback | 0/32 | **32/32** | 31,524 | 36,505 |

The earlier feedback search corrected one point on each teacher. The
updated search held matched fields fixed and continued looking for
other guards, even after a boundary hit. It found 96 more discrepancies
during bisection and retained the eight found during boundary checks.
It checked all immediate neighbors and all cached labels before accepting
the 104 corrections. Bisection accounted for 7,831 new calls. Feedback
used 15.8% more calls overall, with a maximum of 1,481 per fit against
the unchanged 65,536 limit. Both guided and feedback search passed all
165,216 panel checks.

A comparison's position in the trace can change if an earlier equality
enters a different branch. This occurred on a near-maximum pair.
Checking whether earlier equalities still agree and trying the adjacent
inputs restored the search on that case. A separate run with fresh
streams and 32 seeds per family and width passed all 1,321,728 checks
on 256 additional teachers with feedback.

Label-only probing recovered all eight near-maximum cases by continuing
the current pair sweep. It still missed the arbitrary wide exceptions,
even at the higher limit. A fifth distinct disagreement disallows point
repair, as does a mismatch at an immediate neighbor. The learner can
still try a range, shifted relation or refit when supported. These
checks establish agreement on observed inputs only.

For each of the 24 label-only misses, a separate control removed every
arbitrary wide exception, retaining the boundary exception where present.
Across both limits the original and simplified teachers produced identical
sequences of inputs and labels on all 3,140,274 additional calls. Returning
empty comparison traces reproduced the same sequences. These observations
give no way to distinguish the two teachers.

#### What the 24 label-only failures reveal

On the 24 failed panels, the teacher computes XOR except at 80 pairs.
The four-pair teachers hide 32 pairs. The teachers with a shared first
coordinate hide 24. The mixed teachers expose eight boundary pairs
and hide another 16. Both opaque budgets found the eight boundary
pairs and missed the same 72 other inputs.

| Adaptive search on these 24 teachers | Panels passed | Exceptional inputs found | Additional calls |
| --- | ---: | ---: | ---: |
| Off | 0/24 | 0/80 | 96 |
| Boundary | 0/24 | 8/80 | 14,784 |
| Auto | 0/24 | 8/80 | 1,052,576 |
| Opaque | 0/24 | 8/80 | 1,048,162 |
| Opaque, 131,072 limit | 0/24 | 8/80 | 2,092,112 |
| Feedback, runtime orderings | 24/24 | 80/80 | 27,771 |
| Guided, checked Core | 24/24 | 80/80 | 22,696 |

The first five modes use point labels only. Feedback and guided search
have additional information. A found exception counts even if the fit
subsequently failed. Boundary exhausted four searches and auto exhausted
eight. Both opaque runs returned a model for every teacher.

An independent native run with 128 training records reproduced the
72 errors at both opaque budgets. Across the 123,944 checks on these
24 teachers, feedback passed every check with 36,987 additional calls
and guided search did so with 31,912. Memory and representation each
failed validation eight times and missed exceptions in all 16 published
previews. Discovery rejected all 24. Bit trees rejected 12 and left
proof obligations open on 12. Reproduce this comparison with
`adaptive.py --multiple --controls --trials 1 --probe-trials 1`, selecting
the `multi_wide`, `shared` and `mixed` families from its report.

The [paired-teacher audit](../toolchain/learn/induction/labels.mkt)
holds every exceptional input fixed and permutes which output bits flip
there. It preserves the boundary answer in the mixed family. Each side
gets its own fresh fit with the same 64 training inputs, an empty
vocabulary and a teacher that supplies only scalar labels. The audit
compares the full ordered sequence of inputs and answers, search counters
and emitted expressions.
It separately spends any unused calls on distinct blind probes, without
changing the expression. Scoring uses the original panel after both runs.
The [Makoto teachers](../toolchain/learn/induction/pairs.mkt) use separate
`u32` and `u64` functions. A coordinate lookup checks their answers on
every request and every panel row.

At both limits, changing the 72 hidden answers left the training labels,
all queries and responses, counters and generated expressions identical
for all 24 pairs of teachers. The audit added 524,702 probes at the
default limit and 1,053,616 at the higher limit. Even after these checks
the sequences were identical. There were 4,718,592 calls per side across
both budgets, counting repeated inputs across runs separately. On the
eight near-maximum controls, the fits observed different labels and
produced different expressions. Both versions passed all eight panels.

Until a query reaches a changed input, the learner sees the same answers
from both teachers. A deterministic policy then chooses the same next
query. If the entire sequence agrees, the same expression must serve
both teachers even though they require different results on the same
panel. Changing the search order can change which inputs are visited.
It cannot reliably identify an arbitrary, unqueried exception from
point labels alone.

#### Several exceptions near powers of two

A separate stress run placed each coordinate at a power of two or one
step away, using exponents from 9 through the word width minus three.
The two families used either four distinct pairs or three pairs sharing
one coordinate. Eight new seeds at each width gave 32 teachers and 112
exceptions. Neither configuration received an input list.

| Search | Panels passed | Exceptions found | Additional calls |
| --- | ---: | ---: | ---: |
| Previous opaque | 0/32 | 32 | 469,733 |
| Opaque, fixed share for small pairs | 29/32 | 107 | 922,188 |
| Opaque, release the share after a hit | **32/32** | **112** | 1,018,402 |
| Previous feedback | 0/32 | 32 | 30,559 |
| Updated feedback | **32/32** | **112** | 33,878 |

The intermediate build `72da240d` kept two fifths of the remaining
queries for small inputs even after finding an exception. Three u64
teachers had more exceptions later in the power sweep. The updated
learner can finish that sweep with the unused calls. It still limits
exploration to 46,000 proposals. Label-only probing used at most 45,622
additional calls per fit. Both updated modes passed all 165,344 checks.
Without an initial hit, the learner keeps the original reservation.

#### Compiled previews

The CLI comparison used 128 training rows and ran ten configurations
three times per teacher, rotating their order for 960 learning commands.
The table sums the median learning times per teacher with six jobs on
a heavily loaded Apple M2 Ultra. The separate native check compiled each
distinct preview and compared it with the teacher and an independent
point lookup. Use the query counts for a more reproducible comparison.

| Adaptive search | Panels passed | Additional calls | Sum of medians |
| --- | ---: | ---: | ---: |
| Previous opaque | 0/32 | 1,108,439 | 15.43 s |
| Opaque | 8/32 | 1,134,656 | 14.89 s |
| Opaque, 131,072 limit | 8/32 | 2,173,072 | 25.53 s |
| Previous guided | 24/32 | 42,048 | 11.76 s |
| Guided | **32/32** | 42,536 | 10.41 s |
| Previous feedback | 0/32 | 43,812 | 8.57 s |
| Feedback | **32/32** | 48,793 | 10.04 s |

Feedback and guided search generated identical sources on all 32 teachers.
Feedback used at most 1,865 calls per fit and passed all 165,216 native
checks. Ordinary adaptive search, boundary probes and auto each passed
zero complete panels.

An additional run of `--multiple --controls --trials 1 --probe-trials 1`
on `72da240d` included four other learners with their own limits.
Memory and representation each failed validation eight times and
missed every exception on the other 24 panels. Discovery rejected all
32 tasks. Bit trees left proof obligations open on the 16 u32 tasks
and rejected the 16 u64 tasks. The final build reproduced all 224
induction results and counters on these teachers.

#### Cost on the original suites

The updated learner retained every outcome and mismatch count across
the 960 original wide fits. The eight full-width singletons still
required 7,772 additional calls with feedback. The 96 feedback panels
passed all 539,072 checks.

| Mode | Panels passed in both builds | Previous calls | Updated calls |
| --- | ---: | ---: | ---: |
| Opaque | 84/96 | 1,819,146 | 1,956,344 |
| Opaque, 131,072 limit | 88/96 | 3,385,071 | 3,522,269 |
| Guided | 72/96 | 600,196 | 600,212 |
| Feedback | 96/96 | 99,347 | 99,283 |

Finishing pair sweeps increased default opaque queries by 7.5% overall.
The cost is concentrated on singletons near powers and unsigned maxima.
On the ten structured CLI teachers, adaptive opaque queries rose from
49,595 to 96,181. Feedback used 16,767 calls, down from 16,775.
Both still passed all ten. The 110 structured, 137 byte-pair and 136
full-width CLI commands retained all shared outcomes, generated sources,
validation results and proof counts. All 126 equal-budget search results
and counters matched. The compiler builds include unrelated standard
library changes. The Rust comparison used the same driver and teacher
dependencies with both versions of the learner.

The [self-hosted reports](../toolchain/learn/induction/wide.txt) reproduce
all four updated call totals. Enabling `--bit` leaves the 960 original
rows unchanged and adds 96 passing parity rows. The current schedule
uses 186,755 calls and 100,019 bits. Replaying the earlier schedule
reproduced the historical 186,759 calls and 100,021 bits. Only three
parity rows changed, for the 32-bit `power_pair` seeds 73 and 5197 and
the 64-bit `wide_pair` seed 8279.

### One bit of comparison feedback

Run `--induce --ranking adaptive --counterexamples bit` to ask for just
one boolean alongside selected labels. The teacher counts how often the
left operand was less than the right among the first 32 executed
`==` and `!=` tests on machine integers up to 64 bits. It returns true
if that count is odd. An empty trace gives false. The learner chooses
when to request the bit. It receives no operands, guard identifiers,
trace length, candidate values or source code. A teacher must be able
to observe its comparisons.

The [package learner](../toolchain/learn/wide_command/lwide_program.mkt)
uses [`lwide_teacher::query`](../toolchain/learn/wide_command/lwide_teacher.mkt)
for ordinary labels in bit mode. On a bit request, `lwide_teacher::compared`
collects the orderings and the learner reduces them to parity. The
[two-word study](../toolchain/learn/induction/bit.mkt) drives the same
[probe schedule](../toolchain/learn/induction/bit_probe.mkt). The bit count
measures extra information delivered to the search.

For a guard like `x == a && y == b`, sweeping `x` across `a` can flip
the bit even when every label so far agrees with the candidate. The
[search](../toolchain/learn/induction/bit_axis.mkt) bisects a change
and tries each adjacent value of `x` while sweeping `y`. Only the
teacher's label determines whether the prediction is wrong. The usual
neighbor and cached-label checks still apply to all point corrections.
The bit can reveal a constant over many calls.

The [paired-teacher audit](#what-the-24-label-only-failures-reveal)
shows why the recorded labels alone leave the hidden answers ambiguous.
One bit is the smallest nonconstant fixed-width addition to a response.
The result does not rule out a different label-only policy hitting these
particular points, or a different search using fewer bits in total.

#### Which bit worked?

The Rust driver ran the same 24 teachers with 64 training rows each.
The last four rows use identical search code. Only the rule for computing
the boolean changes. Calls include interventions and follow-up checks.

| Teacher information | Panels passed | Exceptions found | Additional calls | Extra comparison responses |
| --- | ---: | ---: | ---: | ---: |
| Labels, opaque | 0/24 | 8/80 | 1,048,162 | None |
| Labels, opaque at twice the limit | 0/24 | 8/80 | 2,092,112 | None |
| Guided, checked Core | 24/24 | 80/80 | 22,696 | Reads source comparisons |
| Full orderings | 24/24 | 80/80 | 27,771 | 82,416 orderings |
| Always false | 0/24 | 8/80 | 1,051,954 | 12,240 bits |
| Any operands equal | 0/24 | 8/80 | 1,067,642 | 27,944 bits |
| First left operand smaller | 0/24 | 8/80 | 1,072,612 | 34,416 bits |
| **Odd count of smaller left operands** | **24/24** | **80/80** | **45,186** | **23,720 bits** |

The constant signal carries no information. An equality flag rarely
changes until a probe already hits an equality. The first comparison
alone can miss a second guard. Parity can change at any of the recorded
comparisons. The search found the 72 hidden exceptions in addition to
the eight boundary hits. It used 95.7% fewer calls than default opaque
search and 62.7% more than full ordering feedback. Each ordering is one
of three outcomes. The table counts individual orderings across all new
queries, including calls outside bisection. It makes no assumption about
wire encoding.

#### How many requests were needed?

In a separate experiment the comparison pass stopped before requesting
another row once it had received a fixed number of bits. Label-only
follow-up, the 65,536-call allowance and 64 training rows stayed the
same. This limit applies to new requests. Cached rows cost no bits.

| Bit cap per fit | Hard panels passed | Exceptions found | Bits received across 24 fits |
| ---: | ---: | ---: | ---: |
| 0 | 0/24 | 8/80 | 0 |
| 512 | 0/24 | 8/80 | 12,288 |
| 768 | 6/24 | 36/80 | 18,256 |
| 1,024 | 19/24 | 72/80 | 21,556 |
| 1,280 | 23/24 | 78/80 | 22,236 |
| 2,741 | 23/24 | 79/80 | 23,697 |
| **2,742** | **24/24** | **80/80** | **23,698** |
| 4,096 | 24/24 | 80/80 | 23,720 |

The limiting teacher was the 64-bit mixed case with seed 5197. A fresh
fit for every integer cap from zero through 2,741 failed that panel.
At 2,742 all 24 passed with 45,165 calls. This establishes the smallest
uniform cap for this probe order and stopping rule on these teachers.
It counts the last query's bit even when its label reveals the exception.
That version used 4,096 attempts including repeats. The current search
can [spend more on a possible hidden pair](#resolving-the-remaining-cancellations).
`--probe-limit` controls total calls. The separate bit cutoff was only
used in the experiment.

#### Compiled comparison

Build `434bd3ac` repeated the comparison with 128 training rows. Each
row summarizes three trials per teacher with six concurrent workers.
Times are sums of per-teacher median CLI times on a shared machine.
The small timing differences between successful modes are inconclusive.

| Adaptive search | Hard panels passed | Calls on 24 | Time on 24 | All panels passed | Calls on 32 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Opaque | 0/24 | 1,052,888 | 14.62 s | 8/32 | 1,134,656 |
| Opaque, 131,072 limit | 0/24 | 2,091,304 | 24.63 s | 8/32 | 2,173,072 |
| Guided | 24/24 | 31,912 | 8.02 s | 32/32 | 42,536 |
| Full orderings | 24/24 | 36,987 | 7.46 s | 32/32 | 48,793 |
| One bit on request | **24/24** | **54,402** | **7.53 s** | **32/32** | **70,671** |

All three successful modes published identical sources per teacher.
They passed all 123,944 checks on the hard panels and all 165,216
checks overall. The parity search requested the same 23,720 bits as
in Rust on the hard cases and 29,768 bits across all 32. The largest
CLI fit needed 4,119 additional calls, including 2,764 bits. No values
were supplied. The 224 existing induction results matched build
`49d20d88`, including counters and output sources. The builds also
differ in unrelated standard library files.

In the separate one-trial comparison, memory and representation each
failed validation on eight of the 24 hard teachers and missed exceptions
on the other 16. Discovery rejected all 24. Bit trees rejected 12 and
left proof obligations open on 12.

All 32 parity previews passed local unreviewed release, verification
and locked rebuild with `makoto-linear/3` and Lean outside the tool path.
The original specification checks the origin. A separate run added
postconditions for all exceptional answers to both the teacher and
the preview. The 32 model bodies, counters and validation results stayed
identical. Replay accepted 10 obligations per ordinary package and 16
or 18 per strengthened package, all with zero assumptions. The release,
Ofuda and lock bytes matched after each locked rebuild. Replay covers
the stated contracts.

#### Generalization

Parity passed the original 96 wide panels with 539,072 correct checks.
It used 222,077 additional calls and 129,298 bits. Full orderings used
99,283 calls. All 960 pre-existing wide fits and all 224 pre-existing
multiple-exception fits retained their outcomes and counters. The paired
label-only audit reproduced the same results at both limits.

The compiled parity previews passed all ten structured panels and
all eight full-width singletons. Across these two suites and the byte
suite, all shared CLI outcomes, query counts and generated sources
matched the previous run. The 126 ranking results and work counts
also matched. An additional 256 teachers used during development passed
every check after refinement.

On 512 additional teachers with new exception streams and training seeds
2001 through 2064, build `434bd3ac` passed **511/512** panels. It made 974,514
additional calls and requested 453,254 bits. All four errors among
2,643,456 checks came from one 32-bit teacher with seed 2049. Two first
coordinates fell in bin 11 and two in bin 80 of the initial 128-way sweep.
Both pairs canceled, leaving no change to bisect. That version could
refine an active sweep but had no signal here.

### When parity changes cancel

Build `ec014a29` retained its initial samples. If every field looked
flat, it tried up to 128 midpoints per word of at least 16 bits within
the same 4,096 attempts. It reused the original bits without querying
those rows again.
The first midpoint that separates a pair exposes two changes. The usual
finer sweep can then distinguish another pair on that field.

On the missed teacher, a midpoint separated the pair in bin 11. The
next subdivision separated the pair in bin 80. Holding each candidate
first coordinate fixed allowed the learner to find its second coordinate.
Only labels supplied the four corrected answers. The teacher interface,
training data, query allowance and correction checks stayed the same.

The `--parity-case` comparison uses 64 training rows. All 5,175
panel checks must agree. Guided search has access to checked Core.
None of the configurations takes an input vocabulary.

| Search | Exceptions found | Additional calls | Comparison responses |
| --- | ---: | ---: | ---: |
| Opaque | 0/4 | 64,665 | None |
| Opaque, twice the limit | 0/4 | 130,337 | None |
| Previous parity | 0/4 | 64,742 | 510 bits |
| **Parity with midpoint retry** | **4/4** | **2,069** | **1,250 bits** |
| Full orderings | 4/4 | 1,047 | 4,320 orderings |
| Guided | 4/4 | 904 | Reads source comparisons |

Off, boundary and automatic probes missed all four exceptions. The
constant, any-equality and first-comparison signals also missed all four.
The parity retry saved 62,673 calls on this teacher. It changed no
other parity result or counter on the 512-teacher suite. New parity
fits requested 453,994 bits in total, 740 more than before. They passed
all 2,643,456 checks. The comparison below adds separate runs of the
same 512 teachers with probes off, label-only opaque probes and guided
search.

| Search | Panels passed | Exceptions found | Additional calls |
| --- | ---: | ---: | ---: |
| Off | 0/512 | 0/1,664 | 2,048 |
| Opaque | 128/512 | 512/1,664 | 18,032,709 |
| Previous parity | 511/512 | 1,660/1,664 | 974,514 |
| **Parity with midpoint retry** | **512/512** | **1,664/1,664** | **911,841** |
| Full orderings | 512/512 | 1,664/1,664 | 584,046 |
| Guided | 512/512 | 1,664/1,664 | 483,968 |

At `7c7a4a633`, the [one-bit sweep](../toolchain/learn/induction/bit_sweep.mkt)
used 509,485 calls and 149,201 bits on the same 512 teachers. The
[revised schedule](#six-hidden-pairs-and-a-shorter-sweep) used
[509,112 calls and 148,828 bits](../toolchain/learn/induction/multiple.txt).
Only three parity rows changed. The 32-bit seeds 2004 and 2017 saved
62 and 207 calls respectively. The 64-bit seed 2029 saved 104 calls.
Full feedback reproduced the 584,046 calls above. Both policies passed
all 2,643,456 checks. The parity replay of seed 2049 used 1,173 calls
and 1,036 bits. The earlier tables retain their original build results.

#### Compiled preview for the missed teacher

The CLI used 128 training rows and five trials per induction mode.
The table reports median CLI time on a busy shared host. Compare calls
for a more reproducible cost measure. The previous executable was
`434bd3ac` and the updated one was `ec014a29`. Their inventories also
differ in the standard library's float parser.

| Search | Correct checks | Additional calls | Median time |
| --- | ---: | ---: | ---: |
| Opaque | 5,171/5,175 | 65,045 | 1,667 ms |
| Opaque, twice the limit | 5,171/5,175 | 130,046 | 2,413 ms |
| Previous parity | 5,171/5,175 | 64,691 | 1,257 ms |
| **Parity with midpoint retry** | **5,175/5,175** | **2,453** | **604 ms** |
| Full orderings | 5,175/5,175 | 1,431 | 620 ms |
| Guided | 5,175/5,175 | 1,288 | 470 ms |

The three successful methods generated identical sources. Memory and
representation each missed the four exceptional pairs, discovery
rejected the task and bit trees left proof obligations open. Each of
those four controls ran once.

The 32 multiple-exception, eight full-width, ten structured and 22
byte-pair CLI comparisons retained all shared outcomes and generated
sources. Only the two structured interval teachers needed extra calls
with parity, 256 each. The 126 ranking results and counters matched.
The paired label-only audit also matched at both query limits.

In Rust, parity retained all 32 original multiple-exception results
and counters. It also passed all 96 wide panels. On that suite only
the eight interval cases changed counts. Total calls rose from 222,077
to 222,640 and requested bits from 129,298 to 131,346.

The repaired teacher and all 32 original multiple-exception teachers
passed two local unreviewed release checks apiece under `makoto-linear/3`.
The first used the origin contract. A separate run added the exceptional
answers as postconditions for both functions. The model bodies and
search counters were identical across the two runs. The repaired case
replayed 10 and 18 obligations, respectively, with zero assumptions.
All 66 releases passed independent verification and reproduced the
artifact, Ofuda and lock bytes in a locked rebuild.

#### Limits of the retry

A separate stress test placed two pairs of guards in two distinct
random bins of the initial 128-way sweep. The offsets within each bin
were independent. The test varied which field was checked first and used
32 seeds per width. The initial bit was constant on all 64 teachers.
The previous parity search passed **0/64**, the retry passed **51/64**
and full orderings passed **64/64**. The retry found two exceptions on
one remaining teacher and none on the other twelve. A midpoint can
still fall outside both pairs.

On 1,024 further teachers with independent exception streams and seeds
3001 through 3128, both parity versions passed **1,023/1,024**. They
produced identical results and counters on every teacher. The two
errors among 5,286,912 checks came from the 64-bit four-pair case with
seed 3072. Two transitions were visible immediately. The other two
remained together even in the same interval of the 2,048-way sweep.
Full orderings passed **1,024/1,024**. Prefer them when the teacher can
provide them and the additional disclosure is acceptable. These panels
leave the rest of the input space unchecked.

### Resolving the remaining cancellations

The [one-bit search](../toolchain/learn/induction/bit_probe.mkt) in
build `40e3dc12` recovered all 56 exceptional inputs on the 14 missed
teachers. The previous build found four. The signal is unchanged. On
each selected query the teacher returns the label and one parity bit.
The search receives no operands, input-value hints or source. Only
label disagreements can supply the corrected outputs.

Twelve teachers still looked flat after the midpoint retry. The search
now doubles the resolution across fields while all look flat, reusing
the earlier answers up to a 1,024-way grid. This alone fixed nine of
the 14 failures. The other five showed two changes at 2,048 ways but
had another pair of changes between matching samples. On one such
field, the search checks finer cuts up to 16,384 ways. As soon as a
bit differs from both endpoints, ordinary bisection can locate the
two changes. Testing each side of a change can expose a second guard
on another field.

In that build the fine pass drew at most 14,336 attempts from the
remaining teacher budget after reserving 4,096 for the ordinary search.
The overall limit remained 65,536 additional calls. Only four of the
1,088 fits requested more than 4,096 bits. The largest used 15,568 bits
and 16,387 calls. The Rust comparison used 64 training rows. A pass
requires agreement on every check in the teacher's panel.

| Search | Paired guards | Calls | Further teachers | Calls |
| --- | ---: | ---: | ---: | ---: |
| Previous parity | 51/64 | 913,887 | 1,023/1,024 | 1,815,154 |
| New flat sweeps only, 4,096 attempts | 60/64 | 174,399 | 1,023/1,024 | 1,815,154 |
| **New parity** | **64/64** | **191,779** | **1,024/1,024** | **1,820,421** |
| Full orderings | 64/64 | 80,605 | 1,024/1,024 | 1,168,227 |

Together the two sets cover 5,618,112 checks and 3,584 exceptions.
On the 1,024-teacher set only the 64-bit case with seed 3072 changed.
It needed 7,985 bits and 8,965 calls. On the paired set, avoiding
long label-only searches on the flat cases more than paid for the
extra queries. Total calls across both sets fell by 26.3%, from
2,729,041 to 2,012,200. All 1,074 previously successful parity fits
kept identical counters. Full orderings took fewer calls on both sets.

#### The 14 missed teachers

The Rust driver repeats the 14 cases with all the controls below.
The flat-sweeps-only experiment sets the optional grid allowance to
zero. Calls include ordinary labels and exclude the training rows.
Guided search inspects the checked teacher program. Full orderings
return up to 32 three-way comparison results per call.

| Search | Panels passed | Exceptions found | Calls | Comparison responses |
| --- | ---: | ---: | ---: | ---: |
| Off | 0/14 | 0/56 | 56 | None |
| Boundary | 0/14 | 0/56 | 9,008 | None |
| Automatic | 0/14 | 0/56 | 915,380 | None |
| Opaque | 0/14 | 0/56 | 913,355 | None |
| Opaque, twice the limit | 0/14 | 0/56 | 1,824,238 | None |
| Constant bit | 0/14 | 0/56 | 913,783 | 32,228 bits |
| Any operands equal | 0/14 | 0/56 | 913,783 | 32,228 bits |
| First left operand smaller | 0/14 | 0/56 | 914,977 | 11,478 bits |
| Previous parity | 0/14 | 4/56 | 791,068 | 14,656 bits |
| New flat sweeps only | 9/14 | 46/56 | 51,580 | 38,566 bits |
| **New parity** | **14/14** | **56/56** | **74,227** | **61,148 bits** |
| Full orderings | 14/14 | 56/56 | 18,854 | 78,538 orderings |
| Guided | 14/14 | 56/56 | 14,256 | Reads source comparisons |

#### Compiled previews for the 14 teachers

The CLI comparison used 128 training rows, three trials per induction
mode and one trial per other learner. Times sum the per-teacher medians
on a shared Apple M2 Ultra with six jobs, excluding native panel checks.
The two compiler inventories also differ in four standard library
modules and their specifications. Call counts are more reproducible.

| Search | Correct checks | Calls | Sum of medians |
| --- | ---: | ---: | ---: |
| Opaque | 72,394/72,450 | 913,210 | 7,849 ms |
| Opaque, twice the limit | 72,394/72,450 | 1,821,224 | 16,745 ms |
| Previous parity | 72,398/72,450 | 790,321 | 7,335 ms |
| **New parity** | **72,450/72,450** | **79,603** | **4,360 ms** |
| Full orderings | 72,450/72,450 | 24,230 | 4,008 ms |
| Guided | 72,450/72,450 | 19,632 | 3,726 ms |

Parity, full orderings and guided search emitted identical sources on
each teacher. Memory and representation each missed all 56 exceptions.
Discovery rejected every task. Bit trees left proofs open on the four
32-bit teachers and could not format the 64-bit expressions.

The 14 new previews, the earlier cancellation case and the original
32 multiple-exception teachers each passed two local unreviewed
releases under `makoto-linear/3`. The first used the origin contract.
A separate check added all exceptional answers as postconditions for
the teacher and the preview. Model bodies, search counts and validation
were identical. For each of the 14, the two runs replayed 10 and 18
obligations respectively with zero assumptions. All 94 releases passed
independent verification and reproduced the executable, Ofuda and lock
bytes on a locked rebuild. The contracts cover the specified points.
The panel results are empirical.

The 512 earlier teachers and 32 original multiple-exception teachers
retained all parity results and counters. Parity passed all 96 wide
panels, with calls rising from 222,640 to 230,380 across the suite.
Only the eight interval cases changed. The earlier multiple, wide,
structured and byte CLI panels retained their outcomes and emitted
sources. All 126 ranking results and the label-only audit matched.

#### Additional teachers

After choosing the search limits, we changed the exception streams
and training seeds. Parity improved from **89/128 to 126/128** on
the new paired tests (seeds 6001–6064 per width). The two remaining
64-bit cases, seeds 6005 and 6025, each hid two exceptions. Both
versions passed all **1,024** new teachers with seeds 7001–7128,
with identical counts. Full orderings passed both additional sets.
Even the finest grid gives no guarantee when changes cancel between
successive samples.

That fine pass cost most when there really were only two changes.
We drew one exception per bin on 64 more teachers, alternating the
first field as before (seeds 8001–8032). Both parity versions passed
all 64. Searching for another pair raised calls from 227,528 to
1,144,136, about fivefold. Full orderings passed with 68,701 calls.
When the teacher can disclose more than one bit, full orderings are
the cheaper choice on these panels.

### Choosing how far to look for another pair

On both missed 64-bit teachers, the parity bit looked constant on the
initial 128-way sweep. The 256-way sweep revealed one pair of changes.
The second pair fell between successive samples even at 16,384 ways.
By contrast, the first sweep revealed both changes on every teacher
in the two-exception control.

Build `84bde429` used that
observation when exactly two changes remain visible at 2,048 ways.
If the first sweep showed changes, it stopped at 8,192 ways. If all
fields looked flat at first, it could continue to 32,768 ways. Both
paths stopped as soon as one more pair became visible. Only one field
gets this extra search. The total budget stays at 65,536 additional
teacher calls, with up to 4,096 attempts reserved for ordinary probes
and bisection. Neither the number of exceptions nor the values of
either input are supplied to the search.

This is a heuristic. Two visible changes can also conceal a very
close pair elsewhere. The shorter search can miss such a pair, and
the longer one can increase the cost when the only two changes were
initially hidden. The ordinary output labels still determine every
correction.

#### Two missed teachers

The Rust driver used 64 training rows. Build `84bde429` recovered
all eight exceptions on the two 64-bit teachers and passed all 10,350
checks. Seeds 6005 and 6025 needed 21,184 and 25,993 parity bits
respectively. The earlier build found two of the four exceptions on
each teacher. Neither label-only probes nor the other three boolean
signals found any.

| Search | Panels passed | Exceptions found | Additional calls |
| --- | ---: | ---: | ---: |
| Opaque | 0/2 | 0/8 | 130,936 |
| Opaque, twice the limit | 0/2 | 0/8 | 260,582 |
| Previous parity | 0/2 | 4/8 | 36,300 |
| **Adaptive depth** | **2/2** | **8/8** | **49,138** |
| Full orderings | 2/2 | 8/8 | 2,925 |
| Guided | 2/2 | 8/8 | 2,128 |

Across the 128 teachers, parity went from 126 to **128** passes and
from 443,663 to 456,501 calls. Only the two repaired fits changed.
All 512 exceptions and 662,400 panel checks agreed. Full orderings
passed all 128 in 161,203 calls. Guided search can read checked Core,
whereas both feedback modes use only teacher responses.

#### Cost on two-exception teachers

All 64 controls passed with both parity searches. Each fit saved 8,184
calls. Skipping the last grid level removed 8,192 candidate cuts,
eight of which the previous search already skipped inside the two
intervals with different endpoint bits. Calls fell by **45.8%**.
Requests for parity bits fell from 1,087,360 to 563,584.

| Search | Two exceptions | Additional calls | Paired stress test | Additional calls |
| --- | ---: | ---: | ---: | ---: |
| Parity with one midpoint retry (`ec014a29`) | 64/64 | 227,528 | 89/128 | 2,034,457 |
| Previous parity (`40e3dc12`) | 64/64 | 1,144,136 | 126/128 | 443,663 |
| **Adaptive depth (`84bde429`)** | **64/64** | **620,360** | **128/128** | **456,501** |
| Full orderings | 64/64 | 68,701 | 128/128 | 161,203 |

The earlier midpoint retry used fewer calls on the two-exception
teachers but missed 39 paired cases. On the two-exception set,
guided search passed all 64 with 58,368 calls. Opaque search failed
all 64 with 4,166,085 calls and still failed with twice the budget.
The constant, any-equality and first-comparison signals each missed
all 128 exceptions.

The other stress set of 1,024 teachers passed unchanged. The earlier
64 paired, 1,024 mixed and 512 additional teachers also retained all
results and counters. Parity retained its 32 multiple-exception and
96 wide results and counts. Among the alternative signals, only the
any-equality control changed. It saved 8,192 calls on each of eight
mixed teachers while still missing two exceptions per teacher.
All 126 ranking comparisons and the label-only audit matched the
previous run.

#### Compiled comparison on both sets

The CLI driver independently generated the same teachers with 128
training rows. It used five trials per induction mode and two jobs
for the two misses, then three trials and eight jobs for the 64
controls. The table sums per-teacher median times on a busy shared
Apple M2 Ultra. Times exclude native panel checks. The two compiler
inventories differ only in the parity search and its tests.

| Search | Misses repaired | Calls | Time | Two-exception passes | Calls | Time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Opaque | 0/2 | 130,606 | 2,848 ms | 0/64 | 4,171,136 | 48,485 ms |
| Previous parity | 0/2 | 37,068 | 1,307 ms | 64/64 | 1,168,712 | 14,931 ms |
| **Adaptive depth** | **2/2** | **49,906** | **1,398 ms** | **64/64** | **644,936** | **12,386 ms** |
| Full orderings | 2/2 | 3,693 | 1,504 ms | 64/64 | 93,277 | 10,834 ms |
| Guided | 2/2 | 2,896 | 1,221 ms | 64/64 | 82,944 | 10,842 ms |

Parity used 44.8% fewer calls on the 64 controls. The sum of medians
fell by 17.0%. Call counts are more reproducible than timings.
Adaptive depth, full orderings and guided search emitted identical
sources for each of the 66 teachers. Memory and representation each
missed all 136 exceptions. Discovery rejected all tasks. Bit trees
left proofs open on 32-bit inputs and failed to format the 64-bit
expressions. Each of these four learners ran once per teacher.

#### Native verification

All 66 previews passed two local unreviewed releases apiece with
`makoto-linear/3`. The benchmark used only the origin contract. For
a separate check we added postconditions for the exceptional answers
on both the teacher and the preview. The model bodies, search counts
and validation results stayed identical. Each run passed 339,630
native panel checks across the 66 previews.

The original contracts replayed ten obligations per teacher. The
additional postconditions raised this to 14 for two exceptions and
18 for four. All 132 releases passed independent verification with
zero assumptions and reproduced the executable, Ofuda and lock bytes
in locked rebuilds. These proofs establish the stated contracts.
Agreement on the rest of the panel is empirical.

#### Independent streams after choosing the limits

We also ran the Rust comparison with new training seeds and exception
streams. The two-exception teachers here use independent coordinates,
so the first two guards can fall in the same initial bin. Each row
reports teachers passing every check, then total calls for the suite.

| Teachers | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| Two exceptions, 9001–9128 | 256/256, 4,578,295 | 256/256, 2,556,847 | 256/256, 274,661 |
| Paired guards, 10001–10064 | 125/128, 467,930 | 126/128, 493,513 | 128/128, 161,230 |
| Four families, 11001–11128 | 1,024/1,024, 1,822,157 | 1,024/1,024, 1,822,157 | 1,024/1,024, 1,167,931 |

Calls fell by 44.2% overall on the two-exception set. The shorter
search saved 8,184 calls on each of 253 teachers. On the three
remaining teachers, seeds 9047, 9059 and 9124 at 64 bits, the deeper
search cost 16,368 extra calls each.

The paired set had two misses in `84bde429`. For the 32-bit teacher with seed
10028, the hidden pair first straddles a cut at depth 18. For seed
10031, neither pair is visible before depth 11, beyond the limit for
flat fields. Both versions missed these teachers. The new search also
recovered the previously missed 32-bit teacher with seed 10019.

### Staggered probes for hidden pairs

The two 32-bit failures in `84bde429` needed different changes. At
seed 10031, parity stayed constant on both fields through the
1,024-way sweep. One more round of midpoints exposed one pair, then
another midpoint exposed the second. At seed 10028, one pair was
visible at 512 ways, but another lay between consecutive cuts even
at 32,768 ways. A probe at four
sevenths of the way across a 2,048-way interval exposed that pair.

The [search](../toolchain/learn/induction/bit_probe.mkt) still receives
only the label and one requested comparison bit. It gets no guard
values, count of exceptions or teacher source. Regular bisection
resolves the changes once a sample distinguishes them. Only wrong
label predictions trigger corrections.

If the first sweep looked flat, build `1ceebfc9` kept the midpoint passes
through eighths of each interval, bisected the two outer eighths and
added cuts at sevenths. The last flat retries share the same budget
as these probes. The limits remain 34,816 parity attempts and 65,536
additional teacher calls. A field that stays flat can cost 1,024 more
attempts. The search can still miss a pair between samples.

#### Replaying the two failures

The Rust driver used 64 training rows and 5,175 checks per teacher.
Parity recovered all eight exceptions. Seed 10028 used 25,014
additional calls and seed 10031 used 7,053. The constant, any-equality
and first-comparison signals each missed all eight exceptions.

| Search | Panels passed | Exceptions found | Additional calls |
| --- | ---: | ---: | ---: |
| Opaque | 0/2 | 0/8 | 129,340 |
| Opaque, twice the limit | 0/2 | 0/8 | 260,684 |
| Previous parity | 0/2 | 2/8 | 99,058 |
| **Staggered parity** | **2/2** | **8/8** | **32,067** |
| Full orderings | 2/2 | 8/8 | 2,088 |
| Guided, with Core | 2/2 | 8/8 | 1,808 |

#### Two-exception query cost

If the first sweep already showed changes and two remain visible
at 2,048 ways, the learner samples just once between matching bits.
It alternates between three quarters and one quarter of the way
across successive intervals. This keeps probes on both sides of
each midpoint introduced by the last subdivision. On each of the
64 controls, skipping two probes in 2,046 intervals saved **4,092
calls**. Parity requests fell from 563,584 to 301,696.

With independent guards, 253 teachers saved the same 4,092 calls
each. The other three needed the longer search. Their costs stayed
unchanged, including the peak of 35,285 calls. The table gives
exact panels and total additional calls, including label-only calls.

| Rust suite | Previous parity | Staggered parity | Full orderings |
| --- | ---: | ---: | ---: |
| Two separated guards | 64/64, 620,360 | **64/64, 358,472** | 64/64, 68,701 |
| Two independent guards | 256/256, 2,556,847 | **256/256, 1,521,571** | 256/256, 274,661 |
| Paired guards, 10001–10064 | 126/128, 493,513 | **128/128, 418,757** | 128/128, 161,230 |
| Four families, 11001–11128 | 1,024/1,024, 1,822,157 | **1,024/1,024, 1,819,485** | 1,024/1,024, 1,167,931 |

The earlier 64 and 128 paired suites retained all passes. Calls fell
from 191,779 to 191,168 on the first and rose from 456,501 to 458,208
on the second. A shorter search when changes are immediately visible
can miss a further pair elsewhere.

Parity retained all 32 multiple-exception and 96 wide passes. The
extra flat retry increased calls on the wide suite from 230,380 to
246,758 (**7.1%**). All eight increases were on `band` teachers.
The label-only audit matched the previous run byte for byte. All
126 ranking comparisons matched after excluding elapsed time.

#### Compiled comparison and verification

The CLI driver generated the teachers independently with 128 training
rows. It compared builds `84bde429` and `1ceebfc9`. The table gives
exact panels and total additional calls. Both current feedback modes
and guided search emitted the same sources on all 322 teachers.

| Search | Two misses | Separated guards | Independent guards |
| --- | ---: | ---: | ---: |
| Opaque | 0/2, 130,090 | 0/64, 4,171,136 | 0/256, 16,684,544 |
| Opaque, twice the limit | 0/2, 260,092 | 0/64, 8,324,800 | 0/256, 33,299,200 |
| Previous parity | 0/2, 99,392 | 64/64, 644,936 | 256/256, 2,655,151 |
| **Staggered parity** | **2/2, 32,835** | **64/64, 383,048** | **256/256, 1,619,875** |
| Full orderings | 2/2, 2,856 | 64/64, 93,277 | 256/256, 372,965 |
| Guided, with Core | 2/2, 2,576 | 64/64, 82,944 | 256/256, 331,776 |

For the two misses the driver ran each induction mode five times
with two jobs. Memory and representation each missed all eight
exceptions, discovery rejected both tasks and bit trees left proofs
open. These four controls ran once each per teacher.

Parity used **40.6% fewer calls** on the 64 separated controls.
Summed per-teacher medians fell from 19.87 to 18.60 seconds over
three trials with five jobs. With independent guards, calls fell
**39.0%** and the single-trial total went from 86.48 to 86.69 seconds
with seven jobs. Times exclude native panel checks on a busy shared
Apple M2 Ultra. The CLI inventories also differ in six standard library
files. The Rust comparisons use identical dependencies.

For the two repaired cases and the 64 separated controls, the original
contracts checked only the origin. Separate packages added postconditions
for each exceptional answer. The preview bodies, search counters and
validation results matched across contract versions. Each passed 339,630
native checks. All 132 local unreviewed releases passed independent
`kamotsu verify` and reproduced the executable, Ofuda and lock on a
locked rebuild. The checker replayed 660 original and 932 strengthened
obligations with no assumptions under `makoto-linear/3`. These contracts
cover the specified points only.

#### Additional streams

We used the first three sets below to check the spacing during
development. Keeping the eighths recovered two teachers missed by
sevenths alone. We then tested the chosen spacing on three further
sets. All runs used the same Rust scoring and budgets.

| Teachers | Previous parity | Staggered parity | Full orderings |
| --- | ---: | ---: | ---: |
| Two exceptions, 12001–12128 | 256/256, 2,556,206 | 256/256, 1,520,930 | 256/256, 274,793 |
| Paired guards, 13001–13064 | 126/128, 507,042 | 127/128, 474,514 | 128/128, 161,235 |
| Four families, 14001–14128 | 1,023/1,024, 1,827,516 | 1,023/1,024, 1,823,983 | 1,024/1,024, 1,168,155 |
| Two exceptions, 15001–15128 | 254/256, 2,592,285 | 256/256, 1,490,932 | 256/256, 274,751 |
| Paired guards, 16001–16064 | 125/128, 586,383 | 127/128, 460,642 | 128/128, 161,240 |
| Four families, 17001–17128 | 1,024/1,024, 1,813,304 | 1,024/1,024, 1,813,304 | 1,024/1,024, 1,168,112 |

Both parity searches missed the 32-bit paired teachers with seeds
13033 and 16059 and the shared-guard teacher with seed 14052. The
updated search missed two exceptional answers on each. Full orderings
resolved all three. Passing a panel establishes agreement on the
checked inputs only.

### Shared guards and flat sweeps

The [one-bit search](../toolchain/learn/induction/bit_probe.mkt)
recovered all 11 exceptions on the three 32-bit teachers missed
by `1ceebfc9`. The Rust driver used 64 training rows. All 15,509
checks agreed with the independent reference. The teacher still
returns just a label and, when requested, a single parity bit.
The learner receives no input values to try, guard count or source.

| Seed | Previous exceptions found | Previous calls | Updated exceptions found | Updated calls |
| --- | ---: | ---: | ---: | ---: |
| 13033 | 2/4 | 34,004 | 4/4 | 20,180 |
| 14052 | 1/3 | 3,538 | 3/3 | 2,828 |
| 16059 | 2/4 | 34,229 | 4/4 | 10,687 |

Across the two archived sets, the previous search passed 2,813 of
2,816 teachers. The updated search passed **2,816/2,816** and all
14,532,864 input checks. The previous search reproduced every archived
row using the same driver and dependencies as the new search.

| Rust suite | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| `--extra` | 1,406/1,408, 3,819,427 calls | 1,408/1,408, 3,809,239 calls | 1,408/1,408, 1,604,183 calls |
| `--blind` | 1,407/1,408, 3,764,878 calls | 1,408/1,408, 3,742,102 calls | 1,408/1,408, 1,604,103 calls |

On seeds 13033 and 16059, two changes cancelled near the edge of a
2,048-way interval. The search still tries at most 15 interior cuts
per interval with matching endpoint bits. Three cuts cover each
outer quarter. If the first pair appears on the final flat retry,
the cuts lie at the centers of three equal bins in that quarter.
Otherwise the search uses the two odd sixteenths there and moves
the middle cut slightly toward the edge. Cuts at 1/24 and 3/28
exposed the two hidden pairs respectively. These are fractions of
each interval and apply across the entire field.

On seed 14052, three exceptions shared one outer equality. The
previous search found one inner change. Two more lay in the same
2,048-way interval. For a single inner change still visible at 256
ways, dividing the intervals into fifths gave a cut between them.
The 1,280-way sweep saves 768 candidate probes when the guard hides
just one exception. Both grids can miss other placements.

#### Cost on the wide suite

If the comparison bit stays flat but a sweep finds a new label
disagreement, the learner lets the existing range and neighborhood
checks investigate it instead of retrying the flat sweep. A cached label
or an earlier boundary hit cannot stop the flat retries. The total
limits remain 34,816 parity attempts and 65,536 additional calls.

| Rust search | Three misses passed | Calls | Wide panels passed | Calls |
| --- | ---: | ---: | ---: | ---: |
| Boundary | 0/3 | 1,656 | 24/96 | 59,136 |
| Auto | 0/3 | 195,810 | 48/96 | 3,565,524 |
| Opaque | 0/3 | 194,016 | 84/96 | 1,956,344 |
| Opaque, twice the limit | 0/3 | 391,032 | 88/96 | 3,522,269 |
| Previous parity | 0/3 | 71,771 | 96/96 | 246,758 |
| **Updated parity** | **3/3** | **33,695** | **96/96** | **189,583** |
| Full orderings | 3/3 | 3,006 | 96/96 | 99,283 |
| Guided, with Core | 3/3 | 2,648 | 72/96 | 600,212 |

All 539,072 wide checks passed with both parity searches. The updated
search used fewer calls on 53 teachers and the same number on 43.
Parity requests fell from 160,018 to 102,819. The most expensive
teacher required 3,422 calls, down from a peak of 5,470.
The eight `band` teachers used 19,315 calls in total, down from 42,854.
The new total for all 96 teachers is also below the 230,380 calls
before the last flat retry was introduced. On the three misses,
calls fell by **53.1%**. The three alternative boolean signals each
missed all 11 exceptions.

The earlier `--stress` set saved 8,184 calls. On `--fresh`, `--held`
and `--stress-held`, total calls increased by 764, 764 and 765
respectively, under 0.1% on each suite. All panels still passed.
The 32 multiple-exception teachers retained the same results and
counts. The label-only audit matched byte for byte and all 126
ranking comparisons matched after excluding timings.
The 320 teachers in `--two` and `--random-two` retained all passes
and the same 1,880,043 calls.

#### Compiled comparison

The CLI driver independently generated the teachers with 128 training
rows and compared builds `1ceebfc9` and `0a28d13c`. The entries give
exact panels and additional teacher calls. Neither comparison mode
received input hints. Guided search had access to checked Core.

| Search | Three misses | Eight wide pairs | Ten structured teachers |
| --- | ---: | ---: | ---: |
| Opaque | 0/3, 195,135 | 0/8, 521,392 | 10/10, 96,181 |
| Previous parity | 0/3, 72,923 | 8/8, 32,275 | 10/10, 37,980 |
| **Updated parity** | **3/3, 34,847** | **8/8, 26,138** | **10/10, 27,251** |
| Full orderings | 3/3, 4,158 | 8/8, 10,844 | 10/10, 16,767 |
| Guided | 3/3, 3,800 | 8/8, 10,176 | — |

The updated parity, full-ordering and guided fits produced identical
sources for the three misses. Discovery rejected all three. Memory
and representation missed every exception. Bit trees left proofs open.
These four controls ran once per teacher.

The three misses ran five times per induction mode with three jobs.
Summed per-teacher parity medians fell from 4.49 to 3.58 seconds.
The other two suites used three trials with four jobs. Parity used
19.0% fewer calls on the wide pairs and 28.2% fewer on the structured
teachers. Timings rose from 2.61 to 2.90 seconds and from 3.47 to
3.60 seconds respectively. These times exclude native output checks
and come from a busy shared Apple M2 Ultra. The CLI builds also
differ in eight standard library files. The Rust comparisons use
the same dependencies.

#### Native verification

On the three repaired cases and 64 separated two-exception teachers,
we checked the original origin-only contracts and then separate
packages with postconditions for every exceptional answer. All 67
original reports matched the measured CLI fits. Adding postconditions
preserved the generated bodies, search counters and validation results.
Each version passed 344,789 native input checks.

All 134 local unreviewed releases passed `kamotsu verify` and reproduced
the executable, Ofuda and lock byte for byte on a locked rebuild.
The `makoto-linear/3` checker replayed 670 original and 948 strengthened
obligations with no assumptions. The contracts cover only the points
specified in them.

#### Further checks on new teachers

During development, an early change to the outer cuts left a gap
that lost a previously passing teacher with seed 19033. Spreading
the cuts across each outer quarter restored that pass. The first row
below includes that case. We fixed the spacing before drawing the
second set. Each row combines 256 two-exception cases, 128 paired
cases and 1,024 cases from four families. Entries give exact panels
and additional calls.

| Rust comparison | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| Development, seeds starting at 18001, 19001 and 20001 | 1,406/1,408, 3,787,584 | 1,406/1,408, 3,783,746 | 1,408/1,408, 1,604,131 |
| Holdout, seeds starting at 21001, 22001 and 23001 | 1,406/1,408, 3,915,963 | 1,407/1,408, 3,890,606 | 1,408/1,408, 1,604,159 |

Both parity searches missed two exceptions each on the 32-bit paired
teacher at seed 19022 and the shared guard at 20057. On the holdout
they both missed four exceptions at seed 22012. The updated search
recovered the 64-bit teacher at seed 22010. These results measure
agreement on the checked inputs. Parity can still cancel between
successive probes.

### Staggered retries and shorter sweeps

The [one-bit search](../toolchain/learn/induction/bit_probe.mkt)
receives a label on each call and one parity bit on selected calls.
It gets no input-value hints, comparison operands, guard count or Core.
The limits remain 34,816 probe attempts within 65,536 additional
teacher calls. The Rust driver fits 64 training rows and checks every
teacher response against an independent reference.

Three 32-bit teachers in `--follow` and `--holdout` exposed different
gaps in build `0a28d13c`.

- At seed 19022 one pair appeared on the first retry. The two other
  changes lay just past the midpoint of the same 2,048-way interval.
  On that retry the search now bisects both eighths touching the
  midpoint. The cut at nine sixteenths separated the hidden pair.
- At seed 20057 one outer equality hid three inner comparisons. Two
  changes sat just to the right of a midpoint. After dividing each
  128-way interval into fifths, the search splits those bins if only
  one change remains visible. It moves the central cut left and right
  by one fortieth of the interval in alternating cells.
- At seed 22012 both pairs disappeared on every binary grid. When
  the fields still look flat after 2,048 divisions, the search tries
  two sevenths and five sevenths of the way through each interval.
  Both probes come out of the fine search allowance. If they reveal
  one pair, the search skips those cuts when looking for another.

The last retry costs up to 4,096 additional bit requests per wide
field on a completely flat signal. It leaves the bisection allowance
intact. Two changes visible on the first sweep take the shorter path.
The final pass then checks the outer quarters of each 256-way interval,
halving its maximum cost from 2,048 calls to 1,024. For a lone outer
change, each side starts with 64 intervals. Only a side showing a
change needs further subdivision.

#### Replaying the three misses

The earlier search found three of 11 exceptions. The updated search
found all 11, and the generated programs agreed with the reference
on all 15,509 checks. Teacher calls fell by **58.8%**. The number of
requested bits fell only from 39,615 to 39,395. Most of the saving
came from avoiding a long label-only search at seed 22012.

| Seed | Previous exceptions | Updated exceptions | Previous calls | Updated calls |
| --- | ---: | ---: | ---: | ---: |
| 19022 | 2/4 | 4/4 | 34,101 | 25,382 |
| 20057 | 1/3 | 3/3 | 2,771 | 2,763 |
| 22012 | 0/4 | 4/4 | 64,774 | 13,703 |

| Rust search | Three misses passed | Calls | Wide panels passed | Calls |
| --- | ---: | ---: | ---: | ---: |
| Boundary | 0/3 | 1,656 | 24/96 | 59,136 |
| Auto | 0/3 | 195,810 | 48/96 | 3,565,524 |
| Opaque | 0/3 | 194,005 | 84/96 | 1,956,344 |
| Opaque, twice the limit | 0/3 | 391,021 | 88/96 | 3,522,269 |
| Previous parity | 0/3 | 101,646 | 96/96 | 189,583 |
| **Updated parity** | **3/3** | **41,848** | **96/96** | **186,875** |
| Full orderings | 3/3 | 3,009 | 96/96 | 99,283 |
| Guided, with Core | 3/3 | 2,648 | 72/96 | 600,212 |

All 539,072 wide checks passed with both parity searches. Calls fell
on 45 panels, stayed the same on 48 and rose on three. A constant bit,
any equality and the first comparison alone each missed all 11 target
exceptions. With constant feedback, the last flat retry increased
requests from 4,350 to 12,542 bits per target.

#### Cost and coverage across streams

Each entry gives passing panels and total calls. The three targets
belong to `--follow` and `--holdout`. These two sets informed the
changes. The previous Rust implementation reproduced the archived
results byte for byte.

| Rust suites | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| `--follow`, `--holdout` | 2,813/2,816, 7,674,352 | **2,816/2,816, 7,036,372** | 2,816/2,816, 3,208,290 |
| `--extra`, `--blind` | 2,816/2,816, 7,551,341 | 2,816/2,816, 6,970,351 | 2,816/2,816, 3,208,286 |
| `--extended` | 1,407/1,408, 3,794,566 | 1,408/1,408, 3,470,763 | 1,408/1,408, 1,604,109 |
| `--unseen` | 1,405/1,408, 3,818,717 | 1,405/1,408, 3,526,194 | 1,408/1,408, 1,604,086 |

The updated search passed all 14,532,864 checks in the two target
sets, saving **8.3%** of calls. It used fewer calls on 1,012 teachers
and more on nine. The other 1,795 were unchanged.

We used `--extended` during development. Replacing the last midpoint
pass with alternating quarter points lost seed 25048. Keeping the
midpoints before trying sevenths preserved it and recovered the
previously missed 64-bit pair at 24033. The inner sweep also kept
the fifths after wider spacing missed shared guards.

We froze the search before checking `--unseen`. Both parity versions
missed two exceptions each on the 64-bit teachers at seeds 28011 and
28049 and the 32-bit teacher at 29086. Even when every sampled label
agrees, pairs of changes can still cancel between probes. Full ordering
feedback passed all 8,448 panels in these six streams with 9,624,771
calls. It supplies a stronger signal.

#### Earlier controls and aggregate cost

Both versions passed all 320 two-exception teachers. The 64 separated
cases went from 358,472 to 292,994 calls. The 256 independent cases
went from 1,521,571 to 1,262,737. Combined, the search used **17.25%
fewer calls**, from 1,880,043 to 1,555,731. It saved calls on 317
teachers and tied on three. Full orderings used 343,362 calls.

Across 17 full Rust suites we counted each family, width and seed
once, excluding the six targeted replays. The 12,800 panels included
66,109,472 input checks. Some functions repeat with different training
samples.

| Search | Panels passed | Wrong predictions | Calls | Peak calls | Parity requests |
| --- | ---: | ---: | ---: | ---: | ---: |
| Previous parity | 12,793/12,800 | 16 | 32,395,611 | 65,340 | 20,836,176 |
| **Updated parity** | **12,797/12,800** | **6** | **30,125,669** | **35,286** | **18,685,811** |
| Full orderings | 12,800/12,800 | 0 | 14,595,275 | 2,606 | — |

The updated search retained every previous pass and saved **7.0%**
of all calls. It used fewer calls on 4,297 panels, the same number
on 8,463 and more on 40. The largest increase was 954 calls on the
64-bit shared guard at seed 3104. The label-only audit matched byte for byte.
All 126 ranking comparisons matched after excluding timings.

#### CLI and native checks

The CLI generated teachers independently with 128 training rows.
The driver ran 971 learning commands across all modes and trials.
The table sums additional calls for one run per teacher. Updated
parity and full orderings passed every panel. Previous parity
missed only the three targets.

| Suite | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| Three targets | 102,382 | 43,000 | 4,161 |
| Eight wide pairs | 26,138 | 25,626 | 10,844 |
| Ten structured teachers | 27,251 | 26,995 | 16,767 |
| 64 two-exception teachers | 383,048 | 317,570 | 93,277 |

On the three targets, discovery rejected each teacher. Memory and
representation missed every exception, and bit trees left proofs open.

For the three targets, summed per-teacher parity medians fell from
3.12 to 2.38 seconds over three trials. The other suites ran once.
Times rose from 2.77 to 2.84 seconds on wide pairs and 2.49 to 2.56
seconds on structured teachers. They fell from 18.20 to 17.78 seconds
on the 64 two-exception teachers. The Apple M2 Ultra was heavily loaded.
Builds `0a28d13c` and `02decfe1` also differ in eight standard library
files. Use the Rust runs for comparisons with matching library sources.

On the three targets, updated parity, full orderings and guided search
produced identical source. Separate local unreviewed releases checked
the original origin contracts and strengthened contracts covering
all 11 exceptional answers. Only the separate verification packages
included the extra postconditions. Fitted models and validation reports
matched between the two versions. All six releases passed `kamotsu verify`
and reproduced the executable, Ofuda and lock on a locked rebuild.
The `makoto-linear/3` checker replayed 30 original and 52 strengthened
obligations with zero assumptions. These contracts cover the stated
inputs. The remaining panel checks are empirical.

### Shorter sweeps and alternating cuts

Build `02decfe1` missed three teachers in `--unseen`. Each has four
isolated exceptions. In each case two changes in the comparison bit
fell between probes, leaving the same bit on both sides. The label
still determines whether a candidate needs correction. The search
receives no input values, comparison positions, operands or teacher
source. It can request one parity bit alongside a label, with the
same limit of 34,816 probe attempts within 65,536 teacher calls.

The first sweep determines how the learner looks for a second pair.

- At seed 29086 two changes were visible immediately. The search
  divides each of the 128 intervals into eighths and tries up to 14
  more cuts per interval. It reaches into the inner quarters where
  the previous sweep left gaps. The maximum number of grid divisions
  falls from 3,072 to 2,816.
- At seed 28049 the first pair appeared on the first retry. A cut at
  two thirds of a 2,048-way interval separated the other pair.
- At seed 28011 the first pair appeared only at depth ten. The search
  alternates between sixteenths and sevenths near the midpoint on
  successive binary retries. The cut at seven sixteenths exposed
  the other pair here.

On wide fields, the search samples both word boundaries sparsely and
fills the gaps if a change reaches either end or the field looks flat.
During refinement of an active field, the first opposite bit between
matching endpoints can end the pass early. Bisection then locates
the changes. Very close pairs can still escape detection, including
at a sparsely sampled boundary when other changes are visible.

We used two sets of 1,408 teachers in `--validation` during development.
In a preliminary probe run,
trying thirds on every even retry lost a previously detected pair at
seed 31010. Limiting thirds to the first retry kept the two-sevenths
cut for deeper pairs. Staggering cuts in the outer quarters and
reaching closer to the ends on deeper retries also separated pairs
at seeds 31001 and 31036.

On the second set a shorter 512-way sweep lost three previously
detected pairs, at seeds 35004, 35005 and 35056. Restoring all
1,024 divisions before the mirrored cuts kept the largest gap at
one 2,048th of the word on an uninterrupted sweep. We froze this
version before testing `--reserve`.

#### Replaying the three holdout misses

The Rust driver uses 64 training rows. Each teacher has 5,175
independent checks, including the exceptional inputs and their
neighbors. All 15,525 checks passed after the change. Requests
for comparison bits fell from 71,494 to 59,581.

| Teacher | Previous exceptions | Updated exceptions | Previous calls | Updated calls |
| --- | ---: | ---: | ---: | ---: |
| 64-bit 28011 | 2/4 | 4/4 | 35,285 | 24,708 |
| 64-bit 28049 | 2/4 | 4/4 | 34,516 | 34,009 |
| 32-bit 29086 | 2/4 | 4/4 | 4,433 | 3,643 |
| **Total** | **6/12** | **12/12** | **74,234** | **62,360** |

| Rust search | Teachers passed | Calls |
| --- | ---: | ---: |
| Boundary | 0/3 | 1,912 |
| Auto | 0/3 | 196,130 |
| Opaque | 0/3 | 195,605 |
| Opaque, twice the limit | 0/3 | 390,909 |
| Previous parity | 0/3 | 74,234 |
| **Updated parity** | **3/3** | **62,360** |
| Full orderings | 3/3 | 3,965 |
| Guided, with Core | 3/3 | 3,032 |

The constant bit, any equality and the first comparison alone each
missed all 12 exceptions. Full orderings expose a comparison trace
and guided search reads the teacher's Core. Both took fewer calls
than parity with their additional information.

#### Coverage and teacher calls

Each entry gives passing teachers and total calls. The three replays
belong to `--unseen`. We count them only once in aggregate results.

| Rust suite | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| `--unseen` | 1,405/1,408, 3,526,194 | **1,408/1,408, 3,362,894** | 1,408/1,408, 1,604,086 |
| `--validation` | 2,814/2,816, 7,017,301 | 2,816/2,816, 6,661,291 | 2,816/2,816, 3,208,295 |
| `--reserve` | 1,407/1,408, 3,422,279 | 1,407/1,408, 3,269,302 | 1,408/1,408, 1,604,292 |

The original holdout passed all **7,266,432 checks** with **4.63%
fewer calls**. The two development sets used 5.07% fewer calls and
the independent holdout used 4.47% fewer. No teacher in these three
rows cost more than before.

Both parity versions missed two exceptions at seed 38125 in
`--reserve`. A single 64-bit outer equality gates three comparisons.
Two changes lie between 80% and 90% of the way through the same
inner interval. Both samples give the same bit, so the search
finds only the third change. The full ordering trace distinguishes
all three. These panels measure agreement on checked inputs and
cannot establish equivalence over the entire word domain.

#### Earlier controls and total cost

The 96 wide panels passed with both parity versions. Calls fell
from 186,875 to 186,139. Both versions also passed the 320
two-exception controls. On the 64 separated cases, calls fell
from 292,994 to 270,696. On the 256 independent cases, they fell
from 1,262,737 to 1,175,317. Together these controls used **7.05%
fewer calls**, from 1,555,731 to 1,446,013. Full orderings took 343,362.

Across the existing 12,800 panels the search recovered all three
misses and retained every previous pass. Calls fell from 30,125,669
to 28,881,122, saving **1,244,547 calls**. The search requested
17,441,225 bits, down from 18,685,811. Full orderings passed the
same panels with 14,595,275 calls.

Adding the two development sets and the independent holdout gives
17,024 distinct panels and 87,908,768 input checks. We counted each
family, width and seed once, excluding targeted replays.

| Search | Panels passed | Wrong predictions | Calls | Peak calls |
| --- | ---: | ---: | ---: | ---: |
| Previous parity | 17,018/17,024 | 12 | 40,565,249 | 35,286 |
| **Updated parity** | **17,023/17,024** | **2** | **38,811,715** | **35,286** |
| Full orderings | 17,024/17,024 | 0 | 19,407,862 | 2,606 |

Calls fell on 9,602 panels and stayed equal on 7,421. The only
increase was one call on the 64-bit teacher at seed 13024. No
previous pass became a failure. The label-only audit matched byte
for byte. All 126 ranking comparisons matched after excluding timing.

#### Generated programs and verification

The CLI used 128 training rows and ran 971 learning commands across
algorithms and trials. The table sums calls for one run per teacher.
The revised search and full orderings passed all 85 teachers. The
previous search missed only the three targets.

| CLI suite | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| Three targets | 75,386 | 63,512 | 5,117 |
| Eight wide pairs | 25,626 | 24,890 | 10,844 |
| Ten structured teachers | 26,995 | 26,811 | 16,767 |
| 64 two-exception teachers | 317,570 | 295,272 | 93,277 |

On the three targets, memory and representation learning each
published three programs and failed all three panels. Discovery
rejected all three teachers. Bit trees rejected two teachers and
left a proof open on the third.

For the three targets the sum of per-teacher median times over three
trials fell from 3.05 to 2.75 seconds. The remaining suites ran once.
The machine was heavily loaded. CLI builds `02decfe1` and `42800e84`
also differ in four standard library files. The Rust comparison used
matching dependencies and reproduced all 24 archived CSVs byte for byte.

Parity, full orderings and guided search emitted the same source for
each target. We separately checked the original contracts and versions
strengthened with all four exceptional answers. The additional
postconditions appeared only in verification packages. Models and
validation reports matched in both runs. All six unreviewed releases
passed `kamotsu verify` and reproduced the executable, Ofuda and lock
on a locked rebuild. The native checker replayed 30 original and 54
strengthened obligations with zero assumptions.

### Finding the hidden pair at seed 38125

The 64-bit teacher at seed 38125 in `--reserve` has three exceptions
behind one outer equality. Build `42800e84` found the outer guard and
one exception. The other two inner comparisons changed about 83.6%
and 85.8% of the way through the same interval. At the old cuts of
80% and 90% their combined parity was identical.

The [search](../toolchain/learn/induction/bit_detail.mkt) now tries
one additional cut per inner interval. It alternates between 15% and
85%, starting with 15% in interval zero. The 85% cut separates the
hidden pair in interval 111. A bit opposite to both endpoints
reveals a pair and ends the pass early. If one change remains, the
search retains all nine original cuts at fifths and staggered tenths.

We used `--guard-holdout` during development. Moving the 20% and 80%
cuts instead of keeping them lost two previously detected pairs at
seeds 41049 and 41084. The extra pass preserves both cuts and costs
up to 128 more requests when no pair appears. We froze this version
before testing `--guard-test`.

Two further changes reduce the cost of checking other teachers.

- Follow a lone outer change with 16 intervals on either side, down
  from 64. If several changes are visible, start with eight intervals
  per side, down from 16. A persistent lone inner change still gets
  the 128-way grid before the two finer passes.
- Sample the first and last 64 values of a wide field sparsely.
  Fill both ends immediately when a change touches either edge.
  Otherwise complete the edge checks only if all fields look flat.

The learner sees labels and one comparison bit on request. It receives
no input-value hints, operands or teacher source. The limits remain
34,816 probe attempts and 65,536 additional teacher calls. A cheaper
initial sweep can still miss an even number of changes between samples,
including a close pair on a field that looks flat while another changes.

#### Replaying the shared guard

The Rust driver used 64 training rows. The revised search passed all
5,159 checks, including all three exceptions and their neighbors.
Parity requests fell from 1,879 to 813. The table counts all
additional teacher calls, including those that requested only labels.

| Rust search | Exceptions found | Wrong predictions | Calls |
| --- | ---: | ---: | ---: |
| Boundary | 0/3 | 3 | 680 |
| Auto | 0/3 | 3 | 65,430 |
| Opaque | 0/3 | 3 | 65,468 |
| Opaque, twice the limit | 0/3 | 3 | 130,291 |
| Previous parity | 1/3 | 2 | 2,840 |
| **Updated parity** | **3/3** | **0** | **1,787** |
| Full orderings | 3/3 | 0 | 1,213 |
| Guided, with Core | 3/3 | 0 | 1,000 |

The constant bit, any equality and the first comparison alone all
missed the three exceptions. Full ordering feedback used 237 queries
to obtain 1,753 individual comparisons. Guided search inspected the
teacher's Core.

#### Shared guard regression and holdout results

Each entry gives passing teachers and additional calls. The target
belongs to `--reserve` and only counts once in the totals. Each set
has 7,266,432 checks, including the exceptions and nearby inputs.

| Rust suite | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| `--reserve` | 1,407/1,408, 3,269,302 | **1,408/1,408, 3,073,882** | 1,408/1,408, 1,604,292 |
| `--guard-holdout` | 1,406/1,408, 3,257,633 | 1,406/1,408, 3,062,882 | 1,408/1,408, 1,604,179 |
| `--guard-test` | 1,407/1,408, 3,241,349 | 1,407/1,408, 3,045,984 | 1,408/1,408, 1,603,883 |

The original set used **5.98% fewer calls**. On the independent
set, calls fell by **6.03%** with the same pass rate. No teacher
in these three sets needed more calls. Both parity versions missed
two exceptions each on three new 32-bit teachers. Seeds 40055
and 41008 belong to the development set. Seed 44085 is a shared
guard on the independent set. All three passed with full orderings.
Agreement on a finite panel does not establish equivalence over
the whole input domain.

#### Total query cost

Across the existing 17,024 Rust panels, parity recovered the one
miss and saved **2,365,761 calls**. Adding the development and
independent sets gives 19,840 distinct panels and 102,441,632
input checks. Each family, width and seed counts once. Targeted
replays are excluded.

| Rust panels | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| Earlier 17,024 | 17,023 passed, 38,811,715 calls | **17,024 passed, 36,445,954 calls** | 17,024 passed, 19,407,862 calls |
| All 19,840 | 19,836 passed, 45,310,697 calls | **19,837 passed, 42,554,820 calls** | 19,840 passed, 22,615,924 calls |

Parity saved **2,755,877 calls** overall, or **6.08%**. Calls fell
on 19,794 panels and stayed equal on 46. No earlier pass became
a failure. Among the 3,720 shared-guard panels the search saved
682,485 calls, or **11.27%**. Both parity versions passed all 96
wide panels, with calls falling from 186,139 to 184,916. The
previous learner reproduced all 27 archived CSV files byte for
byte. The label-only audit and all 126 ranking comparisons also
matched after excluding timings.

All 320 two-exception controls used fewer calls and passed with
both versions. Calls fell from 270,696 to 262,884 on the 64
separated cases and from 1,175,317 to 1,144,362 on the 256
independent cases. Together these controls saved **2.68%**. Full
ordering feedback used 343,362 calls.

#### CLI comparison and replay

The CLI used 128 training rows. Across 909 learning commands, the
revised parity search and full orderings passed every panel. The
previous parity search missed seed 38125. Each entry sums calls
for one run per teacher.

| CLI suite | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| Shared guard at 38125 | 3,224 | 2,171 | 1,597 |
| Eight wide pairs | 24,890 | 24,793 | 10,844 |
| Ten structured teachers | 26,811 | 26,835 | 16,767 |
| 64 two-exception teachers | 295,272 | 287,460 | 93,277 |

The ten structured teachers cost 24 more calls in total. The two
shift teachers used 36 more calls each and four other teachers
saved 12 each. On seed 38125, memory and representation learning
each missed all three exceptions. Discovery and bit trees rejected
the teacher. Parity, full orderings and guided search produced
identical source.

Across three trials at seed 38125, median learning time was 733 ms
before and 742 ms after the change. The machine was heavily loaded
and the other CLI suites ran once. CLI builds `42800e84` and
`e834f261` also differ in six standard library files. Use the Rust
comparison with matching dependencies to compare the learner alone.

The original contract and a version strengthened with all three
exceptional answers produced matching models and validation
reports. Only the separate verification package supplied the extra
postconditions. Both unreviewed releases passed `kamotsu verify`
and reproduced their executable, Ofuda and lock on a locked
rebuild. The native checker replayed 10 original and 16 strengthened
obligations with zero assumptions. They cover the stated contracts.

### Three kinds of parity cancellation

All three 32-bit teachers had two comparisons that changed between
consecutive samples. Since flipping the bit twice restores its original
value, bisection never started on that pair. The three cases needed
different follow-up probes.

| Seed | Why the previous search stopped | What exposed the pair |
| --- | --- | --- |
| 40055 | A first retry exposed two changes. The other pair lay between 29.17% and 33.23% of a fine interval, just short of one third. | Round the thirds to 21/64 and 43/64 on this retry. The first cut lands between the changes. |
| 41008 | The boundary pass found one exception. Just one outer change remained visible after 2,048 subdivisions. | Check one more midpoint in each interval with matching endpoints, stopping at the first opposite bit. |
| 44085 | Two changes behind a shared equality fell between 21.45% and 22.13% of an inner interval. | Move the 20% cut to 7/32 in odd intervals and the 80% cut to 25/32 in even ones, counting from zero. |

The search sees only labels and one comparison bit per requested row.
Only a label disagreement can authorize a correction. No operands,
input-value hints, guard counts or teacher source enter parity search.
The fixture generators use the seeds to construct teachers and test
their exceptional inputs independently.

To reduce costs the learner starts each wide field with 32 intervals.
Three visible changes already leave too little room for another pair
under the four-point repair limit, so it bisects them directly. With
fewer changes it completes the 128 intervals. It samples the two ends
more sparsely and starts nested sweeps with eight intervals for a lone
outer change or four for several. When two changes are visible from the
start, alternating the final two cuts between adjacent intervals reduces
the optional allowance from 768 to 512 attempts. The largest gap on
this grid stays at 1/16 of a root interval.

These are heuristics. A bit transition need not correspond to an
exception, and two transitions can still cancel between cuts. The
extra midpoint pass after an early hit can cost up to 2,048 attempts
even when there is no hidden pair. The overall caps remain 34,816
parity attempts and 65,536 additional teacher calls.

#### Replaying the three teachers

The Rust `--guard-three` run uses 64 training rows per teacher. Both
versions used the same driver and dependencies. The updated search
matched all **15,493** checked inputs. Nine exceptions came from bit
queries and one from the ordinary boundary pass.

| Seed | Exceptions found before → after | Previous calls | Updated calls | Parity bits before → after | Full ordering calls |
| --- | ---: | ---: | ---: | ---: | ---: |
| 40055 | 2 → 4 | 34,200 | 30,432 | 33,392 → 29,612 | 1,046 |
| 41008 | 1 → 3 | 3,167 | 4,920 | 2,370 → 4,110 | 956 |
| 44085 | 1 → 3 | 2,604 | 1,968 | 1,803 → 1,154 | 922 |
| Total | **4 → 10** | 39,971 | **37,320** | 37,565 → **34,876** | 2,924 |

The full ordering strategy matched all three teachers with **476**
feedback requests carrying 8,455 orderings. Guided search used 2,597
calls with access to teacher comparisons. The label-only opaque search
used 130,132 calls and its doubled-budget variant used 261,476. Both
found only the boundary exception. A constant bit, any equality and
the first comparison's less-than bit also found only that exception.
Search with counterexamples off, boundary probes alone and automatic
probing all finished with zero passing panels.

#### Regression suites and independent holdout

| Rust suite | Previous parity passes and calls | Updated parity passes and calls | Full ordering passes and calls |
| --- | ---: | ---: | ---: |
| `--guard-holdout` | 1,406/1,408 · 3,062,882 | **1,408/1,408 · 2,876,489** | 1,408/1,408 · 1,604,179 |
| `--guard-test` | 1,407/1,408 · 3,045,984 | **1,408/1,408 · 2,863,329** | 1,408/1,408 · 1,603,883 |
| `--trio-holdout` | 1,402/1,408 · 3,244,522 | **1,402/1,408 · 3,061,745** | 1,408/1,408 · 1,604,006 |

The first version added the new inner cut to each interval, taking
the total from ten to eleven. It passed all three teachers but raised
the cost of the eight wide CLI cases from 24,793 to 25,496 calls.
Moving one of the fifths instead kept each interval at ten cuts and
saved another 124 calls at seed 44085.

We ran `--trio-holdout` after fixing the three cases, then repeated
it after changing the inner cut. The final search saved **182,777**
calls over the previous learner and used fewer calls on every
teacher in the set. All three parity versions missed
two exceptions each on six four-exception teachers. The seeds were
46022 at 32 bits and 46009, 46014, 46029, 46050 and 47108 at 64 bits.
Full orderings passed all 7,266,432 checks.

#### Total teacher calls

Each family, width and seed counts once. The targeted replays are
excluded. The previous learner reproduced all 30 archived CSV files
byte for byte. We also ran both versions on the two new suites.

| Rust panels | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| 96 wide controls | 96 passed, 184,916 | 96 passed, 183,600 | 96 passed, 99,283 |
| 320 two-exception controls | 320 passed, 1,407,246 | 320 passed, 1,311,758 | 320 passed, 343,362 |
| Earlier 19,840, including both controls | 19,837 passed, 42,554,820 | **19,840 passed, 40,068,238** | 19,840 passed, 22,615,924 |
| All 21,248 | 21,239 passed, 45,799,342 | **21,242 passed, 43,129,983** | 21,248 passed, 24,219,930 |

The new search saved **2,486,582 calls** on the earlier panels and
**2,669,359 calls** overall, or **5.83%**. No previous pass became
a failure. Across all 109,708,064 input checks, the only errors were
the twelve missed exceptions on the new holdout.

Calls fell on 21,195 panels, stayed equal on 46 and rose on seven.
The largest increase was 1,753 calls to recover the two missing
exceptions at seed 41008. Six earlier passes cost 34 to 312 more calls
each. Median calls fell from 1,640 to 1,530 and the 95th percentile
fell from 4,252 to 3,950. Peak calls fell from 35,256 to 35,242.
Parity requests fell from 26,811,943 to 24,142,397.

#### CLI costs and native verification

The CLI used 128 training rows. Across 971 learning commands, the
updated parity search and full ordering search passed every teacher
in these four suites. The previous parity search missed the targeted
three. Each entry sums additional teacher calls for one run per case.

| CLI teachers | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| Three targeted replays | 41,123 | **38,472** | 4,076 |
| Eight wide pairs | 24,793 | **24,472** | 10,844 |
| Ten structured teachers | 26,835 | **26,675** | 16,767 |
| 64 two-exception teachers | 287,460 | **268,176** | 93,277 |

On the three targeted teachers, memory and representation learning
each produced two mismatches and failed validation once. Discovery
rejected all three. Bit trees failed the proof step on all three.
The updated parity, full ordering and guided searches produced
identical source for each teacher. Guided search used 3,749 calls.

Fewer calls did not guarantee lower elapsed time. Across the targeted
teachers the sum of median learning times over three trials went
from 2.31 s to 2.55 s. The machine was heavily loaded. The other CLI
suites ran once. CLI builds `e834f261` and `574f1db6` also differ in
eight standard library files. The Rust comparison isolates the probe
changes. All 126 ranking rows agreed with the earlier run apart from
timing.

For each teacher we repeated learning with the original contract and
with extra postconditions naming every exceptional answer. The model
and validation report were identical in both runs. All six unreviewed
releases passed `kamotsu verify` and reproduced the executable, Ofuda
and lock on a locked rebuild. The native checker replayed 30 original
and 50 strengthened obligations with zero assumptions. These results
cover the stated contracts. The wide input panels remain samples.

### Six missed pairs on the wide holdout

Build `574f1db6` found two of four exceptions on each of six teachers
in `--trio-holdout`. Two changes between samples left the endpoint
bits equal. The learner needed one sample strictly inside each hidden
interval to start the two missing bisections.

The [revised sweep](../toolchain/learn/induction/bit_spacing.mkt)
varies the cut positions over four consecutive cells. The two ends
use reflected patterns. It retains the order of the unchanged cuts
so earlier successes can still stop promptly. The learner uses the
depth at which the first pair appeared and the grid cell index.
Seeds and exception coordinates are confined to the benchmark.

| Seed | Input width | Hidden interval within a cell | Separating cut |
| --- | ---: | --- | --- |
| 46022 | 32 | 75.72% to 76.75% | 97/128 |
| 46009 | 64 | 95.93% to 98.27% | 31/32 |
| 46014 | 64 | 19.16% to 21.11% | 25/128 |
| 46029 | 64 | 75.62% to 76.27% | 97/128 |
| 46050 | 64 | 7.21% to 8.79% | 1/12 |
| 47108 | 64 | 5.54% to 37.37% | 1/4 |

The first five intervals use the 2,048-way grid. After one flat
sweep the cuts at 3/16 and 1/4 move toward each other by 1/128,
with the same adjustment at the opposite end. The outermost cut
remains at 1/16 in three cells out of four and reaches 1/32 in the
fourth. On the last binary retry the outer cuts alternate between
1/24 and 1/12. At seed 47108 two changes were already visible on
the initial sweep. The shorter search now reaches 1/4 of the way
through the first eighth of alternate root cells. The previous
3/8 cut fell just beyond the hidden interval.

#### Replaying the six teachers

The Rust `--trio-six` replay uses 64 training rows per teacher.
Each parity request returns one bit alongside the ordinary label.
No input-value hints, teacher source, comparison operands or guard
counts enter the search. The limits remain 34,816 parity attempts
and 65,536 additional teacher calls. The new search recovered all
24 exceptions through feedback queries and matched all **31,050**
checked inputs.

| Seed | Previous calls | Updated calls | Previous bits | Updated bits | Full ordering calls |
| --- | ---: | ---: | ---: | ---: | ---: |
| 46022 | 34,058 | 8,684 | 33,250 | 8,199 | 1,046 |
| 46009 | 34,472 | 22,064 | 33,506 | 21,421 | 1,469 |
| 46014 | 34,346 | 27,428 | 33,378 | 26,783 | 1,467 |
| 46029 | 34,472 | 9,228 | 33,506 | 8,586 | 1,462 |
| 46050 | 34,247 | 20,395 | 33,280 | 19,751 | 1,461 |
| 47108 | 3,951 | 2,308 | 2,983 | 1,663 | 1,470 |
| Total | 175,546 | **90,107** | 169,903 | **86,403** | 8,375 |

Full orderings passed all six with 2,643 feedback requests carrying
34,929 orderings. Guided search passed with 6,224 calls and access
to the teacher's comparisons. Label-only opaque search found none
of the 24 exceptions in 392,009 calls, or in 781,797 with twice
the budget. Search with counterexamples off, boundary probes alone,
automatic probing, a constant bit, any equality and the first
less-than result all missed every exception.

#### Where the savings come from

The initial sweep samples each wide field at 32 intervals, with
fewer probes near the word ends. It completes the 128 intervals
immediately for one or two changes. Flat fields wait until all
fields look flat and the sweep has found no new label discrepancy.
This saves work on fields that become relevant only after an outer
guard is fixed. A flat field can still conceal a pair when another
field changes.

On records with two to six fields of at least 16 bits each, the
boundary pass initially uses eight training rows for isolation and
neighbor checks. Word edges, shifts, powers, boundary pairs and
relationship probes remain in place. If parity finds four new
disagreements and there are no other known misses, the search uses
its local checks around those four points. In every other case it
finishes the ordinary boundary pass through the shared cache.

An earlier experiment stopped the training-row checks after two
feedback hits. That missed an extra exception visible only beside
training row 64. The final rule recovered it after one, two and
three feedback hits. Once all four slots are occupied, an unrelated
fifth error near a later training row can still go undetected.

#### Comparing the changes separately

The middle column of parity results uses the revised sweep with
the previous boundary pass. Staging the boundary probes saved
another 336 calls on each of the six teachers. It left the parity
requests, exceptions found and errors unchanged on both full sets.
The six replays are a subset of `--trio-holdout`.

| Rust suite | Previous parity | Revised sweep only | Revised sweep and boundary pass | Full orderings |
| --- | ---: | ---: | ---: | ---: |
| `--trio-six` | 0/6 · 175,546 | 6/6 · 92,123 | **6/6 · 90,107** | 6/6 · 8,375 |
| `--trio-holdout` | 1,402/1,408 · 3,061,745 | 1,408/1,408 · 2,848,893 | **1,408/1,408 · 2,719,869** | 1,408/1,408 · 1,604,006 |
| `--six-holdout` | 1,405/1,408 · 3,078,191 | 1,405/1,408 · 2,951,150 | **1,405/1,408 · 2,822,462** | 1,408/1,408 · 1,604,084 |

Calls fell **11.17%** on the original holdout and **8.31%** on
the separate `--six-holdout` panel. Each set checks 7,266,432
inputs. The three parity versions made the same eight errors on
the new set. At seeds 48075 and 49028 the 32-bit sweeps stayed
flat and missed two and four exceptions respectively. At seed
50018 the 64-bit search found one of three exceptions behind a
shared guard. We kept this set separate from the design of the cuts.

The grid still leaves gaps. In a separate test spanning widths
16 through 64, parity bracketed all four changes in 1,176 cases
with a narrow pair centered on a rounded cut. Reflecting thresholds
with `max - value` can move the pair one or two integer steps away
from the cut. The same search missed 28 of 588 such cases, all at
widths 16 through 21. The largest count in either test was 32,884
attempts. The learner caches repeat visits to the same input.

#### Total teacher calls after the six fixes

Each family, width and seed counts once. We excluded targeted replays
and reproduced the previous learner's 32 archived CSVs byte for byte.
The first two rows are subsets of the earlier panels.

| Rust panels | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| 96 wide controls | 96 passed, 183,600 | 96 passed, 178,552 | 96 passed, 99,283 |
| 320 two-exception controls | 320 passed, 1,311,758 | 320 passed, 1,280,254 | 320 passed, 343,362 |
| Earlier 21,248 | 21,242 passed, 43,129,983 | **21,248 passed, 39,149,810** | 21,248 passed, 24,219,930 |
| All 22,656 | 22,647 passed, 46,208,174 | **22,653 passed, 41,972,272** | 22,656 passed, 25,824,014 |

The revised parity search saved **3,980,173 calls** on the earlier
panels and **4,235,902 calls** overall, or **9.17%**. No previous
pass became a failure. Across all 116,974,496 checks the only errors
were the eight missed exceptions on the new holdout. Full orderings
still used fewer calls and required richer feedback.

Of the 22,656 panels, 22,480 cost fewer calls, 79 stayed equal and
97 cost more. The largest increase was 216 calls. Median calls fell
from 1,530 to 1,405 and the 95th percentile from 3,950 to 3,838.
Peak calls stayed at 65,094. Total parity requests fell from
25,859,167 to 23,711,428.

#### CLI costs and verification of the six programs

The CLI used 128 training rows and ran 1,064 learning commands.
Each cell gives the number of passing teachers and the sum of
additional calls for one run per teacher.

| CLI teachers | Previous parity | Updated parity | Full orderings | Label-only opaque |
| --- | ---: | ---: | ---: | ---: |
| Six replays | 0/6 · 177,850 | **6/6 · 90,107** | 6/6 · 10,679 | 0/6 · 391,560 |
| Two exceptions | 64/64 · 268,176 | 64/64 · 261,992 | 64/64 · 93,277 | 0/64 · 4,171,136 |
| Wide inputs | 8/8 · 24,472 | 8/8 · 23,576 | 8/8 · 10,844 | 0/8 · 521,392 |
| Structured opaque teachers | 10/10 · 26,675 | 10/10 · 26,035 | 10/10 · 16,767 | 10/10 · 96,181 |

The six programs from parity matched the generated source from
full orderings and guided search. Guided search took 8,528 calls.
Memory and representation learning produced six programs each
but missed exceptions on every panel. Discovery and bit trees
published none. Ranking alone reproduced the earlier results on
all 126 Rust comparisons, excluding elapsed time.

For the six replays the sums of three-trial CLI medians were 6.27 s
for previous parity, 4.97 s for updated parity and 5.00 s for full
orderings. The other CLI suites used one trial. The host was busy
and the CLI build inventories for `574f1db6` and `db2ac048` also
differed in 24 standard library files. Use teacher calls to compare
the searches. The Rust comparison used matching dependencies.

We verified the six unreviewed releases with their original contracts,
then repeated the checks with an explicit postcondition for each
exception. The strengthened runs produced the same learned models
and validation reports. All twelve releases passed `kamotsu verify`
and reproduced the executable, Ofuda and lock on a locked rebuild.
The native checker replayed 60 original and 108 strengthened
obligations with zero assumptions. These checks establish the stated
contracts. The input panels sample the rest of the domain.

### Flat sweeps and a shared guard

Build `db2ac048` found one of nine exceptions on three teachers
in `--six-holdout`. The updated parity search found all nine and
matched **15,479 of 15,479** checked inputs. It uses the ordinary
labels and at most one comparison bit on selected queries. The
learner receives no input-value hints, comparison operands, guard
counts or teacher source. Seeds and exception coordinates belong
to the benchmark. The limits remain 34,816 parity attempts and
65,536 additional teacher calls.

#### What the sweep missed

- At **48075**, both changes lay between 28.70% and 59.02% of a
  single cell in the 2,048-way grid. The old lower cut at 2/7 fell
  just short. The new 5/16 cut falls inside.
- At **49028**, both pairs disappeared between binary probes. One
  occupied 89.70% to 98.00% of a cell. A cut at 15/16 exposed it.
  The search then found the other pair, from 79.93% to 99.26%
  of another cell, with a cut at 7/8.
- At **50018**, the outer guard exposed one inner change. Two
  more were between 0.19% and 1.36% of a cell in the 128-way
  inner grid. A cut at 1/128 separated them.

The [sweep](../toolchain/learn/induction/bit_spacing.mkt) still
spends two probes per cell on the final flat retry. It uses 5/16
and 11/16, shifting the higher cut to 15/16 in the first cell of
each group of eight and the lower cut to 1/16 in the last. When
this exposes a pair, the next sweep starts at alternate outer
eighths. Inside a lone guard it checks close to every other grid
line from both sides before finishing the interior cuts.

#### Comparing the three replays

The Rust driver uses 64 training rows. Calls include additional
labels requested during learning. The parity columns count which
of those calls requested the extra bit.

| Seed | Exceptions before → after | Previous calls | Updated calls | Parity requests before → after | Full ordering calls |
| --- | ---: | ---: | ---: | ---: | ---: |
| 48075 | 0 → 2 | 65,090 | 33,957 | 12,542 → 33,149 | 914 |
| 49028 | 0 → 4 | 65,094 | 9,744 | 12,542 → 9,469 | 1,044 |
| 50018 | 1 → 3 | 2,675 | 2,202 | 1,715 → 1,228 | 1,213 |
| Total | **1 → 9** | 132,859 | **45,903** | 26,799 → **43,846** | 3,171 |

At 48075 the newly visible pair triggered a search for a possible
second pair. That cost extra bits but avoided the much larger
label-only fallback. Full feedback recovered all three teachers
with 569 requests carrying 7,954 comparison orderings. Guided search
used 2,736 calls and access to the teacher's comparisons. Label-only
opaque search found no exceptions in 194,808 calls or in 390,971
with twice the budget. Probes off, boundary only, automatic probing,
a constant bit, any equality and the first less-than result also
missed all nine exceptions.

#### Separating the query savings

The learner now resolves changes inside a word edge before spending
calls on intermediate values. It refines the 32 intervals in two
steps, to 64 and 128. At three changes, another pair would exceed
the four-point repair limit. The short sweep for two visible changes
shares its last two central cuts across mirrored cells. This saves
up to 128 attempts. Dropping both cuts lost seed 29086 in testing.

For two to six fields of at least 16 bits each, the learner starts
relationship probes on one training row. When the first ordinary
checks reveal a disagreement it finishes those probes immediately.
For example, on the 32-bit `quarter` teacher at seed 73 the first
version deferred the checks and spent 4,291 parity requests on a
relation already visible in the labels. Finishing the checks early
restored the original 793 calls with zero parity requests.

Otherwise the learner completes the usual eight rows through the
cache after the sweep unless parity alone filled all four repair
slots. A separate regression checks a label-only exception
in the eighth relationship context after one, two or three parity
hits. Once all four slots are full, the shortcut can still miss
a fifth defect near a later training row.

A late relationship hit can also change how the learner interprets
one visible parity change. In a separate test, setting the two fields
of the second training row equal exposed a guard. The previous search
found three exceptions in 1,522 calls. Deferring that check without
revisiting the guard found only one in 2,357 calls. The final search
found all three in 3,062 calls. It retries at most once when the
initial ordinary checks found no discrepancy and at least two
repair slots remain. Every visit, including a cache hit, counts
against the remaining ordinary attempt limit.

| Rust suite | Previous parity | New sweep only | New sweep and staged relationship checks | Full orderings |
| --- | ---: | ---: | ---: | ---: |
| `--six-three` | 0/3 · 132,859 | 3/3 · 46,113 | **3/3 · 45,903** | 3/3 · 3,171 |
| `--six-holdout` | 1,405/1,408 · 2,822,462 | 1,408/1,408 · 2,689,743 | **1,408/1,408 · 2,603,728** | 1,408/1,408 · 1,604,084 |
| `--next-holdout` | 1,405/1,408 · 2,752,519 | 1,405/1,408 · 2,706,411 | **1,405/1,408 · 2,621,054** | 1,408/1,408 · 1,603,734 |
| `--next-validation` | 1,404/1,408 · 2,697,296 | 1,404/1,408 · 2,649,802 | **1,404/1,408 · 2,564,654** | 1,408/1,408 · 1,604,048 |

The three replays are part of `--six-holdout`. Each full set
checks 7,266,432 inputs. Staging relationship checks saved another
86,015 calls on that set. It left the bit requests, discoveries and
errors unchanged across all three sets.

An intermediate version replaced the 3/10 inner cut in some cells.
That version lost two exceptions at seed 53043 in `--next-holdout`.
Restoring the cut and adding the edge check separately recovered
both. We then ran `--next-validation` with fresh streams. Final
parity and previous parity made the same errors on both newer sets,
missing two exceptions each at 52010, 52055 and 53100 on the first,
and 55063, 55044, 56057 and 56060 on the second. Calls fell **4.78%**
and **4.92%**, respectively.

#### Query costs across the Rust suites

We replayed the previous learner and matched all 34 archived CSVs
byte for byte. We used the same driver and dependencies for the
new comparisons. Each row counts passing panels and additional
teacher calls. The controls and the 1,408 teachers in `--six-holdout`
are included in the earlier 22,656. The total counts each teacher
once, excluding targeted replays.

| Rust panels | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| 96 wide controls | 96 passed, 178,552 | 96 passed, 186,415 | 96 passed, 99,283 |
| 320 two-exception controls | 320 passed, 1,280,254 | 320 passed, 1,239,752 | 320 passed, 343,362 |
| Earlier 22,656 | 22,653 passed, 41,972,272 | **22,656 passed, 39,821,079** | 22,656 passed, 25,824,014 |
| All 25,472 | 25,462 passed, 47,422,087 | **25,465 passed, 45,006,787** | 25,472 passed, 29,031,796 |

The new parity search saved **2,415,300 calls (5.09%)** overall.
It saved **3.16%** on the two-exception controls, where 317 teachers
cost less and three stayed equal. The wide controls cost **4.40%**
more. Of the 25,472 panels, 13,542 cost less, 11,870 stayed equal
and 60 cost more. The largest increases were 5,904 calls at seed
43018 and 2,210 on the 64-bit `band` teacher at seed 73.

Median calls fell from 1,408 to 1,403, the 95th percentile from
3,838 to 3,710 and the maximum from 65,094 to 35,242. Total parity
requests fell from 26,901,173 to 26,152,568. No earlier pass became
a failure. The updated search missed 14 of 131,507,360 checked inputs.
Full feedback passed all panels with fewer calls, returning 86,242,081
comparison orderings across 6,217,381 requests.

#### Sensitivity to narrow gaps

We also moved a pair across eight adjacent cells at both 32 and
64 bits. Each gap spanned just under 1/64 of a cell. The first
test used centers spaced 1/128 apart. The second shifted the grid
of centers by half that spacing and omitted the last position to
keep both changes inside the cell. The table counts cases where
the raw parity sweep probed both sides of both changes. These
deliberately narrow gaps are separate from the teacher benchmarks.

| Hidden pair | Previous → updated, 2,032 positions | Previous → updated, 2,016 shifted positions |
| --- | ---: | ---: |
| Flat through the binary sweeps | 64 → 32 | 64 → 64 |
| Two other changes visible | 304 → 288 | 608 → 576 |
| Behind a shared guard | 304 → 320 | 320 → 336 |

Moving the flat cuts changes which pairs are visible. Even with the
same total on shifted positions, 64 previously missed pairs became
visible and 64 earlier successes were lost. The shorter search with
two visible changes loses some coverage, while the extra inner pass
finds more pairs at additional cost. In a separate check of earlier
cuts across widths 16 through 64, all 1,176 centered cases passed.
Reflecting the thresholds displaced some pairs by one or two integer
steps. The search still missed 28 of 588 such cases at widths 16–21.

#### CLI costs and verification of the three programs

The CLI used 128 training rows and ran 971 learning commands.
Each cell gives passing teachers and total additional calls for one
run per teacher. The extra rows change the cost of ordinary probes.

| CLI teachers | Previous parity | Updated parity | Full orderings | Label-only opaque |
| --- | ---: | ---: | ---: | ---: |
| Three replays | 0/3 · 133,247 | **3/3 · 46,671** | 3/3 · 4,323 | 0/3 · 195,393 |
| Two exceptions | 64/64 · 261,992 | 64/64 · 253,813 | 64/64 · 93,277 | 0/64 · 4,171,136 |
| Wide inputs | 8/8 · 23,576 | 8/8 · 24,600 | 8/8 · 10,844 | 0/8 · 521,392 |
| Structured opaque teachers | 10/10 · 26,035 | 10/10 · 26,795 | 10/10 · 16,767 | 10/10 · 96,181 |

On the three replays, parity, full orderings and guided search
generated identical source. Guided search used 3,888 calls. Memory
and representation learning generated programs that missed exceptions
on all three panels. Discovery and bit trees published none. All 126
Rust ranking comparisons matched the earlier results apart from timing.

For the three replays, the sums of per-teacher median times over
three trials were 2.56 s for previous parity, 2.00 s for updated
parity and 1.60 s for full orderings. The other CLI suites ran once.
The host was busy, and the CLI builds `db2ac048` and `f899bc6d`
also differed in nine standard library files. Use the Rust query
counts with matching dependencies to compare the searches.

We verified the three unreviewed releases with their original
contracts, then added a postcondition for each exception in separate
verification packages. The models and validation reports stayed
identical. All six releases passed `kamotsu verify` and reproduced
the executable, Ofuda and lock on a locked rebuild. The native
checker replayed 30 original obligations and 48 in the strengthened
packages with zero assumptions. This checks the stated contracts.
The input panels do not establish equivalence over the entire domain.

### Seven hidden pairs

Build `f899bc6d` found two of four exceptions on each of seven
teachers from `--next-holdout` and `--next-validation`. The revised
one-bit search found **all 28 exceptions** and matched all **36,225**
checked inputs. It requested one parity bit on selected calls. Only
disagreements in ordinary labels authorized repairs. The learner
received no input values as hints, teacher source, guard counts or
comparison orderings. The search still allows 34,816 probe attempts
with parity and 65,536 additional teacher calls in total.

#### Where the two changes cancelled

Two changes inside one interval leave its endpoint bits equal. On
three teachers, two other changes were immediately visible and the
search used its shorter sweep. On four, the first visible pair appeared
only after one or more retries. Each row below shows the missed range
as percentages of **one** cell, the new cut inside it and the Rust
driver's additional teacher calls with 64 training rows.

| Seed | Cells | Missed range within a cell | Separating cut | Previous calls | Updated calls |
| --- | ---: | ---: | ---: | ---: | ---: |
| 52010 | 2,048 | 94.883%–97.030% | 61/64 | 34,185 | 21,143 |
| 52055 | 2,048 | 97.604%–99.902% | 47/48 | 35,240 | 20,739 |
| 53100 | 128 | 94.898%–95.847% | 61/64 | 3,422 | 1,710 |
| 55044 | 2,048 | 59.785%–61.018% | 3/5 | 34,729 | 14,237 |
| 55063 | 2,048 | 6.794%–8.337% | 5/64 | 34,441 | 18,569 |
| 56057 | 128 | 59.895%–59.969% | 307/512 | 3,422 | 2,671 |
| 56060 | 128 | 88.305%–89.172% | 57/64 | 3,423 | 2,738 |
| Total | | | | **148,862** | **81,807** |

The seven replays took **45.05% fewer calls**. Bit requests fell
from 142,893 to 80,845. Full feedback passed all seven in 8,172
calls, with 2,104 requests returning 33,859 orderings. Guided search
used teacher source and passed in 6,648 calls. Label-only opaque
search found none of the exceptions in 454,282 calls or in 912,293
with twice the limit. Probes off, boundary only, automatic probing,
a constant bit, any equality and the first less-than result also
missed all 28 exceptions.

#### Which changes saved queries

The [parity sweep](../toolchain/learn/induction/bit_spacing.mkt)
mirrors its cuts across blocks of eight cells. With two changes
visible from the start, it splits each eighth once and uses two
additional cuts per cell, down from three. One option rounds two
fifths and three fifths to a grid of 512 steps, the resolution of
a root cell on a 16-bit word. At seed 56057, the exact three-fifths
cut would fall outside the gap. Its rounded value lands inside.

When a pair first appears on the 512-way retry, the search varies
the first sixteenth of a fine cell by one sixty-fourth in each
direction. After the 1,024-way retry it places cuts up to twice as
close to the edges and alternates three eighths with two fifths.
An early version moved the one-eighth cut and lost seed 49006.
Keeping that cut and varying the outer probe recovered it.

Three visible changes leave no room for another pair under the
four-point repair limit. The learner then bisects immediately,
skipping any remaining dense word-edge probes. It also starts
[ordinary probes](../toolchain/learn/induction/counterexamples.mkt)
on one training row for records with two to six fields of at least
16 bits. The first boundary pass on two fields takes at most 96
proposals. The learner completes the ordinary checks on an early
label disagreement or after parity unless parity filled all four
repair slots. Skipping deferred checks can miss a fifth defect.

We paired the new sweep with the earlier boundary probes to
separate the effects. Each cell gives passing teachers and total
additional calls. The replays are a subset of the first two sets.

| Rust suite | Previous parity | New sweep only | Both changes | Full orderings |
| --- | ---: | ---: | ---: | ---: |
| `--next-seven` | 0/7 · 148,862 | 7/7 · 83,029 | **7/7 · 81,807** | 7/7 · 8,172 |
| `--next-holdout` | 1,405/1,408 · 2,621,054 | 1,408/1,408 · 2,512,056 | **1,408/1,408 · 2,434,488** | 1,408/1,408 · 1,603,734 |
| `--next-validation` | 1,404/1,408 · 2,564,654 | 1,408/1,408 · 2,448,114 | **1,408/1,408 · 2,370,546** | 1,408/1,408 · 1,604,048 |
| `--seven-holdout` | 1,402/1,408 · 2,597,870 | 1,402/1,408 · 2,520,097 | **1,402/1,408 · 2,443,465** | 1,408/1,408 · 1,604,102 |
| `--seven-validation` | 1,406/1,408 · 2,527,107 | 1,406/1,408 · 2,446,531 | **1,406/1,408 · 2,369,495** | 1,408/1,408 · 1,604,209 |

On the two sets containing the seven failures, the revised sweep
saved 225,538 calls and the shorter boundary pass saved 155,136
more. Changing the boundary pass left parity requests, discoveries
and errors unchanged on these four sets.

#### Query costs on all 28,288 teachers

We replayed the 37 archived suites with the previous executable
and again with the new driver linked to the previous learner.
All 37 CSV files matched byte for byte. The table counts each
teacher once, excluding targeted replays. Both control groups
and the two sets containing the seven misses are included in the
earlier 25,472.

| Rust panels | Previous parity | Updated parity | Full orderings |
| --- | ---: | ---: | ---: |
| 96 wide controls | 96 passed, 186,415 | 96 passed, 186,415 | 96 passed, 99,283 |
| 320 two-exception controls | 320 passed, 1,239,752 | 320 passed, 1,199,253 | 320 passed, 343,362 |
| Earlier 25,472 | 25,465 passed, 45,006,787 | **25,472 passed, 42,128,433** | 25,472 passed, 29,031,796 |
| All 28,288 | 28,273 passed, 50,131,764 | **28,280 passed, 46,941,393** | 28,288 passed, 32,240,107 |

Overall, the learner saved **3,190,371 calls (6.36%)**. No earlier
pass became a failure. Of the 28,288 teachers, 20,031 cost fewer
calls and 8,256 stayed equal. The only increase was 117 calls at
seed 2017, where the search reached the hidden pair later. Calls
fell **3.27%** on the two-exception controls. The wide controls
used the same number of calls and 11 additional bit requests.

Median calls fell from 1,403 to 1,299 and the 95th percentile
from 3,710 to 3,583. Peak calls stayed at 65,373. Parity requests
fell from 29,136,538 to 27,514,399. Across 146,040,224 checked
inputs the number of mismatches fell from 32 to 18. Full feedback
returned 95,757,911 orderings across 6,905,056 requests.

#### Limits of the revised spacing

We chose the two additional sets of streams before testing the
revised search. Both parity versions missed the same eight teachers.
On `--seven-holdout` they missed two exceptions each at seeds 58026,
58017, 58037, 58042, 59008 and 59114. On `--seven-validation` they
missed all four at 61014 and two at 62064. Calls fell **6.09%**
across those 2,816 teachers. Full orderings passed every panel.

The short sweep trades some coverage of narrow gaps for fewer
calls. We repeated the [moving pair test](#sensitivity-to-narrow-gaps)
with two other changes visible. On the original grid, the revised
sweep bracketed 284 of 2,032 pairs, down from 288, with 44 gains
and 48 losses. On the shifted grid it bracketed 544 of 2,016,
down from 576, with 64 gains and 96 losses. The flat and shared
guard results stayed the same. In a separate test of the revised
cuts at widths 16–64, the search bracketed all four changes in all
1,568 aligned trials. Reflecting thresholds about the maximum word
value displaced the pairs slightly and produced 51 misses in 784
trials. These synthetic controls are separate from the teacher suites.

#### CLI costs and verification of the seven programs

The CLI used 128 training rows and ran 1,095 learning commands.
Each cell gives passing teachers and the sum of additional teacher
calls for one run per teacher.

| CLI teachers | Previous parity | Updated parity | Full orderings | Label-only opaque |
| --- | ---: | ---: | ---: | ---: |
| Seven replays | 0/7 · 151,550 | **7/7 · 81,807** | 7/7 · 10,860 | 0/7 · 455,831 |
| Two exceptions | 64/64 · 253,813 | 64/64 · 245,633 | 64/64 · 93,277 | 0/64 · 4,171,136 |
| Wide inputs | 8/8 · 24,600 | 8/8 · 24,600 | 8/8 · 10,844 | 0/8 · 521,392 |
| Structured opaque teachers | 10/10 · 26,795 | 10/10 · 26,795 | 10/10 · 16,767 | 10/10 · 96,181 |

The new search found all four exceptions during the parity sweep
on each replay. It could skip the deferred boundary checks, so the
extra training rows did not increase its query cost. Parity, full
feedback and guided search produced identical source on all seven
teachers. Guided search used 9,336 calls. Memory and representation
learning generated programs that missed exceptions on every panel.
Discovery and bit trees published none. All 126 Rust ranking
comparisons matched the previous results apart from elapsed time.

For the seven replays we summed the per-teacher median times over
three trials. Previous parity took 10.20 s, updated parity 9.32 s
and full feedback 7.75 s. The other CLI suites ran once. The host
was busy and the CLI builds `f899bc6d` and `76e4b7ee` also differed
in ten standard library files. The Rust query comparisons used
matching dependencies.

We verified each unreviewed release under its original contract
and repeated the test with an explicit postcondition per exception
in separate packages. The learned models and validation reports
stayed identical. All 14 releases passed `kamotsu verify` and
reproduced the executable, Ofuda and lock on locked rebuilds.
The native checker replayed 70 original obligations and 126 in
the strengthened packages with zero assumptions. These results
establish the stated contracts. Agreement on the targeted inputs
does not establish equivalence over the entire word domain.

### Eight parity replays

Build `76e4b7ee` missed eight teachers on `--seven-holdout` and
`--seven-validation`. It found **12 of 30 exceptions**. The revised
one-bit search found **all 30** and matched **41,368 of 41,368**
targeted checks. Additional teacher calls fell **52.51%** and bit
requests fell **35.74%**. The learner still accepts a repair only
when the ordinary label disagrees. It receives no input-value hints,
comparison operands, ordering trace or teacher source.

Each pair below flipped the bit twice between consecutive samples,
leaving the endpoints equal. The fractions locate the separating
probes within a single interval, measured from its lower end. The
Rust driver starts with 64 observations. Call counts exclude those
observations and the scoring panel.

| Seed | Width | Sweep | Intervals | Fraction | Previous calls | Revised calls |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| 58017 | 64 | First retry | 2,048 | 81/128 | 34,473 | 14,858 |
| 58026 | 32 | Second retry | 2,048 | 85/128 | 34,184 | 13,642 |
| 58037 | 64 | Second retry | 2,048 | 11/25 | 34,729 | 22,010 |
| 58042 | 64 | First retry | 2,048 | 53/64 | 34,346 | 28,978 |
| 59008 | 32 | Shared guard | 128 | 3/4 | 2,579 | 1,434 |
| 59114 | 32 | Shared guard | 128 | 29/48 | 2,580 | 1,666 |
| 61014 | 64 | Two hidden pairs | 2,048 | 3/32 and 1/2 | 65,373 | 15,921 |
| 62064 | 64 | Two visible changes | 128 | 215/256 | 3,583 | 2,105 |
| **Total** | | | | | **211,847** | **100,614** |

The [sweep](../toolchain/learn/induction/bit_coarse.mkt) starts
with 16 intervals per wide field. On a flat response across all
fields it tries the missing midpoints before filling the edges.
Three visible changes already justify bisection under the four-point
repair limit. With two changes visible after the initial refinements,
the learner budgets an average of nine further cuts per interval
after splitting it into eighths, down from ten. The cuts are mirrored
across blocks of eight intervals. Deeper retries and the search behind
a shared guard vary a few positions within each block. The schedule
uses the depth and interval index. The seeds belong to the benchmark.

To separate the effects, we called the parity sweep directly on
28,192 multiple-exception teachers. Each row adds one change to the
row above it. This counts attempts before caching and excludes the
ordinary search, so it differs from teacher calls and returned bits.

| Change | All exceptions reached | Parity attempts |
| --- | ---: | ---: |
| Previous sweep | 28,184 | 27,689,437 |
| Start with 16 intervals | 28,184 | 27,131,551 |
| Shorten the sweep for two visible changes | 28,185 | 26,537,873 |
| Stagger cuts on the first two retries | 28,189 | 26,482,776 |
| Move two probes behind a shared guard | 28,191 | 26,479,897 |
| Vary the final edge cuts on a flat response | **28,192** | **26,483,137** |

At 61014 the last change exposes one pair and a midpoint then
separates the other. That teacher needs 15,780 bit requests, up from
12,542, but avoids most of the label-only fallback. The limits remain
34,816 parity attempts and 65,536 additional calls per teacher.

#### Comparison with the other searches

| Method on the eight replays | Passed | Exceptions found | Additional calls |
| --- | ---: | ---: | ---: |
| Label-only opaque | 0/8 | 0 | 521,348 |
| Label-only opaque with twice the limit | 0/8 | 0 | 1,042,479 |
| Previous parity | 0/8 | 12 | 211,847 |
| Revised parity | **8/8** | **30** | **100,614** |
| Full comparison feedback | 8/8 | 30 | 10,200 |
| Guided by teacher source | 8/8 | 30 | 7,904 |

Parity requested 98,149 bits, down from 152,738. Full feedback
received 37,189 orderings on 2,844 requests. Probes off, boundary
only, automatic probes, a constant bit, any equality and the first
less-than result all missed every exception.

The Rust comparison counts each panel once in the combined row.
The two original holdouts and both control groups are included in
the earlier panels. Each parity column shows passes and additional
calls. Full comparison feedback passed every panel.

| Group | Previous parity | Revised parity | Call reduction | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Wide controls | 96/96 · 186,415 | 96/96 · 185,641 | 0.42% | 99,283 |
| Two-exception controls | 320/320 · 1,199,253 | 320/320 · 1,154,006 | 3.77% | 343,362 |
| Two original holdouts | 2,808/2,816 · 4,812,960 | 2,816/2,816 · 4,581,313 | 4.81% | 3,208,311 |
| All earlier panels | 28,280/28,288 · 46,941,393 | 28,288/28,288 · 45,677,668 | 2.69% | 32,240,107 |
| Two new holdouts | 2,815/2,816 · 4,700,291 | 2,815/2,816 · 4,579,885 | 2.56% | 3,208,222 |
| Combined | 31,095/31,104 · 51,641,684 | 31,103/31,104 · 50,257,553 | 2.68% | 35,448,329 |

Across all panels, 28,207 used fewer calls, 2,883 used the same
number and 14 used more. The largest increase was
112 calls. All of the more expensive panels still passed.
The median fell from 1,299 to 1,267 and the 95th percentile
from 3,583 to 3,439. Total bit requests fell from
30,283,990 to 28,956,508. The largest single search made
35,242 calls. The peak bit count was 34,274.

#### Limits of the one-bit search

On the separate `--eight-holdout`, both versions missed the same
32-bit teacher at seed 65042. After fixing the shared outer guard,
two changes lie 26.25% and 29.68% of the way across interval 87 of
128. No probe splits them. Both versions passed `--eight-validation`
in full. Full comparison feedback passed both sets.

Removing a probe can lose a pair even when no earlier benchmark
regresses. We placed a pair just under 1/64 of an interval apart
at successive offsets on 32-bit and 64-bit words. With two other
changes already visible, the revised sweep bracketed 268 of 2,032
placements, down from 284. Shifting the offsets by half a step gave
508 of 2,016, down from 544. Behind a shared guard the corresponding
counts were 316 instead of 320 and 336 for both. These tests measure
sensitivity to placement. They do not estimate the prevalence of such
pairs or establish equivalence on untested inputs.

#### CLI costs and contract checks

The CLI starts with 128 observations. The replays compare builds
`76e4b7ee` and `b66fd234`. The build inventories also differ in 18
standard-library files. The Rust comparison above uses the same
driver and dependency versions for both learners. Each cell below gives
panels passed and additional calls for one run.

| CLI panel | Previous parity | Revised parity | Full feedback | Label-only opaque |
| --- | ---: | ---: | ---: | ---: |
| Eight replays | 0/8 · 214,402 | **8/8 · 101,382** | 8/8 · 13,272 | 0/8 · 521,650 |
| Two exceptions | 64/64 · 245,633 | 64/64 · 236,480 | 64/64 · 93,277 | 0/64 · 4,171,136 |
| Wide singletons | 8/8 · 24,600 | 8/8 · 24,472 | 8/8 · 10,844 | 0/8 · 521,392 |
| Structured | 10/10 · 26,795 | 10/10 · 26,697 | 10/10 · 16,767 | 10/10 · 96,181 |

Across the replays the sum of median learning times over three
trials per teacher went from 17.14 s to 12.96 s. Full feedback took
10.44 s and guided search 11.24 s. The four architecture controls
each ran once. Discovery rejected all eight, memory and representation
each published eight mismatches, and bit-tree rejected five and
failed proof on three. The other CLI suites ran once. Fewer calls
did not consistently mean faster runs. On the busy benchmark host,
parity took 54.31 s on the two-exception suite, up from 50.35 s.

Revised parity, full feedback and guided search emitted identical
source for each replay. A separate check repeated parity with the
original contracts and with contracts specifying each exception.
The learned bodies and model counters agreed between the two checks.
All 16 releases verified with 220 obligations and zero assumptions.
Locked rebuilds reproduced the executable, Ofuda and lock bytes.
Verification covers the declared contracts. Panel accuracy measures
the tested inputs.

### Shared guard at seed 65042

Build `b66fd234` found one of the three exceptions on this 32-bit
teacher. Once the outer guard on `x` was satisfied, the bit changed
twice between the same two samples of `y`. The hidden changes were
26.25% and 29.68% of the way across interval 87 of 128, counting
from zero. Sampling at 7/32 and 3/10 gave equal bits. The new 9/32
probe lands at 28.125%, which separates the pair. Bisection then
locates both changes. Only actual label discrepancies trigger repairs.

The [sweep](../toolchain/learn/induction/bit_spacing.mkt) applies this
rule at the end of every eight-interval block, with the reflected
23/32 cut at the start. It keeps the 3/10 cut, which an earlier
teacher at seed 50004 still needs. Neither seeds nor teacher-specific
values enter the learner. The teacher returns a label and, on selected
queries, one bit. The limits remain 34,816 parity attempts and
65,536 additional calls per teacher.

To reduce cost, the initial sweep starts with eight intervals on
wide fields. If all fields look flat, it tries 16 and 32 intervals
in separate passes. This saves work on fields that show no changes
while another field is active. Three visible changes still lead
directly to bisection. A field that remains coarse can hide a pair.

To measure the effects separately, we ran the sweep directly on the
31,008 earlier multiple-exception teachers. Each row adds one change
to the previous row. This counts attempts before caching and excludes
ordinary label probes.

| Change | Teachers with all exceptions reached | Parity attempts | Attempts at 65042 |
| --- | ---: | ---: | ---: |
| Previous sweep | 31,007 | 29,159,069 | 1,763 |
| Eight initial intervals | 31,007 | 28,878,040 | 1,755 |
| Bracket the quarter behind a shared guard | **31,008** | **28,877,986** | **1,013** |

#### Other algorithms on the same teacher

The Rust driver starts with 64 observations. Counts exclude these
and the 5,159 evaluation inputs. Revised parity passed the entire
panel with **28.76% fewer calls** and **42.54% fewer bit requests**
than the previous parity search.

| Search | Checks passed | Exceptions found | Additional calls | Feedback |
| --- | ---: | ---: | ---: | --- |
| Label-only opaque | 5,156 | 0 | 64,668 | Labels |
| Label-only opaque with twice the limit | 5,156 | 0 | 130,340 | Labels |
| Previous parity | 5,157 | 1 | 2,563 | 1,763 bits |
| Revised parity | **5,159** | **3** | **1,826** | 1,013 bits |
| Full comparison feedback | 5,159 | 3 | 928 | 1,186 orderings over 112 requests |
| Guided search | 5,159 | 3 | 840 | Teacher source |

Probes off, boundary checks, automatic probes, a constant bit, any
equality and the first less-than result all missed the three exceptions.

#### Results across suites

The Rust comparison counts each panel once in the combined row.
The two original holdouts and both control groups are included in
the earlier panels. Each parity column shows passes and additional
calls. Full comparison feedback passed every panel.

| Group | Previous parity | Revised parity | Call change | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Wide controls | 96/96 · 185,641 | 96/96 · 186,697 | +0.57% | 99,283 |
| Two-exception controls | 320/320 · 1,154,006 | 320/320 · 1,151,838 | -0.19% | 343,362 |
| Two original holdouts | 2,815/2,816 · 4,579,885 | 2,816/2,816 · 4,553,977 | -0.57% | 3,208,222 |
| All earlier panels | 31,103/31,104 · 50,257,553 | 31,104/31,104 · 49,977,537 | -0.56% | 35,448,329 |
| Two new holdouts | 2,810/2,816 · 4,657,820 | 2,810/2,816 · 4,632,672 | -0.54% | 3,208,156 |
| Combined | 33,913/33,920 · 54,915,373 | 33,914/33,920 · 54,610,209 | -0.56% | 38,656,485 |

Across all panels, 29,819 used fewer calls, 4,029 used the same
number and 72 used more. The largest increase was
24 calls. The 96 wide controls passed with 1,056 more calls.
The extra checks near the quarter cost up to 32 attempts when
the inner sweep finds a single transition and no hidden pair.
The median moved from 1,267 to 1,252 and the 95th percentile
from 3,439 to 3,431. Total bit requests fell from
31,679,029 to 31,373,854. The largest single search made
35,242 calls. The peak bit count was 34,274.

#### Coverage and query cost

We also tested a version that kept all eighth boundaries but cut
the number of later probes from 72 to 62 per block of eight
intervals. It passed all 31,008 earlier sweep simulations. On the
new sets, however, it lost two teachers that the previous version
passed, 32-bit 71054 and 64-bit 71121. We restored the full set of
cuts. The final version passes both.

The final and previous versions miss the same six new teachers.
On `--nine-holdout` these are 64-bit 70044, 70049, 70060 and 70063
and 32-bit 71023. On `--nine-validation` it is 32-bit 74033.
Each misses two of four exceptions. Full feedback finds all four.

Because those sets helped select the final schedule, we ran a
separate simulation after freezing it. Eight sets of 1,408 teachers
used the same layout counts with stream seeds from the first 64 bits
of SHA-256 of `Makoto Learn parity sweep audit BASE LAYOUT` in UTF-8.
The bases start at 10000000 and increase by 3000. Both sweeps
reached all exceptions for 11,249 of 11,264 teachers and missed
the same 15. Attempts fell from 11,235,438 to 11,135,053. This
simulates the sweep alone, without learning or program verification.

Narrow pairs can still cancel. On a grid of pairs separated by just
under 1/64 of an interval behind a shared guard, the revised sweep
bracketed 320 of 2,032 placements, up from 316. With offsets shifted
by half a step, it bracketed 344 of 2,016, up from 336. Results
were unchanged when two other changes were already visible and when
the initial sweep was flat. These tests measure sensitivity to position.

#### CLI replay and verification

The CLI starts with 128 observations. On seed 65042, parity went
from one exception and 2,947 calls to all three and 2,210 calls.
The new program matched all 5,159 evaluation inputs. Guided search
and full feedback generated the same source with 1,224 and 1,312
calls respectively. Opaque label search missed all three even at
twice the budget. Memory and representation each published a
mismatching model. Discovery rejected the task and the bit tree
failed its proof.

| CLI panel | Previous parity calls | Revised parity calls | Full feedback calls |
| --- | ---: | ---: | ---: |
| 8 wide | 24,472 | 24,664 | 10,844 |
| 10 structured | 26,697 | 26,841 | 16,767 |
| 64 two-exception | 236,480 | 236,040 | 93,277 |

All three modes passed all 82 controls. On the seed replay, median
parity time over three trials rose from 466 to 508 ms on a busy
host. The CLI builds (`b66fd234` and `aa546156`) also differed in
16 standard library files. We checked the Rust comparison separately
with matched dependencies. All 126 ranking results agreed apart from
elapsed time.

The benchmark supplied no input-value hints to parity. A separate
verification run added postconditions for all three exceptions to
the original contract. Both runs produced identical learned bodies
and model counters. The original and strengthened releases verified
with 10 and 16 obligations respectively and zero assumptions. Locked
rebuilds reproduced each executable, Ofuda and lock file byte for
byte. The proofs cover the declared contracts. The panel checks
cover the sampled inputs.

### Six cancelling pairs

Build `aa546156` recovered two of four exceptions on each of six
teachers. In each case two changes in the outer comparison fell
between consecutive samples, so the parity at the samples agreed.
The new [sweep](../toolchain/learn/induction/bit_spacing.mkt) changes
the spacing of mirrored probes. The same rules apply to every block
of intervals. Only the benchmark knows the seed, input values and
exception count.

The positions below are percentages of one interval, counting
intervals from zero. The cut is a fraction of the same interval.
A probe inside the pair returns the opposite bit. Bisection can
then locate both transitions. Only label disagreements can change
the learned program.

| Seed | Word and field | Interval | Hidden pair | New cut |
| ---: | --- | ---: | ---: | ---: |
| 70044 | 64-bit x | 375 of 2,048 | 78.78–83.50% | 13/16 |
| 70049 | 64-bit y | 1,796 of 2,048 | 96.46–99.35% | 31/32 |
| 70060 | 64-bit x | 1,224 of 2,048 | 41.26–42.51% | 5/12 |
| 70063 | 64-bit y | 153 of 2,048 | 38.65–39.60% | 25/64 |
| 71023 | 32-bit x | 76 of 128 | 44.00–45.10% | 57/128 |
| 74033 | 32-bit x | 104 of 128 | 8.51–9.88% | 3/32 |

The two 32-bit cases already showed two changes on the initial
grid. Their search uses 74 cuts per block of eight intervals, up
from 72. Keeping the shorter schedule in an earlier experiment
lost an existing regression around 45% of a neighboring interval.
The 64-bit cases initially looked flat. On the first binary retry
the new cuts reach closer to the edge and stagger the probes near
3/8. On the third retry they alternate 5/12 and 2/5 with 3/8.
On the last retry, a quarter of the intervals use 3/16 in place
of 1/4, with the corresponding reflection at the other end.

#### Separating coverage and cost

We ran the sweep alone on all 33,824 earlier multiple-exception
teachers. The counts include attempts that a cache could answer.
Each row adds one change. All use the same limits of 34,816 sweep
attempts and 65,536 total additional teacher calls.

| Sweep | Teachers with all exceptions reached | Attempts on six | All attempts |
| --- | ---: | ---: | ---: |
| Previous | 33,818 | 138,722 | 31,602,108 |
| Revised cuts | 33,824 | 58,448 | 31,692,192 |
| Revised cuts and edge search | **33,824** | **58,424** | **30,261,019** |

The learner now starts with offsets 0, 1 and 63 at either end
of a wide field. When it sees a change within an edge it checks
15, 31 and 47 on that side first. If three changes become visible,
the other end cannot hide another pair within the four-point repair
limit. A fully flat search still fills both ends. A narrow pair can
remain hidden on a quiet edge when changes elsewhere end the sweep.

When one fixed field is close to a word boundary, a nested comparison
may be near either edge too. A split at offset 65 leaves only 64
positions from the sample at offset 1. Otherwise the learner keeps
bisecting the larger interval. A cached label without a bit leaves
the original bracket available.

In 1,568 tests with three outer changes on one edge, the revised
sweep reached all three nested exceptions in at most 174 attempts.
Another 2,352 tests exercised the six new cuts on widths 16 through
64, in both field orders, both comparison directions and reflected
cells. Every test bracketed all four changes at the rounded cuts.

A separate simulation used eight sets of 1,408 teachers, with bases
starting at 20000000 and increasing by 3000. The stream seeds were
the first 64 bits of SHA-256 of the UTF-8 string
`Makoto Learn parity sweep audit BASE LAYOUT`. Both sweeps reached
all exceptions on 11,244 of 11,264 teachers and missed the same 20.
Attempts fell from 10,947,473 to 10,550,442. These simulations
exclude fitting, ordinary probes and verification.

#### Comparing the six replays

The Rust driver used the same 64 observations per teacher and
5,175 checks per evaluation panel. Counts exclude those inputs.
Revised parity passed all 31,050 checks with **58.91% fewer calls**
and **57.88% fewer bit requests**. It received no input-value hints,
comparison orderings or teacher source.

| Search | Exact panels | Exceptions found | Additional calls | Bits requested |
| --- | ---: | ---: | ---: | ---: |
| Opaque labels | 0/6 | 0/24 | 391,204 | — |
| Opaque labels, twice the limit | 0/6 | 0/24 | 781,856 | — |
| Previous parity | 0/6 | 12/24 | 144,204 | 138,722 |
| Revised parity | 6/6 | 24/24 | 59,255 | 58,424 |
| Comparison orderings | 6/6 | 24/24 | 7,941 | — |
| Guided by source | 6/6 | 24/24 | 6,064 | — |

Full comparison feedback requested 33,066 orderings over
2,363 calls. Probes off, automatic and boundary probes, a
constant bit, any equality and the first less-than result each
missed all 24 exceptions.

| Seed | Previous calls | Revised calls | Previous bits | Revised bits |
| ---: | ---: | ---: | ---: | ---: |
| 70044 | 34,243 | 13,564 | 33,276 | 13,424 |
| 70049 | 34,474 | 17,280 | 33,506 | 17,140 |
| 70060 | 34,729 | 12,875 | 33,762 | 12,735 |
| 70063 | 34,472 | 11,548 | 33,506 | 11,409 |
| 71023 | 3,144 | 2,444 | 2,336 | 2,307 |
| 74033 | 3,142 | 1,544 | 2,336 | 1,409 |

#### Query costs across 36,736 panels

The two original holdouts and both control groups are included in
the earlier panels. The combined row counts each panel once. Each
parity column shows passes and additional calls. Full comparison
feedback passed every panel.

| Group | Previous parity | Revised parity | Call change | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Wide controls | 96/96 · 186,697 | 96/96 · 186,147 | -0.29% | 99,283 |
| Two-exception controls | 320/320 · 1,151,838 | 320/320 · 1,158,354 | +0.57% | 343,362 |
| Two original holdouts | 2,810/2,816 · 4,632,672 | 2,816/2,816 · 4,467,250 | -3.57% | 3,208,156 |
| All earlier panels | 33,914/33,920 · 54,610,209 | 33,920/33,920 · 53,508,836 | -2.02% | 38,656,485 |
| Two new holdouts | 2,808/2,816 · 4,623,093 | 2,808/2,816 · 4,537,847 | -1.84% | 3,208,094 |
| Combined | 36,722/36,736 · 59,233,302 | 36,728/36,736 · 58,046,683 | -2.00% | 41,864,579 |

Of the 36,736 panels, 26,902 used fewer calls, 3,364 used the same
number and 6,470 used more. The largest increase was
150 calls. Median calls moved from 1,252 to 1,147 and the
95th percentile from 3,431 to 3,451. Bit requests fell from
34,064,806 to 32,882,838. The peak was 34,274 bits and the
largest search used 35,242 calls.

Most of the savings came from the 6,792 teachers with three
exceptions near the top of the word. They used 988,512 fewer calls
(12.21%). The two-exception controls cost 6,516 more calls. When
both changes are already visible and there is no other pair, the
learner tries the added cuts across the entire short sweep.

In a separate sensitivity test we moved a pair just under 1/64 of
an interval apart across multiple cells with two other changes
visible. The revised sweep bracketed 272 of 2,032 placements, up
from 268. It gained eight and lost four. Offsetting the positions
by half a step gave 516 of 2,016, up from 508, with 16 gains and
eight losses. Counts were unchanged for an initially flat field
and behind a single shared guard.

Both versions missed the same eight of 2,816 new teachers.
Two had four separate outer comparisons, 64-bit 76052 and
32-bit 77116. The other six had three comparisons behind one
shared guard, 64-bit 77015, 80034, 80058 and 80087 and 32-bit
80033 and 80035. Each teacher still had two undetected exceptions.
Full comparison feedback found them all.

#### CLI replay and verification

With 128 training rows, the CLI found 24 exceptions instead of 12.
Parity calls fell from 146,508 to **59,255**. Guided search and full
feedback produced the same source with 8,368 and 10,245 calls.
Opaque labels missed all 24 exceptions even at twice the budget.
Discovery rejected all six. Memory and representation each published
six mismatching models. The bit tree rejected four tasks and failed
proof on two.

| CLI controls | Previous parity calls | Revised parity calls | Full feedback calls |
| --- | ---: | ---: | ---: |
| 8 wide | 24,664 | 24,568 | 10,844 |
| 10 structured | 26,841 | 26,739 | 16,767 |
| 64 two-exception | 236,040 | 237,352 | 93,277 |

All three modes passed all 82 controls. Across the six replays the
sum of median parity times over three trials per teacher fell from
10.33 to 8.24 seconds. The host was busy, and the CLI builds
(`aa546156` and `b69e8a33`) also differed in two native proof files
and 64 standard library files. Use the matched Rust runs for the
isolated search comparison. The new Cargo release reproduced all
five Rust reports for the replays and the four holdouts byte for
byte. All 126 ranking results agreed apart from timing.

The parity benchmark supplied no input-value hints. A separate
verification check added postconditions for every exceptional
input. Each program had identical learned source and model counters
under both contracts. The six original and six strengthened
releases verified with 168 obligations and zero assumptions.
Locked rebuilds reproduced every executable, Ofuda and lock file.
Verification covers the declared contracts. The panel checks cover
the sampled inputs.

### Eight parity misses on wide and shared guards

The [one-bit sweep](../toolchain/learn/induction/bit_probe.mkt)
recovered **26 of 26 exceptions**, up from 10 in build `b69e8a33`.
All eight replays used fewer teacher calls. The learner received
labels and, on request, one parity bit per new row. It received no
comparison orderings, input-value hints, source or exception counts.
The limits stayed at 34,816 parity attempts and 65,536 additional
teacher calls. Only a label disagreement can add a correction.

#### Where the pairs cancelled

Each missed pair flipped the bit twice between samples. On two
teachers this happened in the outer field. On six it happened only
after the learner fixed the outer field at a shared guard. The table
uses zero-based intervals. Both percentages and the new cut are
relative to the start of the listed interval.

| Seed | Word and field | Interval | Hidden pair | New cut |
| ---: | --- | ---: | ---: | ---: |
| 76052 | 64-bit x | 845 of 2,048 | 27.28–29.56% | 9/32 |
| 77116 | 32-bit x | 67 of 128 | 4.47–4.74% | 3/64 |
| 77015 | 64-bit y | 99 of 128 | 19.81–19.94% | 51/256 |
| 80033 | 32-bit y | 65 of 128 | 13.72–19.18% | 1/6 |
| 80035 | 32-bit y | 19 of 128 | 74.54–76.14% | 19/25 |
| 80034 | 64-bit y | 111 of 128 | 40.63–42.73% | 5/12 |
| 80058 | 64-bit y | 107 of 128 | 75.91–78.75% | 19/25 |
| 80087 | 64-bit y | 38 of 128 | 97.76–98.77% | 63/64 |

These positions informed a repeating pattern of cuts. The learner
uses the interval's position within a block and the history of the
sweep. Only the benchmark selects teachers by seed. With two changes
visible early, the sweep now shares 72 fine cuts across eight
intervals, down from 74. After the first retry it tries 9/32 in
one interval out of four and keeps 31/128 for a later pass. Behind
a shared guard it redistributes the same number of cuts, reflecting
the positions across each block.

A retry on a previously flat field can stop as soon as two distinct
intervals with matching endpoints each contain an opposite bit.
Two samples can fall inside the same pair, so the learner counts
each interval only once. With four visible changes on a retry, it
follows the guards it found and skips the rest of that pass on
other flat fields. If unrelated comparisons change first, this
shortcut can miss a useful comparison on a later field.

#### Comparing the eight replays

The Rust driver supplied 64 observations per teacher. The revised
sweep passed all 41,304 checks. It used **63.17% fewer additional
calls** and **69.91% fewer bit requests**. The call counts exclude
the initial observations and evaluation panels.

| Search | Exact panels | Exceptions found | Additional calls | Bits requested |
| --- | ---: | ---: | ---: | ---: |
| Opaque labels | 0/8 | 0/26 | 521,341 | — |
| Opaque labels, twice the limit | 0/8 | 0/26 | 1,042,488 | — |
| Previous parity | 0/8 | 10/26 | 53,854 | 46,637 |
| Revised parity | 8/8 | 26/26 | 19,833 | 14,035 |
| Comparison orderings | 8/8 | 26/26 | 9,217 | — |
| Guided by source | 8/8 | 26/26 | 7,648 | — |

Full feedback returned 19,819 orderings over 1,879 requests.
With probes off, automatic or boundary probes, a constant bit,
any equality or the first less-than result, the learner missed
all 26 exceptions.

| Seed | Previous calls | Revised calls | Previous bits | Revised bits |
| ---: | ---: | ---: | ---: | ---: |
| 76052 | 34,345 | 5,976 | 33,378 | 5,837 |
| 77116 | 3,163 | 1,895 | 2,356 | 1,759 |
| 77015 | 2,798 | 2,140 | 1,838 | 1,166 |
| 80033 | 2,576 | 2,337 | 1,775 | 1,524 |
| 80035 | 2,575 | 1,380 | 1,775 | 568 |
| 80034 | 2,799 | 1,948 | 1,839 | 973 |
| 80058 | 2,799 | 1,934 | 1,838 | 960 |
| 80087 | 2,799 | 2,223 | 1,838 | 1,248 |

#### Separating probe placement from early stopping

We ran the sweep alone on the 36,640 earlier multiple-exception
teachers. Attempts include visits that a cache could answer. Each
row adds one change. The peak stayed at 34,274 attempts.

| Sweep | All exceptions reached | Attempts | Attempts on the eight |
| --- | ---: | ---: | ---: |
| Previous | 36,632/36,640 | 32,873,491 | 46,637 |
| Revised spacing | 36,640/36,640 | 32,658,332 | 14,035 |
| Plus early stopping | 36,640/36,640 | 32,487,147 | 14,035 |

The new spacing recovered all eight. Stopping early saved another
171,185 attempts elsewhere. Across widths 16 through 64, all 1,568
outer trials bracketed the changes and all 1,960 shared-guard trials
found all three exceptions. These trials place the pair around the
rounded cut and include both comparison directions and field orders.

Moving the pairs exposes the limits of those checks. For pairs just
under 1/64 of an interval apart with two other changes visible, the
sweep bracketed 268 of 2,032 placements, down from 272. It gained
four and lost eight. Shifting the positions by half a step gave 508
of 2,016, down from 516, with eight gains and 16 losses. Behind a
shared guard it gained and lost 36 placements in each test. Both
sweeps agreed on all initially flat placements.

A separate simulation used eight sets of 1,408 teachers with bases
starting at 30000000 and increasing by 3000. The stream seeds used
the first 64 bits of SHA-256 of the UTF-8 string
`Makoto Learn parity sweep audit BASE LAYOUT`. Both sweeps reached
every exception on 11,251 of 11,264 teachers and missed the same 13.
Attempts fell from 10,610,778 to 10,495,820. These simulations
exclude fitting, ordinary probes and verification.

#### Query costs across 39,552 panels

Each parity column gives the number of exact panels and additional
calls. The earlier panels include the original holdouts and both
control groups. The combined row counts each panel once, excluding
focused replays. Full comparison feedback passed every panel.

| Group | Previous parity | Revised parity | Call change | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Wide controls | 96/96 · 186,147 | 96/96 · 186,148 | +1 call | 99,283 |
| Two-exception controls | 320/320 · 1,158,354 | 320/320 · 1,148,240 | −0.87% | 343,362 |
| Two original holdouts | 2,808/2,816 · 4,537,847 | 2,816/2,816 · 4,481,638 | −1.24% | 3,208,094 |
| All earlier panels | 36,728/36,736 · 58,046,683 | 36,736/36,736 · 57,658,918 | −0.67% | 41,864,579 |
| Two new holdouts | 2,810/2,816 · 4,578,920 | 2,811/2,816 · 4,505,918 | −1.59% | 3,208,396 |
| Combined | 39,538/39,552 · 62,625,603 | 39,547/39,552 · 62,164,836 | −0.74% | 45,072,975 |

No previously exact panel regressed. Of the 39,552 panels, 7,895
used fewer calls, 31,606 used the same number and 51 used more.
Median calls fell from 1,147 to 1,145 and the 95th percentile from
3,451 to 3,419. Bit requests fell from 35,528,038 to 35,069,518.
Peak usage stayed at 35,242 calls and 34,274 bits.

Two teachers accounted for the largest increases. A 32-bit pair
at seed 16015 straddles 31/128 but misses 9/32. Deferring 31/128
raised the cost from 6,523 to 22,891 calls. At 64-bit seed 76061,
the pair ended at 28.05% of the interval, just before 9/32. Calls
rose from 6,159 to 10,250. Every other increase was at most 32 calls.

The new sets were separate from the teachers used to choose the
spacing. The revised sweep recovered 64-bit seed 85024 and passed
all of `--eleven-validation`. Both versions missed two exceptions
apiece on five teachers in `--eleven-holdout`. Three had separate
outer guards (32-bit 83019 and 83104, 64-bit 83077). Two had a
shared guard (32-bit 83121 and 64-bit 83021).

#### CLI replay and verification for the eight teachers

With 128 training rows per teacher, CLI parity went from 10 to
26 exceptions and from 56,926 to **22,137** calls. Guided search
and full feedback learned the same programs with 10,720 and 12,289
calls. Opaque labels missed every exception even at twice the limit.
Discovery rejected all eight. Memory and representation each
published eight mismatching programs. The bit tree rejected five
and failed proof on three.

| CLI controls | Previous parity calls | Revised parity calls | Full feedback calls |
| --- | ---: | ---: | ---: |
| 8 wide | 24,568 | 24,569 | 10,844 |
| 10 structured | 26,739 | 26,739 | 16,767 |
| 64 two-exception | 237,352 | 235,308 | 93,277 |

All three searches passed all 82 controls. Across the eight replays
the sum of the median parity times over three trials per teacher
fell from 2.64 to 2.39 seconds. On the two-exception controls the
single-trial total rose from 13.90 to 14.28 seconds. The host was
busy and the CLI builds (`b69e8a33` and `b84408d7`) also differed in
14 standard library files. Use the matched Rust runs to isolate
search cost. The Cargo release reproduced the five reports for
the eight replays and four holdouts byte for byte. All 126 ranking
results agreed apart from timing.

The parity benchmarks used no input-value hints. A separate
verification run added postconditions for every exceptional input.
The learned source, model counters and validation data were identical
under both contracts for each teacher. All 16 releases verified
with 212 obligations and zero assumptions. Locked rebuilds reproduced
the executable, Ofuda and lock file for every release. Verification
covers the declared contracts. Panel accuracy covers the tested inputs.

### Ten cancelling pairs and four outer guards

Build `b84408d7` missed five teachers on `--eleven-holdout`.
The first revision recovered those five. In the next two sets,
the previous and first revised sweeps missed five more on
`--twelve-holdout`. The final revision uses all ten as regression
cases. The last two sets, `--thirteen-holdout` and
`--thirteen-validation`, were held back until the sweep was fixed.

The learner gets labels and, on request, a single comparison
parity bit per new row. It receives no seed, input-value hints,
exception count, orderings or teacher source. Only a disagreement
in the label can change the fitted program. The limits remain at
34,816 parity attempts and 65,536 additional teacher calls.

#### Locating the ten pairs

In each case two comparisons changed between consecutive samples.
The equal bits at those samples hid the pair. Four pairs were on
the outer field. Six appeared only after the learner fixed a shared
outer guard. The table gives the zero-based interval in the 128-way
grid. The percentages and cut are relative to that interval.

| Seed | Word and field | Interval | Hidden pair | Cut inside the pair |
| ---: | --- | ---: | ---: | ---: |
| 83019 | 32-bit x | 102 | 59.06–60.15% | 307/512 |
| 83104 | 32-bit x | 99 | 19.45–24.78% | 51/256 |
| 83121 | 32-bit y | 71 | 10.61–15.63% | 1/8 |
| 83021 | 64-bit y | 90 | 70.22–77.05% | 3/4 |
| 83077 | 64-bit x | 117 | 34.21–34.64% | 11/32 |
| 89062 | 32-bit y | 126 | 47.52–56.31% | 31/64 |
| 89128 | 32-bit y | 110 | 1.74–8.95% | 1/16 |
| 89006 | 64-bit y | 118 | 47.82–55.74% | 31/64 |
| 89033 | 64-bit y | 32 | 63.56–67.73% | 2/3 |
| 89126 | 64-bit x | 98 | 77.04–80.36% | 205/256 |

These examples informed the [probe positions](../toolchain/learn/induction/bit_spacing.mkt).
The learner repeats the same mirrored pattern in every block of
eight intervals. The short sweep still shares 72 fine cuts per
block. It now tries 5/16 and 11/32 together in the sixth interval
and staggers other cuts around one fifth and two fifths. The inner
sweep moves cuts closer to the quarters, the center and the edge
while keeping the same total per block.

#### Where the savings came from

The position changes recovered the ten pairs. Two shortcuts
reduced the cost of searching the other teachers.

- With two fields, exactly four visible changes on one field
  and none on the other, the sweep budgets for one point per guard.
  For an interior anchor and a remaining word of at least 16 bits,
  it goes straight to the two endpoints. If they disagree it bisects.
  For an endpoint cached without a bit it tries the neighbor.
  Four unrelated outer comparisons could cause this shortcut to
  skip a cancelling inner pair.
- When a changing field is being refined through 128 intervals,
  an opposite bit inside a previously equal-ended interval exposes
  at least two more changes. That brings the total to at least three.
  The learner starts bisection without finishing the midpoint pass.

The table counts attempts in the isolated sweep on 42,272 earlier
multiple-exception teachers. These include visits that the full
learner can answer from its cache. The peak stayed at 34,274.
The last three rows add one change at a time to the previous sweep.

| Sweep | All exceptions reached | Attempts | Attempts on the ten |
| --- | ---: | ---: | ---: |
| Previous | 42,262/42,272 | 37,701,301 | 20,422 |
| First revision with 70 cuts | 42,267/42,272 | 37,060,136 | 18,670 |
| Final spacing with 72 cuts | 42,272/42,272 | 37,699,247 | 18,121 |
| Plus endpoint checks | 42,272/42,272 | 37,328,303 | 17,993 |
| Plus early midpoint stop | 42,272/42,272 | 37,288,891 | 17,993 |

The first revision used fewer attempts but lost one previously
covered pair on a separate simulation starting at base 40000000.
Restoring the cut at 7/16 in the third interval and adjusting the
other positions preserved all previous passes. Both the original
and final sweeps reached 11,238 of those 11,264 teachers.

A second simulation used eight untouched sets of 1,408 teachers
with bases starting at 50000000 and increasing by 3000. Both
simulations used the first 64 bits of SHA-256 of the UTF-8 string
`Makoto Learn parity sweep audit BASE LAYOUT` for each stream.
The previous and final sweeps reached all exceptions on 11,242
of 11,264 teachers and missed the same 22. Attempts fell from
10,468,677 to 10,361,027. These simulations exclude fitting,
ordinary probes and verification.

#### Sensitivity to pair position

Across widths 16 through 64, all 2,352 outer trials bracketed
the changes and all 1,960 shared-guard trials found the three
exceptions. These trials center the pair on a planned cut and vary
field order and comparison direction. Another 392 trials checked
the endpoint shortcut with and without cached endpoint labels.
In 1,568 paired trials of the midpoint stop, each field started
with one or two visible changes and the first midpoint sometimes
had a cached label without a bit. Both versions bracketed every
transition. Attempts fell from 291,256 to 249,704.

Moving a pair just under 1/64 of an interval apart exposed both
gains and losses. With two other changes visible, the final sweep
bracketed 280 of 2,032 placements, up from 268, with 28 gains
and 16 losses. Behind a shared guard it bracketed 304, down from
320, with 24 gains and 40 losses. Shifting the positions by half
a step gave 500 of 2,016 with two visible changes, down from 508,
and 344 behind a shared guard for both sweeps. The two sweeps
agreed on all initially flat placements.

#### Comparing the ten replays

The Rust driver used the same 64 observations for each teacher.
Revised parity recovered **34 of 34 exceptions**, up from 14.
It passed all 51,654 checks and used **18.28% fewer calls** and
**11.89% fewer bit requests**. Call counts exclude training and
evaluation inputs.

| Search | Exact panels | Exceptions found | Additional calls | Bits requested |
| --- | ---: | ---: | ---: | ---: |
| Opaque labels | 0/10 | 0/34 | 650,674 | — |
| Opaque labels, twice the limit | 0/10 | 0/34 | 1,303,146 | — |
| Previous parity | 0/10 | 14/34 | 29,252 | 20,422 |
| Revised parity | 10/10 | 34/34 | 23,905 | 17,993 |
| Comparison orderings | 10/10 | 34/34 | 11,457 | — |
| Guided by source | 10/10 | 34/34 | 9,456 | — |

Full comparison feedback returned 29,763 orderings over 2,481
requests. With probes off, automatic or boundary probes, a constant
bit, any equality or the first less-than result, the learner missed
all 34 exceptions.

| Seed | Previous calls | Revised calls | Previous bits | Revised bits |
| ---: | ---: | ---: | ---: | ---: |
| 83019 | 3,154 | 2,301 | 2,347 | 2,165 |
| 83104 | 3,132 | 1,739 | 2,324 | 1,604 |
| 83121 | 2,575 | 2,366 | 1,775 | 1,552 |
| 83021 | 2,799 | 2,739 | 1,838 | 1,767 |
| 83077 | 3,418 | 2,145 | 2,452 | 2,005 |
| 89062 | 2,576 | 2,626 | 1,775 | 1,812 |
| 89128 | 2,575 | 2,546 | 1,774 | 1,732 |
| 89006 | 2,799 | 2,875 | 1,839 | 1,902 |
| 89033 | 2,798 | 2,465 | 1,838 | 1,492 |
| 89126 | 3,426 | 2,103 | 2,460 | 1,962 |

The first five went from 15,078 to 11,290 calls (−25.12%).
The second five went from 14,174 to 12,615 (−11.00%). Two shared
guards now cost more because finding the hidden pair late in the
sweep still requires bisection and checking the new corrections.

#### Query costs across 45,184 panels

The parity columns give exact panels and additional calls.
The earlier panels include both controls and the four sets used
during development. The combined row counts each panel once,
excluding the ten focused replays. Full comparison feedback
passed every panel.

| Group | Previous parity | Revised parity | Call change | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Wide controls | 96/96 · 186,148 | 96/96 · 186,062 | −0.05% | 99,283 |
| Two-exception controls | 320/320 · 1,148,240 | 320/320 · 1,148,246 | +6 calls | 343,362 |
| First two sets | 2,811/2,816 · 4,505,918 | 2,816/2,816 · 4,475,367 | −0.68% | 3,208,396 |
| Four development sets | 5,622/5,632 · 9,064,890 | 5,632/5,632 · 9,005,506 | −0.66% | 6,416,827 |
| All earlier panels | 42,358/42,368 · 66,723,808 | 42,368/42,368 · 66,308,382 | −0.62% | 48,281,406 |
| Two untouched sets | 2,813/2,816 · 4,427,285 | 2,813/2,816 · 4,400,439 | −0.61% | 3,208,161 |
| Combined | 45,171/45,184 · 71,151,093 | 45,181/45,184 · 70,708,821 | −0.62% | 51,489,567 |

No previously exact panel regressed. Of 45,184 panels, 14,115
cost less, 30,178 cost the same and 891 cost more. The largest
increase was 149 calls at 32-bit seed 29059. Median calls fell
from 1,146 to 1,141. The 95th percentile stayed at 3,419.
Bit requests fell from 40,191,950 to 39,752,670. Peak usage
stayed at 35,242 calls and 34,274 bits.

Teachers with separate outer guards accounted for 434,158 of the
442,272 calls saved. The two-exception controls used six more
calls in total. Both parity versions missed the same three
teachers on the untouched sets, each by two exceptions.
A shared guard hid the pair at 32-bit seed 95083. Two outer
changes cancelled at 64-bit seeds 95067 and 98127.

#### CLI replay and verification for the ten teachers

With 128 training rows, CLI parity recovered 34 exceptions, up
from 14, and reduced calls from 33,092 to **26,209**. Guided search
and full feedback learned the same programs with 13,296 and 15,297
calls. Opaque labels missed all 34 exceptions even at twice the
budget. Discovery rejected all ten. Memory and representation
each published ten mismatching programs. The bit tree rejected
five and failed proof on five.

| CLI group | Previous parity calls | Revised parity calls | Full feedback calls |
| --- | ---: | ---: | ---: |
| Original five | 16,998 | 12,058 | 7,640 |
| Second five | 16,094 | 14,151 | 7,657 |
| 8 wide controls | 24,569 | 24,568 | 10,844 |
| 10 structured controls | 26,739 | 26,833 | 16,767 |
| 64 two-exception controls | 235,308 | 235,307 | 93,277 |

All three searches passed all 82 controls. Across the ten replays,
the sum of median parity times over three trials per teacher
fell from 3.72 to 3.41 seconds. The host was busy. The CLI builds
(`b84408d7` and `e7979053`) also differed in 24 standard library
files and the Windows provider import list. Use the matched Rust
runs for an isolated comparison. The Cargo release reproduced all
eight reports for the two replays and six sets byte for byte. All
126 ranking rows agreed apart from timing.

The parity benchmark used no input-value hints. A separate check
added postconditions for every exceptional input. The learned source,
model counters and validation data were identical under both contracts
for each teacher. All 20 releases verified with 268 obligations and
zero assumptions. Locked rebuilds reproduced every executable,
Ofuda and lock file. Verification covers the declared contracts.
Panel accuracy covers the tested inputs.

### Three cancelling pairs and deferred outer probes

The previous sweep (build `e7979053`) missed three teachers across
`--thirteen-holdout` and `--thirteen-validation`. In each case two
comparisons flipped between consecutive probes. With no change in
parity at the endpoints, the learner needed a probe inside the pair.
All three pairs lay in the third interval of an eight-interval block.
The first pair only became visible with the outer guard fixed.

| Seed | Word and field | Interval of 128, from zero | Pair within interval | New cut |
| ---: | --- | ---: | ---: | ---: |
| 95083 | 32-bit y | 106 | 51.11–58.62% | 9/16 |
| 95067 | 64-bit x | 50 | 13.02–14.53% | 9/64 |
| 98127 | 64-bit x | 122 | 21.74–22.14% | 7/32 |

The [sweep](../toolchain/learn/induction/bit_spacing.mkt) repeats
these placements in every block and reflects them in the sixth
interval. On the outer field, 23/256 covers part of the gap left by
moving the first eighth. The short sweep still has 72 finer cuts per
block. On the inner field it tries a cut near three fifths in even
intervals and two fifths in odd intervals before trying the other
positions. The replay cases informed these choices. The learner
sees labels and one requested bit per fresh probe. It sees no seed,
teacher code, orderings, exception count or input-value hints.
Only a wrong label can trigger a repair.

#### Where the savings came from

With two fields and one changing interior interval at the 32-way
check, three local cuts can finish that interval up to the 128-way
grid. The learner can then follow a shared guard immediately. If
three fresh disagreements appear, two more points would exceed the
four-point repair limit. That saves the remaining 93 outer probes.
If only one inner change appears, the learner resumes the outer grid
before spending the budget on finer inner cuts. It also resumes if
the inner probes finish with fewer than three disagreements. This
shortcut requires the full ordinary reserve and no earlier hit.

The table counts attempted parity probes in a simulation of the
45,088 multiple-exception teachers from earlier sets. Each row
includes the changes above it. Ordinary label probes, fitting and
verification are excluded.

| Sweep | All points found | Attempts | Attempts on the three misses |
| --- | ---: | ---: | ---: |
| Previous | 45,085 | 39,763,830 | 6,679 |
| Revised cuts | 45,088 | 39,761,334 | 4,287 |
| Defer outer probes | 45,088 | 39,274,686 | 4,283 |
| Reorder inner probes | 45,088 | 39,259,111 | 4,283 |

Across 1,176 paired trials at widths 16 through 64, both versions
found every exception without repeated visits. With the full budget
the revised search saved 93 probes on well-separated points sharing
one guard. It used the same number on a single point and seven more
when a singleton hid a separate outer pair. With a 4,095-attempt
limit, all costs matched.

#### Limits of the revised cuts

Centering the pair on a planned cut passed all 1,176 outer trials
and 392 inner trials at widths 16 through 64. Moving pairs spaced
just under 1/64 of an interval apart through other positions showed
a tradeoff. Across two grids of 32- and 64-bit placements, the new
sweep gained 36 and lost 36 cases with two visible outer changes.
It gained 12 and lost eight behind a shared guard. The two versions
agreed on all initially flat placements.

A separate simulation used eight new sets of 1,408 teachers. The
stream seeds are the first 64 bits of SHA-256 of the UTF-8 string
`Makoto Learn parity sweep audit BASE LAYOUT` with bases starting at
60000000 and increasing by 3000. Both sweeps found every exception
on 11,246 of 11,264 teachers and missed the same 18. Attempts fell
from 10,244,633 to 10,120,571. A pair that fits between samples can
still go undetected.

#### Replaying the three teachers

The Rust driver uses 64 training rows per teacher. The revised
parity sweep found all 11 exceptions, up from five, and passed
15,509 evaluation rows. The 64-bit cases each filled all four
repair slots, letting the search skip later ordinary checks.

| Seed | Previous calls | Revised calls | Previous bits | Revised bits | Full feedback calls |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 95083 | 2,577 | 2,000 | 1,776 | 1,187 | 929 |
| 95067 | 3,420 | 1,362 | 2,452 | 1,221 | 1,474 |
| 98127 | 3,418 | 2,015 | 2,451 | 1,875 | 1,466 |
| **Total** | **9,415** | **5,377** | **6,679** | **4,283** | **3,869** |

Full feedback found all 11 exceptions using 13,467 comparison
orderings. Guided search, which uses input values, did so in 2,968
calls. None of the label-only controls passed a panel, including
opaque search with twice the budget. The constant, any-equal and
first-less bit controls also missed all three teachers.

#### Query costs across 48,000 panels

Each parity column shows exact panels followed by additional teacher
calls. The combined row counts each panel once, excluding focused
replays. The first three rows are subsets of the earlier panels.
Full comparison feedback passed every panel using 162,366,477
comparison orderings.

| Group | Previous parity | Revised parity | Calls saved | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Wide controls | 96/96 · 186,062 | 96/96 · 186,038 | 24 | 99,283 |
| Two-exception controls | 320/320 · 1,148,246 | 320/320 · 1,148,250 | −4 | 343,362 |
| Two sets with the original misses | 2,813/2,816 · 4,400,439 | 2,816/2,816 · 4,366,354 | 34,085 | 3,208,161 |
| All earlier panels | 45,181/45,184 · 70,708,821 | 45,184/45,184 · 70,202,458 | 506,363 | 51,489,567 |
| Two untouched sets | 2,811/2,816 · 4,640,686 | 2,811/2,816 · 4,608,330 | 32,356 | 3,207,883 |
| **Combined** | **47,992/48,000 · 75,349,507** | **47,995/48,000 · 74,810,788** | **538,719** | **54,697,450** |

The revised learner used fewer calls on 7,950 panels, the same
number on 39,887 and more on 163. No previous pass was lost.
Shared guards accounted for 535,132 of the savings, a 4.82%
reduction on those teachers. The median stayed at 1,142 calls
and the 95th percentile at 3,419. Bit requests fell from 42,408,732
to 41,871,630. The peaks of 65,373 calls and 34,274 bits remained
within the unchanged limits of 65,536 and 34,816.

Both versions missed two points on each of the same five teachers
in `--fourteen-holdout` and `--fourteen-validation`. Seed 101025 hid
an inner pair behind a shared guard. Seeds 101058, 103030 and
104064 each hid two of four outer guards. At 64-bit seed 102028
both outer guards fell in a single gap and the entire parity sweep
stayed flat. The other four misses used 32-bit inputs. The two new
sets were kept out of the search design.

#### CLI checks for the three teachers

With 128 training rows per teacher the revised CLI recovered all
11 exceptions, up from five. Guided search used 4,120 calls, with
input values. The label-only searches, memory and representation
controls passed no replay panel. Discovery and bit-tree search
published no model on these three cases.

| Group | Previous parity calls | Revised parity calls | Full feedback calls |
| --- | ---: | ---: | ---: |
| Three replays | 10,567 | 5,761 | 5,021 |
| 8 wide controls | 24,568 | 24,544 | 10,844 |
| 10 structured controls | 26,833 | 26,833 | 16,767 |
| 64 two-exception controls | 235,307 | 235,307 | 93,277 |

All three searches passed all 82 control panels. Across the three
replays the sum of median parity times for three trials per teacher
fell from 1.99 to 1.86 seconds. The machine was busy. The two CLI
builds (`e7979053` and `dab38c77`) also differ in 116 standard
library files and the native proof kernel wrapper. The matched Rust
runs isolate the search changes. The Cargo release reproduced the
five Rust reports for the replay and four sets byte for byte. All
126 ranking rows agreed apart from timing.

A separate verification run added postconditions for each exceptional
input. The learned source, model counters and validation data matched
the original run for each teacher. All six releases verified with
82 obligations and zero assumptions. Locked rebuilds reproduced each
executable, Ofuda and lock file. These checks cover the declared
contracts. The benchmark measures accuracy on the evaluation inputs.

### Adaptive interval subdivision

The previous one-bit sweep (build `dab38c77`) missed five of 48,000
teachers. Each miss involved two changes between probes with the
same parity. One pair sat behind a shared outer guard. On seed
102028 the two exceptions cancelled on every probe, so a strategy
that only refines visible changes would miss the entire teacher.

| Seed | Field | Interval, from zero | Pair inside interval | Previous gap | New probe |
| ---: | --- | ---: | ---: | ---: | ---: |
| 101025 | 32-bit inner y | 124 of 128 | 32.75–37.92% | 3/10 to 2/5 | 27/80 |
| 101058 | 32-bit x | 77 of 128 | 51.74–54.27% | 1/2 to 9/16 | 17/32 |
| 102028 | 64-bit x | 857 of 2,048 | 73.72–80.59% | 11/16 to 1 | 25/32 |
| 103030 | 32-bit x | 1,266 of 2,048 | 28.12–29.56% | 31/128 to 21/64 | 37/128 |
| 104064 | 32-bit x | 77 of 128 | 13.12–18.73% | 1/8 to 51/256 | 69/512 |

The [learner](../toolchain/learn/induction/bit_probe.mkt) sees
labels and a single comparison parity bit on requested probes. Only
a label disagreement can trigger a correction. The five replays
informed the probe spacing. Seeds, input-value hints, code, comparison
counts and orderings are unavailable to the search.

#### How the probes change

With two visible changes, the learner probes quarter boundaries
and staggered positions in blocks of eight intervals. It then
splits the widest remaining gaps whose endpoint bits agree. A
matching reply can put both halves back in the queue. An opposite
reply exposes another pair and starts bisection. For 104064 the
usable endpoints were 36/512 and 102/512. Their midpoint was
inside the pair. A cached label without parity can move the split.
If the midpoint itself lacks parity, the learner can try a neighbor
within the same budget. This path uses up to 512 optional attempts.

After a flat sweep or behind a shared guard, the learner can also
subdivide gaps near the thirds, using a split three eighths of
the way in from the nearer end. The final flat sweep staggers
a probe near the outer quarter in two intervals of each block.
When this last sweep first reveals a pair, the learner limits
the following search to seven passes. The caps remain 4,096
ordinary attempts, 30,720 extra attempts and 65,536 additional
teacher calls. The [algorithm description](learn.md#induce-an-expression-from-whole-values)
covers the budget and stopping rules.

#### Which changes helped

A simulation replayed the 47,904 multiple-exception panels from
the earlier suite, excluding the 96 wide controls. It counted
probe attempts during the parity sweep. Cached attempts can be free
and the full learner can spend additional calls on ordinary labels.
The first five rows below are cumulative. The last two compare
the short search with and without the priority queue.

| Sweep | Misses | Attempts | Two-exception attempts |
| --- | ---: | ---: | ---: |
| Previous | 5 | 41,889,582 | 21,807,437 |
| Stagger the last flat cuts | 4 | 41,910,319 | 21,828,172 |
| Subdivide behind a shared guard | 3 | 41,909,935 | 21,828,172 |
| Reuse deep replies and split near thirds | 2 | 41,906,528 | 21,828,172 |
| Limit the final retry | 2 | 41,873,740 | 21,795,384 |
| Replace the short grid with staggered probes alone | 12 | 38,211,980 | 18,135,642 |
| **Add widest-gap subdivision** | **0** | **40,306,837** | **20,227,789** |

#### Five-teacher replay

The Rust benchmark uses 64 training rows per teacher. One-bit
feedback recovered all 17 exceptions, up from seven. All 25,829
evaluation rows matched. The revised search requested more bits
on this replay, but fewer total calls. In particular, finding both
exceptions on 102028 avoided a long fallback to ordinary labels.

| Seed | Previous calls | Revised calls | Previous bits | Revised bits | Full feedback calls |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 101025 | 2,571 | 2,626 | 1,770 | 1,812 | 928 |
| 101058 | 3,130 | 2,005 | 2,322 | 1,870 | 1,052 |
| 102028 | 65,373 | 23,999 | 12,542 | 23,032 | 1,208 |
| 103030 | 34,056 | 30,652 | 33,250 | 30,516 | 1,050 |
| 104064 | 3,133 | 2,347 | 2,325 | 2,212 | 1,058 |
| **Total** | **108,263** | **61,629** | **52,209** | **59,442** | **5,296** |

Full feedback passed all five using 16,769 comparison orderings.
Guided search passed all five with 4,544 calls and access to
input values. With labels alone, automatic search used 326,510
calls, opaque search 324,568 and double-budget opaque search
651,646. All three missed every exception, as did the constant,
any-equal and first-less bit controls.

#### Query costs across 50,816 panels

Each parity column gives exact panels and additional teacher calls.
The earlier 48,000 panels include the first five rows. The 320
controls are part of the 8,256 two-exception teachers. The combined
row counts each panel once, excluding focused replays.

| Group | Previous parity | Revised parity | Calls saved | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Five misses | 0/5 · 108,263 | 5/5 · 61,629 | 46,634 | 5,296 |
| Two sets containing the misses | 2,811/2,816 · 4,608,330 | 2,816/2,816 · 4,464,657 | 143,673 | 3,207,883 |
| Wide controls | 96/96 · 186,038 | 96/96 · 186,038 | 0 | 99,283 |
| Two-exception controls | 320/320 · 1,148,250 | 320/320 · 1,087,591 | 60,659 | 343,362 |
| All earlier two-exception teachers | 8,255/8,256 · 29,182,288 | 8,256/8,256 · 27,550,776 | 1,631,512 | 8,861,405 |
| All earlier panels | 47,995/48,000 · 74,810,788 | 48,000/48,000 · 73,174,193 | 1,636,595 | 54,697,450 |
| Two new sets | 2,814/2,816 · 4,457,547 | 2,814/2,816 · 4,360,400 | 97,147 | 3,208,306 |
| **Combined** | 50,809/50,816 · 79,268,335 | 50,814/50,816 · 77,534,593 | 1,733,742 | 57,905,756 |

On the 48,000 earlier panels the learner saved **1,636,595 calls
(2.19%)** and kept all 47,995 previous passes. The 8,256
two-exception teachers accounted for 1,631,512 of those calls.
Their median fell from 3,417 to 3,225 and the
95th percentile from 3,444 to 3,253. The learner used
fewer calls on 8,196 of those teachers and the same number
on the other 60. The two control suites together saved
60,659 calls (5.28%). On all 512 two-exception teachers
in the two new sets both versions passed, with calls falling
from 1,840,028 to 1,743,008 (5.27%).

The peak on the earlier suite fell from 65,373 calls to 35,242.
The 8,255 two-exception teachers that already passed saved
1,590,138 calls between them.

Across all 50,816 panels, 9,025 used fewer calls, 41,719 used
the same number and 72 used more. Peak usage was 35,242
calls and 34,274 parity bits. Full feedback passed every
panel using 171,882,428 comparison orderings.
Both parity versions missed the same two of 2,816 new teachers.
Seed 106017 hid two of four 32-bit outer guards on y. Seed 110061
hid two of four 64-bit outer guards on x. The new sets were held
out of the probe design.

#### Sensitivity to pair placement

With a narrow pair centered at the new probes, all 1,568 outer
trials and 392 shared-guard trials passed across widths 16 through
64. Moving a pair just under 1/64 of an interval wide across two
grids of 32- and 64-bit placements exposed a cost of the shorter
search. With two visible changes the revised sweep found 720 of
4,048 pairs, down from 780. It gained 128 placements and lost 188.
For a flat field it gained and lost 12 each. Behind a shared guard
it gained and lost 16 each.

On three earlier simulations of 11,264 teachers each, the revised
sweep gained four and lost none. A separate new simulation found
all exceptions on 11,239 of 11,264 teachers, down from 11,240.
It gained seed 70002114 and lost 70006084 and 70020088. Attempts
fell from 10,513,555 to 10,102,475. This simulation used eight
groups with bases starting at 70000000 and increasing by 3000,
taking the first 64 bits of SHA-256 of the UTF-8 string
`Makoto Learn parity sweep audit BASE LAYOUT` for each stream.
These are simulated probe results. They do not measure complete
fits or establish equivalence on all inputs.

#### CLI and native verification

The CLI uses 128 training rows per teacher. Across 1,033 fits it
reported no unexpected results. Counts below use one run per teacher
and method. The five replay cases used three trials per probe method.
The additional controls for those five ran once each.

| CLI suite | Previous parity | Revised parity | Full feedback | Guided |
| --- | ---: | ---: | ---: | ---: |
| Five misses | 0/5 · 109,666 | 5/5 · 62,397 | 5/5 · 7,216 | 5/5 · 6,464 |
| Two exceptions | 64/64 · 235,307 | 64/64 · 223,061 | 64/64 · 93,277 | 64/64 · 82,944 |
| Wide | 8/8 · 24,544 | 8/8 · 24,544 | 8/8 · 10,844 | 8/8 · 10,176 |
| Opaque | 10/10 · 26,833 | 10/10 · 26,833 | 10/10 · 16,767 | — |

The previous and revised CLI builds (`dab38c77` and `e2031a00`)
also differed in 18 standard library files. The matched Rust comparison
isolates the induction change. The 126 ranking rows matched apart
from timing.

A separate native run built and verified the five learned packages
under their original contracts. A second run added a postcondition
per exceptional input to check the resulting functions. The generated
source, model and validation data agreed between runs. All ten
releases verified, covering 50 original and 84 strengthened obligations
with zero assumptions. Locked rebuilds reproduced the executable,
Ofuda and lock bytes. These checks establish the declared contracts.
The accuracy counts come from evaluating the learned functions on
the benchmark inputs.

### Shorter parity sweeps

The previous sweep (build `e2031a00`) missed two of 50,816 panels.
Each missed teacher had four exceptions. Two comparisons changed
between probes with the same endpoint bit. In one case the hidden
interval ended just before the midpoint. In the other it began just
after the 9/64 probe. Sampling inside each gap let the learner
bracket both changes.

| Seed | Outer field | Interval, from zero | Pair inside interval | Previous gap | New probe |
| ---: | --- | ---: | ---: | ---: | ---: |
| 106017 | 32-bit y | 1,518 of 2,048 | 48.404–49.855% | 11/25 to 1/2 | 31/64 |
| 110061 | 64-bit x | 58 of 128 | 14.958–18.380% | 9/64 to 7/32 | 23/128 |

These replays informed the spacing. The [search](../toolchain/learn/induction/bit_probe.mkt)
uses word widths, sampled labels and one parity bit per feedback query.
The teacher supplies no input values, source, seed, exception count or
comparison orderings. Only a label disagreement can trigger a correction.

#### Spending fewer probes on two visible changes

With two visible changes the search still has to check for another
pair. With two exceptions the learner usually runs the whole sweep.
With four it can stop as soon as the second pair appears.

On the initial 128-way sweep the learner now probes halfway between
9/64 and 7/32 in the third interval of each block of eight. It
reflects this probe in the sixth. It shifts a quarter point in the
second and seventh intervals and varies the gap size that triggers
[another split](learn.md#induce-an-expression-from-whole-values).
After the coarse sweep it now plans 58 ordinary probes per block,
down from 60. Across the whole grid it spends up to 352 optional
probes on staggered positions and 160 on splitting observed gaps.
It retains the earlier checks on word boundaries, training
neighbors and relationships between fields.

When the second binary retry first exposes a pair, the 2,048-way
grid gets a probe at 31/64 in the third interval of each block of
four, with its reflection at 33/64 in the second. On 16-bit words
the interval is only 32 values wide. The search uses 15/32 and
17/32 to avoid repeating the midpoint. For the second through
fourth binary retries the last two passes become one, alternating
2/7 and 5/7 in adjacent intervals. The limits remain 4,096 ordinary
parity attempts, 30,720 extra attempts and 65,536 additional teacher
calls in total.

#### What each change contributed

The simulation counts parity sweep attempts on the 50,720 earlier
multiple-exception teachers. The 96 wide controls are separate.
Each row includes the changes above it. The full learner also
makes label-only calls and can satisfy a probe from its cache.

| Sweep | Misses | Attempts | Two-exception attempts | Peak |
| --- | ---: | ---: | ---: | ---: |
| Previous | 2 | 42,741,937 | 21,516,658 | 34,274 |
| Move the deep probe near the midpoint | 1 | 42,735,358 | 21,516,658 | 34,274 |
| Split the remaining short gap | 0 | 43,014,751 | 21,794,701 | 34,274 |
| Redistribute the short probes | 0 | 42,457,860 | 21,239,294 | 34,274 |
| **Alternate the final sevenths** | **0** | **42,382,044** | **21,171,662** | **33,506** |

#### Two-teacher replay

With 64 training rows per teacher, the Rust learner recovered all
eight exceptions, up from four. It matched all 10,350 evaluation
rows and used **21.86% fewer teacher calls**. Finding all four
exceptions on each teacher also filled the four repair slots, so
the learner could skip the remaining ordinary probes.

| Seed | Previous calls | Revised calls | Previous bits | Revised bits | Full feedback calls |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 106017 | 34,441 | 27,191 | 33,634 | 27,055 | 1,048 |
| 110061 | 3,227 | 2,242 | 2,260 | 2,102 | 1,476 |
| **Total** | **37,668** | **29,433** | **35,894** | **29,157** | **2,524** |

Full feedback passed both using 10,488 comparison orderings. Guided
search also passed both, with 1,968 calls and access to input values.
With labels alone, automatic search used 130,700 calls, opaque search
130,140 and double-budget opaque search 260,636. All three missed
all eight exceptions. The constant, any-equal and first-less bit
controls also missed all eight.

#### Query costs across 53,632 panels

Each parity column gives exact panels and additional teacher calls.
Full comparison feedback passed every panel. The first five rows
overlap and belong to the earlier 50,816 panels. The 320 controls
are part of the 8,768 two-exception teachers. The combined row
counts each panel once, excluding focused replays.

| Group | Previous parity | Revised parity | Calls saved | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Two misses | 0/2 · 37,668 | 2/2 · 29,433 | 8,235 | 2,524 |
| Two sets containing the misses | 2,814/2,816 · 4,360,400 | 2,816/2,816 · 4,331,888 | 28,512 | 3,208,306 |
| Wide controls | 96/96 · 186,038 | 96/96 · 186,038 | 0 | 99,283 |
| Two-exception controls | 320/320 · 1,087,591 | 320/320 · 1,073,394 | 14,197 | 343,362 |
| All earlier two-exception teachers | 8,768/8,768 · 29,293,784 | 8,768/8,768 · 28,948,788 | 344,996 | 9,410,904 |
| All earlier panels | 50,814/50,816 · 77,534,593 | 50,816/50,816 · 77,173,202 | 361,391 | 57,905,756 |
| Two new sets | 2,810/2,816 · 4,517,576 | 2,811/2,816 · 4,489,921 | 27,655 | 3,208,187 |
| **Combined** | 53,624/53,632 · 82,052,169 | 53,627/53,632 · 81,663,123 | 389,046 | 61,113,943 |

On the earlier panels, parity kept all 50,814 previous passes and
saved **361,391 calls (0.47%)**. The 8,768 two-exception
teachers accounted for 344,996 of those calls. Their median fell
from 3,225 to 3,193 calls and the 95th percentile fell from
3,253 to 3,221. The learner made fewer calls on 8,735 of these
teachers and the same number on the other 33. The 320 controls
alone saved 14,197 calls (1.31%).

Both versions passed all 512 two-exception teachers in the two new
sets, with calls falling from 1,775,651 to 1,749,290 (1.48%).
These sets were held out of the probe design. Parity passed 1,405
of 1,408 on the first set and improved from 1,405 to 1,406 on
the second by recovering seed 115059. **Five misses remain**.
Both versions missed two outer guards on 112001, 113015 and
116075 and two inner comparisons behind a shared guard on 113125
and 116115.

Across both generations, all **9,280 two-exception teachers**
passed. Of these, 9,246 needed fewer calls and 34 were unchanged.
Total calls fell from 31,069,435 to 30,698,078 (1.20%).
The upper tail is still expensive. On the earlier two-exception
suite, 65 teachers needed more than 30,000 calls each.

Across all 53,632 panels, 9,352 used fewer calls, 44,258 used
the same number and 22 used more. All increases were on
four-exception teachers that still passed. The largest increase
was 916 calls on seed 35103. Peak usage fell from 35,242 to
34,474 calls and from 34,274 to 33,506 parity bits. Full
feedback used 181,397,898 comparison orderings.

#### Sensitivity to narrow pairs

All 1,568 trials centered on the four new or retained probes passed at
widths 16 through 64, in both field orders, comparison directions and
reflections. Moving the pair away from a planned cut exposes the
tradeoff. These 32-bit and 64-bit trials place two changes just under
1/64 of an interval apart. Each row counts placements that bracketed
both changes. The visible row combines two offset grids. The other
rows sweep 127 placements in each of eight intervals at both widths.

| First pair visible on | Placements | Previous | Revised | Gains | Losses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial sweep | 4,048 | 720 | 700 | 24 | 44 |
| Second binary retry | 2,032 | 336 | 304 | 8 | 40 |
| Third binary retry | 2,032 | 352 | 320 | 0 | 32 |
| Fourth binary retry | 2,032 | 336 | 336 | 16 | 16 |

The initially flat single-pair and shared-guard trials were unchanged.
These deliberately narrow cases show why passing the two replays
does not guarantee coverage for other placements.

Four earlier simulations of 11,264 teachers each kept every outcome.
In a fifth, independent simulation both versions found every exception
on the same 11,238 of 11,264 teachers. Attempts fell from 9,931,050 to
9,844,891. This simulation uses eight groups with bases starting at
80000000 and increasing by 3000. The stream key is the first 64 bits
of SHA-256 of the UTF-8 string `Makoto Learn parity sweep audit BASE LAYOUT`.
These simulations count sweep attempts, including cached visits.

#### CLI and native verification

With 128 training rows per teacher the CLI reported no unexpected
outcomes across 940 fits. Each table entry counts exact panels and
teacher calls for one run per teacher. The two replays used three
trials per probe method. Their four other controls ran once each.
Discovery, memory, representation and bit-tree search all failed
to match the full evaluation grid on either teacher.

| CLI suite | Previous parity | Revised parity | Full feedback | Guided |
| --- | ---: | ---: | ---: | ---: |
| Two misses | 0/2 · 38,436 | 2/2 · 29,433 | 2/2 · 3,292 | 2/2 · 2,736 |
| Two exceptions | 64/64 · 223,061 | 64/64 · 221,023 | 64/64 · 93,277 | 64/64 · 82,944 |
| Wide | 8/8 · 24,544 | 8/8 · 24,544 | 8/8 · 10,844 | 8/8 · 10,176 |
| Opaque | 10/10 · 26,833 | 10/10 · 26,833 | 10/10 · 16,767 | — |

The CLI builds (`e2031a00` and `583ac54c`) also differed in 13
standard library files. The matched Rust comparison isolates the
induction change. The 126 ranking rows matched apart from timing.

The native verifier checked the two learned packages under their
original contracts, then again with a postcondition for each
exception. These additional checks used values from the evaluation
fixtures. The learned source, model and validation data agreed
between runs. All four releases verified with zero assumptions,
covering 20 original and 36 strengthened obligations. Locked
rebuilds reproduced the executable, Ofuda and lock bytes. These
checks establish the declared contracts. The accuracy counts
measure agreement on the evaluation inputs.

### Staggered intervals and shared guards

The previous parity sweep (build `583ac54c`) missed five of 53,632
panels. On each, two comparisons changed between probes with matching
bits. Three pairs were on the outer field. The other two became
observable only after fixing a shared outer guard and probing the
inner field. In all five cases the revised [sweep](../toolchain/learn/induction/bit_detail.mkt)
sampled inside the gap and bisected the two resulting brackets.

| Seed | Field | Interval, from zero | Pair inside interval | New probe |
| ---: | --- | ---: | ---: | ---: |
| 112001 | 64-bit outer y | 894 of 2,048 | 81.805–83.645% | 53/64 |
| 113125 | 32-bit inner y | 5 of 128 | 60.494–60.995% | 39/64 |
| 113015 | 64-bit outer x | 2 of 128 | 9.073–10.683% | 13/128 |
| 116075 | 32-bit outer x | 3 of 128 | 62.451–65.191% | 499/768 |
| 116115 | 64-bit inner y | 13 of 128 | 5.122–7.414% | 1/16 |

These five replays informed the spacing. The learner works with
word widths, training examples, labels and one parity bit on each
requested probe. It receives no teacher source, input-value hints,
seed, exception count or ordering trace. Only a label disagreement
can trigger a correction.

#### Why the sweep costs less

With two visible changes, the search still needs to check whether
the equal-ended intervals hide another pair. On a two-exception
teacher it usually runs this search to completion. On a teacher
with four exceptions, finding an opposite bit can end it early.

The [initial sweep](learn.md#induce-an-expression-from-whole-values)
now staggers landmarks over sixteen intervals. It keeps two close
cuts at 46/512 and 52/512 in the third interval and thins out other
clusters. Each block now uses 110 ordinary probes after the coarse
grid, down from 116. That saves up to 48 planned probes across
the eight blocks. The optional allowance still covers 352 more
landmarks and 160 splits of the widest gaps. In the middle two
intervals of each group of eight, the learner splits the observed
gap at a third from opposite ends. For instance, the gap from
307/512 to 3/4 produces a split at 499/768 before rounding. A
cached endpoint without a bit can move that split.

When the first retry exposes two changes, the finer grid now uses
11/64 and its reflection in both middle intervals of a four-interval
block. Behind a single outer guard, the search keeps the previous
inner cuts and adds sixteen probes if the first inner change persists.
It alternates a cut near two fifths with an outer sixteenth and
reflects both. The limits remain 4,096 ordinary parity attempts,
30,720 extra attempts and 65,536 additional teacher calls in total.
The learner retains the checks on ordinary labels at powers of two,
training neighbors and relationships between fields.

#### Sweep experiments

These simulations count attempts on the 53,536 earlier teachers
with multiple exceptions. They exclude the 96 wide controls. Each row
includes the changes above it. The full learner can reuse cached
rows and also makes label-only calls.

| Sweep | Misses | Attempts | Two-exception attempts | Peak |
| --- | ---: | ---: | ---: | ---: |
| Previous | 5 | 44,945,738 | 22,466,816 | 33,506 |
| Extend the inner sweep | 3 | 44,944,996 | 22,466,816 | 33,506 |
| Move the first retry cuts | 2 | 44,939,970 | 22,466,816 | 33,506 |
| Add the short cut and split at thirds | 0 | 45,087,216 | 22,614,010 | 33,506 |
| **Thin the crowded intervals** | **0** | **44,494,516** | **22,025,604** | **33,506** |

#### Five-teacher replay with 64 training rows

The Rust learner recovered all 18 exceptions, up from eight.
It matched all 25,843 evaluation rows with **20.62% fewer calls**.
On 116075 it requested 19 more bits. Finding all four exceptions
filled the repair slots and saved a longer pass over ordinary labels.

| Seed | Previous calls | Revised calls | Previous bits | Revised bits | Full feedback calls |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 112001 | 34,474 | 28,621 | 33,506 | 28,481 | 1,462 |
| 113125 | 2,571 | 2,044 | 1,770 | 1,230 | 924 |
| 113015 | 3,197 | 1,175 | 2,229 | 1,036 | 1,470 |
| 116075 | 2,905 | 2,254 | 2,099 | 2,118 | 1,054 |
| 116115 | 2,799 | 2,378 | 1,838 | 1,404 | 1,209 |
| **Total** | **45,946** | **36,472** | **41,442** | **34,269** | **6,119** |

Full comparison feedback passed all five using 19,495 orderings.
Guided search passed all five with 4,872 calls and access to input
values. With labels alone, automatic search used 326,830 calls,
opaque search 325,745 and double-budget opaque search 651,548.
All three missed all 18 exceptions. So did the constant, any-equal
and first-less bit controls.

#### Query costs across 56,448 panels

Each parity column gives exact panels and additional teacher calls.
Full comparison feedback passed every panel. The first five rows
overlap and belong to the earlier 53,632 panels. The 320 controls
are part of the 9,280 two-exception teachers. The combined row
counts each panel once, excluding focused replays. A negative
number in the savings column means the revised sweep used more calls.

| Group | Previous parity | Revised parity | Calls saved | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Five misses | 0/5 · 45,946 | 5/5 · 36,472 | 9,474 | 6,119 |
| Two sets containing the misses | 2,811/2,816 · 4,489,921 | 2,816/2,816 · 4,456,070 | 33,851 | 3,208,187 |
| Wide controls | 96/96 · 186,038 | 96/96 · 186,758 | -720 | 99,283 |
| Two-exception controls | 320/320 · 1,073,394 | 320/320 · 1,058,200 | 15,194 | 343,362 |
| All earlier two-exception teachers | 9,280/9,280 · 30,698,078 | 9,280/9,280 · 30,256,866 | 441,212 | 9,960,434 |
| All earlier panels | 53,627/53,632 · 81,663,123 | 53,632/53,632 · 81,210,320 | 452,803 | 61,113,943 |
| Two new sets | 2,811/2,816 · 4,290,155 | 2,811/2,816 · 4,265,683 | 24,472 | 3,208,076 |
| **Combined** | 56,438/56,448 · 85,953,278 | 56,443/56,448 · 85,476,003 | 477,275 | 64,322,019 |

The revised sweep retained all 53,627 earlier passes and saved
**452,803 calls (0.55%)** across those 53,632 panels.
On the 9,280 two-exception teachers, the median fell from
3,193 to 3,146 calls. The 95th percentile fell from
3,222 to 3,174. The 320 controls saved 15,194 calls (1.42%).

The two new sets were held out of the design. Both versions passed
all 512 new two-exception teachers. Calls fell from 1,692,770 to
1,668,419 (1.44%). Across **all 9,792 two-exception teachers**,
9,713 needed fewer calls and 79 were unchanged. Total calls
fell from 32,390,848 to 31,925,285, saving **465,563 (1.44%)**.

Both parity versions missed the same five new teachers. Seeds
118029, 118063, 121022 and 122063 hid an outer pair. Seed 119076
hid two inner comparisons behind a shared guard. These misses
account for all 10 mismatches in 291,368,864 evaluation rows.

Across the combined panels, 9,836 used fewer calls, 46,538 used
the same number and 74 used more. Of the increases, 45 were
on the wide controls, at 16 calls each. Shared guards accounted
for another 28. The largest increase was 352 calls on the
four-exception teacher 101124, which still passed. Peak usage
remained 34,474 calls and 33,506 parity bits. Full feedback used
190,913,097 comparison orderings.

#### Sensitivity to placement

All 1,568 outer and 784 inner trials centered on the selected
cuts passed at widths 16 through 64, including both field orders,
comparison directions and reflections. The spacing still matters.
The next trials move pairs just under 1/64 of an interval apart
across 32-bit and 64-bit inputs. The first three rows combine two
offset grids over 32 cells. Each retry row uses 127 placements in
each of eight fine cells. Counts are placements where the search
bracketed both changes.

| Sweep | Placements | Previous | Revised | Gains | Losses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initially flat, one pair | 16,192 | 384 | 384 | 0 | 0 |
| Two changes initially visible | 16,192 | 2,800 | 2,728 | 88 | 160 |
| Shared guard | 16,192 | 2,608 | 2,628 | 20 | 0 |
| First binary retry | 2,032 | 272 | 272 | 8 | 8 |
| Second binary retry | 2,032 | 304 | 304 | 0 | 0 |
| Third binary retry | 2,032 | 320 | 320 | 0 | 0 |
| Fourth binary retry | 2,032 | 336 | 336 | 0 | 0 |

Thinning the short sweep reduced coverage on these deliberately
narrow pairs. The extra inner probes helped on the shared guards
but cost 16 more attempts when a single inner change remained.
A separate check of 1,176 searches at two budgets recovered every
exception without repeating a probe.

On five earlier simulations of 11,264 teachers each, the revised
search kept all 56,207 passes and gained one. On a sixth independent
simulation, both versions found every exception on the same 11,240
of 11,264 teachers. Attempts fell from 9,806,284 to 9,707,851.
That simulation uses eight groups with bases starting at 90000000
and increasing by 3000. Each stream key is the first 64 bits of
SHA-256 of the UTF-8 string `Makoto Learn parity sweep audit BASE LAYOUT`.
The simulations only exercise the sweep. A passing evaluation panel
establishes agreement on the tested inputs.

#### CLI and native verification

The CLI used 128 training rows per teacher. Across 1,033 fits
it reported no unexpected outcomes. Each entry gives exact panels
and teacher calls for one run per teacher. The five replays used
three trials per probe method. Their four other controls ran once
each. Memory and representation search missed all five. Discovery
and bit-tree search published no programs for these teachers.

| CLI suite | Previous parity | Revised parity | Full feedback | Guided |
| --- | ---: | ---: | ---: | ---: |
| Five misses | 0/5 · 47,866 | 5/5 · 37,240 | 5/5 · 8,039 | 5/5 · 6,792 |
| Two exceptions | 64/64 · 221,023 | 64/64 · 217,954 | 64/64 · 93,277 | 64/64 · 82,944 |
| Wide | 8/8 · 24,544 | 8/8 · 24,672 | 8/8 · 10,844 | 8/8 · 10,176 |
| Opaque | 10/10 · 26,833 | 10/10 · 26,929 | 10/10 · 16,767 | — |

The wider and opaque controls cost parity 128 and 96 more calls
respectively. The CLI builds (`583ac54c` and `ecfebf23`) differed
in 42 standard library and 28 Rust source files, including the two
induction files. The matched Rust comparison uses the same driver
and dependencies for both sweeps. All 126 ranking rows matched
apart from timing.

The native verifier checked the five learned packages under their
original contracts, then again with a postcondition per exceptional
input. The extra verification checks used values from the evaluation
fixtures. Both runs produced identical learned source, model and
validation data. All ten releases verified, covering 50 original
and 86 strengthened obligations with zero assumptions. Locked
rebuilds reproduced the executable, Ofuda and lock bytes. These
checks establish the declared contracts. The accuracy counts come
from running the learned programs on the benchmark inputs.

### Fewer probes after two visible changes

The [one-bit search](../toolchain/learn/induction/bit_probe.mkt)
found all 19 exceptions on the five teachers missed by `ecfebf23`.
Each miss came from two comparisons changing between probes.
The outer probes saw the same bit on either side. On 119076 the
learner first had to fix the outer field to make the two inner
changes observable. One probe between the two changes allowed
the learner to bisect both sides.

| Seed | Field | Interval, from zero | Pair within interval | New probe |
| ---: | --- | ---: | ---: | ---: |
| 118029 | 64-bit outer y | 947 of 2,048 | 13.801–19.179% | 3/16 |
| 118063 | 32-bit outer y | 1,488 of 2,048 | 31.797–33.267% | 21/64 |
| 119076 | 32-bit inner y | 60 of 128 | 45.479–46.381% | 11/24 |
| 121022 | 64-bit outer x | 1,495 of 2,048 | 26.690–27.565% | 35/128 |
| 122063 | 32-bit outer x | 52 of 128 | 59.237–59.615% | 19/32 |

The five cases informed probe spacing. The learner receives
training rows, field widths, labels and a parity bit on requested
probes. It receives no teacher source, seed, input-value hints,
exception count or comparison orderings. Only disagreements on
ordinary labels can trigger repairs.

#### Why two-exception teachers cost less

When two changes are visible, the learner still needs to check for
a hidden pair. With exactly two exceptions it usually finishes that
sweep. The revised [initial search](learn.md#induce-an-expression-from-whole-values)
uses one probe at 19/32 in place of two nearby probes in both the
second and fifth intervals of a block. The sixth interval uses 7/8
between the probes at 420/512 and 31/32. The seventh stops at 7/8.
The other half of the block reflects these positions. That removes
eight ordinary probes per block of sixteen intervals, saving up to
64 over eight blocks. The optional passes still have room for 352
landmarks and 160 splits of the widest gaps. Two probes moved to
the optional pass, so smaller budgets can reach different points.

Behind a shared guard, the middle two intervals in each group of
eight now straddle the midpoint at 13/24 and 11/24. On the third
binary retry the learner tries 3/16 and its reflection. On the last
retry it varies the cuts near 5/16 at opposite ends of each group of
eight. At 16 bits it retains the previous cuts to avoid an overlap
after rounding. The limits remain 4,096 ordinary attempts, 30,720
extra attempts and 65,536 additional teacher calls in total. The
checks on training neighbors, relationships between fields, powers
of two and values near word boundaries are unchanged.

The following simulation isolates each change on the 56,352 earlier
multiple-exception teachers. Each row includes all preceding changes.
Attempts count requests to the parity sweep. The full learner can
reuse cached rows and also makes label-only requests.

| Sweep | Misses | Attempts | Two-exception attempts | Peak |
| --- | ---: | ---: | ---: | ---: |
| Previous | 5 | 46,833,230 | 23,239,848 | 33,506 |
| Shift inner probes | 4 | 46,832,931 | 23,239,848 | 33,506 |
| Shift retry probes | 1 | 46,818,964 | 23,239,848 | 33,506 |
| Move a short probe to 19/32 | 0 | 46,818,726 | 23,239,874 | 33,506 |
| **Consolidate nearby probes** | **0** | **46,194,774** | **22,619,169** | **33,506** |

#### Five-teacher replay with 64 training rows

Each target matched its entire evaluation panel. The learner went
from 9 to 19 exceptions found and matched all 25,859 rows while
using **19.44% fewer calls**. Every teacher used fewer calls.

| Seed | Previous calls | Revised calls | Previous bits | Revised bits | Full feedback calls |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 118029 | 33,196 | 27,394 | 32,228 | 27,254 | 1,462 |
| 118063 | 27,806 | 22,571 | 26,999 | 22,435 | 1,036 |
| 119076 | 2,586 | 2,300 | 1,786 | 1,487 | 922 |
| 121022 | 23,998 | 18,744 | 23,032 | 18,603 | 1,455 |
| 122063 | 2,860 | 1,858 | 2,052 | 1,723 | 1,057 |
| **Total** | **90,446** | **72,867** | **86,097** | **71,502** | **5,932** |

Full feedback passed all five using 21,986 comparison orderings.
Guided search passed all five using 4,776 calls and input-value
hints. Automatic search with labels alone used 326,670 calls,
opaque search used 324,948 and double-budget opaque search used
651,614. All three missed all five teachers. The constant, any-equal
and first-less bit controls also missed all five.

#### Query costs across 59,264 panels

Each parity column gives exact panels and additional teacher calls.
Full comparison feedback passed every panel. The first five rows
overlap and belong to the earlier 56,448 panels. The 320 controls
are part of the 9,792 two-exception teachers. The combined row
counts each panel once and excludes focused replays. A negative
saving means the revised search used more calls.

| Group | Previous parity | Revised parity | Calls saved | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Five misses | 0/5 · 90,446 | 5/5 · 72,867 | 17,579 | 5,932 |
| Two sets containing the misses | 2,811/2,816 · 4,265,683 | 2,816/2,816 · 4,215,511 | 50,172 | 3,208,076 |
| Wide controls | 96/96 · 186,758 | 96/96 · 186,759 | -1 | 99,283 |
| Two-exception controls | 320/320 · 1,058,200 | 320/320 · 1,037,942 | 20,258 | 343,362 |
| All earlier two-exception teachers | 9,792/9,792 · 31,925,285 | 9,792/9,792 · 31,304,606 | 620,679 | 10,510,026 |
| All earlier panels | 56,443/56,448 · 85,476,003 | 56,448/56,448 · 84,834,563 | 641,440 | 64,322,019 |
| Two new sets | 2,805/2,816 · 4,246,643 | 2,805/2,816 · 4,213,612 | 33,031 | 3,207,846 |
| **Combined** | 59,248/59,264 · 89,722,646 | 59,253/59,264 · 89,048,175 | 674,471 | 67,529,865 |

The revised sweep retained all 56,443 earlier passes and saved
**641,440 calls (0.75%)** across the earlier 56,448
panels. On the 9,792 two-exception teachers, the median fell
from 3,146 to 3,082 calls and the 95th percentile
from 3,174 to 3,110. The 320 controls saved
20,258 calls (1.91%).

The two new sets were held out of development. Both versions passed
511 of 512 new two-exception teachers. Calls fell from 1,639,404
to 1,606,817 (1.99%). Across **all 10,304 two-exception
teachers**, 10,223 needed fewer calls and 81 were unchanged.
Total calls fell from 33,564,689 to 32,911,423, saving
**653,266 (1.95%)**.

Both versions passed 2,805 of 2,816 new panels. Each missed the
same eleven teachers, with two missed inputs per teacher. Six
four-exception teachers hid an outer pair (124042, 124062,
125051, 125118, 125044 and 125080). Four others hid two inner
changes behind a shared guard (125021, 128032, 128047 and
128076).

On the remaining teacher, 64-bit two-exception seed 123018, the
two changes fell at 62.72% and 67.50% of interval 889 of 2,048.
Neither the binary grid nor the last two cuts at 10/32 and 25/32
exposed a change. Both versions used 12,542 parity bits and
65,373 total calls without finding either exception. The holdouts
were scored after fixing the probe schedule.

Across all 59,264 panels, the revised sweep used fewer calls on
10,355, the same number on 48,905 and more on 4.
Three four-exception cases used more calls (110090 added 593,
62026 added 567 and 71018 added 357). One wide control used one
more call. All four stayed exact. None of the two-exception teachers
used more calls. The 22 mismatches in
305,901,728 evaluation rows were all on the new holdouts.
Peak usage was 65,373 calls and 33,506 parity bits.
Full feedback passed every panel using
200,427,372 comparison orderings.

#### Sensitivity to placement

All 2,336 outer and 784 inner trials centered around the chosen
probes passed. These trials cover both field orders and both
comparison directions, including reflections, across widths 16 to
64. The two last-retry positions start at width 17. The ordinary
edge test also caught an earlier candidate that dropped the 31/32
probe. The revised sweep retains it.

The next trials place two changes just under 1/64 of an interval
apart. They move the pair across 32-bit and 64-bit inputs. The first
three rows use two offset grids over 32 cells. Each retry row uses
127 placements in each of eight fine cells. Counts show where the
sweep bracketed both changes.

| Sweep | Placements | Previous | Revised | Gains | Losses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initially flat, one pair | 16,192 | 384 | 384 | 0 | 0 |
| Two changes initially visible | 16,192 | 2,728 | 2,632 | 72 | 168 |
| Shared guard | 16,192 | 2,628 | 2,628 | 64 | 64 |
| First binary retry | 2,032 | 272 | 272 | 0 | 0 |
| Second binary retry | 2,032 | 304 | 304 | 0 | 0 |
| Third binary retry | 2,032 | 320 | 312 | 8 | 16 |
| Fourth binary retry | 2,032 | 336 | 336 | 0 | 0 |
| Final nonbinary retry | 2,032 | 144 | 144 | 8 | 8 |

The cheaper initial sweep caught 96 fewer placements on balance
when two changes were visible. Matching endpoints can still hide
any even number of changes in an unprobed gap.

Across six archived simulations with 11,264 teachers apiece the
revised sweep gained one teacher and lost none. In a separate new
simulation, both versions found every exception on the same 11,234
of 11,264 teachers. Attempts fell from 9,675,742 to 9,545,076.
The new simulation uses eight groups starting at base 100000000
and increasing by 3000. Each stream key is the first 64 bits of
SHA-256 of the UTF-8 string `Makoto Learn parity sweep audit BASE LAYOUT`.
These simulations test the probe schedule in isolation.

#### CLI and native verification

The CLI used 128 training rows. All 1,033 fits had the expected
outcomes. The table counts teacher calls for one run per teacher.
On the five replays the CLI ran each probe method three times and
four other controls once. Memory and representation search published
programs that missed all five. Discovery and bit-tree search published
none for these teachers.

| CLI suite | Previous parity | Revised parity | Full feedback | Guided |
| --- | ---: | ---: | ---: | ---: |
| Five misses | 0/5 · 92,366 | 5/5 · 73,251 | 5/5 · 7,852 | 5/5 · 6,696 |
| Two exceptions | 64/64 · 217,954 | 64/64 · 213,864 | 64/64 · 93,277 | 64/64 · 82,944 |
| Wide | 8/8 · 24,672 | 8/8 · 24,673 | 8/8 · 10,844 | 8/8 · 10,176 |
| Opaque | 10/10 · 26,929 | 10/10 · 26,929 | 10/10 · 16,767 | — |

The eight wide controls used one extra call in total. The CLI
builds (`ecfebf23` and `8081edca`) differed in the two induction
files and 14 standard library files. The matched Rust comparison
used one driver and identical dependencies to isolate the change to
the sweep. All 126 ranking rows matched apart from timing.

The five learned programs passed native verification under their
original contracts and again with a postcondition for every
exceptional input. These additional checks used the evaluation
fixtures. The learned source, model and validation data matched
the original runs. All ten releases verified, covering 50 original
and 88 strengthened obligations with zero assumptions. Locked
rebuilds reproduced the executable, Ofuda and lock bytes. The
verifier checks the declared contracts. The accuracy figures
measure agreement on the tested inputs.

### Recovering eleven hidden pairs

#### Earlier Makoto replay at `7c7a4a633`

The [Makoto study](../toolchain/learn/induction/multiple.mkt) advanced each
coordinate stream across both widths before selecting a focused panel.
The eleven teachers missed by build `8081edca` passed in both modes.
The `--eighteen-eleven` replay used 71,562 calls and 66,193 bits for
parity and 12,587 calls and 37,890 orderings for full feedback.

| Panels | Checks per policy | Parity exact | Parity calls | Full feedback exact | Full feedback calls |
| --- | ---: | ---: | ---: | ---: | ---: |
| Paired and held through the eighteenth validation | 302,553,984 | 58,624/58,624 | 87,929,280 | 58,624/58,624 | 66,810,031 |
| Nineteenth holdout and validation | 14,532,864 | 2,813/2,816 | 4,227,670 | 2,816/2,816 | 3,207,901 |

Each of the three parity misses in `--nineteen-holdout` left two
incorrect predictions. They occurred at 64-bit seeds 130023 and
131079 and 32-bit seed 131024. All three used four isolated guards.
The historical report retains these failures. Read it with
`git show 7c7a4a633:selfhost/learn/induction/archive.txt`.
These checks measure agreement on the panels. They do not qualify
source proofs or releases.

The table counts each panel once. It excludes the 111 focused replays
and the separate wide, multiple and fresh controls. Adding back the
99,283, 36,505 and 584,046 full-feedback calls for those controls
recovers the [earlier 67,529,865-call total](#query-costs-across-59264-panels)
through the eighteenth validation. Later schedules changed parity costs
and recovered the three misses.

#### How the probes recovered the eleven teachers

The [one-bit search](../toolchain/learn/induction/bit_probe.mkt)
recovered all eleven teachers missed by build `8081edca`. On each
teacher, two comparisons changed between adjacent probes, so the
parity bit agreed at the endpoints. A probe inside that gap exposed
both changes. On four teachers the learner first had to find a
shared outer guard before probing the inner field.

The eleven misses informed the spacing of the probes. At inference
time the learner sees the training rows, field widths, output labels
and one parity bit on requested probes. It has no access to the seed,
teacher source, input-value hints, exception count or comparison
orderings. A repair requires a disagreement on an output label.

| Seed | Field | Interval, from zero | Pair within interval | New probe |
| ---: | --- | ---: | ---: | ---: |
| 123018 | 64-bit outer x | 889 of 2,048 | 62.721–67.503% | 21/32 |
| 124042 | 32-bit outer x | 1606 of 2,048 | 0.293–6.143% | 3/64 |
| 124062 | 32-bit outer x | 771 of 2,048 | 81.425–85.986% | 27/32 |
| 125021 | 32-bit inner y | 71 of 128 | 81.423–83.310% | 53/64 |
| 125051 | 32-bit outer x | 123 of 128 | 70.224–71.483% | 1459/2048 |
| 125118 | 32-bit outer x | 35 of 128 | 82.837–93.578% | 239/256 |
| 125044 | 64-bit outer x | 48 of 128 | 0.689–5.953% | 3/64 |
| 125080 | 64-bit outer x | 72 of 128 | 28.505–30.494% | 77/256 |
| 128032 | 32-bit inner y | 71 of 128 | 72.008–72.650% | 13/18 |
| 128047 | 64-bit inner y | 22 of 128 | 23.447–34.447% | 1/3 |
| 128076 | 64-bit inner y | 15 of 128 | 48.925–51.551% | 1/2 |

For example, seed 123018 has only two exceptions. The old search
sampled 10/32 and 25/32 of the way through interval 889, missing
both. On the last retry, the new search shifts the second probe to
21/32 in the second interval of every eighth block. It reflects
this change at 11/32 in the opposite block. The probe at 65.625%
reveals the pair, so bisection can find both edges.

#### Cost of searching for another pair

With two visible changes the learner still checks for a second pair.
On a two-exception teacher this check often runs to completion.
The [short sweep](learn.md#induce-an-expression-from-whole-values)
now uses 98 ordinary probes per block of sixteen intervals, down
from 102. It merges two close probes near 348/512 and two near
180/512, then shifts a quarter probe to cover a gap near 9/32.
The opposite half of the block mirrors those choices. This saves
32 scheduled probes across eight blocks. The optional allowance
still covers 352 probes and up to 160 splits of the widest gaps.

The split position depends on the observed gap. For example, the
quarter split from 128/512 to 205/512 lands at 589/2048. Its
reflection at 1459/2048 finds the pair on 125051. A cached label
without a bit can move a gap endpoint and change that position.
The limits remain 4,096 ordinary attempts, 30,720 extra attempts
and 65,536 additional teacher calls. Label-only checks are unchanged.

The following simulation adds one change per row on 59,168 earlier
multiple-exception teachers. Attempts count requests within the
parity sweep. The full learner also reuses cached answers and
makes label-only calls. Finding the pair on 123018 takes 10,489
extra sweep attempts in isolation, but avoids the expensive
fallback search in the full learner.

| Sweep | Misses | Attempts | Two-exception attempts | Peak |
| --- | ---: | ---: | ---: | ---: |
| Previous | 11 | 48,428,352 | 23,719,978 | 33,506 |
| Stagger probes behind shared guards | 7 | 48,425,507 | 23,719,978 | 33,506 |
| Move flat and binary retry probes | 4 | 48,426,280 | 23,730,467 | 33,506 |
| Shift short probes and gap splits | 0 | 48,429,307 | 23,734,391 | 33,506 |
| **Consolidate nearby probes** | **0** | **48,094,569** | **23,403,841** | **33,506** |

#### Eleven teachers with 64 training rows

The learner found 38 exceptions, up from 16. It matched all 56,831
evaluation rows and used **53.57% fewer calls** across the eleven
teachers. Every teacher needed fewer calls.

| Seed | Previous calls | Revised calls | Previous bits | Revised bits | Full feedback calls |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 123018 | 65,373 | 23,997 | 12,542 | 23,031 | 1,204 |
| 124042 | 32,139 | 18,844 | 31,332 | 18,707 | 1,043 |
| 124062 | 34,058 | 13,789 | 33,250 | 13,654 | 1,043 |
| 125021 | 2,588 | 1,515 | 1,787 | 701 | 925 |
| 125051 | 2,795 | 2,132 | 1,988 | 1,994 | 1,052 |
| 125118 | 2,794 | 1,119 | 1,986 | 983 | 1,039 |
| 125044 | 3,081 | 2,073 | 2,115 | 1,932 | 1,464 |
| 125080 | 3,084 | 1,602 | 2,117 | 1,461 | 1,470 |
| 128032 | 2,586 | 2,350 | 1,786 | 1,538 | 924 |
| 128047 | 2,812 | 1,759 | 1,851 | 785 | 1,210 |
| 128076 | 2,810 | 2,382 | 1,850 | 1,407 | 1,213 |
| **Total** | **154,120** | **71,562** | **92,604** | **66,193** | **12,587** |

Full feedback passed all eleven using 37,890 comparison orderings.
Guided search passed all eleven using 10,416 calls and input-value
hints. Automatic search with labels alone used 718,770 calls,
opaque search used 715,343 and double-budget opaque search used
1,433,508. All three missed all eleven teachers. Search with
counterexamples disabled, boundary search and the constant,
any-equal and first-less bit controls also missed all eleven.

#### Query costs across 62,080 panels

Each parity column gives exact panels and additional teacher calls.
Full comparison feedback passed every panel. The first five rows
overlap and belong to the earlier 59,264 panels. The 320 controls
are part of the 10,304 two-exception teachers. The combined row
counts each panel once and excludes focused replays.

| Group | Previous parity | Revised parity | Calls saved | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Eleven misses | 0/11 · 154,120 | 11/11 · 71,562 | 82,558 | 12,587 |
| Two sets containing the misses | 2,805/2,816 · 4,213,612 | 2,816/2,816 · 4,114,316 | 99,296 | 3,207,846 |
| Wide controls | 96/96 · 186,759 | 96/96 · 186,755 | 4 | 99,283 |
| Two-exception controls | 320/320 · 1,037,942 | 320/320 · 1,027,812 | 10,130 | 343,362 |
| All earlier two-exception teachers | 10,303/10,304 · 32,911,423 | 10,304/10,304 · 32,543,421 | 368,002 | 11,059,556 |
| All earlier panels | 59,253/59,264 · 89,048,175 | 59,264/59,264 · 88,658,239 | 389,936 | 67,529,865 |
| Two new sets | 2,813/2,816 · 4,243,973 | 2,813/2,816 · 4,227,670 | 16,303 | 3,207,901 |
| **Combined** | 62,066/62,080 · 93,292,148 | 62,077/62,080 · 92,885,909 | 406,239 | 70,737,766 |

The revised sweep retained all 59,253 earlier passes. On the
10,304 two-exception teachers it saved **368,002 calls
(1.12%)**. The median fell from 3,082 to 3,050
and the 95th percentile from 3,110 to 3,078. The 320 controls
saved 10,130 calls (0.98%). Of the savings on the 10,304 teachers,
41,376 calls came from recovering seed 123018. The 10,303 teachers
that already passed saved the other 326,626 calls.

On the two untouched sets both versions passed 2,813 of 2,816
panels, including all 512 two-exception teachers. Calls for those
512 fell from 1,666,295 to 1,650,102 (0.97%).
Across all **10,816 two-exception teachers**, 10,731 needed fewer
calls, 85 were unchanged and none needed more. Total calls
fell from 34,577,718 to 34,193,523, saving 384,195 (1.11%).

Both versions missed the same three four-exception teachers.
On seed 130023 the hidden pair spanned 7.343% to 7.651% of fine
interval 857 of 2,048 on the 64-bit y field. The two other pairs
fell inside the initial 128-way grid. Seed 131024 hid its changes
between 20.513% and 21.945% of interval 21 on the 32-bit x field.
Seed 131079 hid them between 82.795% and 83.850% of interval 114
on the 64-bit x field. The schedule was frozen before these
holdouts were scored.

Across all 62,080 panels, 10,884 used fewer calls, 51,182 were
unchanged and 14 used more. Ten increases involved four exceptions
and four involved a shared guard. All stayed exact. The largest increase was
18,414 calls on seed 31047. Peak usage was
34,474 calls and 33,506 parity bits.
There were 6 mismatches in
320,434,592 evaluation rows. Full feedback used
209,941,796 comparison orderings.

#### Sensitivity to placement

All 2,744 short-sweep trials, 1,176 retry trials and 1,568
shared-guard trials around the new probes passed. They covered
widths 16 through 64, reflected positions, both field orders and
both comparison directions. On an additional 2,940 trials varying
the available attempts and the retry depth, no probe repeated or
exceeded the limit.

A separate test placed the two changes just under 1/64 of an
interval apart and moved them across 32-bit and 64-bit inputs.
The first three rows combine two offset grids across 32 cells.
Each retry row uses 127 placements per fine cell in eight cells.
Counts measure whether the sweep bracketed both changes.

| Sweep | Placements | Previous | Revised | Gains | Losses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initially flat, one pair | 16,192 | 384 | 384 | 6 | 6 |
| Two changes initially visible | 16,192 | 2,632 | 2,600 | 208 | 240 |
| Shared guard | 16,192 | 2,628 | 2,612 | 112 | 128 |
| First binary retry | 2,032 | 272 | 272 | 4 | 4 |
| Second binary retry | 2,032 | 304 | 304 | 8 | 8 |
| Third binary retry | 2,032 | 312 | 312 | 0 | 0 |
| Fourth binary retry | 2,032 | 336 | 336 | 0 | 0 |
| Final nonbinary retry | 2,032 | 144 | 144 | 0 | 0 |

The cheaper sweep bracketed 48 fewer pairs on balance across
58,736 placements. Equal bits at both ends can conceal an even
number of changes anywhere inside an unprobed gap.

Across seven archived simulations of 11,264 teachers each, the
revised search gained six teachers and lost none. On a new simulation
it found all exceptions on 11,244 of 11,264 teachers, down from
11,245. It gained 110002041 and lost 110019064 and 110023012.
Attempts fell from 9,590,774 to 9,565,795. This simulation used
eight groups starting at base 110000000 and increasing by 3000.
Each key is the first 64 bits of SHA-256 of the UTF-8 string
`Makoto Learn parity sweep audit BASE LAYOUT`. These simulations
exercise the probe schedule in isolation.

#### CLI and native verification

The CLI used 128 training rows. All 1,219 fits had the expected
outcomes. The table gives exact panels and calls for one run per
teacher. Each probe method ran three times on the eleven replays
and four other learners ran once. Memory and representation search
published programs that missed all eleven. Discovery and bit-tree
search published none on these teachers.

| CLI suite | Previous parity | Revised parity | Full feedback | Guided |
| --- | ---: | ---: | ---: | ---: |
| Eleven misses | 0/11 · 157,827 | 11/11 · 73,482 | 11/11 · 16,811 | 11/11 · 14,640 |
| Two exceptions | 64/64 · 213,864 | 64/64 · 211,819 | 64/64 · 93,277 | 64/64 · 82,944 |
| Wide | 8/8 · 24,673 | 8/8 · 24,671 | 8/8 · 10,844 | 8/8 · 10,176 |
| Opaque | 10/10 · 26,929 | 10/10 · 26,929 | 10/10 · 16,767 | — |

The CLI builds (`8081edca` and `14fb2769`) differed in the two
induction files and ten standard library files. The matched Rust
comparison used identical dependencies and one driver to isolate
the sweep changes. All 126 ranking rows matched apart from timing.

Each learned program passed native verification with its original
contract and again with a postcondition for each exceptional input.
Only the strengthened contracts used the exceptional input values
from the evaluation fixtures. Learned source, models and validation
results were identical across the two runs. The 22 releases
verified with 110 original and 186 strengthened obligations and
zero assumptions. Locked rebuilds reproduced the executable, Ofuda
and lock bytes. Verification covers the declared contracts.
Accuracy measures agreement on the tested inputs.

### Staggered probes for three hidden pairs

The [one-bit search](../toolchain/learn/induction/bit_probe.mkt)
found all twelve exceptions on the three teachers missed by
`14fb2769`. Each teacher had two comparisons that changed between
consecutive probes. Both endpoints returned the same bit. A probe
inside the pair gave the learner two intervals to bisect.

| Seed | Field | Interval, from zero | Pair within interval | New probe |
| ---: | --- | ---: | ---: | ---: |
| 130023 | 64-bit outer y | 857 of 2,048 | 7.343–7.651% | 3/40 |
| 131024 | 32-bit outer x | 21 of 128 | 20.513–21.945% | 27/128 |
| 131079 | 64-bit outer x | 114 of 128 | 82.795–83.850% | 853/1024 |

These cases informed the spacing of the probes. During learning
the search receives training rows, field widths, labels and one
bit on requested probes. It receives no input-value hints, teacher
source, seed, exception count or comparison orderings. Only a
disagreement on an output label can trigger a repair.

On 130023 the first binary retry now probes 3/40 of the way into
the second fine interval of each group of four. The previous 1/16
fell just before the two changes. Its reflection also moves, from
15/16 to 37/40. At width 16 both versions round to the same inputs.

The two other pairs needed changes to the [initial sweep](learn.md#induce-an-expression-from-whole-values).
On 131024 the new probe at 108/512 complements the existing
102/512. On 131079 the endpoints of a gap lay at 410/512 and
476/512. A quarter split at 853/1024 caught the pair that the
midpoint at 443/512 had missed. The split follows the observed
gap, so a cached label without a bit can move either endpoint.
The middle two blocks of each group of four retain the midpoint.

#### Reducing the cost of checking for another pair

When exactly two changes are visible, the search checks whether
another pair is hidden. A two-exception teacher usually needs the
entire sweep. The revised schedule removes 64 planned probes from
a complete short sweep, including the cost of the new probe.

* In two intervals per block of sixteen the probes surrounding
  the third quarter are at most an eighth of an interval apart.
  Skipping that quarter and its reflection saves 32 probes.
* Four extra probes that already have close neighbors now repeat
  once per 64 intervals, with reflections. This saves 48 probes.
* Bracketing one fifth with two probes in each of sixteen
  intervals costs 16 probes.

The optional allowance still covers 352 probes and up to 160 gap
splits. The limits remain 4,096 ordinary attempts, 30,720 extra
attempts and 65,536 teacher calls beyond training. Label-only
checks are unchanged.

The simulation below adds one change per row on 61,984 earlier
multiple-exception teachers. Attempts count requests inside the
parity sweep. The full learner can reuse cached results and also
makes label-only requests.

| Sweep | Misses | Attempts | Two-exception attempts | Peak |
| --- | ---: | ---: | ---: | ---: |
| Previous | 3 | 50,395,979 | 24,599,778 | 33,506 |
| Shift the first retry | 2 | 50,380,685 | 24,599,778 | 33,506 |
| Bracket one fifth and split near the edge | 0 | 50,552,759 | 24,771,350 | 33,506 |
| Skip redundant quarters | 0 | 50,211,189 | 24,428,607 | 33,506 |
| Stagger four extra probes | 0 | 49,694,051 | 23,914,441 | 33,506 |

#### Three teachers with 64 training rows

Parity found twelve exceptions, up from six. It matched all
15,525 evaluation rows while using **45.70% fewer teacher calls**.

| Seed | Previous calls | Revised calls | Previous bits | Revised bits | Full feedback calls |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 130023 | 34,473 | 18,351 | 33,506 | 18,211 | 1,462 |
| 131024 | 2,763 | 999 | 1,956 | 863 | 1,051 |
| 131079 | 3,417 | 2,724 | 2,450 | 2,584 | 1,472 |
| **Total** | **40,653** | **22,074** | **37,912** | **21,658** | **3,985** |

On 131079, finding all four exceptions cost 134 additional parity
bits but saved 693 teacher calls overall.

Full feedback passed all three using 16,588 comparison orderings.
Guided search passed all three using 3,032 calls and input-value
hints. Automatic search with labels alone used 196,130 calls, opaque
search used 195,601 and double-budget opaque search used 390,926.
None passed a teacher. The same was true for boundary search,
search with counterexamples disabled, and the constant, any-equal
and first-less bit controls.

#### Query costs across 64,896 panels

Each parity column gives exact panels and additional teacher calls.
Full comparison feedback passed every panel. The first five rows
overlap and belong to the earlier 62,080 panels. The 320 controls
are part of the 10,816 two-exception teachers. The combined row
counts each panel once and excludes focused replays.

| Group | Previous parity | Revised parity | Calls saved | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Three misses | 0/3 · 40,653 | 3/3 · 22,074 | 18,579 | 3,985 |
| Two sets containing the misses | 2,813/2,816 · 4,227,670 | 2,816/2,816 · 4,176,915 | 50,755 | 3,207,901 |
| Wide controls | 96/96 · 186,755 | 96/96 · 186,755 | 0 | 99,283 |
| Two-exception controls | 320/320 · 1,027,812 | 320/320 · 1,007,559 | 20,253 | 343,362 |
| All earlier two-exception teachers | 10,816/10,816 · 34,193,523 | 10,816/10,816 · 33,508,186 | 685,337 | 11,609,046 |
| All earlier panels | 62,077/62,080 · 92,885,909 | 62,080/62,080 · 92,181,656 | 704,253 | 70,737,766 |
| Two new sets | 2,813/2,816 · 4,393,182 | 2,813/2,816 · 4,360,495 | 32,687 | 3,208,451 |
| **Combined** | 64,890/64,896 · 97,279,091 | 64,893/64,896 · 96,542,151 | 736,940 | 73,946,217 |

The revised search retained all 62,077 earlier passes. On the
10,816 earlier two-exception teachers it saved **685,337 calls
(2.00%)**. The median fell from 3,050 to 2,986 calls
and the 95th percentile from 3,124 to 3,060. The 320 controls
saved 20,253 calls (1.97%).

On the two untouched sets both versions passed 2,813 of 2,816
panels, including all 512 two-exception teachers. Calls for those
512 fell from 1,650,974 to 1,618,603 (1.96%).
Across all **11,328 two-exception teachers**, 11,237 needed fewer
calls, 91 were unchanged and none needed more. Total calls
fell from 35,844,497 to 35,126,789, saving 717,708 (2.00%).

Both versions missed the same three teachers. Each missed pair
accounted for two evaluation errors. The first two pairs were
hidden on the outer field. The third required a shared outer
guard. These sets were scored after the schedule was frozen.

| Seed | Field | Interval, from zero | Pair within interval |
| ---: | --- | ---: | ---: |
| 136041 | 32-bit outer y | 406 of 2,048 | 64.446–64.476% |
| 137001 | 32-bit outer x | 108 of 128 | 8.232–17.750% |
| 140042 | 64-bit inner y | 23 of 128 | 78.248–78.483% |

Across all 64,896 panels, 11,506 used fewer calls, 53,373 were
unchanged and 17 used more. All increases were on four-exception
teachers that remained exact. The largest increase was 707 calls on seed 35038.
Peak usage was 34,474 calls and 33,506 parity bits.
There were 6 mismatches in
334,967,456 evaluation rows. Full feedback used
219,458,256 comparison orderings.

#### Sensitivity to placement

All 2,352 trials around short-sweep probes and 784 around the first
retry passed. They covered widths 16 through 64, both field orders,
both comparison directions and reflected positions. An additional
2,940 trials varied the retry depth and the budget. No probe
repeated or exceeded the limit.

A separate test moved a pair just under 1/64 of an interval apart
across 32-bit and 64-bit inputs. The first three rows combine two
offset grids over 32 cells. Each retry row uses 127 placements per
fine cell in eight cells. Counts show how often the sweep bracketed
both changes.

| Sweep | Placements | Previous | Revised | Gains | Losses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initially flat, one pair | 16,192 | 384 | 384 | 0 | 0 |
| Two changes initially visible | 16,192 | 2,600 | 2,498 | 40 | 142 |
| Shared guard | 16,192 | 2,612 | 2,612 | 0 | 0 |
| First binary retry | 2,032 | 272 | 280 | 16 | 8 |
| Second binary retry | 2,032 | 304 | 304 | 0 | 0 |
| Third binary retry | 2,032 | 312 | 312 | 0 | 0 |
| Fourth binary retry | 2,032 | 336 | 336 | 0 | 0 |
| Final nonbinary retry | 2,032 | 144 | 144 | 0 | 0 |

The first retry gained eight placements on balance. The cheaper
short sweep lost 102. A matching bit at the two ends of an
unprobed gap can still hide an even number of changes.

Across eight archived simulations of 11,264 teachers apiece the
revised sweep gained one teacher (80020043) and lost none. A new
simulation passed the same 11,238 of 11,264 teachers under both
versions. Attempts fell from 9,556,931 to 9,426,990. Its eight groups
start at base 120000000 and increase by 3000. Keys are the first
64 bits of SHA-256 of the UTF-8 string
`Makoto Learn parity sweep audit BASE LAYOUT`.
These simulations exercise the probe schedule in isolation.

#### CLI and native verification

The CLI used 128 training rows. All 971 fits had the expected
outcomes. The table gives exact panels and calls for one run per
teacher. Each probe method ran three times on the three replays
and four other learners ran once. Memory and representation search
published programs that missed all three. Discovery and bit-tree
search published none on these teachers.

| CLI suite | Previous parity | Revised parity | Full feedback | Guided |
| --- | ---: | ---: | ---: | ---: |
| Three misses | 0/3 · 41,805 | 3/3 · 22,074 | 3/3 · 5,137 | 3/3 · 4,184 |
| Two exceptions | 64/64 · 211,819 | 64/64 · 207,724 | 64/64 · 93,277 | 64/64 · 82,944 |
| Wide | 8/8 · 24,671 | 8/8 · 24,671 | 8/8 · 10,844 | 8/8 · 10,176 |
| Opaque | 10/10 · 26,929 | 10/10 · 26,929 | 10/10 · 16,767 | — |

The CLI builds (`14fb2769` and `40f83d47`) differed in 36 inputs,
including compiler and standard library files. The two changed Makoto Learn
build inputs were the probe implementation and its tests. The matched Rust
comparison used identical dependencies and one driver to isolate
the sweep changes. All 126 ranking rows matched apart from timing.

Each learned program passed native verification with its original
contract and again with a postcondition for each exceptional input.
Only the strengthened contracts used the exceptional input values
from the evaluation fixtures. Learned source, models and validation
results were identical across the two runs. The six releases
verified with 30 original and 54 strengthened obligations and
zero assumptions. Locked rebuilds reproduced the executable, Ofuda
and lock bytes. Verification covers the declared contracts.
Accuracy measures agreement on the tested inputs.

### A shorter sweep for two-exception teachers

The [one-bit search](../toolchain/learn/induction/bit_probe.mkt)
recovered the three teachers missed by build `40f83d47`. In each
case two comparisons changed between probes. The equal bits on
either side concealed the pair. A probe between the two changes
gave the learner two intervals to bisect.

| Seed | Field | Interval, from zero | Pair within interval | New probe |
| ---: | --- | ---: | ---: | ---: |
| 136041 | 32-bit outer y | 406 of 2,048 | 64.446–64.476% | 165/256 |
| 137001 | 32-bit outer x | 108 of 128 | 8.232–17.750% | 1/8 |
| 140042 | 64-bit inner y | 23 of 128 | 78.248–78.483% | 47/60 |

The three misses informed the probe schedule. The search receives
training rows, widths, labels and at most one parity bit per
requested probe. It receives no teacher source, seed, input-value
hints, exception count or comparison orderings. A repair requires
a disagreement on the output label.

On 136041 the pair occupied less than 0.03% of one fine interval.
The second binary retry now tests 91/256 halfway between 43/128
and 3/8 in the second interval of eight. Its reflection at 165/256
exposed this pair. At width 16 the new position would repeat a
rounded probe, so the original positions remain.

On 137001 the search had already found two changes. In the middle
two blocks of each group of four the [short sweep](learn.md#induce-an-expression-from-whole-values)
now moves one probe from 13/16 to 7/8. The reflected cut moves from
3/16 to 1/8. The outer blocks keep the previous positions.

On 140042 an outer equality hid the comparisons on the second
field. In the central pair of intervals in a block of sixteen,
the search keeps the cut at 23/32 and moves its neighbor from
7/10 to 13/60. The reflected cut at 47/60 separates the two
inner changes.

#### Query cost after two visible changes

The learner still checks for another pair. Two-exception teachers
usually require the full sweep. The previous schedule added
752 ordinary probes after the coarse grid. The new schedule adds
680, saving 72 on a complete pass.

* Each of eight blocks has 76 fixed probes. One edge probe and
  its reflection in each block add 16 across the grid.
* Three more probes and their reflections run in the middle
  two blocks of four, adding 24 across the grid.
* Eight probes in closely spaced regions and their reflections
  run once per 64 intervals, adding 32 across the grid.

The optional allowance still covers 352 probes and up to 160
splits of the widest eligible gaps. The limits remain 4,096
ordinary attempts, 30,720 extra attempts and 65,536 additional
teacher calls. Label-only checks are unchanged.

The simulation below adds one change per row on the 64,800
earlier multiple-exception teachers. Attempts count requests
inside the parity sweep. The full learner can also reuse cached
rows and makes label-only calls.

| Sweep | Misses | Attempts | Two-exception attempts | Peak |
| --- | ---: | ---: | ---: | ---: |
| Previous | 3 | 52,129,356 | 25,078,886 | 33,506 |
| Move the shared-guard cut | 2 | 52,128,946 | 25,078,886 | 33,506 |
| Bisect a gap on the second retry | 1 | 52,125,347 | 25,078,886 | 33,506 |
| Alternate the outer edge probes | 0 | 52,124,814 | 25,078,883 | 33,506 |
| Stagger eight probes per half-block | 0 | 51,585,035 | 24,540,255 | 33,506 |
| Restrict three probes to the middle blocks | 0 | 51,313,335 | 24,270,932 | 33,506 |

#### Three teachers with 64 training rows

Parity found eleven exceptions, up from five. It matched all
15,509 evaluation rows while using **15.60% fewer teacher calls**.

| Seed | Previous calls | Revised calls | Previous bits | Revised bits | Full feedback calls |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 136041 | 32,394 | 28,125 | 31,588 | 27,989 | 1,042 |
| 137001 | 2,724 | 1,472 | 1,918 | 1,335 | 1,056 |
| 140042 | 2,813 | 2,415 | 1,852 | 1,442 | 1,207 |
| **Total** | **37,931** | **32,012** | **35,358** | **30,766** | **3,305** |

Full feedback passed all three using 10,385 comparison orderings.
Guided search passed all three using 2,808 calls and input-value
hints. Automatic search with labels alone used 195,970 calls, opaque
search used 194,816 and double-budget opaque search used 390,986.
All three methods missed every teacher. Boundary search, search
with counterexamples disabled and the constant, any-equal and
first-less bit controls also missed every teacher.

#### Query costs across 67,712 panels

Each parity column gives exact panels and additional teacher calls.
Full comparison feedback passed every panel. The first five rows
overlap and belong to the earlier 64,896 panels. The 320 controls
are part of the 11,328 two-exception teachers. The combined row
counts each panel once and excludes focused replays.

| Group | Previous parity | Revised parity | Calls saved | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Three misses | 0/3 · 37,931 | 3/3 · 32,012 | 5,919 | 3,305 |
| Two sets containing the misses | 2,813/2,816 · 4,360,495 | 2,816/2,816 · 4,317,966 | 42,529 | 3,208,451 |
| Wide controls | 96/96 · 186,755 | 96/96 · 186,755 | 0 | 99,283 |
| Two-exception controls | 320/320 · 1,007,559 | 320/320 · 984,767 | 22,792 | 343,362 |
| All earlier two-exception teachers | 11,328/11,328 · 35,126,789 | 11,328/11,328 · 34,318,835 | 807,954 | 12,158,669 |
| All earlier panels | 64,893/64,896 · 96,542,151 | 64,896/64,896 · 95,724,803 | 817,348 | 73,946,217 |
| Two new sets | 2,809/2,816 · 4,243,811 | 2,810/2,816 · 4,205,243 | 38,568 | 3,208,179 |
| **Combined** | 67,702/67,712 · 100,785,962 | 67,706/67,712 · 99,930,046 | 855,916 | 77,154,396 |

The revised search retained all 64,893 earlier passes. On the
11,328 earlier two-exception teachers it saved **807,954 calls
(2.30%)**. The median fell from 2,986 to 2,914 calls
and the 95th percentile from 3,060 to 2,988. The most expensive
cases still needed deep retries. On 86 teachers the learner
made more than 30,000 calls. The 320 controls saved 22,792 calls
(2.26%).

Across all **11,840 two-exception teachers**, 11,746 needed fewer
calls, 94 were unchanged and none needed more. Total calls
fell from 36,680,535 to 35,835,981, saving 844,554 (2.30%).
The reduction was exactly 72 calls for 10,583 teachers. The 94
with unchanged costs were the only ones that needed at least
10,000 calls.

Across all 67,712 panels, 11,898 used fewer calls and 55,807 were
unchanged. The seven that used more calls were four-exception
teachers that remained exact.
The largest increase was 569 calls on seed 11096.
Peak usage was 34,474 calls and 33,506 parity bits.
There were 12 mismatches in 349,500,320 evaluation rows.
Full feedback used 228,973,610 comparison orderings.

#### Comparison on 64 two-exception controls

Both builds passed the same teachers in each mode. Guided search
had input-value hints. Full feedback had comparison orderings.
The three alternative bits test how much the choice of bit matters.

| Method | Exact | Previous calls | Revised calls |
| --- | ---: | ---: | ---: |
| One-bit parity | 64/64 | 183,148 | 178,547 |
| Full feedback | 64/64 | 68,701 | 68,701 |
| Guided | 64/64 | 58,368 | 58,368 |
| Automatic | 0/64 | 4,182,400 | 4,182,400 |
| Opaque | 0/64 | 4,166,085 | 4,166,085 |
| Opaque with twice the budget | 0/64 | 8,340,111 | 8,340,111 |
| Boundary | 0/64 | 39,424 | 39,424 |
| Disabled | 0/64 | 256 | 256 |
| Constant bit | 0/64 | 4,171,443 | 4,171,443 |
| Any-equal bit | 0/64 | 4,171,443 | 4,171,443 |
| First-less bit | 0/64 | 4,163,161 | 4,163,161 |

#### Two new sets of 1,408 teachers

We froze the probe schedule before scoring the two new sets.
Both versions passed all 512 two-exception teachers. Calls on those
teachers fell from 1,553,746 to 1,517,146 (2.36%).

Overall parity improved from 2,809 to **2,810 of 2,816**.
On seed 143116 two comparisons changed between 10.857% and
15.885% of interval 44 of 128. The same 1/8 probe that recovered
137001 separated them.

Both versions missed the following six four-exception teachers.
In each case two changes on the outer 64-bit x field went
undetected, causing two evaluation errors.

| Seed | Interval, from zero | Pair within interval | Revised calls |
| ---: | ---: | ---: | ---: |
| 142026 | 1456 of 2,048 | 97.167–98.986% | 34,344 |
| 143008 | 84 of 128 | 46.717–48.236% | 2,917 |
| 143068 | 20 of 128 | 12.139–17.464% | 2,915 |
| 143114 | 80 of 128 | 86.531–87.522% | 2,918 |
| 145016 | 798 of 2,048 | 59.498–60.642% | 32,683 |
| 146003 | 100 of 128 | 33.640–40.033% | 2,942 |

#### Sensitivity to placement

All 5,488 trials around the revised probes passed. They included
3,136 on the short sweep, 784 on the second binary retry and 1,568
behind a shared guard. The trials covered widths 16 through 64,
both field orders, both comparison directions and reflected
positions. A further 2,940 trials varied the depth and budget
without repeating a probe or exceeding the limit.

A separate test moved a pair just under 1/64 of an interval apart
across 32-bit and 64-bit inputs. The first three rows combine two
offset grids over 32 cells. Each retry row uses 127 placements per
fine cell in eight cells. Counts show how often the sweep bracketed
both changes.

| Sweep | Placements | Previous | Revised | Gains | Losses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initially flat, one pair | 16,192 | 384 | 384 | 0 | 0 |
| Two changes initially visible | 16,192 | 2,498 | 2,390 | 12 | 120 |
| Shared guard | 16,192 | 2,612 | 2,612 | 32 | 32 |
| First binary retry | 2,032 | 280 | 280 | 0 | 0 |
| Second binary retry | 2,032 | 304 | 308 | 8 | 4 |
| Third binary retry | 2,032 | 312 | 312 | 0 | 0 |
| Fourth binary retry | 2,032 | 336 | 336 | 0 | 0 |
| Final nonbinary retry | 2,032 | 144 | 144 | 0 | 0 |

The shorter sweep lost 108 placements on balance. The second
retry gained four. Across all 58,736 placements the revised
sweep gained 52 and lost 156. Equal parity at the ends of a gap
can still hide a pair anywhere inside it.

Across nine archived simulations the two schedules passed the
same 101,172 of 101,376 teachers. Attempts fell from 84,704,794
to 83,377,357. A separate simulation passed the same 11,250 of
11,264 under both versions and used 9,131,594 attempts, down
from 9,279,722. Its eight groups start at base 130000000 and
increase by 3000. Keys are the first 64 bits of SHA-256 of the
UTF-8 string `Makoto Learn parity sweep audit BASE LAYOUT`.
These simulations exercise the probe schedule in isolation.

#### CLI and native verification

The CLI used 128 training rows. All 971 fits had the expected
outcomes. The table gives exact panels and calls for one run per
teacher. Each probe method ran three times on the three replays
and four other learners ran once. Memory and representation search
published programs that missed all three. Discovery and bit-tree
search published none on these teachers.

| CLI suite | Previous parity | Revised parity | Full feedback | Guided |
| --- | ---: | ---: | ---: | ---: |
| Three misses | 0/3 · 39,083 | 3/3 · 32,396 | 3/3 · 4,457 | 3/3 · 3,960 |
| Two exceptions | 64/64 · 207,724 | 64/64 · 203,123 | 64/64 · 93,277 | 64/64 · 82,944 |
| Wide | 8/8 · 24,671 | 8/8 · 24,671 | 8/8 · 10,844 | 8/8 · 10,176 |
| Opaque | 10/10 · 26,929 | 10/10 · 26,929 | 10/10 · 16,767 | — |

The CLI builds (`40f83d47` and `a4e4f17a`) differed in ten inputs.
Eight were standard library files. The other two were the probe
implementation and its tests. The Rust comparison used identical
dependencies and one driver to isolate the sweep changes. All
126 ranking rows matched apart from timing.

Each learned program passed native verification under its original
contract. A separate run added a postcondition for each exceptional
input to the package before fitting. The postconditions use values
from the evaluation fixtures. The parity search receives no values
from the contracts. Both runs produced identical learned source,
models and validation results. The six releases
verified with 30 original and 52 strengthened obligations and
zero assumptions. Locked rebuilds reproduced the executable, Ofuda
and lock bytes. Verification covers the declared contracts.
Accuracy measures agreement on the tested inputs.

### Six hidden pairs and a shorter sweep

The [one-bit search](../toolchain/learn/induction/bit_probe.mkt)
recovered all six misses from build `a4e4f17a` and matched all
31,050 evaluation rows. It found 24 exceptions, up from 12, with
**50.79% fewer calls**. In each case two comparisons on the
outer 64-bit x field changed between probes. Equal parity on
either side hid the pair. A probe between the changes provided
two intervals to bisect.

| Seed | Interval, from zero | Pair within interval | New probe |
| ---: | ---: | ---: | ---: |
| 142026 | 1456 of 2,048 | 97.167–98.986% | 109/112 |
| 143008 | 84 of 128 | 46.717–48.236% | 15/32 |
| 143068 | 20 of 128 | 12.139–17.464% | 1/8 |
| 143114 | 80 of 128 | 86.531–87.522% | 7/8 |
| 145016 | 798 of 2,048 | 59.498–60.642% | 3/5 |
| 146003 | 100 of 128 | 33.640–40.033% | 743/2048 |

The six cases informed the schedule. During learning, the search
sees widths, training rows, output labels and at most one parity
bit per requested probe. It gets no input-value hints, teacher
source, seed, exception count or comparison orderings. Only a
label disagreement can trigger a repair. The search still allows
4,096 ordinary attempts, 30,720 extra attempts and at most
65,536 additional teacher calls including label checks.

The first binary retry now places a probe at 3/112 in the last
fine interval of eight. Its reflection at 109/112 exposed the
pair on 142026. On the third retry, a probe at 2/5 in the second
interval reflects to 3/5 in the seventh and recovers 145016.

The other four cases had two changes visible before a retry.
The [short sweep](learn.md#induce-an-expression-from-whole-values)
now uses a repeating sequence of eight groups. The first four
groups have different probe positions and the next four reflect
them. In the third group, 15/32 and 1/8 separate the pairs on
143008 and 143068. A cut at 7/8 catches 143114. On 146003
the learner splits the gap from 128/512 to 205/512 one quarter
of the way from its high end, landing at 743/2048.

#### Cost of checking for another pair

A complete short sweep now uses 608 ordinary probes after the
coarse grid, down from 680. There are 448 fixed probes and 160
that vary by group. The optional allowance still covers 352
probes and up to 160 splits of the widest eligible gaps.

An intermediate 600-probe version missed a regression with a
pair centered on 1/32. Restoring 31/32 and its reflected 1/32
in the two middle blocks of four cost eight probes and recovered
the regression. The original test still uses its 2,048-call bound.

The following simulation isolates the probe schedule on 67,616
earlier multiple-exception teachers. The full learner can reuse
cached labels and also makes label-only calls.

| Change | Misses | Attempts | Two-exception attempts | Peak |
| --- | ---: | ---: | ---: | ---: |
| Previous | 6 | 53,589,649 | 25,333,918 | 33,506 |
| Reposition two retry probes | 4 | 53,555,516 | 25,333,918 | 33,506 |
| Revise the short sweep as well | 0 | 52,705,042 | 24,489,473 | 33,506 |

#### Six replays with 64 training rows

| Seed | Previous calls | Revised calls | Previous bits | Revised bits | Full feedback calls |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 142026 | 34,344 | 16,779 | 33,378 | 16,638 | 1,461 |
| 143008 | 2,917 | 1,525 | 1,949 | 1,387 | 1,471 |
| 143068 | 2,915 | 1,790 | 1,948 | 1,651 | 1,476 |
| 143114 | 2,918 | 1,953 | 1,951 | 1,813 | 1,474 |
| 145016 | 32,683 | 14,461 | 31,716 | 14,322 | 1,453 |
| 146003 | 2,942 | 2,226 | 1,974 | 2,086 | 1,472 |
| **Total** | **78,719** | **38,734** | **72,916** | **37,897** | **8,807** |

Full feedback used 36,779 comparison orderings across the six
replays. Guided search used input-value hints. Both passed all six
and used fewer calls than parity. The label-only alternatives and
three other one-bit signals missed all six.

| Method | Six replays · calls | Exact on 64 two-exception controls | Previous control calls | Revised control calls |
| --- | ---: | ---: | ---: | ---: |
| One-bit parity | 6/6 · 38,734 | 64/64 | 178,547 | 173,945 |
| Full feedback | 6/6 · 8,807 | 64/64 | 68,701 | 68,701 |
| Guided | 6/6 · 6,384 | 64/64 | 58,368 | 58,368 |
| Automatic | 0/6 · 392,580 | 0/64 | 4,182,400 | 4,182,400 |
| Opaque | 0/6 · 392,808 | 0/64 | 4,166,085 | 4,166,085 |
| Opaque with twice the budget | 0/6 · 781,749 | 0/64 | 8,340,111 | 8,340,111 |
| Boundary | 0/6 · 4,080 | 0/64 | 39,424 | 39,424 |
| Disabled | 0/6 · 24 | 0/64 | 256 | 256 |
| Constant bit | 0/6 · 392,237 | 0/64 | 4,171,443 | 4,171,443 |
| Any-equal bit | 0/6 · 392,237 | 0/64 | 4,171,443 | 4,171,443 |
| First-less bit | 0/6 · 391,428 | 0/64 | 4,163,161 | 4,163,161 |

#### Query costs across 70,528 panels

The parity columns show exact panels and additional teacher calls.
Full comparison feedback passed every panel. The first five rows
overlap and are included in the earlier 67,712 panels. The 320
controls are part of the 11,840 earlier two-exception teachers.
The combined row counts each panel once and excludes replays.

| Group | Previous parity | Revised parity | Calls saved | Full feedback calls |
| --- | ---: | ---: | ---: | ---: |
| Six replays | 0/6 · 78,719 | 6/6 · 38,734 | 39,985 | 8,807 |
| Two sets containing the six | 2,810/2,816 · 4,205,243 | 2,816/2,816 · 4,128,569 | 76,674 | 3,208,179 |
| Wide controls | 96/96 · 186,755 | 96/96 · 186,755 | 0 | 99,283 |
| Two-exception controls | 320/320 · 984,767 | 320/320 · 961,976 | 22,791 | 343,362 |
| Earlier two-exception teachers | 11,840/11,840 · 35,835,981 | 11,840/11,840 · 34,991,536 | 844,445 | 12,708,292 |
| All earlier panels | 67,706/67,712 · 99,930,046 | 67,712/67,712 · 99,040,473 | 889,573 | 77,154,396 |
| Two further sets | 2,808/2,816 · 4,323,541 | 2,809/2,816 · 4,285,735 | 37,806 | 3,207,937 |
| **Combined** | 70,514/70,528 · 104,253,587 | 70,521/70,528 · 103,326,208 | 927,379 | 80,362,333 |

The revised sweep retained all 67,706 previous passes. On 11,840
earlier two-exception teachers it saved **844,445 calls
(2.36%)**. The median fell from 2,914 to 2,842 calls
and the 95th percentile from 2,943 to 2,871. The 320 controls
saved 22,791 calls (2.31%).

Across all **12,352 two-exception teachers**, calls fell from
37,469,702 to 36,588,957, saving 880,745 (2.35%).
Of these teachers, 12,251 needed fewer calls and none needed
more. Exactly 10,931 saved 72 calls. The 101 with unchanged
costs were the only ones to need at least 10,000 calls.

Over the full suite, 12,417 panels cost less, 58,105 were
unchanged and six cost more. All increases were on four-exception
teachers that remained exact. The largest increase was
778 calls on seed 86054. Peak usage stayed at 65,084 calls
and 33,506 parity bits. There were 16 mismatches in
364,033,184 evaluation rows. Full comparison feedback used
238,488,006 comparison orderings.

#### Two new sets of 1,408 teachers

The two new suites use bases 147000 and 150000. No probe was
selected using their inputs. The 600-probe candidate was scored
before the older 1/32 regression led to the eight restored probes.
Both revisions passed the same new teachers.

Parity improved from 2,808 to **2,809 of 2,816** against the
previous build. A pair on 152056 occupied 9.849% to 13.079% of
interval 84 of 128. The same 1/8 cut that recovered 143068
separated this pair. Both builds passed all 512 new two-exception
teachers, with calls falling from 1,633,721 to 1,597,421
(2.22%).

Seven four-exception teachers remain unresolved. On 151019 both
pairs went undetected. On each of the other six, parity missed
one pair. The table shows one row per pair.

| Seed | Outer field | Interval, from zero | Pair within interval |
| ---: | --- | ---: | ---: |
| 148063 | 64-bit y | 1437 of 2,048 | 18.115–18.230% |
| 149119 | 64-bit x | 40 of 128 | 49.111–49.637% |
| 151019 | 32-bit y | 257 of 2,048 | 69.272–74.869% |
| 151019 | 32-bit y | 736 of 2,048 | 64.126–71.182% |
| 151028 | 32-bit x | 713 of 2,048 | 92.874–96.777% |
| 152067 | 32-bit x | 65 of 128 | 19.315–23.202% |
| 152069 | 32-bit x | 119 of 128 | 82.321–85.530% |
| 152087 | 32-bit x | 62 of 128 | 78.218–80.996% |

#### Sensitivity to placement

All 3,136 checks around the new short-sweep positions and 784
around the retry probes passed. They cover widths 16 through 64,
both comparison directions, field orders and reflections. The
sweep rounds the quarter down and reflects the integer split.
Rounding the reflected fraction independently shifted the center
by one input in four failing width-17 trials. The 2,940 checks
that varied the retry depth and budget found no duplicate probes
or overruns.

A separate test moved pairs just under 1/64 of an interval apart
on 32-bit and 64-bit inputs. The first three rows combine two
offset grids over 32 cells. The retry rows use 127 placements in
each of eight fine cells. Counts show how often both changes were
bracketed.

| Sweep | Placements | Previous | Revised | Gains | Losses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initially flat | 16,192 | 384 | 384 | 0 | 0 |
| Two visible changes | 16,192 | 2,390 | 2,274 | 62 | 178 |
| Shared guard | 16,192 | 2,612 | 2,612 | 0 | 0 |
| First binary retry | 2,032 | 280 | 284 | 4 | 0 |
| Second binary retry | 2,032 | 308 | 308 | 0 | 0 |
| Third binary retry | 2,032 | 312 | 316 | 8 | 4 |
| Fourth binary retry | 2,032 | 336 | 336 | 0 | 0 |
| Final nonbinary retry | 2,032 | 144 | 144 | 0 | 0 |

Across 58,736 placements the revised sweep gained 74 and lost
182. The short sweep lost 116 on balance and the retries gained
eight. Less frequent probing can leave a pair hidden between
two equal bits. In ten archived stress simulations the revised
schedule gained one teacher, 90017098, and lost none. Passes
rose from 112,422 to 112,423 of 112,640 and attempts fell from
92,508,951 to 91,039,777.

#### CLI and native verification

With 128 training rows the CLI completed 1,064 fits across the
four suites. The table shows exact panels and calls for one run
per teacher. Probe methods ran three times on the six replays.
Memory and representation search published programs that missed
all six. Discovery and bit-tree search published none.

| CLI suite | Previous parity | Revised parity | Full feedback | Guided |
| --- | ---: | ---: | ---: | ---: |
| Six replays | 0/6 · 81,023 | 6/6 · 38,734 | 6/6 · 11,111 | 6/6 · 8,688 |
| Two exceptions | 64/64 · 203,123 | 64/64 · 198,521 | 64/64 · 93,277 | 64/64 · 82,944 |
| Wide | 8/8 · 24,671 | 8/8 · 24,671 | 8/8 · 10,844 | 8/8 · 10,176 |
| Opaque | 10/10 · 26,929 | 10/10 · 26,929 | 10/10 · 16,767 | — |

The builds (`a4e4f17a` and `b1a20250`) differed in eight standard
library files plus the probe implementation and its tests. The
Rust comparison used identical dependencies and one driver to
isolate the learner changes. All 126 ranking rows matched apart
from timings.

Each recovered program passed native verification under its
original contract. A separate run added one postcondition per
exception to the package before fitting. Only those contracts
used exception values from the evaluation fixtures. The search
received no values from the contracts. Both runs produced
identical learned source, models and validation results. The
twelve releases verified with 60 original and 108 strengthened
obligations and zero assumptions.
Locked rebuilds reproduced the executable, Ofuda and lock bytes.
Verification covers the declared contracts. Accuracy measures
agreement on the tested inputs.

### Replaying the archived panels in Makoto

The [Makoto study](../toolchain/learn/induction/multiple.mkt) replays the
archived teachers with the current search schedule. It advances each
coordinate stream across both widths before selecting a focused panel.
All 80 sweeps, the wide controls and the 544 generated teachers
reproduced the combined totals above.

| Measure | 70,528 panels |
| --- | ---: |
| Exact with parity | 70,521 |
| Parity calls | 103,326,208 |
| Exact with full feedback | 70,528 |
| Full feedback calls | 80,362,333 |
| Comparison orderings | 238,488,006 |

The three misses from `--nineteen-holdout`, the three from the
twentieth sets and the six from the twenty-first all pass in both
modes. The parity costs below use the current schedule. The sections
introducing `--nineteen-three` and `--twenty-three` measured earlier
schedules, so their parity totals differ. Feedback costs agree with
all three sections.

| Replay | Parity calls | Parity bits | Feedback calls | Orderings |
| --- | ---: | ---: | ---: | ---: |
| `--nineteen-three` | 21,912 | 21,496 | 3,985 | 16,588 |
| `--twenty-three` | 31,950 | 30,704 | 3,305 | 10,385 |
| `--twenty-one-six` | 38,734 | 37,897 | 8,807 | 36,779 |

Seven teachers in the twenty-second sets remain unresolved with
parity. The [per-suite results](../toolchain/learn/induction/archive.txt)
retain these failures. These checks measure agreement on the panels.
They do not qualify source proofs or releases.

### Native comparison with and without known IDs

The updated `--wide` driver ran 440 learning commands. It tested 17
induction configurations three times per teacher and four other
learners once each. It compared native outputs on 5,124 pairs per
teacher. The table uses adaptive ranking and sums CLI medians across
the eight teachers. Timings exclude native checks, with six jobs on a
heavily loaded Apple M2 Ultra. Teacher calls are more reproducible.

| Configuration | Exact panels | Additional calls | Sum of medians |
| --- | ---: | ---: | ---: |
| Auto | 0/8 | 521,816 | 2.54 s |
| Guided, with Core | 8/8 | 10,176 | 0.97 s |
| Opaque | 0/8 | 521,392 | 3.15 s |
| Opaque, 131,072 limit | 0/8 | 1,040,600 | 7.08 s |
| Opaque, unrelated IDs | 0/8 | 521,176 | 2.42 s |
| Opaque, relevant IDs | **8/8** | 42,880 | 0.79 s |
| Feedback, runtime orderings | **8/8** | **10,844** | 0.92 s |

With 128 training rows, feedback used 1,233–1,248 additional calls on
each 32-bit case and 1,466–1,469 on each 64-bit case. The relevant list
used 5,280 and 5,440 respectively. Both approaches produced the same
source as guided probing on all eight tasks. Each passed all 40,992
native checks. Guided mode uses fewer calls because it can extract just
the two comparison constants. The CLI times include teaching, fitting
and proof replay. The small timing differences between the three
successful approaches may reflect machine load.

Discovery and bit trees published no model. Memory and representation
published ordinary XOR and each missed the single exception on every
panel. The earlier compiler and this build agreed on outputs, work and
queries with probes off and with auto. Separate checks reproduced the
100 induction outcomes on the ten structured tasks, all 137 byte-pair
outcomes and all 126 equal-budget search results and counters.

### Native comparison on ten structured teachers

The [CLI driver](../examples/learn-general/adaptive.py) with `--opaque`
uses different parameters for the same five families at 32 and 64 bits.
Each teacher begins with 128 records and a contract constraining the
origin. After fitting, the driver compiles every distinct published
source through C and compares the teacher and preview against a Python
reference. All three rankings with opaque probes produced identical
source per task and matched **58,946/58,946** native checks each.

| Configuration | Published | Exact panels | Sum of CLI medians |
| --- | ---: | ---: | ---: |
| Previous adaptive | 6/10 | 0/10 | 0.93 s |
| Previous adaptive + auto | 8/10 | 0/10 | 3.59 s |
| Size | 6/10 | 0/10 | 0.83 s |
| Learned | 6/10 | 0/10 | 0.90 s |
| Adaptive | 6/10 | 0/10 | 0.79 s |
| Adaptive + boundary | 8/10 | 0/10 | 0.98 s |
| Size + auto | 8/10 | 0/10 | 4.69 s |
| Learned + auto | 8/10 | 0/10 | 4.38 s |
| Adaptive + auto | 8/10 | 0/10 | 3.90 s |
| Size + opaque | 10/10 | **10/10** | 1.20 s |
| Learned + opaque | 10/10 | **10/10** | 1.33 s |
| Adaptive + opaque | 10/10 | **10/10** | 1.26 s |
| Discovery | 2/10 | 0/10 | 0.48 s |
| Response memory | 6/10 | 0/10 | 11.60 s |
| Numeric representation | 6/10 | 0/10 | 4.37 s |
| Bit tree | 2/10 | 0/10 | 137.83 s |

Each opaque configuration used 49,595 additional calls including
interventions. Adaptive with auto used 393,874 calls on the eight
published cases alone. Both interior bands failed validation with auto,
so their diagnostics omit query and discovery counts. The previous
compiler and current one agreed on outputs and available counters for
ordinary adaptive ranking with probes off and with auto. Memory and
representation each failed validation on four tasks. Discovery also
failed validation on four and rejected four. Bit trees failed validation
on four, rejected two and left proof obligations open on two. Every
published program from these four learners disagreed with its panel.

The original 400 commands included three rotated trials per induction configuration
and one run each for the four other learners, which have their own limits.
Times include rejection and proof failures and exclude the native checks.
Six teachers ran in parallel on a heavily loaded Apple M2 Ultra. Use
these timings as a local comparison. The separate Rust search regression
matched all 126 previous results and counters. The 137 byte-pair CLI
runs also matched their previous outcomes. A further 22 adaptive fits
with opaque probes reproduced the automatic mode's generated sources
and matched all 65,536 byte pairs on every task.

A follow-up with `--opaque --trials 1 --probe-trials 1` ran the original
100 induction fits and ten feedback fits. All shared outcomes and counters
matched the previous build. Feedback produced identical source to adaptive
opaque probing on all ten teachers, passing the same 58,946 checks. It
used 16,775 additional calls against 49,595 for adaptive opaque. Four
isolated pairs were discovered during the comparison pass. The other
six teachers still relied on label probes.

## End-to-end comparison

The [CLI benchmark](../examples/learn-general/adaptive.py) extends the
original 16 byte-pair teachers with guarded quotient XOR remainder and
five teachers chosen to expose sampling failures. Each fit starts with
128 generated records and allows at most 65,536 further training queries
and 16,777,216 units of enumeration work. Increasing coverage costs
additional teacher calls even when enumeration work is unchanged.

The synthetic contract constrains only the origin. All publications must
pass proof replay with zero assumptions and the original validation
panels. Outside the timer the driver lowers each distinct generated
package to C and builds it with Clang. It compares the teacher against
Python and the preview against the teacher on all 65,536 byte pairs.
A published mismatch counts separately from an unsuccessful search.
Exhaustive mode has already seen every label. Its native score measures
correct emission and execution across the domain.

| Ranking | Counterexamples | Published | Exact on all pairs | Sum of CLI medians |
| --- | --- | ---: | ---: | ---: |
| Size | Off | 17/22 | 14/22 | 8.43 s |
| Learned | Off | 16/22 | 13/22 | 4.11 s |
| Previous adaptive | Off | 19/22 | 16/22 | 5.13 s |
| Adaptive | Off | 20/22 | 17/22 | 1.86 s |
| Size | Auto | 19/22 | 19/22 | 13.04 s |
| Learned | Auto | 18/22 | 18/22 | 7.55 s |
| Previous adaptive | Auto | 21/22 | 21/22 | 9.94 s |
| Adaptive | Auto | 22/22 | **22/22** | 6.12 s |

Each adaptive fit with auto used 65,408 distinct additional records.
With the 128 distinct training records this covers every pair. The
combined mode made 1,438,976 additional calls and used 15,634,234
enumeration units. Previous adaptive with auto used 1,373,570 calls and
62,745,782 units. It could not reach the probe stage on `xor_half`.

| Expression | Previous adaptive work | Adaptive work |
| --- | ---: | ---: |
| `xor_half` | 16,777,214 (exhausted) | 158,277 |
| `weave` | 14,990,006 | 1,418,363 |
| `xor_product` | 15,638,500 | 1,506,022 |
| Guarded quotient XOR remainder | 11,043,569 | 11,168,495 |

On the 13 original tasks solved by all four rankings without probes,
adaptive used 1,367,287 work units, previous adaptive 4,280,703, learned
3,947,521 and size 12,632,962. The small increase for guarded division
illustrates the extra cost when the conditional search finishes first.

The time column sums three-run medians per case, with six teachers
running concurrently and rotated order within a teacher. Of the 631
learning commands, 543 cover the eight variants and a boundary-only
check on the five exception teachers. The remaining 88 run the four
other learners once per teacher. Kamotsu used release optimization level
one with the learner and interpreter at their normal release settings.
A single interpreter worker evaluates the additional calls for a fit.
Each call starts with fresh machine state.

### Other wide-record learners

| Learner | Published | Exact on all pairs |
| --- | ---: | ---: |
| Numeric representation | 7/22 | 4/22 |
| Graph discovery | 4/22 | 2/22 |
| Bit trees | 4/22 | 2/22 |
| Response memory | 4/22 | 1/22 |

These learners have their own query and search limits. The teachers
were chosen to stress expression induction. These numbers describe
end-to-end coverage on the chosen suite. For example, a bit-tree
candidate can fail to publish when native proof search leaves an
obligation open, even if its predictions would have been accurate.
All ten published mismatches among these learners missed one input
pair each on the three isolated interior exceptions.

### Guarded arithmetic and sparse exceptions

For `if y == 0 { 0u8 } else { (x / y) ^ (x % y) }`, size order used
10,928,184 work units. Fixed learned ranking exhausted the full limit,
including its size retry. The adaptive policy kept separate witnesses
for its two trials and selected size order. It used 65,532 units in
learned order and 11,102,963 in size order, for 11,168,495 total.
Generating counterexamples found no further mismatches.

For the isolated exception at (137, 91), all four unprobed policies
published XOR. They returned 210 where the teacher returned 228. Auto
found the mismatch and added a guard only after checking every pair.
The other single-record cases covered an initially constant function,
a previously inactive field and the boundary pair (1, 1). A fifth
teacher returned zero at `x == 1` and XOR otherwise. This produced
255 mismatches and triggered a new search on the combined records.
The refit used the same overall work limit. No sparse correction was
needed.

On those five teachers, boundary probes used 765 additional queries
per fit, compared with 65,408 for exhaustive checking. The boundary
probes found (1, 1) and five mismatches on the fifth teacher. Both
refits matched the entire domain. They missed all three isolated
interior exceptions.

### Interpreting coverage

`model.counterexamples.checked` counts distinct teacher records including
training and intervention rows. `queries` in this object counts only
the additional probe calls. `model.additional_queries` includes both
interventions and probe calls. Reused labels incur no new calls. The
enumeration work limit excludes teacher evaluation, rechecking cached
answers, constructing equality, interval and shift guards, compilation and
verification. The CLI times include all those steps through publication
or failure. They exclude the independent native grid test.

The independent validation streams are never used to rank or fit an
expression. After exhaustive checking, every possible input is already
known. The contract still determines what the compiler must prove and
only a checked program can be published. No proof rules changed.

### Release checks

The benchmark compiler (build fingerprint prefix `afde3bc1`) independently
verified `xor_half`, guarded division, five exceptional byte-pair teachers,
the isolated XOR exception with a stronger contract at three widths
and the photometry library. The stronger contract required 228 at
(137, 91) for u8, u32 and u64. Each replayed 12 obligations. For u32
and u64 the report recorded a grid side of 253 with 128 training rows
and partial coverage. The generated programs matched the teacher on
every pair from 0 through 255. The `xor_half` program replayed 14
obligations and photometry replayed 108. All eleven local rehearsals
used the native profile, no specification approvals and zero assumptions.
Locked rebuilds reproduced the artifacts, Ofuda and lock files byte
for byte.

For the eight full-width exceptions, the guided compiler (fingerprint
prefix `70d5f90c`) passed 16 additional local release checks. The first
eight used the benchmark contracts, which constrain only the origin.
The next eight added a postcondition requiring the correct return at
the exceptional input on both the teacher and the preview. These two
groups replayed 10 and 12 obligations per package respectively with
zero assumptions. Each package passed independent verification and
reproduced its artifact, Ofuda and lock in a locked rebuild. These are
unreviewed local checks. The stronger postcondition establishes that
single case, without establishing whole-domain equivalence.

The opaque compiler (fingerprint prefix `8f695dbe`) completed 20 local
unreviewed release checks on the ten structured teachers. Each was
fitted with the origin contract and again with an extra postcondition
for one affected pair on both the teacher and the preview. Both fits
produced identical function bodies. Each origin-only package replayed
10 obligations, or 12 for a shift. Adding the two postconditions raised
the counts to 12 and 14. Every run had zero assumptions, passed
independent verification and reproduced the artifact, Ofuda and lock
byte for byte. These contracts establish only the specified behavior.

The follow-up compiler (fingerprint prefix `8c1c7841`) passed 32
independent release and locked rebuild checks on the eight small and
eight full-width singleton teachers. Each case was fitted with the
origin contract and again with the exceptional pair required on both
the teacher and preview. The runs replayed 10 and 12 obligations
respectively, with zero assumptions. The compiled functions were
identical across the two contracts. Each matched 5,133 native checks
including the eight neighbors and the reversed pair. The small cases
produced the same functions with the higher limit alone. The full-width
cases needed only the relevant ID list at the default limit. These are
unreviewed local rehearsals. Each locked rebuild reproduced its artifact,
Ofuda and lock byte for byte.

The comparison-feedback compiler (fingerprint prefix `bf5d612f`) repeated
the 32 local release checks with the default query limit and no vocabulary.
All 16 teachers passed 5,133 native comparisons each under both contracts.
The origin-only and strengthened versions generated identical function
bodies for each teacher. The two groups replayed 10 and 12 obligations
respectively, with zero assumptions. Independent verification succeeded
and locked rebuilds reproduced the artifacts, Ofuda and locks byte for
byte. Only the strengthened contracts require the exceptional answer.

The comparison observer is opt-in in the reference interpreter. With
the ordinary proof path, all 317 obligations in the seven acceptance
fixtures and all 2,804 in the pinned Norito library matched build
`8c1c7841` by ID, goal digest and replay result. Only the reports’
base digests changed. These checks cover the listed programs.

Build `49d20d88` passed 64 local unreviewed release checks on the 32
multiple-exception teachers. Each feedback fit used the origin contract
first and then a contract requiring every exceptional answer on both the
teacher and preview. The generated functions were identical across
contracts. Origin-only packages replayed 10 obligations each. The stronger
contracts replayed 16 obligations for three points and 18 for four.
All had zero assumptions, passed independent verification and reproduced
the artifact, Ofuda and lock byte for byte in a locked rebuild.

## Reproduce

Run the induction studies from the repository root with a
[bootstrapped seed](../toolchain/README.md#start-without-rust).

```sh
sh toolchain/learn/induction/check.sh target/toolchain/makoto-seed > search.csv
sh toolchain/learn/induction/labels-check.sh target/toolchain/makoto-seed > labels.csv
sh toolchain/learn/induction/multiple-check.sh target/toolchain/makoto-seed
```

The last check includes five representative sweeps. Append `--archive`
after the seed path to run all 80 sweeps in four processes. The full
check compares both rows of each of 123 focused replays with their
parent panels. It excludes these replays when checking the
[combined results](#query-costs-across-70528-panels). See the
[expected counts and CSV checksums](../toolchain/learn/induction/archive.txt).

To exercise the [package command](../toolchain/learn/training/induction-check.sh)
with an installed Makoto build, set `bin` to the directory containing
`kamotsu` and `makotoc`. The check includes accepted fits, invalid probe
options and inputs outside the training set.

```sh
sh toolchain/learn/training/induction-check.sh target/toolchain/makoto-seed "$bin/kamotsu"
```

For individual reports, choose an unused output path for the executable.

```sh
sh toolchain/learn/hidden-build.sh target/toolchain/makoto-seed counterexamples target/multiple-study
target/multiple-study > wide.csv
target/multiple-study --bit > wide-bit.csv
target/multiple-study --multiple > multiple.csv
target/multiple-study --multiple --bit > multiple-bit.csv
target/multiple-study --fresh > fresh.csv
target/multiple-study --parity-case > parity-case.csv
```

The CLI comparison uses Python 3 and Clang. Its report includes raw timings, diagnostics, search
counters, coverage, proof counts and native comparisons. Omit
`--controls` for the induction-only comparison. Use `--jobs 1` for serial
timings. To include the two previous adaptive rows add
`--previous /path/to/previous/kamotsu`. The comparison used the
earlier compiler with fingerprint prefix `098962f2` for the byte-pair
suite, `afde3bc1` for the eight full-width exceptions and `70d5f90c` for
the ten opaque teachers. Use `8f695dbe` as the previous compiler for the
earlier `--wide` run with vocabulary controls. The comparison with
feedback uses `8c1c7841` as the previous compiler. The previous Rust search
rows use the learner from `098962f2` on the expanded inputs. The wide
driver runs ten configurations including comparison feedback, the larger
budget and vocabulary controls. For the 960-command `--multiple`
comparison, add `--previous /path/to/bf5d612f/kamotsu` to the command
below. It repeats opaque, guided and feedback search with the previous
compiler. The historical comparison ran the original `--multiple` driver
with each version of the learner.

Use `--bit` for parity on the wide panels and `--multiple --bit` for
parity and three alternative signals on the multiple-exception panels. With
`adaptive.py`, add `--bit` to `--multiple`, `--wide` or `--opaque`.
The `--multiple --bit` report includes `hard_summary` for the 24
teachers outside the near-maximum family. To include discovery,
memory, representation and bit trees in a separate one-trial run,
add `--controls` and set both trial counts to one.

The Makoto `--fresh` run compares parity and full orderings on the 512
additional teachers. `--parity-case` selects the original miss after
generating the same sequence of hidden coordinates. For the CLI
comparison, add `--previous /path/to/434bd3ac/kamotsu` to reproduce the
old parity failure. The driver checks that the old preview misses all
four special cases.

Use the Makoto driver's `--paired` for the 64 cancellation stress tests and `--held` for
the 1,024 further teachers. Both compare one bit against full orderings.
`--cancellations` selects the 14 misses from build `ec014a29` and runs
the other controls too. The CLI driver independently generates those
teachers. Give it `--previous /path/to/ec014a29/kamotsu` to check the
previous failure counts as well as the new results.

The Makoto driver's `--stress` and `--stress-held` options replay the
next 128 paired and 1,024 mixed teachers. Both drivers accept
`--close-pairs` to select the two 64-bit misses from `--stress` and
`--two` for the 64 two-exception controls. For these last two CLI runs,
add `--previous /path/to/40e3dc12/kamotsu` to repeat the previous
parity fits. The driver checks that the earlier build misses two
exceptions on each selected stress case and passes the 64 controls.

Use `--tight-stress` and `--tight-held` for the next 128 paired and
1,024 mixed teachers. Both drivers accept `--tight` for the two misses
from `--tight-stress` and `--random-two` for two independently placed
exceptions per teacher. To repeat the comparison with `84bde429`,
add `--previous /path/to/84bde429/kamotsu` to the CLI commands for
`--tight`, `--two` and `--random-two`.

Use `--extra` and `--blind` to replay the streams starting at seeds
12001 and 15001 respectively. Each includes 256 two-exception teachers,
128 paired teachers and 1,024 teachers across four families. Both
drivers accept `--three` for the three misses in `1ceebfc9`. To compare
with that build, add `--previous /path/to/1ceebfc9/kamotsu` to the
CLI commands for `--three`, `--wide --bit` and `--opaque --bit`.

Use `--follow` and `--holdout` for the two later sets, starting at
18001 and 21001. Both drivers accept `--new-three` for their three
misses. Compare with the previous parity implementation by passing
`--previous /path/to/0a28d13c/kamotsu` to the CLI.
`--extended` and `--unseen` repeat the layouts with fresh streams
starting at 24001 and 27001 respectively.

Use `--holdout-three` in either driver to replay the misses from
`--unseen`. Add `--previous /path/to/02decfe1/kamotsu` to the CLI
command to compare the old search. The Makoto driver takes
`--validation` for the two development sets starting at 30001 and
33001. Use `--reserve` for 1,408 teachers starting at 36001.

Use `--shared-case` in either driver to replay the shared guard at
seed 38125. Add `--previous /path/to/42800e84/kamotsu` to the CLI
command to include the earlier parity search. The Makoto driver takes
`--guard-holdout` for the development set starting at 39001 and
`--guard-test` for the independent set starting at 42001. Both have
1,408 teachers.

Use `--guard-three` in either driver for the three 32-bit misses
from those two sets. Pass `--previous /path/to/e834f261/kamotsu`
to the CLI to include the previous parity search. The Makoto
driver takes `--trio-holdout` for 1,408 teachers starting at 45001.

Use `--trio-six` in either driver to replay the six misses from
`--trio-holdout`. Pass `--previous /path/to/574f1db6/kamotsu` to
compare the previous CLI. The Makoto driver takes `--six-holdout`
for the 1,408 new teachers starting at 48001. Use the same driver
and dependencies with each version of the learner.

Use `--six-three` in either driver to replay the three misses from
`--six-holdout`. Pass `--previous /path/to/db2ac048/kamotsu` to
the CLI for the previous parity search. The Makoto driver also takes
`--next-holdout` and `--next-validation` for sets of 1,408 teachers
starting at 51001 and 54001 respectively.

Use `--next-seven` in either driver for the seven misses from those
two sets. Pass `--previous /path/to/f899bc6d/kamotsu` to the CLI
for the previous search. The Makoto driver accepts `--seven-holdout`
and `--seven-validation` for two new sets of 1,408 teachers starting
at 57001 and 60001. The six stream seeds for each set are the first
64 bits of SHA-256 of the UTF-8 string `Makoto Learn holdout BASE LAYOUT`
with base 57000 or 60000 and layout `two`, `paired`, `wide`, `shared`,
`mixed` or `tail`. Neither driver passes these seeds to the learner.

Use `--seven-eight` in either driver for the eight misses from
`--seven-holdout` and `--seven-validation`. Pass
`--previous /path/to/76e4b7ee/kamotsu` to the CLI for the previous
search. The Makoto driver accepts `--eight-holdout` and
`--eight-validation` for two separate sets of 1,408 teachers.
They use the same stream recipe with bases 63000 and 66000.

Use `--eight-one` in either driver to replay the 32-bit shared guard
at seed 65042. Pass `--previous /path/to/b66fd234/kamotsu` to the CLI
for the previous search. The Makoto driver accepts `--nine-holdout`
and `--nine-validation` for two more sets of 1,408 teachers using
the same stream recipe with bases 69000 and 72000.

Use `--nine-six` in either driver to replay the six misses from those
two sets. Pass `--previous /path/to/aa546156/kamotsu` to the CLI for
the previous search. The Makoto driver accepts `--ten-holdout` and
`--ten-validation` for two more sets of 1,408 teachers using the
same stream recipe with bases 75000 and 78000.

Use `--ten-eight` in either driver to replay the eight misses from
those two sets. Pass `--previous /path/to/b69e8a33/kamotsu` to the CLI
for the previous search. The Makoto driver accepts `--eleven-holdout`
and `--eleven-validation` for two more sets of 1,408 teachers using
the same stream recipe with bases 81000 and 84000.

Use `--eleven-five` for the five misses on the first of those sets.
Use `--twelve-five` for five more from `--twelve-holdout`. Both
drivers accept these flags. Pass `--previous /path/to/b84408d7/kamotsu`
to the CLI to replay the earlier sweep on both groups. The Makoto
driver uses the same recipe for `--twelve-holdout` and
`--twelve-validation` (87000 and 90000) and for `--thirteen-holdout`
and `--thirteen-validation` (93000 and 96000). Each set has 1,408
teachers. The final two sets were held back during development.

Both drivers accept `--thirteen-three` to replay the three misses from
those last two sets. For a matched CLI comparison add
`--previous /path/to/e7979053/kamotsu`. The Makoto driver also accepts
`--fourteen-holdout` and `--fourteen-validation`. They use the same
stream recipe with bases 99000 and 102000 and 1,408 teachers each.

Replay the five misses with `--fourteen-five` in either driver.
For a matched CLI comparison, add `--previous /path/to/dab38c77/kamotsu`.
The Makoto driver uses bases 105000 and 108000 for `--fifteen-holdout`
and `--fifteen-validation`, each with 1,408 teachers.

Both drivers accept `--fifteen-two` for the two misses on those
sets. For a matched CLI comparison add `--previous /path/to/e2031a00/kamotsu`.
In the Makoto driver `--sixteen-holdout` and `--sixteen-validation`
use bases 111000 and 114000, respectively. Each contains 1,408
teachers from the same six-stream recipe.

Use `--sixteen-five` in either driver for the five misses on those
sets. Pass `--previous /path/to/583ac54c/kamotsu` to the CLI to
compare the previous sweep. The Makoto driver also accepts
`--seventeen-holdout` and `--seventeen-validation`. They use the same
stream recipe with bases 117000 and 120000, each with 1,408 teachers.

Use `--seventeen-five` in either driver for the five misses on those
sets. Pass `--previous /path/to/ecfebf23/kamotsu` to the CLI to compare
the previous sweep. The Makoto driver accepts `--eighteen-holdout` and
`--eighteen-validation` for two more sets of 1,408 teachers each.
They use bases 123000 and 126000 and the same six layouts.

Use `--eighteen-eleven` in either driver for the eleven misses on
those sets. Add `--previous /path/to/8081edca/kamotsu` to compare
the two CLI versions. The Makoto driver accepts `--nineteen-holdout`
and `--nineteen-validation` for two further sets of 1,408 teachers
using bases 129000 and 132000 and the same six layouts.

Use `--nineteen-three` in either driver for the three misses on
those sets. Add `--previous /path/to/14fb2769/kamotsu` to compare
the two CLI versions. The Makoto driver accepts `--twenty-holdout`
and `--twenty-validation` for two further sets of 1,408 teachers
using bases 135000 and 138000 and the same six layouts.

Use `--twenty-three` in either driver for the three misses on
those sets. Add `--previous /path/to/40f83d47/kamotsu` to compare
the two CLI versions. The Makoto driver accepts `--twenty-one-holdout`
and `--twenty-one-validation` for two further sets of 1,408 teachers
using bases 141000 and 144000 and the same six layouts.

Use `--twenty-one-six` in either driver for the six misses on
those sets. Add `--previous /path/to/a4e4f17a/kamotsu` for the
CLI comparison. The Makoto driver accepts `--twenty-two-holdout`
and `--twenty-two-validation` for two further sets of 1,408
teachers using bases 147000 and 150000 and the same six layouts.

Generate all 80 CSV files with the Makoto executable built above.

```sh
for suite in paired held cancellations stress stress-held close-pairs two \
             tight tight-stress tight-held random-two extra blind three follow \
             holdout new-three extended unseen holdout-three validation reserve \
             shared-case guard-holdout guard-test guard-three trio-holdout \
             trio-six six-holdout six-three next-holdout next-validation \
             next-seven seven-holdout seven-validation seven-eight \
             eight-holdout eight-validation eight-one nine-holdout nine-validation \
             nine-six ten-holdout ten-validation ten-eight \
             eleven-holdout eleven-validation eleven-five \
             twelve-holdout twelve-validation twelve-five \
             thirteen-holdout thirteen-validation thirteen-three \
             fourteen-holdout fourteen-validation fourteen-five \
             fifteen-holdout fifteen-validation fifteen-two \
             sixteen-holdout sixteen-validation sixteen-five \
             seventeen-holdout seventeen-validation seventeen-five \
             eighteen-holdout eighteen-validation eighteen-eleven \
             nineteen-holdout nineteen-validation nineteen-three \
             twenty-holdout twenty-validation twenty-three \
             twenty-one-holdout twenty-one-validation twenty-one-six \
             twenty-two-holdout twenty-two-validation
do
  target/multiple-study "--$suite" > "$suite.csv"
done
```

For the separate CLI comparison, set `bin` to the directory containing
`kamotsu` and `makotoc` from the build under study. Kamotsu must support
`learn --induce --ranking adaptive` and the counterexample modes below.

```sh
for suite in eleven-five twelve-five thirteen-three fourteen-five fifteen-two sixteen-five seventeen-five eighteen-eleven nineteen-three twenty-three twenty-one-six
do
  python3 -B examples/learn-general/adaptive.py "--$suite" --controls \
    --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
    --trials 3 --probe-trials 3 --jobs 5 --timeout 720 --report "$suite.json"
done
python3 -B examples/learn-general/adaptive.py --ten-eight --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 5 --timeout 720 --report ten-eight.json
python3 -B examples/learn-general/adaptive.py --nine-six --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 4 --timeout 480 --report nine-six.json
python3 -B examples/learn-general/adaptive.py --eight-one --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 1 --timeout 480 --report eight-one.json
python3 -B examples/learn-general/adaptive.py --seven-eight --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 5 --timeout 480 --report seven-eight.json
python3 -B examples/learn-general/adaptive.py --next-seven --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 5 --timeout 480 --report next-seven.json
python3 -B examples/learn-general/adaptive.py --six-three --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 3 --timeout 480 --report six-three.json
python3 -B examples/learn-general/adaptive.py --trio-six --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 6 --timeout 480 --report trio-six.json
python3 -B examples/learn-general/adaptive.py --guard-three --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 3 --timeout 480 --report guard-three.json
python3 -B examples/learn-general/adaptive.py --shared-case --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 1 --timeout 480 --report shared-case.json
python3 -B examples/learn-general/adaptive.py --holdout-three --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 3 --timeout 480 --report holdout-three.json
python3 -B examples/learn-general/adaptive.py --new-three --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 3 --timeout 480 --report new-three.json
python3 -B examples/learn-general/adaptive.py --three --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 5 --probe-trials 5 --jobs 3 --timeout 480 --report three.json
python3 -B examples/learn-general/adaptive.py --wide --bit \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 4 --timeout 480 --report cli.json
python3 -B examples/learn-general/adaptive.py --opaque --bit \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 4 --timeout 480 --report structured.json
python3 -B examples/learn-general/adaptive.py --tight --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 5 --probe-trials 5 --jobs 2 --timeout 480 --report tight.json
python3 -B examples/learn-general/adaptive.py --random-two \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 1 --probe-trials 1 --jobs 7 --timeout 480 --report random-two.json
python3 -B examples/learn-general/adaptive.py --close-pairs --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 5 --probe-trials 5 --jobs 2 --timeout 480 --report close-pairs.json
python3 -B examples/learn-general/adaptive.py --two --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 8 --timeout 480 --report two.json
python3 -B examples/learn-general/adaptive.py --cancellations --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 6 --timeout 480 --report cancel.json
python3 -B examples/learn-general/adaptive.py --parity-case --controls \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 5 --probe-trials 5 --jobs 1 --timeout 480 --report parity.json
python3 -B examples/learn-general/adaptive.py \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 6 --timeout 180 --controls --report adaptive.json
python3 -B examples/learn-general/adaptive.py --wide \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 6 --timeout 240 --controls --report wide.json
python3 -B examples/learn-general/adaptive.py --multiple \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 6 --timeout 240 --report multiple.json
python3 -B examples/learn-general/adaptive.py --multiple --bit \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 6 --timeout 480 --report multiple-bit.json
python3 -B examples/learn-general/adaptive.py --opaque \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --probe-trials 3 --jobs 6 --timeout 240 --controls --report opaque.json
```

For a complete specification on real package code, learn the photometry
absolute difference function and run a local unreviewed verification
rehearsal. Use the same executable for the entire sequence.

```sh
out="$(mktemp -d)"
pkg="$out/photometry"
"$bin/kamotsu" --package examples/learn-general learn \
  --item contrast::distance --as contrast::preview --samples 128 --max-error 0 \
  --induce --ranking adaptive --counterexamples auto --out "$pkg"
"$bin/kamotsu" --package "$pkg" build --release --unreviewed
artifact="$pkg/target/release/photometry"
"$bin/kamotsu" --package "$pkg" verify "$artifact.ofuda" "$artifact" --unreviewed
"$bin/kamotsu" --package "$pkg" build --release --locked --unreviewed
```
