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
and **40.5%** on 256 with independent guards. Full ordering feedback
took fewer teacher calls.

## Search at equal budgets

The [Rust driver](../crates/makoto-learn/examples/induction_ranking.rs)
includes the [original twelve tasks](learn-ranking.md#equal-budget-search),
three guarded byte functions, five 32-bit or 64-bit compositions and
`xor_half`. It uses identical 64-row observations with counterexample
generation off. Each policy makes the same 98 intervention calls across
the suite. Every successful fit agrees with the entire unseen test grid.
The driver checks deterministic counters across three rotated runs.
The previous adaptive implementation used the same driver and budgets.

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
[search](../crates/makoto-learn/src/induction/search.rs) can use the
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

The [wide stress test](../crates/makoto-learn/examples/counterexamples.rs)
hides effects from 64 training rows. It holds adaptive ranking fixed
and runs each teacher on two widths (32 and 64) and four seeds. Every
mode gets its training and probe labels from the Makoto interpreter.
The driver independently checks those labels and every panel answer
against Rust. Only guided mode can inspect the teacher's checked Core.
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

The [probe generator](../crates/makoto-learn/src/induction/probes.rs)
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

With `--counterexamples guided`, the
[collector](../crates/makoto-learn/src/induction/comparisons.rs) extracts
the two comparison values from the checked function. The probe generator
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

The [Rust benchmark](../crates/makoto-learn/examples/counterexamples.rs)
runs ten configurations on the same 96 tasks. It retains the original 56
and adds five families at two widths and four seeds, with independent
random streams. The learner sees 64 training rows and a callback.
Only the guided comparison receives checked Core. The list experiments
supply an unlabelled vocabulary. Feedback gets runtime comparison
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
the [comparison pass](../crates/makoto-learn/src/induction/feedback.rs)
finds no disagreement.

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

The `--multiple` suite compares builds `bf5d612f` and `49d20d88` on 32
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

The [paired-teacher audit](../crates/makoto-learn/examples/counterexamples/labels.rs)
holds every exceptional input fixed and permutes which output bits flip
there. It preserves the boundary answer in the mixed family. Each side
gets its own fresh fit with the same 64 training inputs, an empty
vocabulary and a scalar callback. The audit compares the full ordered
sequence of inputs and answers, search counters and emitted expressions.
It separately spends any unused calls on distinct blind probes, without
changing the expression. Scoring uses the original panel after both runs.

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

### One bit of comparison feedback

Run `--induce --ranking adaptive --counterexamples bit` to ask for just
one boolean alongside selected labels. The teacher counts how often the
left operand was less than the right among the first 32 executed
`==` and `!=` tests on machine integers up to 64 bits. It returns true
if that count is odd. An empty trace gives false. The learner chooses
when to request the bit. It receives no operands, guard identifiers,
trace length, candidate values or source code. A teacher must be able
to observe its comparisons.
The CLI computes the trace internally even for ordinary probes. The
bit count measures extra information delivered to the learner.

For a guard like `x == a && y == b`, sweeping `x` across `a` can flip
the bit even when every label so far agrees with the candidate. The
[search](../crates/makoto-learn/src/induction/bit.rs) bisects a change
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

The Rust `--parity-case` comparison uses 64 training rows. All 5,175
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

The [one-bit search](../crates/makoto-learn/src/induction/bit.rs) in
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

The [search](../crates/makoto-learn/src/induction/bit.rs) still receives
only the label and one requested comparison bit. It gets no guard
values, count of exceptions or teacher source. Regular bisection
resolves the changes once a sample distinguishes them. Only wrong
label predictions trigger corrections.

If the first sweep looked flat, the search keeps the midpoint passes
through eighths of each interval, bisects the two outer eighths and
adds cuts at sevenths. The last flat retries share the same budget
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

Run from the repository root with Python 3 and Clang. The Rust drivers
emit CSV. The Python report includes raw timings, diagnostics, search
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
compiler. The Rust comparison uses the same `--multiple` driver with
each version of the learner.

Add `--bit` to the Rust wide driver for the parity mode, or run
`--multiple --bit` for parity and three alternative signals. With
`adaptive.py`, add `--bit` to `--multiple`, `--wide` or `--opaque`.
The `--multiple --bit` report includes `hard_summary` for the 24
teachers outside the near-maximum family. To include discovery,
memory, representation and bit trees in a separate one-trial run,
add `--controls` and set both trial counts to one.

The Rust `--fresh` run compares parity and full orderings on the 512
additional teachers. `--parity-case` selects the original miss after
generating the same sequence of hidden coordinates. For the CLI
comparison, add `--previous /path/to/434bd3ac/kamotsu` to reproduce the
old parity failure. The driver checks that the old preview misses all
four special cases.

Use `--paired` for all 64 cancellation stress tests and `--held` for
the 1,024 further teachers. Both compare one bit against full orderings.
`--cancellations` selects the 14 misses from build `ec014a29` and runs
the other controls too. The CLI driver independently generates those
teachers. Give it `--previous /path/to/ec014a29/kamotsu` to check the
previous failure counts as well as the new results.

The Rust driver's `--stress` and `--stress-held` options replay the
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
`--tight`, `--two` and `--random-two`. For the Rust comparison, run the
same driver with each version of the learner.

```sh
cargo run --release --locked -p makoto-learn --example induction_ranking > search.csv
cargo run --release --locked -p makoto-learn --example counterexamples > wide.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --multiple > multiple.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --audit-labels > labels.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --bit > wide-bit.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --multiple --bit > multiple-bit.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --fresh > fresh.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --parity-case > parity-case.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --paired > paired.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --held > held.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --cancellations > cancellations.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --stress > stress.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --stress-held > stress-held.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --close-pairs > close-pairs.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --two > two.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --tight > tight.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --tight-stress > tight-stress.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --tight-held > tight-held.csv
cargo run --release --locked -p makoto-learn --example counterexamples -- --random-two > random-two.csv
cargo build --release --locked -p kamotsu -p makotoc \
  --config 'profile.release.package.kamotsu.opt-level=1'
bin="${CARGO_TARGET_DIR:-target}/release"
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
