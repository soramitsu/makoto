# Which algorithms should Makoto Learn add next?

**26 December 2026 · Survey of 2024–2026 research**

All four proposals are now implemented. See the benchmarks for
[order-sensitive folds and error-bounded trees](learn-ordered-trees.md),
[boosted integer trees](learn-boosted.md) and [learned expression ranking](learn-ranking.md).
The experiments below explain why these proposals were chosen, starting
from the learner at revision `c6591479`.

| Priority | Proposed addition | First use | Evidence and main risk |
| --- | --- | --- | --- |
| 1 | [Learn a one-pass fold](#learn-a-one-pass-fold) | Count changes, drops and runs in a slice | A small rule set overcame a limit of the original features on binary inputs. Finding the longest run needs more state |
| 2 | [Fit trees to the error budget](#fit-trees-to-the-error-budget) | Approximate tables and calibration bands | Lower estimated cost on some exhaustive tests. A lower cost can come with larger errors |
| 3 | [Boost a few shallow integer trees](#boost-a-few-shallow-integer-trees) | Combine independent corrections on several fields | A new scalar model family. More branches may make proof replay expensive |
| 4 | [Learn which expressions to try first](#learn-which-expressions-to-try-first) | Spend the same induction budget on more promising candidates | Reuses the current expression language. A biased training set can hurt unfamiliar tasks |

This is a focused survey of primary research with local experiments.
Priority reflects new tasks unlocked, reuse of the [existing fitters](learn.md#choose-an-architecture),
the cost of emitting and checking a candidate, and the strength of the evidence.
The proposals are adaptations for Makoto.

## Learn a one-pass fold

The first seven [sequence features](../toolchain/learn/dynamic/layout.mkt)
were the original encoder's entire description of a byte slice. They
record its length, first and last values, minimum, maximum,
nonzero count and sum. For example, `[1,2,3,4]` and `[1,3,2,4]` have identical
features. The second has a drop from 3 to 2. No downstream predictor of these
features can count drops exactly on both. The existing [recursive fold](learn.md#learn-a-recursive-tree-function)
works on trees and the [sequence decoder](learn.md#generate-a-sequence)
generates outputs from graph or tree inputs.

Recent work on counting shows why testing on *longer* inputs matters.
[Chang and Bisk, ICLR 2025](https://proceedings.iclr.cc/paper_files/paper/2025/hash/378226e5df7eded3e401de5c9493143c-Abstract-Conference.html)
compare how architectures generalize counting beyond training lengths.
[AbstractBeam, 2024 preprint](https://arxiv.org/abs/2405.17514) learns
reusable list operations from solved synthesis tasks. For Makoto, start
with a small set of typed updates and learn the choice of update. Only
mine new operations from solved tasks after measuring that baseline.

### A limit on the original features

The 256 binary byte slices of length eight produce only
28 distinct feature vectors. For drops, 18 groups contain conflicting
answers. Even an oracle that knows the most frequent test answer for each
group can get at most **160/256** right, giving every slice equal weight.

The experiment searches 12 rules. Each counts adjacent pairs satisfying one of
six comparisons, starting from zero or the first bit (zero on empty input).
Training uses **all 15 slices of lengths 0–3**. Testing uses only length eight.

| Target | Best possible using the seven summaries | Exact training rules | Correct at length eight |
| --- | ---: | ---: | ---: |
| Rises | 160 | 1 | 256 |
| Drops | 160 | 1 | 256 |
| Changes | 160 | 1 | 256 |
| Runs of ones | 160 | 1 | 256 |
| Longest run of ones | 145 | 0 | No fit |

These tasks deliberately test the operations in the rule set. Longest run
is the negative control. It needs a different rule, for example updating a
current run and a running maximum. This experiment uses a Python model of
the features. It makes no claim about compilation or arbitrary byte strings.

<details>
<summary>Reproduce the slice comparison with Python 3</summary>

```python
from collections import Counter, defaultdict
from itertools import groupby, product
from operator import lt, le, eq, ne, ge, gt

train = [x for n in range(4) for x in product((0, 1), repeat=n)]
test = list(product((0, 1), repeat=8))
rules = list(product((lt, le, eq, ne, ge, gt), (0, 1)))

def predict(rule, x):
    op, seed = rule
    return (x[0] if x and seed else 0) + sum(op(a, b) for a, b in zip(x, x[1:]))

tasks = {
    "rises": lambda x: sum(a < b for a, b in zip(x, x[1:])),
    "drops": lambda x: sum(a > b for a, b in zip(x, x[1:])),
    "changes": lambda x: sum(a != b for a, b in zip(x, x[1:])),
    "runs": lambda x: sum(v and (i == 0 or not x[i-1]) for i, v in enumerate(x)),
    "longest": lambda x: max((len(list(g)) for v, g in groupby(x) if v), default=0),
}
for name, target in tasks.items():
    groups = defaultdict(Counter)
    for x in test:
        key = (len(x), x[0], x[-1], min(x), max(x), sum(v != 0 for v in x), sum(x))
        groups[key][target(x)] += 1
    ceiling = sum(max(c.values()) for c in groups.values())
    fits = [r for r in rules if all(predict(r, x) == target(x) for x in train)]
    correct = [sum(predict(r, x) == target(x) for x in test) for r in fits]
    print(name, len(groups), sum(len(c) > 1 for c in groups.values()), ceiling, len(fits), correct)
```

</details>

### Design considerations

Group rows by existing features. For each output coordinate, half the
range within a group, rounded up, is a lower bound on the worst error
of any integer predictor of those features. When this exceeds the budget,
report the two inputs with the smallest and largest answers.
Try separating the pair with adjacent comparisons, threshold crossings or
run lengths. Retain the original rows to check the complete candidate.

Generate only the selected updates in the existing traversal. Start with a
previous value and a counter bounded by the processed length. Test empty,
singleton, constant, alternating, reversed and long slices, unseen byte
values and the existing oversized-input fallback. Compare with
[the slice examples](../examples/learn-shapes/README.md) on matched inputs
and run contract replay on the emitted loop. Count fallback calls separately.

The longest-run failure above applies to the 12-rule experiment.
Today `auto` offers [nine ordered summaries](../toolchain/learn/general/ordered.mkt),
including the lengths of the longest nonzero and equal runs.
[`--architecture fold`](learn.md#learn-an-order-sensitive-fold) restricts
the prediction to an integer affine expression. The
[emitter](../toolchain/learn/dynamic/columns.mkt) generates only the
selected updates. The [`drops` package check](../toolchain/learn/training/shapes-check.sh)
tests two permutations and alternating slices of lengths 4,096 and 4,098.

## Fit trees to the error budget

The [greedy scalar tree](../toolchain/learn/general/tree.mkt) chooses each split
using squared error and predicts the midpoint of each leaf's label range.
[Selection](../toolchain/learn/general/general_search.mkt) enforces the maximum
absolute error on every supplied row. Those criteria can disagree.

For inputs 0 through 5 with labels `[0,0,0,2,3,5]` and an allowance of 1,
the greedy split after 2 predicts 0 and 3. Its worst error is 2.
Splitting after 3 and predicting 1 and 4 meets the budget with one test.
The shallowest passing tree the greedy fitter found needs two tests in
the worst case.

[Van den Bos et al., ICML 2024](https://proceedings.mlr.press/v235/van-den-bos24a.html)
specialize dynamic programming for shallow regression trees.
[SPLIT, ICML 2025](https://proceedings.mlr.press/v267/babbar25a.html)
spends more search near the root and uses greedy choices near the leaves.
[CLARITree, ICML 2026](https://proceedings.mlr.press/v306/wang26fu.html)
extends lookahead to linear leaves. The following specialization comes
from Makoto's integer error budget. It needs no general solver.

1. For one coordinate, sort by input and keep ties together. A constant
   can cover a block within allowance `E` if and only if
   `max(label) - min(label) <= 2E`. Use widened arithmetic. If a group
   of tied inputs alone violates the condition, this coordinate cannot work.
2. Take the longest feasible prefix, then repeat. This minimizes the
   number of intervals on the observations. Extending any shorter first
   interval to that boundary only deletes or shortens later intervals.
3. Use midpoint predictions and balance the splits by interval count.
   Four intervals fit in depth two. Keep the ordinary candidates too.
   The [exact-integer path](../toolchain/learn/exact/segments.mkt)
   already tries long intervals with polynomial formulas. The
   [bounded scalar fitter](../toolchain/learn/general/bounded.mkt) uses
   constant leaves. The command tries it with `--architecture tree`,
   `error-tree` and `auto`.

### Comparison with the greedy fitter

The [Makoto survey](../toolchain/learn/trees/survey.mkt) compares
[greedy trees](../toolchain/learn/trees/greedy.mkt) with
[error-bounded trees](../toolchain/learn/trees/bounded.mkt) for byte outputs.
The tree columns count feasible trees after identical subtrees collapse.
The pruning control keeps the first two levels of each feasible
tree and asks if a constant can replace each deeper subtree within budget.
The updated experiment measures the actual error-bounded trial and checks
its depth against an independent partition search or a known construction.

| Family | Tables | Error-tree ≤2 | Greedy tree ≤2 | After pruning ≤2 | Greedy tree at any depth | Original auto |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Four bands on a byte, E=0 | 455 | 455 | 449 | 449 | 455 | 455 |
| Eight inputs with labels 0–3, E=1 | 65,536 | 62,464 | 51,298 | 51,298 | 65,536 | 65,536 |
| XOR of two of nine bits, E=0 | 36 | 36 | 35 | 35 | 35 | 36 |

The first row varies the three [exposure](../examples/learn-general/src/exposure.mkt)
cuts over positive multiples of 16 below 256. The second enumerates all
4⁸ labelings of inputs 0 through 7. The last uses all 512 input vectors
for each pair of columns. With the two relevant columns last, seven
distractors consume the depth budget. A ReLU candidate already solves it.
This argues for trying the inexpensive one-coordinate change first.

**Pruning closed none of the 11,166 missed shallow fits** in the middle
row. Across all 65,536 tables, the segmented candidate beat the leading
automatic candidate on [static cost](../toolchain/learn/trees/cost.mkt)
14,676 times. Only **3,465** of those wins also kept both maximum and total
absolute error at or below the baseline. The corresponding counts were 6
and 6 for bands, 0 and 0 for XOR. All candidates compared met the requested
budget on the supplied rows.

From the repository root, use a [bootstrapped seed](../toolchain/README.md#start-without-rust).
The check prints the full CSV after comparing it against the published results.

```sh
sh toolchain/learn/trees/check.sh target/toolchain/makoto-seed
```

The [automatic baseline](../toolchain/learn/trees/ranking.mkt) ranks
constant, affine, greedy tree and rectified network fits by cost, then
held-out total error, maximum error and total error. A tie on all four
leaves the reported counters unchanged. The baseline excludes both
error-bounded and boosted trials.
The cost estimates the longest path. See the [CLI comparison](learn-ordered-trees.md#trees)
for independent builds, source sizes, checked contracts and paired native
timings. Reaching a search cap leaves feasibility unknown.

## Boost a few shallow integer trees

Suppose six sensors each take values 0–3. Count how many read at least 2.
Six one-split trees can sum their answers. On the full grid a single
axis-aligned tree with constant leaves needs at least 64 leaves. Each leaf
must settle all six comparisons, since changing any unresolved one can
change the count. Both representations can take six tests per prediction.
The potential saving here is code size.

[LOP, ICML 2025](https://proceedings.mlr.press/v267/devos25a.html) prunes
levels or whole trees while refitting their leaf predictions.
[PINE, ICML 2026](https://proceedings.mlr.press/v306/yajima26a.html)
studies equivalence inside a calibrated region. Any full-domain claim in
Makoto still needs the ordinary proof.

The [boosted fitter](../toolchain/learn/general/boosted.mkt) fits two,
four or eight depth-one or depth-two trees to signed residuals. It refits
integer leaf values and checks every partial sum before the final clamp.
Use [`--architecture boosted`](learn.md#combine-shallow-integer-trees)
to request this family. The [study check](../toolchain/learn/boosted/check.sh)
compares its results with the saved table and runs the module tests.
The [comparison](learn-boosted.md) measures held-out sensor combinations,
source size and native performance against the earlier families. It also
tests the [native residual rules](../crates/makoto-learn/native/residual/README.md)
on matching unsigned inputs.

## Learn which expressions to try first

The [`--induce` command](../toolchain/learn/wide_command/lwide_program.mkt)
defaults to size order. The [search](../toolchain/learn/induction/search.mkt)
enumerates by syntax size and retains one representative per typed
behavior on current witnesses. [EcoSearch, AAAI 2025 and expanded 2026
manuscript](https://arxiv.org/abs/2412.17330) schedules bottom-up search
by costs known before generating each expression.

[`--induce --ranking learned`](learn.md#induce-an-expression-from-whole-values)
converts [smoothed operator counts](../toolchain/learn/induction/costs.mkt)
from separate solved tasks into positive integer costs by input and
result type. The
[scheduler](../toolchain/learn/induction/schedule.mkt) reserves a quarter
of the remaining work budget for size ordering, rounding up. If the
learned order runs out of work or space, the fallback keeps the same
distinguishing inputs. The learner retains the
distinction between a value and a fault, conditional shortcuts,
counterexample rounds and proof replay.

The [equal-budget comparison](learn-ranking.md) found that learned ranking
reduced work on eight of twelve compositions. Size ordering cost less on
all four guarded expressions, including the cases with untaken failing arms.
The [adaptive follow-up](learn-adaptive.md) compares short trials of
both orders. Inverse lookups recover sums of two compound expressions
such as `xor_half`. Related inputs and small-value grids expose more
exceptions on wide records, at a higher cost in teacher calls.
When the checked teacher is available, `--counterexamples guided`
can use its comparison values to test rare branches directly. The
wide-input benchmark reports this separately from black-box sampling.
For a callback alone, [opaque probes](learn-adaptive.md#black-box-probes-for-opaque-teachers)
trade some small-pair coverage for shifts, sampling across the word
range and bisection around disagreements.
When the teacher can also expose [comparison orderings](learn-adaptive.md#runtime-comparison-feedback),
`--counterexamples feedback` uses bisection to find equality guards
even before a label differs. This can reveal hidden constants.
With `--counterexamples bit`, the teacher reduces those orderings to
[one parity bit on selected queries](learn-adaptive.md#one-bit-of-comparison-feedback).
Both modes recovered all 24 multiple-exception cases missed by label-only
search. Two changes between probes can cancel in the parity bit.
The paper's enumeration guarantee does not cover Makoto's evaluation and
verification time.

The [ranking study](../toolchain/learn/induction/check.sh) checks the
deterministic columns against the recorded rows. The
[package checks](../toolchain/learn/training/families-check.sh) compare
size and learned ranking on a single field read. Separate
[counterexample checks](../toolchain/learn/training/induction-check.sh)
exercise the query limits, repairs and published functions.

## Other promising experiments

The next choice depends on the workload.

| Workload | Research direction | Makoto experiment and deciding measurement |
| --- | --- | --- |
| Byte streams with memory | [Symbolic Mealy machines, TCS 2026](https://www.sciencedirect.com/science/article/abs/pii/S0304397526004032) learn which input symbols distinguish transitions. | Learn one output per byte from a resettable teacher, such as marking commas outside quotes. [Continuations](../crates/makoto-learn/native/continuations/README.md) already learns one word from parts of a fixed record. Test long distinguishing suffixes, state counts and query counts. Exhaustive product traversal can compare two explicit finite machines from reset. Sampled traces alone cannot. |
| Graphs with cycles | [Jin et al., ICML 2024](https://proceedings.mlr.press/v235/jin24a.html) study pattern counts. [EB-GNN, ICML 2026](https://proceedings.mlr.press/v306/barcelo26a.html) passes messages along edges and triangles. | Add an optional count of directed triangles through the root. One directed six-cycle and two disjoint directed triangles with uniform node values give identical [incoming sums](learn.md#learn-a-multi-hop-graph-network) at every layer but different counts. Test relabelings, parallel edges, self-loops, workspace and latency on sparse and dense graphs. |
| Nonuniform sorted keys | [Qin et al., 2025 preprint](https://arxiv.org/abs/2506.20139) compare error-bounded piecewise linear indexes. | Extend the [single stride](../toolchain/learn/lookup/stride.mkt) to a few rational segments and a short correction window. Keep the [unique-match guard](../toolchain/learn/lookup/guard.mkt) on sorted slices. Fall back on duplicates, misses and unsafe arithmetic. Measure fallback rate and [throughput](../examples/learn/README.md) on clustered, shifted and changed slices. |
| Expensive candidate pools | [Doumont et al., AISTATS 2026](https://proceedings.mlr.press/v300/doumont26a.html) found transformed linear models competitive in high-dimensional Bayesian optimization. | Compare a seeded Bayesian linear model with Thompson sampling against [nearest-neighbor search](../toolchain/learn/pool.mkt) on finite machine-integer pools. Rank untried rows only. Keep exact measured costs for winning and stopping. Compare calls to first satisfactory result and wall time, including model updates. |
| Interactions on fixed tables | [Tensor Separation Learning, ICML 2026](https://proceedings.mlr.press/v306/liu26aw.html) fits sums of products of single-feature functions. | Try products of small integer step functions where the [digit-product fitter](../toolchain/learn/representation/expansion.mkt) cannot request interventions. Compare with boosted trees on withheld grid cells and check all intermediate product bounds. |

### Calibration for predictions on new data

For empirical approximations where fresh labeled data are available, add
a reporting option for **split conformal intervals**. Classical
[split conformal regression](https://arxiv.org/abs/1604.04173) supplies
the baseline. [EffOrt, ICML 2025](https://proceedings.mlr.press/v267/bars25a.html)
targets shorter intervals. [UP-OCP, ICML 2026](https://proceedings.mlr.press/v306/liu26y.html)
addresses long-run coverage with sequential feedback, a different setting.

Freeze the selected model after refitting. Use [evaluation](learn.md#evaluate-and-compare-saved-functions)
on a separate calibration set of `n` cases. For target coverage `1 − α`,
take the absolute residual at one-based sorted rank `ceil((n+1)(1−α))`.
Return that radius around the prediction, clipped to the output type,
or the whole range if the rank exceeds `n`. Never calibrate on adaptive
queries or the validation rows used again in the final fit.

Under exchangeability of calibration and future cases, this gives marginal
coverage. It cannot certify a particular call or replace `--max-error`.
Measure coverage and width on untouched cases. For [extrema](learn-extrema-online.md),
keep recordings from the same participant or event together and include a
fixed schedule as a control. A domain shift can invalidate exchangeability.

### What to leave outside the runtime

[TabPFN, Nature 2025](https://www.nature.com/articles/s41586-024-08328-6)
and [TabICLv2, ICML 2026](https://proceedings.mlr.press/v306/qu26a.html)
are strong tabular prediction baselines. Their benchmark results answer a
different question from whether Learn can emit a small standalone integer
function. Use them as optional offline comparisons on noisy tables. Any
distilled student should face the original labels and contracts independently.

For any new candidate, retain [the selection and replay checks](learn.md#read-the-selection-report).
Report observed agreement, held-out behavior, formally established claims
and native measurements separately. Promote an experiment into `auto` only
after comparing with the current winner, including fitting and proof costs.
