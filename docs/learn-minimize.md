# How quickly can Learn find a satisfactory input?

**Measure the first input that meets a cost ceiling.** If that takes too
long, return the lowest cost actually observed within the budget. This
criterion works even when the global optimum is unknown. The
[calibration walkthrough](../examples/learn-minimize/README.md) uses a
128-bit setting and a signed pair of controls.

A range can be enormous and easy to search. Four evaluations suffice for
the shifted absolute-distance example below. A much smaller range can be
hopeless. Suppose a function is 1 everywhere except for a single uniformly
hidden 0 among N inputs. Until a hit, every query tells us only that one
point failed. With B distinct queries, the hit probability is
`min(B / N, 1)`. For a full `u128` and 64 queries that is 2⁻¹²².
No choice of model removes this limitation for arbitrary functions.

## Literature review, December 2026

This is a focused review of work on threshold attainment, adaptive
sampling and low-cost local search. The selection emphasizes 2024–2026
papers, with earlier work for the foundations. The setting here is a
deterministic program with exact integer inputs and a single integer cost.
The distinctions below matter when applying results from continuous,
noisy or expensive experiments to a compiler tool.

### What counts as success?

* [Cai, Gomes and Scarlett, ICML 2021](https://proceedings.mlr.press/v139/cai21c.html)
  studied how to find a single acceptable action with a known threshold.
  They found that methods designed for this objective could reach it sooner
  than standard optimization on their experiments. [Rouyer, Ortner and
  Auer, ICML 2026](https://proceedings.mlr.press/v306/rouyer26a.html)
  analyzed how proximity to a threshold complicates decisions under noise.
  An exact Makoto result settles the comparison in one call. The CLI uses
  the threshold for stopping. For machine integers its candidate order is
  independent of the threshold, so a run can be evaluated against multiple
  budgets. The arbitrary-precision search also uses the threshold as a hint
  for how far to extrapolate.
* [Wilson, NeurIPS 2024](https://proceedings.neurips.cc/paper_files/paper/2024/hash/b204de7078301292a8876a762eed3dcb-Abstract-Conference.html)
  studies stopping based on the probability of being within a tolerance of
  the optimum under a probabilistic model. That stronger question needs
  assumptions about unobserved values. Learn reports the measured output
  without attaching a confidence level or optimality gap.
* [Kinnunen et al., UAI 2026](https://proceedings.mlr.press/v337/kinnunen26a.html)
  prefer satisfactory inputs that remain acceptable under deployment
  perturbations. This matters for calibration. When small setting changes
  are expected, the objective can compute the worst cost over a specified
  neighborhood. The caller pays for the extra work inside that objective.
  A single nominal measurement only tests the requested setting.

### What should guide the next call?

* [Karantoumanis and Ploskas, Journal of Global Optimization 2025](https://link.springer.com/article/10.1007/s10898-025-01566-6)
  evaluated adaptive sampling added to derivative-free solvers on 594
  mixed-integer problems and GCC tuning. Their use of model error motivates
  reserving queries for regions poorly covered by observations. Learn uses
  normalized distance as a cheap measure of coverage. Large distance alone
  does not establish a prediction error.
* [Hvarfner, Hellsten and Nardi, ICML 2024](https://proceedings.mlr.press/v235/hvarfner24a.html)
  showed that scaling Gaussian process length scales with dimension can
  substantially improve high-dimensional optimization. [Papenmeier,
  Poloczek and Nardi, ICML 2025](https://proceedings.mlr.press/v267/papenmeier25a.html)
  linked failures to model initialization and found value in local search.
  [Tang, Kudva and Paulson, AISTATS 2026](https://proceedings.mlr.press/v300/tang26c.html)
  learn curvature in low-dimensional subspaces. Together these results
  argue for testing simple local models before fitting all interactions.
  Learn combines joint steps in shuffled groups of coordinates with
  one-dimensional models of each coordinate. It switches between them by
  their measured gain per call. A rotated cost surface tests whether
  these simple models capture enough of the interactions.
* [Malherbe and Vayatis, ICML 2017](https://proceedings.mlr.press/v70/malherbe17a.html)
  analyze sequential optimization under a Lipschitz condition, a bound on
  how quickly the objective changes with distance. [Almasi, Anahideh and
  Rosenberger, Computational Optimization and Applications 2026](https://link.springer.com/article/10.1007/s10589-026-00824-x)
  study how distance metrics affect estimated lower bounds and candidate
  selection with sparse observations. Learn uses a slope estimated on the
  current line to suggest a query. An unseen discontinuity can violate the
  estimate, so no interval is permanently discarded by that calculation.
* [Papalexopoulos et al., ICML 2022](https://proceedings.mlr.press/v162/papalexopoulos22a.html)
  use a piecewise-linear neural network and mixed-integer programming to
  solve constrained discrete acquisition problems. This can help when
  explicit constraints dominate search. Solving the model's acquisition
  problem exactly can still leave the true objective poorly understood.
  Learn supports independent bounds and explicit candidate pools, avoiding
  a solver invocation between cheap calls.

These papers inform the design. Their convergence and sample-complexity
results depend on their assumptions and algorithms. The measurements below
test the particular heuristic implemented in Makoto.

## How the search works

### Arbitrary-precision inputs and costs

If any numeric coordinate or the return type is `BigInt` or `BigUint`,
the [arbitrary-precision search](../toolchain/learn/big/session.mkt)
keeps coordinates, costs and thresholds in their original units.
`BigInt` extends in both directions. `BigUint` starts at zero.
The [walkthrough](../examples/learn-minimize/README.md#search-beyond-128-bits)
shows how to supply bounds or leave an endpoint open.

The search starts each finite interval at its upper midpoint, each
one-sided interval at its finite endpoint and a fully open axis at zero.
All arithmetic is exact. No input is ever measured twice.

1. **Along one line, let models compete.** A polynomial of degree at most
   six reveals itself through integral divided differences. A kink is where
   the straight pieces on both sides of a gap meet, which takes two slopes
   but no knowledge of the minimum's value. A parabola through three points
   covers the rest. Each new measurement scores the predictions. Follow the
   model with the smaller recent error and halve the bracket if progress
   stops. While the cost keeps falling toward an open side, take longer
   steps, at least to where the current slope would reach the threshold or
   zero. On a flat line, double the exponent of the step.
2. **Combine up to eight coordinates.** Measure each axis from the same
   point and move all of them to their predicted minima at once. If that
   call returns the predicted cost, the axes are separate and each keeps
   its own line. Otherwise measure the cross terms. Solve the resulting
   quadratic exactly, then take Newton steps from adjacent integers for
   other smooth costs. For sharp ridges, minimize the largest of the
   measured tangent planes with an exact linear program. If a point still
   resists, repeat the separation test with some moves reversed. Then
   displace one coordinate and let the others make up for it. Rounding or a
   small remainder term hides the shape from adjacent integers. In that case
   fit the quadratic to distant points, after one more measurement on each of
   two axes confirms the curve.
3. **Explore when the models are finished.** Leap from the best input by a
   distance borrowed from earlier measurements and descend briefly from
   there. Every eighth leap doubles the explored distance, so no plateau
   confines the search on an open side. If nothing else is left in a finite
   domain, take the remaining points in order until it is exhausted.

A call can only grow the numbers by a limited amount. A coordinate may
always use 64 bits. The next call may then add as many bits as the widest
coordinate has, at most 4,096, or reach the width of the largest cost seen.
Beyond 65,536 bits, each call adds at most 256. This bounds the growth per
call, not the magnitude that a search can reach.

With `--inputs`, the search ranks unused rows by nearest measured cost and
distance. If the rows have a single feature, three of four choices are the
unused rows closest to where the line models point.

The report claims a global minimum in two cases only. `exhausted` means
that every input was measured. `type-minimum` means that no value of the
return type is lower. If the best input is also the farthest one on an open
side after at least four improvements that each doubled its distance,
`unbounded_evidence` names the coordinates. This suggests that the cost has
no minimum. It is not a proof.

### Save, inspect and resume a search

`--save FILE` keeps every measurement and `--resume FILE` continues the
search. On resume, `--probes N` allows N additional calls. Name the same
file twice to extend it. The [self-hosted example](../examples/learn-minimize/search.sh)
links [`cost::loss` and `cost::distance`](../examples/learn-bigint/src/cost.mkt),
[`calibration::alignment` and `calibration::level`](../examples/learn-minimize/src/calibration.mkt),
[three record and array examples](../examples/learn-minimize/README.md#search-records-and-arrays),
[`samples::energy`](../examples/learn-minimize/README.md#search-byte-sequences),
[`window::drift`](../examples/learn-minimize/README.md#search-signed-readings),
[`history::score`](../examples/learn-minimize/README.md#search-reading-histories)
and [`network::influence`](../examples/learn-minimize/README.md#search-directed-graphs).
Select one with `--item`. The default is `cost::loss`.
It and the [inspector](../examples/learn-minimize/inspect.sh) use a
[bootstrapped seed](../toolchain/README.md) and a C11 compiler on a
64-bit POSIX host. Set `MAKOTO_SEED` to select a seed outside `target/toolchain`.

```sh
run="$(mktemp -d)/run.json"
sh examples/learn-minimize/search.sh --probes 3 --save "$run"
sh examples/learn-minimize/inspect.sh "$run"
sh examples/learn-minimize/search.sh --probes 9 --resume "$run" --save "$run"
```

The second search reports nine new evaluations, three reused observations
and one recheck. It measures a minimum of
`340282366920938463463374607431768211463`. Use `--at-most N` to stop
early. A missed target leaves the best measurement and any requested
checkpoint available, sets `target_met` to false and returns status 1.
The default budget is 64 and the maximum is 1,024.

With the Makoto build of Kamotsu, run `kamotsu learn --inspect FILE`
to print the saved measurements and mark the first minimum. For JSON,
use `kamotsu --message-format json learn --inspect FILE`.
The [command](../toolchain/learn/learn_command.mkt) shares the standalone
inspector’s [saved-search reader](../toolchain/learn/big/saved_search.mkt).
It resolves the file from the caller’s working directory and reads at most
1 GiB. Inspection does not call the teacher or check a package review.
The command refuses a review pin. A malformed save produces `K0603`
without a partial report.

To search a checked package, use the installed [Kamotsu command](../toolchain/learn/minimize_command/lmin_command.mkt)
on a 64-bit POSIX host. Kamotsu checks the package and starts its matching
`learn-minimize` helper. The helper forks the interpreter, communicates
over a local socket pair and records the checked model identity and each
measured cost.

The Windows package includes the helper. It validates the objective, then
reports `K0603` before starting a search or writing a checkpoint. You can
still run `kamotsu learn --inspect FILE` because Kamotsu reads saved searches
in its own process.

Run these commands from the repository root with the installation’s `bin`
directory on `PATH`. Keep `libexec/makoto` beside `bin`. Kamotsu checks that
all the helper files are present even for commands such as `check`.

```sh
save="$(mktemp -d)/level.json"
kamotsu --package examples/learn-minimize learn --minimize \
    --item calibration::level --probes 2 --save "$save"
kamotsu learn --inspect "$save"
kamotsu --package examples/learn-minimize learn --minimize \
    --item calibration::level --probes 2 --resume "$save" --save "$save"
```

The first run saves two measurements. The resumed search rechecks the
best saved input and reaches zero at `245003304183075693693629717350873112248`
after one new evaluation. The result is a `u128`, so zero is the lowest
possible value. The search stops with `type-minimum` and leaves three
observations in the file.

For `kamotsu learn --minimize --inputs FILE`, name a regular file directly.
On POSIX the reader refuses a symbolic link in the last path component.
`--resume` resolves a link to a saved history before reading it. A history
with duplicate JSON fields is refused even if both values agree. The
[file checks](../toolchain/learn/big/prefix-check.sh) verify that these
refusals leave no new checkpoint.

With very large integers, resuming a history can require considerably
more memory than the file occupies. In a macOS ARM64 run, four additional
calls after 256 measurements of `cost::endless` used about 1.2 GB for a
17 MB save. Memory use varies with the size and number of integers. Use `--bounds`
to limit coordinate growth when the domain allows it.

Run `sh toolchain/learn/command-check.sh target/toolchain/makoto-seed`
to compare human and JSON output with the [independent reader](../toolchain/learn/inspect/main.mkt).
Pass a Kamotsu executable as the second argument to check its integrated
`learn --inspect` command with the same inputs.

The standalone inspector accepts `--json` or `--message-format json`.
It also accepts Kamotsu's `--package DIR` and `--classroom` flags. It reads
the history relative to the working directory without opening the package.

Supply one inclusive pair per coordinate in `--bounds`. Each `null`
restores that side of the type's range. Omitting the option on resume
keeps the saved bounds. For a numeric pool, use `--inputs FILE` with 2 to
4,096 distinct numeric rows in at most 16 MiB. Give one entry per scalar
in parameter, field and array index order. Quote integers outside the range
from `i64::MIN` through `u64::MAX`. The [argument reader](../toolchain/learn/big/exact.mkt)
checks every coordinate and the target against the declared types before
search. The JSON summary reports the effective span of each axis, including
the full range of each candidate column. An open box side gives a null span.

For `samples::energy`, pass `--inputs FILE` with 2 to 4,096 byte arrays
in at most 16 MiB. The [sequence reader](../toolchain/learn/big/sequence.mkt)
accepts up to 4,096 bytes per row and 262,144 in total. The solver ranks
rows by length, first and last byte, minimum, maximum, nonzero count and
sum. Empty rows have seven zero features. The reported spans cover those
seven columns. The objective receives the original bytes on every probe
and recheck. Read the winning row at `best.index` in the source array.
Checkpoints store indices and costs. The pool digest covers the original
ordered rows with JSON whitespace removed, so swapping distinct rows
with identical features still invalidates a resume.

For `window::drift`, pass sequences of signed bytes from −128 to 127
with the same input limits. The ranking uses the same seven reductions.
The declared minima for first, last, minimum and maximum are −128 and
the minimum sum is −524,288. The objective receives the original row as
`&Vec<i8>` and returns a signed 16-bit difference. Its checkpoint records
the signed vector type, feature minima and ordered input digest. This
example stages a development compiler from the pinned sources. It does
not qualify signed vector parameters for package proofs or releases.

For `history::score`, supply 2 to 4,096 histories in at most 16 MiB.
The [reader](../toolchain/learn/big/recursive.mkt) accepts one to eight
nodes per history. Each node has a `value` from 0 to 255 and a `tail`
containing the next node or `null`. The deepest row determines the
number of features. The root contributes its value and each additional
level contributes a presence bit and a value. Both are zero when absent.
Reordering object keys preserves the digest. Changing a reading anywhere
in the chain invalidates a saved search, even if the score stays the same.

For `network::influence`, supply 2 to 4,096 graphs in at most 16 MiB.
Each object must contain exactly `nodes`, `edges` and `root`. Use 1 to
4,096 byte values, at most 4,096 ordered pairs of node indices and a
valid root index. The total number of nodes plus twice the number of
edges must fit within 262,144 across all graphs. The [graph reader](../toolchain/learn/big/graph.mkt)
counts nodes, edges, the root value, outgoing edges, incoming edges and
self-loops. The final two features sum the values at outgoing destinations
and incoming sources. Calls and rechecks use the original graph. The
digest ignores object key order and preserves every array's order.

The linked example follows the package command's solver selection.
Machine types use the [fixed-width solver](../toolchain/learn/big/fixed.mkt)
unless you supply `--guide`, `--save` or `--resume`. Those options and
arbitrary-precision types select the exact solver, even with narrow bounds.
For `calibration::level --at-most 0`, the fixed-width solver measures
2¹²⁷, both endpoints and the setpoint. Adding `--save` measures 2¹²⁷,
2¹²⁷ − 1 and the setpoint. A small pool budget can also produce different
winners. To compare split and uninterrupted searches, save both runs.

The example identifies the objective by the SHA-256 of its implementation,
specification and any proof companion, in that order, under the prefix
`selfhost-source-sha256:`. Kamotsu identifies
the checked model instead. Each runner resumes only its own histories.
Inspection works with either. Use `kamotsu learn` for arbitrary checked
packages and for resuming a Kamotsu history.

The self-hosted runner accepts [three linked guides](../examples/learn-minimize/README.md#try-a-guide).
The build checks each parameter type, array length and borrowing mode.
It walks local calls through helpers and excludes any guide that can call
its objective. For example, `samples::preview` calls `samples::energy`
and cannot guide that search. The guide can have a different integer
return type. A guide name in a checkpoint records the previous choice.
It never authorizes an executable or selects one on resume.

For a box, `guide.minimizer` reports the guide's proposed coordinates
or null if it supplied no starting point. For a pool, it reports the
highest-ranked row's coordinates or sequence features. Only `best` reports
the winning measurement. The linked runner counts guide calls, proposals
and improvements separately. It has no interpreter step count.

Inspection needs only the saved file. It reads up to 1 GiB and checks the
schema, decimal strings, domain membership and uniqueness of observations
before printing. It rejects duplicate JSON keys even when spelled with
different escapes. Labels with terminal controls appear escaped. The table
numbers evaluations from one. Add `--json` for a machine-readable report
with zero-based `best.evaluation`. Pool indices always start at zero.
Checking the file against a particular function requires a resume.

The resumed result is the same as with a single run of 12 calls and the same
threshold. If you change the threshold, the guide or the bounds, the search
takes another path but still learns from every saved measurement in the
domain.

* The file has the schema `makoto.learn.observations.v1`. It records the
  function, its model identity, types and domain, and each input and cost
  as decimal strings. A search writes it before the first call, about once
  per second, after a failure and at the end. Each write replaces the file
  in one step.
* A file is not evidence. Resuming checks that the function and its types
  are unchanged and rejects a row that is malformed, repeated or outside
  the file's domain. It then measures the best saved input once more and
  stops if the result differs. `resumed.rechecks` counts this call
  separately. The other saved costs steer the search but are not checked.
* Without `--bounds`, a resumed search keeps the saved bounds. New bounds
  may be narrower or wider. Measurements outside them stay in the file
  under `outside_domain`. A saved candidate list needs the same `--inputs`.
* `--save` refuses to replace a file unless `--resume` names it too.
* With any of these flags or `--guide`, machine integers also use the
  arbitrary-precision search. Its calls differ from those of a plain run.

Allow extra memory when resuming a search over very large integers.
For example, the macOS ARM64 run of `cost::endless` used about 1.2 GB
to resume a 17 MB history of 256 probes and save four more observations.
Some inputs exceeded 100,000 bits. Use `--bounds` to limit the size of
the input coordinates when the intended domain permits it.

### Linked search reports

Use [`search.sh --json`](../examples/learn-minimize/README.md#inspect-the-search-order)
to inspect the search without changing the probe order. The default
command prints a compact JSON summary. The detailed form wraps
`report` in an object with `kind` set to `learn`. Its schema is
`makoto.learn.linked-minimize.v1`. The linked runner identifies the
objective by source digest. It omits package review information and
interpreter step counts, which require the checked package command.

| Search | Box | Candidate list |
| --- | --- | --- |
| Fixed-width | `nearest-lines-v1` | `nearest-pool-v1` |
| Arbitrary precision | `big-models-v2` | `big-pool-v2` |

`report.model` contains the family, spans and ordered observations.
Each observation gives its measured cost as a decimal string. Numeric
inputs retain their signed coordinates. Encoded candidates report
feature offsets from `report.domain.feature_min` and the index in the
original pool. Equal feature rows keep distinct indices. An open box
side produces a `null` span.

On resume, the observation count equals `evaluations` plus
`resumed.observations`. Excluded rows and winner rechecks have separate
counts under `resumed`. A rejected recheck produces no report.
`unbounded_evidence` lists the zero-based coordinates still improving
toward an open side and the largest count of qualifying improvements
on one coordinate. This is a search heuristic. A detailed report cannot
be used as a checkpoint or as package proof evidence.

### Frozen package admission

The [self-hosted check](../examples/learn-minimize/README.md#check-an-objective-in-a-frozen-package)
asks `makoto-package locked` for one resolved source stream. The seed
compiles those bytes before the [admission code](../toolchain/learn/big/admission.mkt)
reads the same bytes. A source lock alone says nothing about whether
the package compiles. The generated C is discarded. No package code runs.

The first supported case is a module function with 1 to 256 integer
parameters passed by value and one integer result. The function can be
private. The optional guide must take exactly the same parameter types
in order and may return a different integer type. Both must resolve to
executable declarations. The check follows local, imported and qualified
calls in every branch. It refuses a guide that reaches the objective,
even in a branch that runs only for some inputs or never runs at all.

The check accepts half-open `for` ranges with two unsigned integer
literals and a body immediately after the upper endpoint. For example,
`for i in 0usize..4 { y = offset(y); }` visits the helper four times.
The static limit is 65,536 iterations per invocation of the objective
or guide. A loop of 256 iterations containing a loop of 255 reaches
the limit exactly. The check counts both arms of a branch and charges
each call for its helper's loops. Even a zero-trip loop must pass the
call checks. This limit measures loop iterations only.

The check excludes tests, partial functions, declared effects,
preconditions, host calls, methods, other loops and recursion. It considers
both implementation and companion declarations. Each traversal allows
64 active functions and 256 distinct functions including its root.
The source stream is limited to 16 MiB. Passing this check establishes
eligibility for the supported subset only. Package execution, checked
model identity, proof replay and release verification remain separate.

### Evaluating a frozen library

[`search.sh --locked`](../examples/learn-minimize/README.md#search-a-frozen-library)
repeats admission for the exact stream it compiles. The
[linker](../toolchain/learn/big/frozen.mkt) accepts flat modules with the
resolver's empty library entry point. It places a typed forwarding function
inside each selected module, so private functions keep their visibility.
The search supplies the entry point. Module names must be distinct from
the search runner's modules. The linker reserves `learn_probe_0` and
`learn_probe_1` for the generated calls.

The checked compiler enforces supported contracts at runtime. A failed
check while measuring the objective, including inside a helper, ends the
search with status 101 and no final report. A checkpoint can retain earlier
successful observations. It never records the failing return value.

With `--guide`, the runner evaluates predictions in a local child process.
A failed prediction counts toward `guide.evaluations` and spends no
objective probes. For a candidate list, only successful predictions can
rank rows. If every prediction fails, the solver can still measure the
rows. For a box, failure at the origin ends the initial guide search.
The measured search continues.

The [worker](../toolchain/learn/big/isolated.mkt) handles one request at a
time over an anonymous socket pair. Each request and reply is limited to
16 MiB of decimal JSON. A failed check, an unavailable worker or an
incomplete or oversized message leaves that prediction unavailable. The
next request can start a fresh worker. Guided builds require the seed's
single-threaded entry point. A record with an inline array of 16,384 or
more elements can select a threaded entry point even in an unused module.
Use trusted sources and a trusted toolchain. The worker inherits the
runner's permissions.

The linked report and checkpoint use the SHA-256 of the entire resolved
source stream before adding the search code. This includes helpers,
companions and proof files in the stream. A change to any of them can
invalidate a checkpoint even when the selected function is unchanged.
Keep the matching source lock. Runtime checks do not replay proofs or
establish a checked Core identity.

### Let an approximation propose inputs

If the function is expensive, `--guide MODULE::FN` can name a cheap
approximation in the same package, such as one from `learn --item`. It must
take the same parameters and may return any integer type. It must not call
the function itself, since those calls would escape the count.

The search first minimizes the guide with up to 1,024 calls to it and
measures the function at the result. Later the guide may replace every other
exploratory leap with one where it predicts an improvement. It is dropped if
its minimizer is no better than the starting point or after two of these
predictions fail in a row. With `--inputs`, the guide ranks all rows once
and chooses the first and every second one after that.

Only measured costs of the original function enter the result. The report
counts calls to the guide under `guide.evaluations`, with the inputs it
proposed and how many of them improved the result. The
[results below](#arbitrary-precision-benchmark) include misleading guides.

### Machine integers

1. The [command](../toolchain/learn/minimize_command/lmin_command.mkt) checks
   the package and the objective's executable closure. It maps each legal
   coordinate to an unsigned offset from its lower endpoint. For a signed
   output, the score is the exact offset from the return type's minimum.
   The caller sees the original signed values.
2. The [optimizer](../toolchain/learn/minimize.mkt) tries the upper
   midpoint and the all-low and all-high corners. It never forms the product
   of the widths. Each call adds one input and its measured score to the
   model. The best input changes only on a strict improvement.
3. For one movable coordinate, search along a line through
   the best input. Use the last 64 observations and the incumbent, keeping
   only points whose other coordinates match. Test missing endpoints. For a gap of width `w`
   between measured costs `a` and `b`, imagine descending from both ends
   at the same estimated rate `k`. Their lines cross at a distance
   `(w - |a - b| / k) / 2` from the cheaper end. The optimizer scores the
   predicted improvement across gaps. It rounds the slope using integers
   or their reciprocals and can bisect a gap when the crossing gives no
   progress. A local parabola through three neighboring observations can
   also propose a step on smooth objectives. Periodically, or if the line
   runs out of proposals, rank eight candidates by predicted cost and
   distance from the same recent observations.
4. With two or more movable coordinates, the block fit [shuffles them into groups](../toolchain/learn/blocks.mkt)
   of up to eight on the first pass and four thereafter. Probe each
   coordinate once from the same measured point, even if a probe wins.
   Estimate a slope along each axis relative to its span. Try moving
   the entire group downhill, then use the measured cost and the initial
   slope to fit a quadratic along that direction. A nearly linear response
   suggests trying the corresponding bounds. A flat or repeated proposal
   ends the group and triggers a broad sample. Pinned axes stay fixed.

   The ordinary solver shuffles directly. In the [paired timing study](../examples/learn-minimize/scaling/overhead/slot.mkt),
   Ridge6 caches the first order for the twelve most recently used sizes
   from 8 through 1,024 axes with equal positive spans. Each solver keeps
   its own cache. A hit copies the order directly. A miss uses the first
   D − 1 draws from a saved sequence, reducing each draw modulo the
   current shuffle size. Reuse requires exactly three observations and
   the original generator seed. Both paths advance the generator by
   D − 1 draws. If a duplicate corner advanced the stream, the solver
   restores the original order and shuffles from that position.

   The [block solver](../toolchain/learn/blocks.mkt) shuffles 1,025 through
   2,048 axes directly. Earlier versions cached a single order for these
   sizes. The [order checks](../toolchain/learn/block_checks.mkt)
   compare every axis and the final generator state across both boundaries.

   Probes normally start at 1/20 of each span. If the first group's
   largest change times the number of movable coordinates is at most
   half the largest cost difference to a corner, a longer move may help.
   During the first two passes, use 1/3 of the span as the base distance
   when neither of the last two trials improved the incumbent. Disable
   widening once a group improves the cost by more than three times its
   largest single-coordinate change. An exact tie between a probe and
   its starting point takes precedence. From the next group on, use 1/8
   of the span and spend two passes at each scale. Both probe distances
   and joint step sizes halve each scale and reset after eight scales.
   These choices reuse the same measurements and have no separate budget.

   With at least 32 movable coordinates, the search can use other
   strategies. It compares the largest initial probe response times
   the number of movable axes to the largest corner response. Both
   responses are absolute differences from the first group's starting
   cost. The denominator is at least one. The following thresholds are
   empirical. The solver uses no function names, optima or future
   budgets.

   * When the midpoint wins and all eight probe costs rise by similar
     amounts, a coarse step may have overshot a useful slope. Require
     the smallest rise to be at least half the largest, with some
     variation. If a joint step fails within the first 63 calls, the
     midpoint is still best and there are no ties with the anchor,
     estimate the full direction there. Each movable axis gets one
     downward probe of its span divided by 2²⁷, rounded down to at
     least one unit. Normalize the slopes by the largest magnitude.
     Search up to a quarter span along the downhill direction, trying
     fractions 1/2, 1/4, 3/4, 1/8 and so on. A repeated point, zero
     slope vector or 256 line trials ends this search.
   * If both corners cost nearly the same, changing the other axes
     can reveal a useful direction. This requires at least 128 movable
     axes, a winning midpoint among the three initial points, a response
     ratio at most 16 and some improvement on an initial probe. The
     corner difference must be at most 1/16 of the larger corner
     response. The mean absolute probe response times the movable axis
     count must be at least 3/8 of that larger response. Keep a first
     group that improves by more than four times its largest probe
     response. Otherwise make one balanced pass in groups of up to
     127 axes. Probe at ±45% of the span around the midpoint, holding
     unvisited groups at the better corner. Apply the fitted step at
     the group's original incumbent. Use a nominal eighth of a span,
     blending 80% of the contrast sign with 20% of its normalized
     magnitude. Refine in groups of eight with probes of 1/10,000
     span and a joint root mean square step starting at 0.006 span.

   The remaining alternatives require a failed downhill trial within
   the first 63 evaluations and no exact ties with the anchor.

   * For a response ratio from 1/16 through 1.5, if both joint trials
     fail, try a group of up to 63 axes together. This requires at least
     six of the first eight slope magnitudes to be at least 1/32 of the
     largest. A Walsh–Hadamard matrix supplies balanced directions, with
     one column per axis and the constant column omitted. Each row costs
     one evaluation. The number of rows is the smallest power of two
     greater than the group size. Use the measured cost contrasts to try
     one joint move toward lower cost. The initial probe distance is a
     quarter span and the joint move has a nominal root mean square of
     one eighth of the normalized span. Both shrink by a factor of four
     each pass and reset after eight passes. If the first group makes no
     improvement, resume the local search.
   * Above a ratio of 16, if the group's gain is no larger than the
     biggest probe response, take single-coordinate steps from the latest
     winner. Start at half a span. The interval between halvings is
     one third of the movable axis count rounded down, clamped to
     16–96 evaluations and counted from the start of the run.
     For intervals shorter than 96 calls, halve up to twelve times.
     The region search in step 5 decides when to leave these steps.
   * At the 96-call limit, keep the coordinate search and normally
     halve up to ten times. Compare the cost range on calls 14–48
     with the largest initial probe response. If the range exceeds
     four times that response and at least one of those calls costs
     more than the midpoint, shrink continuously between successive
     halvings. Use two thirds of the movable axis count rounded down,
     capped at 512 calls per halving, ending at 1/4,096 of a span.

   With at least 288 movable axes, Learn also checks the local fit or
   coordinate search after 64 calls. Let D be the movable axis count
   and P the largest absolute change on calls 4–11 from the best of
   the first three costs. Consider a joint search if D × P exceeds
   eight times the range of those first three costs, neither joint
   trial on calls 12–13 improved that starting cost by more than 8P,
   and the range on calls 14–64 exceeds 4P. Start after 64 calls.
   If even the worst cost on calls 14–64 beats the midpoint by more
   than a third of that window's range, allow the existing search
   through call 384. Shorten that wait to 256 when D exceeds 384 and
   the initial joint trials gained at most 2P. When no switch is
   pending or active at call 256, reconsider the local or coordinate
   search with the same thresholds on the wider window of calls
   14–256. Require strict improvements to the running minimum on at
   least 4% of those calls before switching, with one exception.

   Above 512 movable axes, a weak joint fit can precede a stall.
   When the record count falls short, require the midpoint to be a
   best initial point and the joint gain to be at most P/2. Relative
   to that midpoint, calls 14–256 must include both an improvement
   above 2P and a setback above 4P. If calls 193–256 set no record,
   start halfway to the winner. Use a 32-batch cycle with radius
   and step coefficients 0.04 and 0.14.

   For 288–384 movable axes, check for infrequent progress at call 128
   if no switch is active or pending. Retain the D × P and 8P joint-gain
   tests. On calls 14–64 and again on 65–128 require two new lows
   at least eight calls apart and a cost more than P above the best of
   the first three. Count records over the entire search. Allow at
   most five new lows across the two windows. If the best cost has
   fallen by more than P from that initial reference, start the next
   batch around the best measured input. This rule does not require
   a range above 4P.

   At that same review, a joint gain above 2P and at most 8P can
   justify a switch even when the two windows lacked repeated
   improvements. Require the D × P test, a range at most 4P on
   calls 14–64, a range above 4P on calls 14–128 and a setback
   above P from the best of the first three
   costs on calls 65–128. With at most one measurement below the
   best through call 64, probe around the winner with a 16-batch
   cycle and coefficients 0.035 and 0.12 unless the previous rule
   applies. If several beat the old low but only one sets a new
   record, require call 64 to match the first window's best. Start
   halfway from the midpoint to the winner with a 16-batch cycle
   and coefficients 0.045 and 0.14. This catches
   [a stall after a productive window](../examples/learn-minimize/scaling/bend8/README.md#why-20670-stalled).

   On those same dimensions, check again at 192 if no switch is
   active or pending. Let S be the range of the first three costs.
   If the initial joint trials gained more than zero but at most P,
   look for an improvement above 2P but below S by call 128, measured
   from the best of the first three. Require fewer than 4% new lows
   on calls 129–192 and a range above 4P on calls 14–192. Keep the
   D × P test. Start halfway between the midpoint and the best input
   at call 192, with a 16-batch sign cycle, radius coefficient 0.035
   and step coefficient 0.12.

   For D above 512, an initial gain above 8P can still lead to a
   switch at call 65. Keep the spread and range checks. Require that
   no point on calls 33–64 beats the best on calls 1–32 and at least
   one costs as much as the best of the first three or more. This
   catches a large early gain followed by a stall.

   If this stall check fails above 512 dimensions and the joint
   gain exceeds 8P but is at most S/2, check calls 14–64 for both
   a gain above S/2 and a setback of more than P relative to the
   best of the first three. Keep the same spread and range tests.
   Wait eight more calls, then start halfway from the midpoint to
   the best input measured through call 72. Use the same directions,
   step and decay as the 192-call switch.

   Two other patterns favor starting from the **best measured input**.
   Keep the D × P test and require the cost range from call 14 through
   the review to exceed 4P in both cases.

   * At 64 calls, if the joint gain exceeds both 8P and half the initial
     three-point spread, look for a point after call 13 beating both
     joint trials. Give the stall rule above priority.
   * With D above 512 and no pending switch, recheck a joint gain in
     (P/2, P] after 96 calls, or one in (P, 8P] after 128. The midpoint
     must be at least as good as either corner. Require a cost exceeding
     the midpoint cost by more than P/2 both on calls 14–64 and on
     calls 65 through the review.

   With D above 512, a better corner can also justify a switch at
   call 128 if none is pending or active. Keep the D × P test and
   require a range above 4P on calls 14–128. A corner must beat the
   midpoint. The best probe on calls 4–11 must beat both corners
   and both joint trials. It must gain P from the better corner,
   so no other probe moves the cost more in the opposite direction.
   On calls 14–64, require that no cost beats that probe and at least
   one exceeds the midpoint cost. Require a new low on calls 65–128.
   Start halfway between the box midpoint and the best measured input.
   Use a 64-batch sign cycle, radius coefficient 0.035 and step
   coefficient 0.14.

   The same halfway start at call 129 can help after a
   [productive joint step from a corner](../examples/learn-minimize/scaling/ridge6/README.md#why-20776-stalled).
   Keep the dimension, corner, D × P and overall range tests above.
   Require a joint gain above P and at most 8P, and a range at most
   4P on calls 14–64. Calls 65–128 must beat the low on calls 14–64
   and include at least two costs more than 4P above the better
   corner. A single outlier leaves this search alone.

   [A corner can also hide variation](../examples/learn-minimize/scaling/trough7/README.md#why-20445-stalled).
   Above 512 movable axes, keep the D × P test and consider a range
   at most 4P on calls 14–64. Require the better corner to beat the
   midpoint and every trial on calls 4–13. If the later window has
   both a gain and a setback larger than P relative to that corner,
   start probing from the midpoint at call 65. Use the balanced
   16-batch cycle with coefficients 0.045 and 0.14.

   One exceptionally good axis can make 4P too large. At call 64
   only, if the range on calls 14–64 is at most 4P, keep the D × P
   test but also check the second-largest absolute response Q on
   calls 4–11. Require P > 2Q, Q > 0 and a range exceeding 4Q. The
   midpoint must be at least as good as either corner. The probe
   gaining P must still beat every measurement on calls 12–64,
   and some cost on calls 14–64 must exceed the midpoint cost.
   Start the balanced search at the winning probe.

   Above 512 movable axes, review a pending 384-call switch at call
   256. Look for at least four new lows on calls 65–128 and at least
   two more on calls 129–192 with a total gain below P in this latter
   window. If calls 193–256 then set no record, start the joint search
   immediately halfway to the best input from the box midpoint. Use
   a 64-batch cycle with radius and step coefficients 0.04 and 0.12.

   Above 512 movable axes, review the record counts and total gains
   in successive 64-call windows once at the start of joint search.
   A record strictly improves the lowest cost seen so far. The
   [first study](../examples/learn-minimize/scaling/range14/README.md)
   and [follow-up](../examples/learn-minimize/scaling/horizon5/README.md)
   give examples of the following decisions, in priority order.

   * At 256, only review a balanced start at the midpoint. Suppose
     window two sets at least four records and window three sets at
     least as many with a smaller total gain. If window four sets no
     records, start halfway to the winner from the midpoint. Use a
     64-batch cycle with coefficients 0.035 and 0.14.
   * Otherwise at 256, four or
     more records in each window but a total gain below 4P favor a
     32-batch cycle with coefficients 0.045 and 0.14. Otherwise,
     if the initial joint gain exceeds P, the second window gains
     more than zero but less than half of P (rounded down), the
     third sets at least four records and the fourth gains more
     than 2P, use 0.035 and 0.12 over 32 batches. Keep the original
     schedule if the smaller radius would round to zero on every
     axis by the second batch.
   * At 384, check for exactly one record in window two and at least
     four in each of windows four, five and six. Start at the midpoint.
     If window three also set at least four records, use a 64-batch
     cycle with coefficients 0.05 and 0.15. Otherwise use a 16-batch
     cycle with coefficients 0.045 and 0.14.
   * At 384, if windows two and four each set at least four records,
     look for a decline to at least two but fewer records in window
     five, then none in window six. Require one of windows four and
     five to gain less than P/2 and the other more than P. Start
     halfway to the winner. If the larger gain came last, use
     coefficients 0.04 and 0.12 over 64 batches. If it came first,
     refresh signs every 16 batches with 0.045 and 0.14.
   * Otherwise at 384, if window six sets more records than window five,
     check for either of two patterns. Windows two and three set
     no records, windows three and four together gain less than P,
     and window six sets at least four records. Or window four gains
     more than 2P and window six gains less than window five. In
     either case start halfway between the midpoint and the winner
     with a 32-batch cycle and radius coefficient 0.045. Use step
     coefficient 0.14 if the first pattern has a record in window
     four, and 0.125 otherwise.
   * If window two sets fewer than four records, window three sets
     none, window four sets at least four, window five gains at
     least 2P and window six sets fewer than four records, start at
     the winner with coefficients 0.035 and 0.125 over 16 batches.

   For the remaining cases start at the midpoint by default. After 256 calls
   with at most 384 movable axes, start halfway from the midpoint
   to the best point measured so far. Also use this halfway start
   after 384 calls when D exceeds 512 and a productive sweep has
   slowed, subject to the following priority rule. If calls 193–256
   and 257–320 each decreased the running minimum by more than P
   and calls 321–384 set no record, move three quarters of the way
   to the winner with a 32-batch sign cycle and coefficients 0.035
   and 0.12. This takes precedence over the halfway start.

   For the halfway start after 384 calls, require at least four
   strict improvements to the running
   minimum on calls 129–192. The gain over calls 129–256 must exceed
   both 2P and the gain over calls 257–384. If calls 257–320 and
   321–384 each set exactly one record and the latter gained more,
   retain three quarters of the displacement instead of half. Keep
   the same probe radius, step and cycle.

   If that slowdown test fails with D above 512, compare consecutive
   64-call windows. Count only new lows over the whole search. Measure
   each window's gain by the decrease in the running minimum.

   * Start halfway if the gain on calls 193–256 was smaller than on
     calls 129–192, calls 257–320 set at least two records, and calls
     321–384 set fewer records than calls 257–320.
   * Otherwise, if calls 65–128 set fewer than four records and calls
     257–320 gained at least 2P, start three quarters of the way to the
     winner. Compute this with two successive integer midpoints.
     If calls 257–320 set at least eight records and calls 321–384
     set even more, retain only half of the displacement.
   * Otherwise, check for a gain above 4P on calls 65–128 followed
     by gains below 2P on both 129–256 and 257–384. If each of
     the final two 64-call windows set at least four records,
     retain three quarters of the displacement and use coefficients
     0.04 and 0.14 over a 32-batch cycle.
   * If each of the final two windows set just one record, check that
     gains fell from calls 129–192 to 193–256. When the gain over
     129–256 exceeds both 2P and the gain over 257–384, start three
     quarters of the way to the winner with a 64-batch sign cycle and
     coefficients 0.04 and 0.12.
   * If none of those checks matched, also consider a later slowdown.
     Require at least four records on calls 193–256, none on calls
     321–384 and a gain on calls 129–256 exceeding both 2P and the
     gain on calls 257–384. Start three quarters of the way to the
     winner with a smaller probe radius.
   * Use that same smaller radius and three-quarter start after two
     bursts of progress. Require no record on calls 129–192, at least
     four on 193–256, fewer than four on 257–320 and at least four on
     321–384.
   * Next, look for at least four records in each of
     calls 65–128 and 193–256. Require a gain above P in 193–256,
     but at most 2P in each of 129–256 and 257–384. Start three
     quarters of the way to the winner with a 64-batch sign cycle
     and radius coefficient 0.04. Use step coefficient 0.125 if
     calls 257–320 gained more than P, 0.15 if the last window
     gained more than the preceding one, and 0.14 otherwise.
   * If none matched, consider a slowdown after a gain above 2P
     with at least four new records on 193–256. Require the gain
     over 257–384 to exceed P/2 but fall below that over 129–256,
     and the last 64 calls to gain less than P. Move three quarters
     of the way to the winner. Use coefficients 0.035 and 0.12 over
     32 batches, except after one record in the final 64 calls,
     when the coefficients are 0.04 and 0.14 over 64 batches.
   * Finally, if calls 129–192 and 321–384 each saw at least two
     records but gains on 129–256 and 257–384 were below 2P and P
     respectively, use the same three-quarter start with the
     32-batch settings.

   If the 384-call review above 512 axes leaves the starting point
   at the midpoint, two patterns still favor balanced signs. After
   no record on calls 129–192, require gains at most P/2 on 129–256 and
   below 2P on 257–384, with at least four records in the last 128
   calls. Use a 32-batch cycle with coefficients 0.04 and 0.14.
   If every 64-call window after the first set at least four records,
   use a 64-batch cycle with coefficients 0.05 and 0.125.

   Assign each movable axis to one of 15 nonconstant Walsh columns and a sign.
   Measure 16 points, moving each axis eight times in each direction
   before rounding and clipping. Cache both offsets and the sign
   pattern for each axis. Sum the two possible contributions to the
   visited index by column. A butterfly calculation forms the 16 keys
   from the all-positive sum and the difference for each sign change,
   using wrapping integer arithmetic. Axes with the same
   span and column can also share the rounded step magnitude.
   When every span is equal and fits in a `u64`, the probe offsets
   use saturating word arithmetic before clipping to the span.
   For spans below 2⁴⁸ and D ≤ 2¹⁵, check that twice the rounded
   step times D² fits in a word. The odd weights in the visited key
   sum to D², so this bounds the total decrease from the key with all
   axes high. Accumulate that key at full width and the decreases per
   signed column in single words. When centered at the original
   midpoint, compute the two shared offsets once. Multiply the high
   offset by D² for the baseline key. For each signed column, sum
   its odd weights and multiply by the difference between the offsets.
   Store the 16 sign bits below the
   upper offset in one word and keep the lower offset in another.
   Select eight packed pairs at a time. Capture the row mask by
   value so the selection loop can keep it in a register.
   For other word spans store the upper offset and the bitwise XOR
   of the offsets, reading the signs separately. Select eight pairs
   at a time in that case. Both loops handle remaining axes individually.
   A 16 KiB table generated at compile time holds the initial random
   column choices. When the requested group fits, advance the stream
   by the corresponding draw count. Otherwise generate the whole
   group directly. Both paths give the same coordinates and state.
   Use signed word offsets for the fitted center only when every rounded
   magnitude is strictly less than 2⁶³. Compute both signs once per
   column so each axis can look up its signed step directly. On a
   uniform span M ≤ 2⁶² − 1, first clip each signed step to [−M, M].
   A larger step would land at the same boundary. Add the step to
   each coordinate and clip to [0, M]. The sum lies in [−M, 2M]
   and fits in a signed word. For larger word spans, flip bit 63
   to map the unsigned coordinate and span into signed order, add with
   saturation, clip to the translated span and flip back. For larger
   steps or unequal spans, shift each coordinate separately. Where
   its span fits in a nonnegative signed 64-bit integer, saturating a
   rounded step to the signed range already reaches the same clipped
   endpoint. Use full-width arithmetic for larger spans. The inputs,
   costs and visited keys remain `u128`.
   Use the cost contrasts to propose a new center. Continue from it
   even when it loses. Keep the best measurement over all searches.
   With b completed batches, set `t = 17b/D`.

   * For ordinary starts after 64 or 384 calls, draw new signed columns each
     batch. Divide the probe radius of 0.035 span and root mean square
     step of `0.09 × sqrt(16/D)` span by `1 + 2t`.
   * For an ordinary start after 256 calls, spread the shuffled axes evenly
     across the columns. Within each column, vary the relative signs
     using a second Walsh pattern over 16 batches. Draw new random
     signs for each cycle. Divide the radius of 0.045 span and step
     of `0.14 × sqrt(16/D)` span by `1 + 4t + 4 × max(0, t − 1)`.
     When a flat fourth window advances a scheduled 384-call switch,
     use the same decay with coefficients 0.04 and 0.12 and a 64-batch
     cycle. Use the ordinary 16-batch settings after the strong initial
     gain and stall.
     For a slowing sweep at 384, extend the sign cycle to 64 batches
     to distinguish up to 64 axes within each column.
   * For falling record counts or renewed gains after 384 calls, use the
     balanced schedule and decay above with radius numerator 0.05
     and step numerator `0.125 × sqrt(16/D)`. Use 32 batches per cycle
     for falling record counts and 64 for renewed gains.
     For the later slowdown or the two bursts after a flat window,
     use 32 batches per cycle with radius numerator 0.035 and step
     numerator `0.12 × sqrt(16/D)`.
   * When starting at the best measured input, use balanced signs over
     16 batches with the same decay. The radius and step coefficients
     are 0.015 and 0.09 through 512 axes and 0.05 and 0.14 above that.
     For the infrequent progress rule at 128 calls, use 0.05 and 0.12.
     For the isolated axis gain with range at most 4P, use 0.035
     and 0.12 at either size.
     The step coefficient multiplies `sqrt(16/D)`.

   Normally measure each center. For a start after 64 calls, if the
   best first-batch probe beats the midpoint but loses to the prior
   winner, use the first center only to generate probes. Spend the
   saved call on a provisional step by call 128. Subtract the mean
   of the first 13 costs in the fourth batch and give the three unseen
   rows zero weight. The provisional step can win. Its cost stays out
   of the full 16-row fit that sets the next center.

   For an ordinary start after 64 calls above 512 movable axes, check
   for a corner that beat the midpoint and a later winner from calls
   14–64. If all 16 first probes lost to the midpoint and one to three
   beat the measured fit, start batch two halfway from the midpoint
   to that winner. Retain the batch count and use balanced signs over
   16 batches, the 256-call decay and coefficients 0.035 and 0.12.

   For an ordinary start after 64 calls above 512 dimensions, keep
   a winning fourth-batch preview at call 128 if both the second
   and third measured centers improved on the pre-switch winner,
   the third beat the second, and both lost to the best probe of
   batch two. All third-batch probes must lose to the second center.
   Require the full fourth center to beat the second probe winner.
   At call 133, start from the preview with balanced signs and
   coefficients 0.04 and 0.12 over 16 batches. Retain the batch
   count. If the partial fit was flat and skipped the preview, an
   ordinary probe at call 128 cannot trigger this change.

   For an ordinary start at call 65 above 512 movable axes, check
   whether the best cost through call 64 was first reached on calls
   57–64. The first two batches must both lose to this winner, with
   the same number of probes beating the midpoint in each batch,
   either zero or one. Require the second fitted center to beat the
   midpoint and all 32 probes. The third center must beat the second
   and its own probes. Wait until three full fitted centers have
   been measured. If the first was provisional, require a measured
   preview and a fourth full center that beat the third. Skip this
   check when the second center was deferred. Start the next batch
   around the best measurement so far, retaining the batch count.
   Use balanced signs over 64 batches, coefficients 0.035 and 0.14,
   and the decay of the 256-call switch.

   For starts other than the 256-call switch, check the first two batches of
   probes. If all 32 cost more than the best point before the switch
   and fewer probes beat the midpoint in the second batch, use the
   second center without measuring it. This advances later trials by
   one call, including the provisional step when present. Spend the
   saved call after the last complete batch that fits within the
   smallest power of two at least D, counting from the start of the
   entire search. Try the coordinate-wise midpoint of the latest center
   and the one four batches earlier. Skip it if already measured.
   Resume the same sequence from the latest center. The extra trial
   can win or stop the run, and stays out of every batch fit.

   Above 512 axes, review an ordinary delayed start at call 385
   after two complete random batches. Require a winner from calls
   369–384 that still leads, and at most eight first probes beating
   the midpoint. If both centers improved in turn from the midpoint
   but the second gained less than the integer part of one eighth
   of the winner’s gain, start halfway from the midpoint to that
   winner. Use coefficients 0.045 and 0.14 over 16 batches.

   After an ordinary delayed start at call 385 with more than 384 movable axes,
   check the first three centers if all three were measured and the
   best point still predates the switch. If the second center costs
   strictly less than both neighbors, start the fourth batch there.
   Use the balanced columns, step and decay of the 256-call switch
   with the original radius numerator of 0.035. Keep the batch count
   and draw fresh signs for the remainder of the cycle. Returning to
   a measured center costs no extra call.

   Above 512 axes, the same three measured batches can also reveal a
   reversal in the best probes while the fits keep improving. Require
   the pre-switch winner to lead and the second probe winner to beat
   the third. In ascending cost order the next points must be the third
   fit, first probe winner, second fit and first fit, with no ties.
   Keep the third fit and switch to balanced signs over 16 batches
   with coefficients 0.045 and 0.14.

   Above 512 axes, check any delayed start after four measured batches
   if the pre-switch winner still leads. Require one to three probes
   in the first batch to beat the initial midpoint and a strictly
   better probe winner in each of the next two batches. If the fourth
   center improved on the third while the best probe got worse, keep
   the fourth center only if it beat all its probes. Otherwise return
   to the measured winner. For this change use balanced columns, a
   64-batch cycle, the 256-call decay and coefficients 0.05 and 0.14.

   Also check for broader support when the directions are still random
   and the same pre-switch winner leads. At least eight first probes must
   beat the midpoint. Require both the count and the best probe to
   improve strictly in batches two and three. If the best probe or the
   fit then gets worse in batch four, apply the same center choice and
   64-batch cycle with coefficients 0.04 and 0.12.

   For a 32-batch sign cycle, check a delayed search after six measured
   batches if the pre-switch winner still leads. Require six strictly
   improving centers. If the fifth fit lost to its probes, the sixth
   won and the best probe got worse, keep the sixth center. Draw fresh
   signs and narrow the probe radius to coefficient 0.035 with step
   coefficient 0.125 and a 32-batch cycle.

   Above 512 axes, check again after eight full batches when the
   local winner still leads and no fit was deferred. Require three
   strictly improving probe winners, each beating its fitted center.
   The second must fall short of recovering half the local gain from
   the box midpoint. The third must exceed that halfway mark. If both
   the seventh and eighth fits beat their own probes, keep the eighth
   center and draw new balanced signs. Use a 64-batch cycle with
   coefficients 0.04 and 0.14.

   Above 512 axes, review delayed starts after `ceil(D/64)` complete
   batches, about a quarter probe per axis. Include random directions
   and 16-batch cycles only, with no deferred center. If calls 129–192
   set no records and each of the latest two fitted centers set a
   record, keep the latest center. Use balanced signs over 64 batches,
   the 256-call decay and coefficients 0.035 and 0.09.

   Above 512 axes, review these delayed starts again after
   `ceil(D/32)` batches, about half a probe per axis. Include a search
   that returned to the second center. Exclude starts with long sign
   cycles or a deferred center. Require the current winner to come
   from the joint search. Check for a burst of progress followed by a
   reversal in its first eight batches. None of the first six may
   beat the local winner. Batch seven must improve on the best of
   those six by more than one eighth of the local gain from the
   midpoint. Batch eight must lose to batch seven.

   If the running minimum fell by less than half as much over the last
   four batches as over the preceding four, regroup now. Keep the
   latest center, use balanced signs over 16 batches and the 256-call
   decay with coefficients 0.04 and 0.12. Otherwise allow four more
   batches before regrouping with a 64-batch cycle. Use coefficients
   0.06 and 0.15 if the latest center won, or 0.04 and 0.10 otherwise.

   With more than 512 movable axes and an ordinary start at call 65,
   check whether the measured second center lost to its best probe.
   Two patterns warrant a switch to balanced columns at this point.
   Both use the 256-call decay and radius numerator 0.035.

   * If every trial since the switch lost to the initial midpoint,
     return to the measured winner. Use a 64-batch sign cycle and
     step coefficient 0.14.
   * If exactly two of the 32 probes beat the midpoint, require a new
     record in the second batch and a second center better than the
     midpoint. When both centers were measured, move halfway from the
     second center to the winner. If the first was provisional, keep
     the second. Use a 32-batch cycle and step coefficient 0.125.

   If directions are still random after three batches, check for
   disagreement between the probes and the fit. Require a strictly
   lower best probe cost in each of the first three batches. The
   second and third centers must have been measured. The third center
   must lose to the best probe in its own batch.

   If the second center fails to beat the pre-switch winner, check
   whether each of the first three batches improved on the midpoint
   with at most four such probes in the second batch. Require the
   third batch's best probe to beat the pre-switch winner while
   gaining less than half the range on calls 14–64 from the midpoint.
   Finish any pending provisional step and its batch. Regroup halfway
   between the latest measured center and the incumbent. Use balanced
   columns, a 16-batch sign cycle, the 256-call decay, radius numerator
   0.035 and step numerator `0.12 × sqrt(16/D)`.

   If the second center beats the pre-switch winner, apply a different
   check for reversal. The third must lose to the
   second center, the best measurement before that center and the
   best probe in its own batch. Also require the third center to
   retain less than half the cost reduction from the initial midpoint
   to the better of the second center and the best third-batch probe.
   If all conditions hold, finish the batch containing call 256.
   Start batch 13 at the latest center with balanced columns and
   fresh signs. Use the 256-call decay,
   radius numerator 0.035 and step numerator `0.12 × sqrt(16/D)`.
   Batch 13 starts at call 269 when all centers are measured or
   the provisional evaluation uses the saved call. A zero provisional
   direction can bring it forward by one call.

   At the end of batch four, if directions are still random, check
   for a weak start. Require one to three probes in the first batch
   beating the midpoint and a third center that lost to its own
   best probe. If both initial centers were skipped and the pre-switch
   winner still leads, check for an improving best probe in batch two.
   If the third center beat the second probe winner and the fourth
   center lost to the third, start halfway between the fourth center
   and the incumbent. Keep the scheduled blend and use the balanced
   settings of batch 13.

   If the best probe got worse in batch two, check the following.

   * If both initial centers were skipped, every second-batch probe
     must cost more than the midpoint. If the pre-switch winner still
     leads, use the balanced 256-call settings with coefficients 0.045
     and 0.14. If the third fit beat the first batch's best probe and
     the fourth fit set a record, use a 32-batch cycle with coefficients
     0.035 and 0.125. Both keep the latest center and pending blend.
   * With a measured second center, it must lose to its own best
     probe and to the third center. If the first center was skipped,
     require a still worse third probe winner and no new incumbent.
     Start halfway between the fourth center and the incumbent.
     If the first center was measured, require the second center
     to lose to the first and the fourth to set a record. Keep that
     fourth center. Both paths use the balanced settings of batch 13.

   For a random start after 64 calls above 512 axes, check after
   `ceil(D/64)` batches if all fitted centers were measured. Exactly
   one first-batch probe must have beaten the midpoint. It must also
   have beaten the pre-switch winner and every second-batch probe.
   If both latest fits set records, keep the latest center and use
   balanced signs with coefficients 0.04 and 0.12 over 64 batches.

   If the first center was provisional and the next two were measured,
   also check for these patterns while directions are still random.
   Keep the latest center and use the same balanced settings as batch 13
   unless a different cycle is given.

   * After six batches, the pre-switch winner still stands. The second
     center beat all three initial probe winners, then the third center
     lost to all three.
   * After eight full batches including the extra preview, require
     a new record at the eighth center. One to three first probes beat
     the midpoint. The best probe improved in batch two, then got worse
     in batch three as fewer probes beat the midpoint. The second fit
     beat its own probes but lost to the local winner. The third fit
     beat that winner. Use 32 batches with coefficients 0.035 and 0.125.
   * After `ceil(D/32)` batches, require fewer than four first-batch
     probes to have beaten the midpoint. The second center must have
     beaten the midpoint and the third must have beaten the second.
     If the gain on the initial joint trials was at most P, regroup
     only if the four latest measured centers show three consecutive
     strict cost increases. A tie breaks that sequence.
   * At the same review, with the same early probe and center checks
     and an initial joint gain above P, look for either of two patterns.
     In the first, the second probe winner lost to the first, fewer
     than eight third-batch probes beat the midpoint and the third
     center lost to the pre-switch winner. In the second, the third
     probe winner lost to the second after more than eight second-batch
     probes beat the midpoint.

   Four batches after the half-probe review, reconsider a provisional
   start with random directions and an initial joint gain above P.
   Require a record at the latest center, fewer than eight first probes
   beating the midpoint and at least as many such probes in the third
   batch as in the second. Both the second and third centers must beat
   the midpoint. Keep the new record and use the balanced decay if
   either condition holds.

   * Just one first probe beat the midpoint and the third fit set a
     record. Use coefficients 0.03 and 0.12 over 16 batches.
   * The second fit retained less than half the gain of its best
     probe. The third batch had a worse best probe and its center
     lost to the first probe winner. Use coefficients 0.04 and 0.125
     over 64 batches.

   For starts at 64 with more than 512 movable axes, check completed
   batches that still use random directions after the earlier reviews.
   Count support as the number of probes that beat the box midpoint.
   Compare a fit to the best probe in its batch separately. These
   checks spend no calls and keep the current batch number for decay.

   * When the midpoint is at least as good as both corners and
     both joint trials lost to all three anchors, check the first
     measured fit. If it beat every probe but lost to the midpoint,
     return to a winner from calls 49–64. Use coefficients 0.035
     and 0.12 over 16 batches.
   * After a provisional first fit, check for at least two supporting
     first probes and more than twice that many supporting second
     probes, still fewer than eight. The first probe winner must
     retain less than half the local winner’s gain. If the second
     center beat every second probe but lost to the first probe
     winner, return to the leading local winner. Use coefficients
     0.04 and 0.12 over 64 batches.
   * If the preview at call 128 still leads after the fourth fit,
     check for a provisional first fit and this strict order from
     best to worst cost. The fourth fit beats the second fit, which
     beats the local winner, followed by the third fit and the
     second and third probe winners. Start halfway from the preview
     to the fourth fit with coefficients 0.04 and 0.12 over 64 batches.
   * If all first probes lost to the midpoint but the first fit beat
     it, compare the gain to the local winner's gain. If the fit
     retained less than half and the winner came on call 64,
     start halfway from the first fit to that winner with 0.035
     and 0.12 over 16 batches. For winners from calls 49–63,
     require the initial joint gain to exceed P and the first fit
     to beat both initial joint trials. Return to the winner
     with coefficients 0.05 and 0.125 over 64 batches.
   * After two measured fits, consider a first batch entirely worse
     than the midpoint, fewer than 16 improvements on the midpoint
     in calls 14–64, and at most four supporting second probes. The
     second probes must beat the previous local best and their fit
     must beat the midpoint. Keep a record fit with coefficients
     0.035 and 0.12 over 16 batches. If the fit lost to its probes
     and at least three supported it, start halfway back to the
     winner with 0.045 and 0.14 over 64 batches.
   * If all 48 probes in the first three batches and the first
     fit lost to the midpoint but the next two fits set records,
     revisit after six complete batches. If the sixth fit lost
     to the fifth, return to the best measured input with 0.04
     and 0.12 over 64 batches.
   * After a skipped first fit, check for weak support and a fourth
     fit worse than both its partial estimate and the third fit.
     If the sixth fit approaches the local best from above, use
     0.045 and 0.14 over 64 batches. The check accounts for a
     skipped second fit when locating the preview.
   * With a skipped first fit and a measured second fit, a single
     supporting first probe can precede a record in batch two. If the
     preview at call 128 strictly beat every other point through batch
     four and the sixth fit lost to the fourth, start halfway from the
     sixth fit to the winner with 0.04 and 0.12 over 64 batches.
   * With the same fit schedule, suppose the second probe winner
     improves on the first but still loses to the local winner. If
     both batches have equal support of one or two, check the third.
     If the best probe got worse and the second fit beat the midpoint
     but the third lost to it, keep the third fit and use 0.04 and
     0.14 over 32 batches. Still take the preview at call 128. If the
     fit in batch two beat its own probes and the next fit got worse,
     a record fit at batch 12 can instead start a 64-batch cycle with
     0.04 and 0.12.
   * With a skipped first fit and a measured second, check for
     fewer than four supporting first probes and strictly increasing
     support through batch three. Suppose a second probe beat the
     local winner, the second fit lost to it, and the third fit
     beat it. If the third probe winner improved, still beat its fit
     and had at most four supporting probes, keep the fit with
     0.035 and 0.14 over 64 batches. If the third fit fell between
     the second probe winner and a worse third probe winner, use
     0.045 and 0.14 over 16 batches. Retain the preview at call 128.
   * With the same fit schedule, if both first batches had equal
     support of one or two and the second probe winner was worse,
     require the second fit to beat the local winner. The third
     fit must beat the second fit and all its own probes, then the
     preview and full fourth fit must each improve on the preceding
     fit. Keep a record fourth fit with 0.04 and 0.12 over 64 batches.
   * If at least eight first probes supported the move, the second
     probe winner improved but still lost to the local winner, and
     the best probes then worsened twice, count the preview among
     the fourth probes. Also require strictly improving fits from
     batch two through four. If the fit at batch 15 is still the winner
     after batch 16, keep the latest fit with 0.04 and 0.14 over
     32 batches. This also requires skipping only the first fit.
   * If the second fit was measured and the best probe improved in
     each of the first three batches, look for confirmation in the
     fourth fit or a sparse start followed by a stall or a record
     at the 12th or 16th batch. The exact support and ordering checks
     are in `Projection::review_early`. Use 0.04 and 0.12 over 64
     batches when confirmed.

   When converting nonnegative step sizes to integer offsets, use a
   64-bit conversion followed by widening for amounts below 2⁶⁴.
   Convert amounts at or above that boundary directly to 128 bits.
   Each proposal keeps its original rounding or truncation rule.

   A repeated regular proposal or zero direction in a completed batch ends
   the joint search and restores local fitting. The search can stop
   anywhere in a group. Only measured candidates can win.
5. With 2–287 movable coordinates, a [region search](../toolchain/learn/regions.mkt)
   uses the block fit as one of its moves. The fit usually probes within
   a twentieth of a span of its best input, so on its own it tends to
   stay in the well it starts in. The region search adds three moves.

   * **Search single axes.** Keep the measured costs along each axis
     through the best input. Between two neighbors, descend from both
     at a rate taken from the nearby slopes. The two descents meet at
     the lowest cost those slopes allow. The steepest slope on the axis
     also counts, scaled by the width of the interval over the widest
     one. An unmeasured end is probed two thirds of the way out.
     Evaluate the point with the largest predicted gain over all axes,
     so an axis without any response costs nothing further. When
     the best input moves, carry the costs over as if the axes added
     up. Drop them on an axis if a new measurement misses the
     prediction by more than 0.3 of that axis's cost range. Each axis
     keeps at most 64 points.
   * **Follow a valley.** After each pass over the groups, extend the
     move from an earlier best input to the current one. Both lie on the
     floor of a narrow valley, while a group step crosses it. Double
     the move while the cost falls, then fit a parabola, for at most
     three calls.
   * **Open another region.** Compare the best cost whenever the calls
     spent in a region double. If the latest half brought at most 1% of
     the region's improvement, descend from a new uniform point. After
     that region also stalls, return to the best input overall. Then
     keep alternating.

   Measured gain per call picks the next move. With up to 16 axes the
   search opens with 2(D + 1) calls on single axes. In larger boxes it
   starts with the block fit, since that many calls would delay
   the descent on a smooth cost. After a pass that adds at most an eighth
   of the improvement so far, it tries single axes for 2(D + 1) calls.
   They continue for as many again while they beat the last pass. Each
   later pass competes with the last axis search in the same way. No rule
   looks at the budget, the ceiling or the kind of objective.
6. A hash table maps each weighted sum of offsets modulo 2¹²⁸ to
   an initial slot for duplicate detection. The weights are successive odd
   integers starting at one. For N equal spans, the initial midpoint
   and corner keys use the sum of the weights, N². For a changed group,
   weight each changed coordinate's wrapping difference once.
   For a fitted center with equal spans below 2⁴⁸ and at most 2,048
   coordinates, every weight is below 2¹². Each group of 16 weighted
   terms fits in a 64-bit sum. Widen the group sums to 128 bits
   before adding them. Longer, mixed and larger boxes keep the
   general wrapping sum.

   Start with eight slots per planned call, rounded up to a power
   of two and capped at 1,024 slots. A slot holds a
   one-based observation index or zero if vacant. On a collision,
   advance by one slot, then two, then three and so on, wrapping at
   the table size. This visits every slot. Compare saved sums first
   and check full inputs on a match. The first vacancy proves absence
   because entries are never deleted. Insert there unless the table
   is half full, in which case double it and reinsert the saved sums.
   Proposal order is independent of the hash table's iteration order.
   Allocate the mixed-radix cursor only on fallback. It can always
   produce an unseen point or detect exhaustion. On a supplied
   pool, start with row zero and update the nearest measured neighbor
   of every unused row after each call.
7. The interpreter evaluates every selected point. A failed call aborts.
   Only a measured hit, the output type minimum, exhaustion or the budget
   ends a successful search for a low value. With a requested ceiling,
   missing it produces a report and status 1.

The model uses floating point for distance and proposal scores and for
a parabolic displacement. It computes integer differences before conversion.
The domain, arguments, output ordering, threshold checks and final result
stay exact. Adjacent large integers remain distinct. A poor proposal can
waste a call but cannot manufacture a low result.

For B evaluations and D coordinates, the full observation log still takes
O(BD) storage. The duplicate index adds O(B) entries. With bounded groups,
bounded history for line proposals and few key collisions, the box search
takes O(BD) expected work excluding objective calls. Adversarial collisions
can still force O(B²D) exact comparison work. On P supplied rows, the
nearest-neighbor updates take O(BPD) work and the feature table takes
O(PD) space in addition to the actual data. A large pool with a cheap
objective can be faster to scan directly.

## Reuse the Makoto solvers

For machine integers, encode coordinates and costs as unsigned offsets
from their type minima. Each span is an inclusive maximum. A full-width
axis has span `u128::MAX`. Keep the measurements in order, with one
flat row of coordinates per cost.

Start with [`minimize::new`](../toolchain/learn/minimize.mkt) and request
one point at a time with `minimize::next`. Read coordinate `j` from the
output buffer with [`point::get`](../toolchain/learn/point.mkt). Append the
point and its measured cost together. Check `minimize::stop` before the
next request. The [full-width example](../toolchain/learn/minimize.mkt)
recovers four hidden shifts, including one at `u128::MAX - 61`.

Use [`history::predict`](../toolchain/learn/history.mkt) to estimate the
cost of another point. It searches the entire history. Equal distances
favor the earliest measurement. Empty or mismatched inputs give `None`.
An estimate never counts as an evaluation.

```makoto
let estimate = history::predict(&spans,&points,&costs,&query);
```

For a fixed list of candidates, [`pool::next`](../toolchain/learn/pool.mkt)
returns the original row index. Measure the object at that index even if
another row has identical features. Use `pool::predict` with the original
feature table and the costs in measurement order.

Arbitrary-precision searches use signed values in their original units.
The [box solver](#checking-resumed-box-searches) supports open endpoints.
For an [exact candidate search](#checking-candidate-searches) without
a guide or prior measurements, call `candidates::new` and go straight to
`candidates::next`. The [tests](../toolchain/learn/big/candidate_tests.mkt)
show how to record each response, check the stop reason and recover the
winning row index.

## Integer widths and difficult objectives

The [integer benchmark](../examples/learn-minimize/scaling/ranges/README.md)
repeats the same hidden shifts across 8, 16, 32, 48, 64 and 128 bits
and a mixed box with one pinned axis. It measures the first call that
closes 50%, 90% or 99% of the gap from the midpoint to zero. Each run
uses an explicit ceiling and checks its measurements against an
untargeted search. A miss costs the full 256 calls.

```sh
work=$(mktemp -d)
sh toolchain/learn/build.sh target/toolchain/makoto-seed "$work/minimize"
"$work/minimize" --ranges |
    examples/learn-minimize/scaling/ranges.sh -
```

At the 90% target, Learn reached all 384 one-dimensional wells, 344 of
448 eight-dimensional wells and 418 of 448 ridges. The terraced objective
gave 448 of 448. The previous solver reached 24 wells and 364 ridges. The
hidden point was found only on the eight-bit domain, where 256 distinct
queries cover every possible input.

A second benchmark covers [30 landscapes and two hopeless controls](../examples/learn-minimize/scaling/regions/README.md)
on 2 to 128 axes with up to 1,024 calls, including rotated valleys,
deceptive basins, jumps, plateaus and interacting axes. Eight of the
formulas were run only once, after the last change to the solver. On
those 1,296 cases Learn closed 90% of the gap on 1,046, the previous
solver on 970 and uniform random search on 346. The report lists where
the new search does worse.

```sh
work=$(mktemp -d)
sh toolchain/learn/build.sh target/toolchain/makoto-seed "$work/minimize"
"$work/minimize" --landscapes > landscapes.csv
```

## Arbitrary-precision benchmark

The [benchmark](../crates/makoto-learn/examples/minimize_big.mkt) compares
three searches with 256 calls each. *Random* samples uniformly between two
bounds and picks a random scale for open sides. *Previous* runs an
[independent port of the earlier search](../crates/makoto-learn/examples/minimize_big/legacy.mkt).
*Current* uses the [joint search](../toolchain/learn/big/joint.mkt)
described above.

There are 5,796 instances with a minimum, 12 for each family, dimension and
width. The widths are 8, 64, 128, 256, 1,024, 4,096 and 16,384 bits. Domains
are open, open on one side or bounded. Each instance hides its minimum and
adds an unknown floor to the cost. No search receives a threshold.
`rounded` is a tilted quadratic divided by a constant, as integer code often
does. `ripples` adds a small remainder term to one.

Each cell gives the share of instances solved, then the median and the 90th
percentile of the calls needed. `>` means more than 256. "99%" closes 99% of
the gap between the first cost and the minimum. "Exact" is the minimum.

The policies and constants were tuned on other seeds of the same families,
so the results say little about other kinds of objectives. Two earlier
held-out sets were scored and read before the final version. Each exposed a
defect. A test that moved two coordinates the same way took a term like
`|x + y|` for two separate ones. Later, a cost divided by a constant hid its
quadratic shape from differences between adjacent integers. Both fixes were
tuned on the tuning seeds, and `rounded` and `ripples` were added there. The
earlier sets are now called `seen` and `seen-too`. These tables use a fourth
set, scored once.

| Family | Random, 99% | Previous, 99% | Current, 99% | Random, exact | Previous, exact | Current, exact |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| quadratic | 11%, >, > | 100%, 12, 32 | 100%, 8, 18 | 1%, >, > | 100%, 12, 32 | 100%, 8, 18 |
| distance | 4%, >, > | 99%, 19, 63 | 100%, 8, 18 | 1%, >, > | 99%, 20, 64 | 100%, 8, 18 |
| asymmetric | 6%, >, > | 51%, 223, > | 100%, 21, 42 | 1%, >, > | 16%, >, > | 100%, 21, 42 |
| kinks | 6%, >, > | 57%, 152, > | 100%, 33, 77 | 0%, >, > | 10%, >, > | 100%, 39, 88 |
| waves | 10%, >, > | 99%, 12, 32 | 98%, 9, 31 | 1%, >, > | 10%, >, > | 39%, >, > |
| rotated | 18%, >, > | 79%, 28, > | 99%, 16, 50 | 0% | 4%, >, > | 99%, 23, 50 |
| crossed | 1%, >, > | 75%, 84, > | 91%, 54, 227 | 0%, >, > | 7%, >, > | 91%, 60, 236 |
| valley | 9%, >, > | 82%, 48, > | 92%, 44, 220 | 0% | 2%, >, > | 63%, 173, > |
| parabola | 17%, >, > | 63%, 27, > | 72%, 43, > | 0% | 0% | 36%, >, > |
| steps | 13%, >, > | 40%, >, > | 78%, 95, > | 12%, >, > | 40%, >, > | 73%, 99, > |
| penalty | 6%, >, > | 57%, 163, > | 75%, 112, > | 1%, >, > | 11%, >, > | 63%, 163, > |
| quartic | 21%, >, > | 88%, 48, > | 100%, 17, 38 | 1%, >, > | 10%, >, > | 100%, 17, 38 |
| needle | 4%, >, > | 5%, >, > | 1%, >, > | 0%, >, > | 1%, >, > | 1%, >, > |
| rounded | 18%, >, > | 82%, 40, > | 95%, 20, 117 | 0%, >, > | 4%, >, > | 84%, 47, > |
| ripples | 15%, >, > | 82%, 32, > | 95%, 17, 72 | 0% | 1%, >, > | 51%, 144, > |

The current search is not better everywhere.

* With eight inputs the previous search closes 99% of the gap more often for
  `crossed`, `valley` and `parabola`. It also finds more one-dimensional
  needles. It often needs fewer median calls for the 99% level of `valley`
  and `parabola`, but rarely reaches their exact minimum. For `waves` it
  closes 99% of the gap about as often.
* Neither search finds a needle beyond one input except by luck.
* `waves` with eight inputs has thousands of local minima. The current
  search found the best one in 2% of instances. `parabola`, `penalty` and
  `valley` with eight inputs reach the exact minimum in 4%, 8% and 10%.
* Roughness hides the exact minimum. `ripples` gets within 1% in 95% of
  instances and reaches the minimum in 51%.

| Family | Inputs | Previous, 99% | Current, 99% | Previous, exact | Current, exact |
| --- | ---: | ---: | ---: | ---: | ---: |
| quadratic | 1 | 100%, 4, 5 | 100%, 4, 5 | 100%, 4, 5 | 100%, 4, 5 |
| quadratic | 2 | 100%, 8, 9 | 100%, 6, 7 | 100%, 8, 9 | 100%, 6, 7 |
| quadratic | 3 | 100%, 12, 13 | 100%, 8, 9 | 100%, 12, 13 | 100%, 8, 9 |
| quadratic | 5 | 100%, 20, 20 | 100%, 12, 13 | 100%, 20, 21 | 100%, 12, 13 |
| quadratic | 8 | 100%, 32, 32 | 100%, 18, 19 | 100%, 32, 33 | 100%, 18, 19 |
| distance | 1 | 100%, 4, 6 | 100%, 3, 4 | 100%, 4, 6 | 100%, 4, 5 |
| distance | 2 | 99%, 8, 16 | 100%, 6, 6 | 99%, 14, 16 | 100%, 6, 6 |
| distance | 3 | 96%, 20, 32 | 100%, 8, 8 | 96%, 24, 35 | 100%, 8, 8 |
| distance | 5 | 99%, 32, 53 | 100%, 12, 12 | 99%, 40, 59 | 100%, 12, 12 |
| distance | 8 | 99%, 32, 67 | 100%, 18, 18 | 99%, 64, 101 | 100%, 18, 18 |
| asymmetric | 1 | 99%, 4, 23 | 100%, 3, 6 | 45%, >, > | 100%, 7, 7 |
| asymmetric | 2 | 73%, 61, > | 100%, 17, 18 | 13%, >, > | 100%, 17, 18 |
| asymmetric | 3 | 55%, 186, > | 100%, 21, 25 | 13%, >, > | 100%, 21, 25 |
| asymmetric | 5 | 25%, >, > | 100%, 30, 42 | 7%, >, > | 100%, 30, 42 |
| asymmetric | 8 | 2%, >, > | 100%, 42, 45 | 0% | 100%, 42, 45 |
| kinks | 1 | 99%, 10, 33 | 100%, 8, 12 | 26%, >, > | 100%, 11, 15 |
| kinks | 2 | 86%, 43, > | 100%, 24, 29 | 13%, >, > | 100%, 27, 36 |
| kinks | 3 | 71%, 156, > | 100%, 32, 39 | 10%, >, > | 100%, 38, 50 |
| kinks | 5 | 25%, >, > | 100%, 49, 62 | 0% | 100%, 58, 72 |
| kinks | 8 | 2%, >, > | 100%, 76, 88 | 0% | 100%, 88, 109 |
| waves | 1 | 99%, 4, 7 | 100%, 5, 7 | 25%, >, > | 90%, 42, 233 |
| waves | 2 | 100%, 8, 19 | 100%, 7, 26 | 11%, >, > | 60%, 172, > |
| waves | 3 | 100%, 12, 24 | 99%, 9, 35 | 10%, >, > | 30%, >, > |
| waves | 5 | 100%, 20, 53 | 98%, 13, 65 | 6%, >, > | 12%, >, > |
| waves | 8 | 96%, 32, 74 | 94%, 19, 122 | 0% | 2%, >, > |
| rotated | 2 | 96%, 5, 8 | 100%, 7, 8 | 15%, >, > | 100%, 8, 17 |
| rotated | 3 | 85%, 8, > | 98%, 10, 15 | 0% | 98%, 12, 24 |
| rotated | 5 | 69%, 159, > | 100%, 23, 40 | 0% | 100%, 23, 40 |
| rotated | 8 | 68%, 152, > | 100%, 47, 72 | 0% | 100%, 47, 72 |
| crossed | 2 | 58%, 36, > | 100%, 21, 39 | 10%, >, > | 100%, 24, 41 |
| crossed | 3 | 74%, 43, > | 99%, 30, 73 | 8%, >, > | 99%, 34, 77 |
| crossed | 5 | 87%, 68, > | 96%, 58, 152 | 7%, >, > | 96%, 60, 171 |
| crossed | 8 | 81%, 132, > | 70%, 195, > | 1%, >, > | 69%, 204, > |
| valley | 2 | 65%, 9, > | 99%, 19, 37 | 4%, >, > | 99%, 73, 106 |
| valley | 3 | 73%, 25, > | 100%, 31, 67 | 5%, >, > | 93%, 139, 239 |
| valley | 5 | 92%, 56, 116 | 95%, 59, 199 | 0% | 50%, 254, > |
| valley | 8 | 98%, 64, 125 | 75%, 116, > | 0% | 10%, >, > |
| parabola | 2 | 61%, 9, > | 98%, 7, 204 | 0% | 83%, 67, > |
| parabola | 3 | 65%, 9, > | 71%, 9, > | 0% | 30%, >, > |
| parabola | 5 | 65%, 17, > | 67%, 43, > | 0% | 29%, >, > |
| parabola | 8 | 61%, 32, > | 52%, 187, > | 0% | 4%, >, > |
| steps | 1 | 45%, >, > | 95%, 15, 31 | 44%, >, > | 95%, 15, 38 |
| steps | 2 | 43%, >, > | 98%, 48, 125 | 43%, >, > | 96%, 54, 153 |
| steps | 3 | 43%, >, > | 87%, 85, > | 43%, >, > | 83%, 86, > |
| steps | 5 | 36%, >, > | 60%, 177, > | 36%, >, > | 52%, 224, > |
| steps | 8 | 33%, >, > | 49%, >, > | 33%, >, > | 37%, >, > |
| penalty | 1 | 81%, 18, > | 100%, 16, 50 | 29%, >, > | 100%, 24, 62 |
| penalty | 2 | 77%, 53, > | 95%, 55, 177 | 14%, >, > | 94%, 71, 211 |
| penalty | 3 | 71%, 109, > | 87%, 106, > | 10%, >, > | 79%, 144, > |
| penalty | 5 | 44%, >, > | 67%, 217, > | 4%, >, > | 33%, >, > |
| penalty | 8 | 10%, >, > | 25%, >, > | 0% | 8%, >, > |
| quartic | 1 | 52%, 255, > | 100%, 6, 7 | 35%, >, > | 100%, 6, 7 |
| quartic | 2 | 95%, 35, 119 | 100%, 13, 16 | 11%, >, > | 100%, 13, 16 |
| quartic | 3 | 96%, 47, 73 | 100%, 17, 21 | 2%, >, > | 100%, 17, 21 |
| quartic | 5 | 98%, 68, 81 | 100%, 25, 28 | 0% | 100%, 26, 28 |
| quartic | 8 | 100%, 96, 120 | 100%, 38, 41 | 0% | 100%, 38, 41 |
| needle | 1 | 23%, >, > | 5%, >, > | 5%, >, > | 5%, >, > |
| needle | 2 | 0% | 0% | 0% | 0% |
| needle | 3 | 0% | 0% | 0% | 0% |
| needle | 5 | 0% | 0% | 0% | 0% |
| needle | 8 | 0% | 0% | 0% | 0% |
| rounded | 2 | 95%, 5, 21 | 100%, 8, 10 | 18%, >, > | 99%, 17, 31 |
| rounded | 3 | 88%, 13, > | 99%, 11, 20 | 0% | 96%, 25, 141 |
| rounded | 5 | 80%, 96, > | 94%, 26, 110 | 0% | 75%, 47, > |
| rounded | 8 | 67%, 159, > | 88%, 50, > | 0% | 65%, 95, > |
| ripples | 2 | 94%, 5, 12 | 100%, 8, 8 | 5%, >, > | 80%, 17, > |
| ripples | 3 | 90%, 9, 247 | 99%, 10, 17 | 0% | 56%, 51, > |
| ripples | 5 | 77%, 73, > | 92%, 26, 175 | 0% | 46%, >, > |
| ripples | 8 | 64%, 141, > | 90%, 50, 210 | 0% | 24%, >, > |

### Scaling with magnitude and dimension

The number of calls barely depends on the width. The time for the search
itself does, because the numbers grow. It is the median over all families in
milliseconds and excludes the cost of a call to an expensive function. The
machine was shared and heavily loaded.

| Bits | Random, 99% | Previous, 99% | Current, 99% | Previous, exact | Current, exact | Previous, ms | Current, ms |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 14%, >, > | 75%, 45, > | 87%, 30, > | 40%, >, > | 79%, 42, > | 0.41 | 0.15 |
| 64 | 11%, >, > | 71%, 40, > | 87%, 22, > | 23%, >, > | 74%, 47, > | 0.81 | 0.36 |
| 128 | 10%, >, > | 70%, 44, > | 86%, 22, > | 21%, >, > | 73%, 43, > | 0.91 | 0.47 |
| 256 | 10%, >, > | 69%, 44, > | 86%, 23, > | 20%, >, > | 73%, 47, > | 1.00 | 0.66 |
| 1024 | 10%, >, > | 70%, 44, > | 86%, 22, > | 18%, >, > | 73%, 47, > | 2.22 | 1.78 |
| 4096 | 10%, >, > | 68%, 51, > | 86%, 24, > | 18%, >, > | 72%, 47, > | 69.32 | 33.68 |
| 16384 | 10%, >, > | 67%, 53, > | 85%, 23, > | 17%, >, > | 71%, 47, > | 512.98 | 379.15 |

| Inputs | Random, 99% | Previous, 99% | Current, 99% | Previous, exact | Current, exact | Previous, ms | Current, ms |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 30%, >, > | 78%, 7, > | 89%, 6, > | 45%, >, > | 88%, 8, > | 6.89 | 0.24 |
| 2 | 16%, >, > | 76%, 14, > | 93%, 13, 98 | 24%, >, > | 87%, 24, > | 2.03 | 0.41 |
| 3 | 11%, >, > | 74%, 36, > | 89%, 20, > | 20%, >, > | 78%, 38, > | 1.50 | 1.03 |
| 5 | 3%, >, > | 66%, 77, > | 85%, 39, > | 17%, >, > | 66%, 66, > | 1.22 | 1.86 |
| 8 | 0%, >, > | 59%, 132, > | 76%, 71, > | 16%, >, > | 55%, 157, > | 1.26 | 3.64 |

### Costs without a minimum

A cost that falls forever never satisfies the search, so its numbers keep
growing. A 256-call search then took 0.02 to 0.7 seconds, with a median of
0.3, mostly for arithmetic with 100,000-bit numbers. The median for 1,024-bit
instances with a minimum was 2 ms. All 420 of these runs were flagged in
`unbounded_evidence`. So were 13 of the 5,796 instances that do have a minimum,
in `valley`, `parabola`, `crossed`, `rounded` and `ripples`, so treat the flag
as a hint. The table shows
two of seven widths and three of five dimensions.

| Bits | Dimensions | Search | Median bits of the best cost | Flagged | Median ms |
| ---: | ---: | --- | ---: | ---: | ---: |
| 64 | 1 | Random | 30827 | 0/12 | 0.5 |
| 64 | 1 | Previous | 16066 | 0/12 | 7.4 |
| 64 | 1 | Current | 123941 | 12/12 | 180.2 |
| 64 | 3 | Random | 31898 | 0/12 | 1.2 |
| 64 | 3 | Previous | 3846 | 0/12 | 0.7 |
| 64 | 3 | Current | 98870 | 12/12 | 329.9 |
| 64 | 8 | Random | 32558 | 0/12 | 10.2 |
| 64 | 8 | Previous | 1225 | 0/12 | 0.6 |
| 64 | 8 | Current | 91196 | 12/12 | 519.8 |
| 16384 | 1 | Random | 31850 | 0/12 | 0.4 |
| 16384 | 1 | Previous | 28451 | 0/12 | 60.2 |
| 16384 | 1 | Current | 128746 | 12/12 | 77.0 |
| 16384 | 3 | Random | 32172 | 0/12 | 1.4 |
| 16384 | 3 | Previous | 20486 | 0/12 | 3.3 |
| 16384 | 3 | Current | 103408 | 12/12 | 281.3 |
| 16384 | 8 | Random | 32383 | 0/12 | 3.4 |
| 16384 | 8 | Previous | 16390 | 0/12 | 3.8 |
| 16384 | 8 | Current | 95734 | 12/12 | 516.3 |

### Whole commands

These runs of `kamotsu learn --minimize --probes 256` receive the exact
minimum as `--at-most`. The time includes startup and proof checks, which
the first row shows alone. Prefer the CPU time, since the machine was busy.

| Objective | Search | Minimum reached | Calls | Widest input, bits | CPU s | Elapsed s | Peak MiB |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| (checks only) | current | - | 1 | 0 | 0.04 | 0.10 | 18 |
| (checks only) | previous | - | 1 | 0 | 0.04 | 0.15 | 17 |
| `bowl_64` | current | yes | 4 | 64 | 0.04 | 0.20 | 18 |
| `bowl_64` | previous | yes | 4 | 64 | 0.04 | 0.14 | 17 |
| `distance_64` | current | yes | 3 | 64 | 0.04 | 0.15 | 18 |
| `distance_64` | previous | yes | 10 | 128 | 0.04 | 0.18 | 17 |
| `steps_64` | current | yes | 18 | 64 | 0.04 | 0.12 | 18 |
| `steps_64` | previous | yes | 225 | 120 | 0.06 | 0.19 | 17 |
| `ridge_64` | current | yes | 24 | 70 | 0.05 | 0.07 | 18 |
| `ridge_64` | previous | no | 256 | 132 | 0.06 | 0.47 | 18 |
| `bowl_1024` | current | yes | 4 | 1024 | 0.04 | 0.14 | 18 |
| `bowl_1024` | previous | yes | 4 | 1024 | 0.05 | 0.21 | 18 |
| `distance_1024` | current | yes | 3 | 1024 | 0.04 | 0.08 | 17 |
| `distance_1024` | previous | yes | 6 | 1088 | 0.04 | 0.07 | 17 |
| `steps_1024` | current | yes | 20 | 1024 | 0.04 | 0.09 | 18 |
| `steps_1024` | previous | no | 256 | 1080 | 0.07 | 0.19 | 18 |
| `ridge_1024` | current | yes | 24 | 1028 | 0.04 | 0.03 | 18 |
| `ridge_1024` | previous | no | 256 | 1089 | 0.08 | 0.31 | 19 |
| `bowl_16384` | current | yes | 4 | 16384 | 0.05 | 0.07 | 18 |
| `bowl_16384` | previous | yes | 4 | 16384 | 0.04 | 0.08 | 17 |
| `distance_16384` | current | yes | 3 | 16384 | 0.04 | 0.11 | 17 |
| `distance_16384` | previous | yes | 6 | 16448 | 0.03 | 0.11 | 17 |
| `steps_16384` | current | yes | 20 | 16384 | 0.10 | 0.41 | 19 |
| `steps_16384` | previous | no | 256 | 10616 | 0.11 | 0.44 | 24 |
| `ridge_16384` | current | yes | 24 | 16390 | 0.06 | 0.14 | 19 |
| `ridge_16384` | previous | no | 256 | 16449 | 1.25 | 8.93 | 36 |
| `endless` | current | - | 256 | 102501 | 0.89 | 5.41 | 95 |
| `endless` | previous | - | 256 | 5824 | 0.07 | 0.25 | 20 |
| `needle` | current | no | 256 | 24605 | 0.09 | 0.35 | 24 |
| `needle` | previous | no | 256 | 34 | 0.06 | 0.25 | 18 |

### Guides

A *displaced* guide is the same cost with each input moved by up to 1/64 of
the largest magnitude. An *unrelated* guide belongs to another instance of the
family, and a *negated* guide points away from the minimum. These runs use
1,656 instances of 64 and 1,024 bits. Calls to the guide are not counted.

| Family | Threshold | No guide | Displaced | Unrelated | Negated |
| --- | --- | ---: | ---: | ---: | ---: |
| quadratic | 99% | 100%, 8, 18 | 100%, 2, 2 | 100%, 9, 19 | 100%, 8, 18 |
| quadratic | exact | 100%, 8, 18 | 100%, 9, 19 | 100%, 9, 19 | 100%, 8, 18 |
| distance | 99% | 100%, 8, 18 | 100%, 7, 19 | 100%, 9, 19 | 100%, 8, 18 |
| distance | exact | 100%, 8, 18 | 100%, 9, 19 | 100%, 9, 19 | 100%, 8, 18 |
| asymmetric | 99% | 100%, 21, 42 | 100%, 7, 41 | 100%, 22, 43 | 100%, 21, 42 |
| asymmetric | exact | 100%, 21, 42 | 100%, 21, 43 | 100%, 22, 43 | 100%, 21, 42 |
| kinks | 99% | 100%, 31, 76 | 100%, 4, 33 | 100%, 30, 75 | 100%, 31, 76 |
| kinks | exact | 100%, 38, 89 | 100%, 29, 77 | 100%, 39, 87 | 100%, 39, 89 |
| waves | 99% | 100%, 9, 19 | 100%, 2, 2 | 100%, 10, 20 | 100%, 9, 19 |
| waves | exact | 34%, >, > | 31%, >, > | 31%, >, > | 35%, >, > |
| rotated | 99% | 100%, 17, 47 | 100%, 2, 5 | 100%, 18, 48 | 100%, 18, 48 |
| rotated | exact | 100%, 23, 47 | 100%, 13, 48 | 99%, 24, 48 | 100%, 23, 48 |
| crossed | 99% | 97%, 54, 189 | 100%, 25, 104 | 98%, 55, 190 | 97%, 55, 190 |
| crossed | exact | 96%, 60, 198 | 99%, 61, 200 | 97%, 61, 199 | 96%, 61, 199 |
| valley | 99% | 93%, 44, 221 | 100%, 2, 2 | 91%, 45, 237 | 93%, 44, 221 |
| valley | exact | 65%, 153, > | 86%, 86, > | 66%, 159, > | 65%, 153, > |
| parabola | 99% | 66%, 44, > | 72%, 2, > | 72%, 2, > | 66%, 45, > |
| parabola | exact | 33%, >, > | 40%, >, > | 26%, >, > | 32%, >, > |
| steps | 99% | 79%, 100, > | 95%, 2, 149 | 78%, 93, > | 79%, 100, > |
| steps | exact | 75%, 103, > | 81%, 13, > | 72%, 104, > | 75%, 103, > |
| penalty | 99% | 75%, 108, > | 94%, 34, 171 | 78%, 102, > | 72%, 121, > |
| penalty | exact | 62%, 163, > | 82%, 52, > | 62%, 154, > | 62%, 166, > |
| quartic | 99% | 100%, 17, 38 | 100%, 2, 2 | 100%, 18, 39 | 100%, 17, 38 |
| quartic | exact | 100%, 17, 38 | 100%, 18, 38 | 100%, 18, 39 | 100%, 18, 38 |
| needle | 99% | 0% | 0% | 0% | 0% |
| needle | exact | 0% | 0% | 0% | 0% |
| rounded | 99% | 99%, 18, 62 | 100%, 2, 6 | 98%, 19, 132 | 99%, 18, 62 |
| rounded | exact | 88%, 47, > | 100%, 32, 96 | 85%, 48, > | 88%, 47, > |
| ripples | 99% | 94%, 15, 117 | 98%, 2, 8 | 93%, 16, 118 | 94%, 16, 117 |
| ripples | exact | 46%, >, > | 62%, 50, > | 49%, >, > | 45%, >, > |

A close guide helps most when the goal is a good input rather than the exact
minimum. For exact minima it saves calls on `valley`, `steps`, `penalty`,
`rounded`, `ripples` and `kinks`. It costs a few successes on `waves`.
Unrelated and negated guides change most results by a few calls. The worst
losses come from unrelated guides, which lower the exact success rate of
`parabola` with two inputs from 88% to 67% and of `waves` with one input from
83% to 62% of 24 instances. Part of that is chance. With up to 1,024 calls to
these cheap guides, the median search took 0.03 to 0.4 seconds.

### Is it worth fitting a guide?

Not for a single search. This test fits a real guide with
`learn --item F --max-error N --inputs FILE` on 16 or 64 random inputs, then
minimizes the original with and without it. It has 216 held-out instances
with one to three `i16` inputs. "With training" adds the calls that
labeled the training rows and counts a row that already meets the
threshold. If no guide could be fitted, the search runs without one.
*Default* is the search for machine integers, *Exact* the one that
`--guide` uses. Cells give the success rate and the median calls. The last
column counts the guides fitted to 16 and to 64 rows.

| Family | Runs | Threshold | Default | Exact | 16 rows, search only | 16 rows, with training | 64 rows, search only | 64 rows, with training | Guides fitted |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| quadratic | 24 | 99% | 100%, 11 | 100%, 7 | 100%, 8 | 100%, 24 | 100%, 7 | 100%, 71 | 24, 11 |
| quadratic | 24 | exact | 92%, 68 | 100%, 13 | 100%, 13 | 100%, 29 | 100%, 13 | 100%, 77 | 24, 11 |
| distance | 24 | 99% | 100%, 18 | 100%, 6 | 100%, 7 | 100%, 23 | 100%, 2 | 100%, 66 | 24, 22 |
| distance | 24 | exact | 83%, 22 | 100%, 6 | 100%, 7 | 100%, 23 | 100%, 7 | 100%, 71 | 24, 22 |
| asymmetric | 24 | 99% | 96%, 40 | 100%, 17 | 100%, 16 | 100%, 32 | 100%, 2 | 100%, 66 | 24, 22 |
| asymmetric | 24 | exact | 42%, > | 100%, 17 | 100%, 18 | 100%, 34 | 100%, 18 | 100%, 82 | 24, 22 |
| waves | 24 | 99% | 100%, 11 | 100%, 13 | 100%, 11 | 100%, 27 | 100%, 13 | 100%, 77 | 24, 9 |
| waves | 24 | exact | 33%, > | 96%, 43 | 100%, 41 | 100%, 57 | 96%, 31 | 96%, 95 | 24, 9 |
| steps | 24 | 99% | 100%, 19 | 100%, 29 | 100%, 36 | 100%, 52 | 100%, 2 | 100%, 66 | 23, 22 |
| steps | 24 | exact | 100%, 19 | 100%, 29 | 100%, 36 | 100%, 52 | 100%, 2 | 100%, 66 | 23, 22 |
| penalty | 24 | 99% | 96%, 26 | 100%, 6 | 100%, 9 | 100%, 25 | 100%, 9 | 100%, 73 | 24, 17 |
| penalty | 24 | exact | 67%, 44 | 100%, 6 | 100%, 9 | 100%, 25 | 100%, 9 | 100%, 73 | 24, 17 |
| rotated | 16 | 99% | 100%, 21 | 100%, 13 | 100%, 15 | 100%, 31 | 100%, 13 | 100%, 77 | 15, 3 |
| rotated | 16 | exact | 88%, 92 | 100%, 14 | 100%, 15 | 100%, 31 | 100%, 14 | 100%, 78 | 15, 3 |
| crossed | 16 | 99% | 69%, 101 | 100%, 21 | 100%, 30 | 100%, 46 | 100%, 28 | 100%, 92 | 16, 12 |
| crossed | 16 | exact | 6%, > | 100%, 24 | 100%, 34 | 100%, 50 | 94%, 34 | 88%, 98 | 16, 12 |
| parabola | 16 | 99% | 75%, 61 | 75%, 66 | 75%, 46 | 75%, 62 | 69%, 66 | 69%, 130 | 16, 3 |
| parabola | 16 | exact | 25%, > | 75%, 81 | 81%, 63 | 81%, 79 | 69%, 81 | 69%, 145 | 16, 3 |
| needle | 24 | 99% | 0%, > | 0%, > | 0%, > | 0%, > | 0%, > | 0%, > | 24, 24 |
| needle | 24 | exact | 0%, > | 0%, > | 0%, > | 0%, > | 0%, > | 0%, > | 24, 24 |
| all | 216 | 99% | 84%, 26 | 87%, 17 | 87%, 18 | 87%, 34 | 87%, 10 | 87%, 73 | 214, 145 |
| all | 216 | exact | 55%, 150 | 87%, 18 | 88%, 20 | 88%, 36 | 86%, 18 | 85%, 82 | 214, 145 |

* **With training included, only `parabola` needs fewer median calls**, and
  only with 16 rows: 62 instead of 66 for the 99% level and 79 instead of 81
  for the exact minimum, in 16 runs.
* If the training data already exists, a guide from 64 rows lowers the
  median for the 99% level of `distance`, `asymmetric` and `steps` to 2
  calls. It also does so for the exact minimum of `steps`. A guide from 16
  rows changes little.
* 71 of 216 fits on 64 rows failed, and 2 of 216 on 16 rows. A fit fails if
  no model meets the tolerance or if the proofs for its generated code do
  not close. The tolerance was 5% of the true cost range, which users rarely
  know. With a looser one the fit can return a constant, which is useless
  as a guide.
* For machine integers, `--guide` also gives up the default search, which
  needs 19 calls for `steps` where the exact search needs 29.
* These instances were also used to read an earlier version, so unlike the
  tables above they are not a fresh sample. They cover `i16` inputs only. The
  [walkthrough](../examples/learn-bigint/README.md) fits and uses a guide for
  one `BigInt` objective.

### Candidate lists

With `--inputs`, 64 calls to search 2,000 random candidates of 64 or 1,024
bits gave these results. The gain is limited to rows with a single feature.
Rows with several features use the same ranking as before.

| Family | Inputs | Previous, 99% | Current, 99% | Previous, exact | Current, exact |
| --- | ---: | ---: | ---: | ---: | ---: |
| quadratic | 1 | 100%, 8, 14 | 100%, 4, 4 | 100%, 19, 24 | 100%, 4, 4 |
| quadratic | 3 | 100%, 35, 56 | 100%, 35, 56 | 92%, 46, 60 | 92%, 46, 60 |
| distance | 1 | 100%, 15, 19 | 100%, 3, 7 | 100%, 22, 26 | 100%, 3, 7 |
| distance | 3 | 79%, 46, > | 79%, 46, > | 71%, 51, > | 71%, 51, > |
| asymmetric | 1 | 100%, 15, 22 | 100%, 3, 8 | 100%, 22, 26 | 100%, 3, 8 |
| asymmetric | 3 | 62%, 51, > | 62%, 51, > | 62%, 56, > | 62%, 56, > |
| kinks | 1 | 100%, 10, 16 | 100%, 7, 14 | 100%, 19, 24 | 100%, 12, 18 |
| kinks | 3 | 83%, 48, > | 83%, 48, > | 62%, 51, > | 62%, 51, > |
| waves | 1 | 100%, 7, 16 | 100%, 6, 6 | 100%, 20, 23 | 100%, 6, 6 |
| waves | 3 | 100%, 34, 48 | 100%, 34, 48 | 100%, 44, 60 | 100%, 44, 60 |
| rotated | 3 | 96%, 24, 58 | 96%, 24, 58 | 12%, >, > | 12%, >, > |
| crossed | 3 | 71%, 47, > | 71%, 47, > | 71%, 50, > | 71%, 50, > |
| valley | 3 | 96%, 18, 56 | 96%, 18, 56 | 67%, 56, > | 67%, 56, > |
| parabola | 3 | 96%, 19, 32 | 96%, 19, 32 | 12%, >, > | 12%, >, > |
| steps | 1 | 100%, 11, 20 | 100%, 7, 13 | 100%, 12, 23 | 100%, 7, 13 |
| steps | 3 | 79%, 46, > | 79%, 46, > | 79%, 46, > | 79%, 46, > |
| penalty | 1 | 92%, 14, 39 | 96%, 11, 50 | 92%, 20, 47 | 88%, 14, > |
| penalty | 3 | 54%, 56, > | 54%, 56, > | 46%, >, > | 46%, >, > |
| quartic | 1 | 100%, 3, 12 | 100%, 6, 6 | 100%, 20, 23 | 100%, 6, 6 |
| quartic | 3 | 100%, 19, 32 | 100%, 19, 32 | 71%, 54, > | 71%, 54, > |
| needle | 1 | 38%, >, > | 42%, >, > | 38%, >, > | 42%, >, > |
| needle | 3 | 100%, 1, 1 | 100%, 1, 1 | 100%, 1, 1 | 100%, 1, 1 |
| rounded | 3 | 92%, 17, 59 | 92%, 17, 59 | 12%, >, > | 12%, >, > |
| ripples | 3 | 92%, 19, 62 | 92%, 19, 62 | 21%, >, > | 21%, >, > |

### Reproduce these tables

The [Makoto report reader](../examples/learn-minimize/scaling/big/report/src/main.mkt)
uses the self-hosted seed and a C11 compiler. It takes plain or gzipped
CSV files up to 64 MiB each after decompression. With no arguments it
reads the published trials, guides and pools in the scaling archive.

```sh
PATH=/usr/bin:/bin sh toolchain/bootstrap.sh --snapshot
examples/learn-minimize/scaling/big_trials.sh
sh examples/learn-minimize/scaling/big/report/check.sh
```

For an existing seed, set `MAKOTO_SEED` to its absolute path or pass
`--seed PATH` to `big_trials.sh`. The [trial launcher](../examples/learn-minimize/scaling/minimize_big.sh)
uses the same seed. It runs one process per trial to release temporary
large integers between searches. Start with a small selection. The
widest instances can take substantial time and memory per worker.

```sh
scale=examples/learn-minimize/scaling
"$scale/minimize_big.sh" --bits 8 --dims 1 --families quadratic --case 0 --csv
sh "$scale/big/check.sh"
```

To regenerate the complete studies, choose a worker count that fits
the available memory. Compare the first 12 fields by family, width,
dimension, case and method. Search times depend on the machine and build.

```sh
scale=examples/learn-minimize/scaling
minimize_big() {
    "$scale/minimize_big.sh" --csv --jobs "${JOBS:-1}" "$@"
}
minimize_big > trials.csv
minimize_big --methods model,guided,unrelated,opposite --bits 64,1024 > guides.csv
minimize_big --pool 2000 --budget 64 --bits 64,1024 --dims 1,3 > pools.csv
for study in trials guides pools
do
    sh "$scale/big/archive.sh" --compare "$study" "$study.csv"
done
"$scale/big_trials.sh" trials.csv
```

Run `sh examples/learn-minimize/scaling/big/archive.sh` to check the
published grids and the shared model results offline. Add `--full` to run
and compare all three studies directly, or `--full pools` for just one.

### Checking fixed-width searches

The [fixed-width tests](../toolchain/learn/big/fixed_tests.mkt) use
the same [box and pool adapter](../toolchain/learn/big/fixed.mkt) as
the linked search command. A [test objective](../toolchain/learn/big/fixed_score.mkt)
counts calls. A separate [reader](../toolchain/learn/big/fixed_checks.mkt)
decodes the reported measurements and checks the first minimum against
the returned input. Two identical feature rows can have different costs,
so the reader checks their original indices.

The [wide cases](../toolchain/learn/big/fixed_width_tests.mkt) compare
7 and 19 observations with the start of a 37-call run. A flat search
selects the nineteenth point for a target hit, a lower bound and an
objective failure. Each run must stop at that point. A second failure
during a projection must preserve the callback's `probe failed` message
and stop after exactly 75 calls.

```sh
work=$(mktemp -d)
sh toolchain/learn/big/build.sh "${MAKOTO_SEED:-target/toolchain/makoto-seed}" "$work/fixed" fixed-tests
"$work/fixed"
```

### Checking search recovery

Run both solver suites with the self-hosted compiler. The same checks
run in [the Learn test script](../toolchain/learn/check.sh).

```sh
work=$(mktemp -d)
for mode in tests recovery-tests; do
    sh toolchain/learn/build.sh "${MAKOTO_SEED:-target/toolchain/makoto-seed}" "$work/$mode" "$mode"
    "$work/$mode"
done
```

The [projection tests](../toolchain/learn/projection_tests.mkt) compare
the proposed points with independently calculated centers, radii and
directions. One run withholds the cost on call 75. The solver must
refuse another proposal until that observation is complete.

The [sweep tests](../toolchain/learn/sweep_tests.mkt) score each point
using [integer objectives](../toolchain/learn/sweep_cost.mkt). They
check stalled searches, short final groups, repeated probes and steps
on either side of 2⁶⁴. The [observation log](../toolchain/learn/probe_log.mkt)
checks bounds, detects repeated points by comparing every coordinate
on a key collision, and tracks the first minimum independently.

The [recovery](../toolchain/learn/recovery_tests.mkt),
[sparse feedback](../toolchain/learn/sparse_tests.mkt),
[window](../toolchain/learn/window_tests.mkt) and
[review](../toolchain/learn/review_tests.mkt) tests supply one cost
per call. A change to a single measurement can delay a restart or
change the next batch of sixteen probes. The 165- and 256-call
comparisons repeat a 320-axis search with one extra fixed coordinate.
At a span of 2⁴⁸ − 1 they also compare every proposal with the timing
study's packed implementation.

### Checking block searches

The [rounding checks](../toolchain/learn/rounding_tests.mkt) compare
integer steps with a binary64 reference built by long division.
The [projection checks](../toolchain/learn/projection_checks.mkt)
exercise all sixteen probe rows at and across the 16,384-draw cache
boundary, including clipped endpoints and weights wider than 64 bits.
The timing index groups sixteen products only for uniform spans below
2⁴⁸ and at most 2,048 axes. It uses full-width sums otherwise.

```sh
work=$(mktemp -d)
sh toolchain/learn/build.sh "${MAKOTO_SEED:-target/toolchain/makoto-seed}" "$work/blocks" block-tests
"$work/blocks"
```

### Checking a fresh box search

Use [`boxes::minimize`](../toolchain/learn/big/boxes.mkt) to start a search
with inclusive bounds, a positive call budget and optional target and
floor. The caller links an objective as `score` and supplies a vector
containing its initial data. The length must match `source.prefix`.
The search appends each measured point and its cost after that prefix.
Check the returned `stop` before reading the winning row with `run::input`
and `run::value`. Invalid bounds produce `run::INVALID`. A failed objective
produces `run::FAILED` and keeps the callback state in `source`.

The [box tests](../toolchain/learn/big/box_tests.mkt) link
[independent objectives](../toolchain/learn/big/box_score.mkt).
They compare finite searches with direct enumeration, check signed
and unbounded intervals, and exercise interacting coordinates with
rounded costs and misleading guides. Before the first improvement, the
search extrapolates toward the value given by `--at-most`, or zero if
there is no target. For `cost::loss`, setting the target to `FLOOR`
finds the minimum at `-CENTER` on the third measurement.

```sh
work=$(mktemp -d)
sh toolchain/learn/big/build.sh "${MAKOTO_SEED:-target/toolchain/makoto-seed}" \
    "$work/boxes" box-tests
"$work/boxes"
```

### Checking resumed box searches

The [self-hosted tests](../toolchain/learn/big/replay.mkt) build against
[independent objectives](../toolchain/learn/big/replay_score.mkt). To run
them separately with a bootstrapped seed, use a private build directory.

```sh
work=$(mktemp -d)
sh toolchain/learn/big/build.sh "${MAKOTO_SEED:-target/toolchain/makoto-seed}" \
    "$work/replay" replay-tests
"$work/replay"
sh toolchain/learn/big/build.sh "${MAKOTO_SEED:-target/toolchain/makoto-seed}" \
    "$work/checked" checked-tests
"$work/checked"
```

The first suite resumes a 150-call search after 1, 2, 7, 33, 90 and
149 calls. It compares every point and cost, the winning row and the
descent count on each axis. The objective rejects repeated measurements
as they happen. The [second suite](../toolchain/learn/big/checked_candidate_tests.mkt)
checks finite candidate histories, including a new target met by saved
rows alone. Even when the second saved row meets the target, the third
can still be the best.

`run::resume` takes saved measurements in their original order. Each row
holds all coordinates followed by the cost. The search rejects incomplete
rows, repeated coordinates and points outside the bounds before consulting
the objective. It trusts the supplied costs. Supply only results from the
same objective. A prior hit reports the best of all saved rows.

When a new query diverges from the original search, the solver incorporates
the remaining saved observations before spending another call. The number of
fresh calls is `calls - reused`. The caller reads the resulting history with
`run::input` and `run::value`. A guide may decline to score a point. If
the objective itself fails, the run stops with `run::FAILED` and discards
the failed measurement.

### Checking candidate searches

The same command tests the [finite candidate search](../toolchain/learn/big/candidates.mkt).
Pass a flat array of rows, its width, a fresh call budget and optional
target and floor to `candidates::new`. If using a guide, score every row
once and pass only successful indices and scores to `candidates::guide`.
Refusals still count towards the guide's evaluations.

Supply saved indices and costs to `candidates::resume` before requesting
new work. Equal feature vectors can belong to different original rows.
Keep the rows unchanged and let the search append to the two output
vectors. While the search is active, measure the index returned by
`candidates::next` and pass that index and the result to
`candidates::record`. A failed evaluation returns `None` from the objective.
The search's `best` selects the first lowest cost in the output vectors.
The index at that position identifies the original row.

### Validating saved measurements for replay

The [saved-search module](../toolchain/learn/big/saved.mkt) prepares
histories for both solvers. The caller must supply the item, teacher
digest, input and output types and type ranges from the checked program.
For pools, also supply the current domain description, including the
candidate digest, and the current rows in original order.

* `saved::box_history` checks all the recorded rows against the function's
  ranges, including excluded rows. An empty list of requested bounds keeps
  the saved bounds. New bounds can bring excluded inputs back into play.
* `saved::pool_history` compares the domain description and checks each
  numeric input against its indexed candidate. Encoded rows carry only
  the index. Their feature vectors can coincide.
* Both functions fill a `saved::Issue`. On refusal, `MEASUREMENT` means a
  coordinate or cost exceeds its declared range. `DOMAIN` means the saved
  box itself exceeds the range, including an open side for a bounded type.
  A bad measurement takes precedence. Narrowing the bounds cannot repair
  a saved type error. Other refusals leave the reason at zero.
* Start with empty output buffers. On success, measure the first lowest
  retained input at `review.best` and pass the result to `saved::rechecked`
  before handing the buffers to either solver. A missing or different
  result for that input rejects the history. An empty history needs no
  call. Other costs remain unverified.

The [replay fixtures](../toolchain/learn/big/saved_tests.mkt) exercise
these library calls directly. The standalone inspector has no access to
the checked program and performs only the file checks described above.

### Checking live checkpoints

The [checkpoint test](../examples/learn-minimize/scaling/big/checkpoint-cases.sh)
rereads the empty history and each of three successive measurements. Two
inputs tie at `−3 × 2⁵⁰⁰⁰`. Both inspectors must select the first one and
produce the same table and JSON, including the excluded measurement.

For a guided pool, the [session](../toolchain/learn/big/session.mkt)
publishes the initial checkpoint before ranking the rows. A failed save
therefore skips the guide calls. The [ordering test](../toolchain/learn/big/model_tests.mkt)
first checks that the guide proposes the second row and makes two
predictions. With an unusable save path it requires a write error and
empty proposal and result buffers.

Build once for repeated runs. The [session tests](../examples/learn-minimize/scaling/big/checkpoint-check.sh)
compare complete files after split box and pool searches, then check
reclassification under new bounds and refusal of unrelated outputs.
They also limit file size so that the initial checkpoint fits but the
last write fails. In both searches the standalone command exits with
status 1, prints no result and leaves a checkpoint the inspector can
read. An unfinished new checkpoint remains private even under a zero
umask. A completed new save uses mode `0666` filtered by the umask.
Resuming a private file keeps it private.
The [scalar examples](../examples/learn-minimize/scaling/big/typed-check.sh)
check a missed target followed by a successful
resume, full-width endpoints and changes to the saved types or source identity.
The [dispatch checks](../examples/learn-minimize/scaling/big/machine-check.sh)
compare the fixed-width and exact probe order on boxes, signed pairs
and linked histories. They also check when a target takes precedence
over the type minimum and budget.
The [aggregate tests](../examples/learn-minimize/scaling/big/aggregate-check.sh)
verify field order, byte order, shared arrays and incompatible histories.
The [sequence tests](../examples/learn-minimize/scaling/big/sequence-check.sh)
cover equal features, duplicate rows, original indices, input limits and
the saved identity after a split run.
The [signed reading tests](../examples/learn-minimize/scaling/big/window-check.sh)
check both extremes, the feature minima, type bounds and a resumed search.
The [history tests](../examples/learn-minimize/scaling/big/history-check.sh)
check the pool digest, presence bits, depth limit, repeated rows,
checkpoint changes and byte-for-byte replay.
The full search build below needs `patch` to prepare its
[development compiler](../toolchain/maintainer/signed-bytes/README.md).
The [graph checks](../examples/learn-minimize/scaling/big/graph-check.sh)
cover edge direction, parallel edges, self-loops, reordered keys, changed
edges, invalid vertex indices and size limits.
The [guide checks](../examples/learn-minimize/scaling/big/guide-check.sh)
exercise all three guides, tied predictions, a missed target, changing
the guide on resume and rejection of a prediction saved as a measurement.

```sh
work=$(mktemp -d)
seed=${MAKOTO_SEED:-target/toolchain/makoto-seed}
sh toolchain/learn/big/build.sh "$seed" "$work/search" search
sh toolchain/learn/big/build.sh "$seed" "$work/inspect" inspect
sh toolchain/learn/big/build.sh "$seed" "$work/trace" trace
sh toolchain/learn/big/build.sh "$seed" "$work/checkpoints" checkpoint-cases
sh examples/learn-minimize/scaling/big/checkpoint-cases.sh "$work/checkpoints" "$work/inspect" "$work/trace"
sh examples/learn-minimize/scaling/big/checkpoint-check.sh "$work/search" "$work/inspect"
sh examples/learn-minimize/scaling/big/typed-check.sh "$work/search" "$work/inspect"
sh examples/learn-minimize/scaling/big/machine-check.sh "$work/search" "$work/inspect"
sh examples/learn-minimize/scaling/big/model-check.sh "$work/search"
sh examples/learn-minimize/scaling/big/aggregate-check.sh "$work/search" "$work/inspect"
sh examples/learn-minimize/scaling/big/sequence-check.sh "$work/search" "$work/inspect"
sh examples/learn-minimize/scaling/big/window-check.sh "$work/search" "$work/inspect"
sh examples/learn-minimize/scaling/big/history-check.sh "$work/search" "$work/inspect"
sh examples/learn-minimize/scaling/big/graph-check.sh "$work/search" "$work/inspect"
sh examples/learn-minimize/scaling/big/guide-check.sh "$work/search" "$work/inspect"
```

The [layout tool](../toolchain/learn/big/layout.mkt) reads the same frozen
modules as the search build. It uses the compiler's companion checker
and symbol resolver. The [adapter generator](../toolchain/learn/big/shape.mkt)
keeps the declared parameter types in `input_types` and derives a separate list
of scalar types for bounds and numeric rows. For `pixels::opaque` that
means one `[u8; 3]` parameter and three byte coordinates. The generated
Makoto call passes the reconstructed array by shared reference.
For a single `&[u8]` parameter the generated call borrows the selected
row directly. The checkpoint records one `[u8]` input type.
For the borrowed history, the [linker](../toolchain/learn/big/links.mkt)
expands the closed module into eight record types. It preserves the
[scoring expression](../examples/learn-recursive/src/history.mkt) and
[companion](../examples/learn-recursive/src/history.spec.mkt). The checkpoint
identifies the original sources before expansion. This specialization
is limited to the linked search and does not qualify general recursive
records for package proofs.
The graph adapter passes a byte slice of node values, two `[u32]` slices
of sources and destinations, and a `u32` root. It builds the two endpoint
buffers only for the graph being measured.

The linked examples require a public declaration with a postcondition,
integer result and a self-contained module. The generator rejects
preconditions, mutable arguments, unsupported or empty aggregates and
more than 256 coordinates. The seed also limits which array and reference
types it can compile. A failed build stops the run.
These checks do not establish the package's proofs or release identity.

The [recorder](../toolchain/learn/big/recorder.mkt) encodes each completed
row once. The [writer](../toolchain/learn/big/checkpoint.mkt) writes a new
sibling in the open destination directory. The first publication of a
new file uses a hard link and refuses an occupied name. Updates check
the previous file's identity and use a single rename. Use one writer per
history. Atomic publication lets readers see a complete file, but it
does not serialize competing updates or guarantee recovery after power loss.

### Archived fitted guides

The [report reader](../examples/learn-minimize/scaling/big/fitted_summary/src/main.mkt)
builds with the same seed. It accounts for training hits and falls back
to the exact search when no guide fitted. Reprint the archived tables
and check their digest, reordered CSV and malformed inputs.

```sh
sh examples/learn-minimize/scaling/fitted.sh --summary
sh examples/learn-minimize/scaling/big/fitted_summary/check.sh
```

### Separate Kamotsu experiments

The [fitted guide experiment](../examples/learn-minimize/scaling/big/fitted/src/main.mkt)
uses OpenSSL to hash each text seed. Makoto regenerates the training
samples and checks each reported observation against the objective.

Use a [complete Makoto installation](../toolchain/README.md) with `kamotsu`
and `makotoc` on the tool path. Keep the `learn-minimize` helper in the
installation’s `libexec/makoto` directory.

```sh
k=$(command -v kamotsu)
examples/learn-minimize/scaling/fitted.sh "$k" > fitted.csv
examples/learn-minimize/scaling/big.sh "$k"
```

Pass an older `kamotsu` as a second argument to `big.sh` to compare it.
The [Makoto runner](../examples/learn-minimize/scaling/big/run/src/main.mkt)
generates the objective package, thresholds and measurement plan. It
uses BSD `/usr/bin/time -l` for elapsed time and peak memory. Run
`big/report/check.sh` and `big/run/test.sh` from the scaling directory to
check the archive tables and the live runner. Use `big/fitted/test.sh`
for the live guide experiment. Use
`--set tune` with `minimize_big` or `fitted.sh` to select the tuning seeds.
The sampler stops after 1,024 attempts per training set if it cannot
produce enough distinct rows.

## Results under a 64-call budget

Run the [Makoto benchmark](../crates/makoto-learn/examples/minimize.mkt)
from the repository root. The [self-hosted solver](../toolchain/learn/minimize.mkt)
proposes a point, then the benchmark records the measured cost and checks
the stopping rule. Only measured points can win. Use the
[bootstrap instructions](../toolchain/README.md) to build the seed first.

```sh
work=$(mktemp -d)
sh toolchain/learn/build.sh target/toolchain/makoto-seed "$work/minimize"
"$work/minimize"
```

Each family uses 64 reproducible shifts after one warm-up. Uniform random
search with replacement uses the same hidden shifts and the same budget.
Each method stops on its first hit. A miss costs 64 calls in the mean.
The benchmark also prints hits by 8 and 32 calls and median elapsed
nanoseconds per search, including the cheap Makoto objective. It excludes
compilation, proof replay, interpreter overhead and post-run assertions.

| Problem and acceptance criterion | Hits by 16, Learn / random | Hits by 64, Learn / random | Mean calls, Learn / random |
| --- | ---: | ---: | ---: |
| Full `u128` absolute distance ≤ 2¹⁰⁸ | 64 / 0 | 64 / 0 | 4.00 / 64.00 |
| Three `u32` axes, sum of distances ≤ 2²⁷ | 10 / 0 | 64 / 1 | 23.45 / 63.69 |
| Two `u32` axes, rotated quadratic ≤ 2⁵⁵ | 29 / 1 | 64 / 4 | 21.03 / 62.17 |
| Four unequal wells on a `u32` ring, cost ≤ 2²³ | 64 / 5 | 64 / 12 | 11.72 / 57.25 |
| One hidden `u32` input, exact match | 0 / 0 | 0 / 0 | 64.00 / 64.00 |

The thresholds are in each objective's own units. The rotated quadratic
uses `(dx + dy)² + 4(dx − dy)²`. The four wells are equally spaced but
only the deepest can meet the target. The absolute-distance family is a
particularly favorable match to the line model. The previous solver took
13.12 calls on the three separate axes, where its fixed cycle of line
searches is close to ideal, and 31.81 on the rotated quadratic. Varying shifts within five
families gives a regression benchmark, with limited evidence about other
objectives. For a comparison with five other solvers on 24 function
families, see the [20 to 640 dimension scaling study](../examples/learn-minimize/scaling/README.md).
It measures first hits at three thresholds under both fixed and
dimension-dependent budgets. A modest increase in dimension can make the
same evaluation cap too small to visit every coordinate.

### Time per search before block proposals

For the original search on an Apple M2 Ultra with rustc 1.95.0 in release
mode, the median of seven runs of the benchmark's reported medians gave
the following times. The [scaling study](../examples/learn-minimize/scaling/README.md)
measured wall time to a satisfactory input for later search policies.
The machine was shared, so use these measurements as an indication of
scale. Rerun on the intended hardware and objective.

| Problem | Learn, µs | Uniform random, µs |
| --- | ---: | ---: |
| Absolute distance | 0.58 | 0.17 |
| Three axes | 4.27 | 0.38 |
| Rotated quadratic | 17.27 | 0.29 |
| Four wells | 4.67 | 0.38 |
| Hidden input | 87.54 | 0.13 |

Random sampling finished its budget faster on these cheap objectives.
Those times include runs that **never found a satisfactory input**.
Learn's advantage here is the probability of meeting the target within
the call budget. For costly objectives, compare total elapsed time to a
hit and the proportion of runs that hit, keeping failures visible.

The [Makoto examples](../examples/learn-minimize/README.md) measure a
different workload. With `KAMOTSU_EVIDENCE_CACHE=off`, one warm-up and 11
timed CLI invocations per case, the median elapsed times were 60.7 ms for
`level` and 64.5 ms for `alignment`. Each invocation includes process
startup, package checks, fresh proof search and replay of all 29 obligations
and the interpreted search. The objectives took 4 and 10 queries respectively.
The [Makoto search session](../toolchain/learn/big/session.mkt) checks
the saved domain and remeasures the best retained candidate on resume.

### Reproduce the checks

Run the solver, package command and proof checks from the repository
root. The package suite compares exit status, output and saved searches
with the reference recordings. The prefix check computes the expected
costs independently and tests the boundary between three and four probes.

```sh
seed="$PWD/target/toolchain/makoto-seed"
work=$(mktemp -d)
sh toolchain/learn/check.sh "$seed"
sh toolchain/driver/build.sh "$seed" "$work/tools"
sh toolchain/learn/minimize_command/check.sh "$work/tools/bin/kamotsu"
sh toolchain/learn/minimize_command/check.sh "$work/tools/bin/kamotsu" table memory interrupted
sh toolchain/learn/big/prefix-check.sh "$seed" "$work/tools/bin/kamotsu"
KEEP="$work/front" sh toolchain/front/check.sh "$seed" makotoc
sh toolchain/learn/proof_command/claims-check.sh "$seed" "$work/front/makotoc"
sh toolchain/learn/proof_command/loops-check.sh "$seed" "$work/front/makotoc"
sh toolchain/learn/proof_command/schedules-check.sh "$seed" "$work/front/makotoc"
```

To isolate the search stage, run
`sh toolchain/learn/minimize_command/check.sh --stage "$work/tools/libexec/makoto/learn-minimize" "$work/tools/bin/makotoc"`.
This reads Core from Makotoc and skips package argument parsing.

The interpreter also runs all six calibration tests and examples.
The native test harness skips the two specification examples with inputs
above `i128::MAX` (K0506). The direct `full_scale` test exercises both of
those settings and the two endpoints in generated code. The minimizer
uses interpreted execution for its measurements.
