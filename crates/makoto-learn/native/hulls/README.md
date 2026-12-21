# Affine hulls from finite examples

Learn a whole u32 function of a record of u64 values. The main model
uses XOR-linear maps with an offset, possibly intersecting several
mapped words. Input directions come from differences between observed
values. The learner has no list of numerical divisors or periods.

## Interface

Include [predict.mkt](predict.mkt) and [fit.mkt](fit.mkt) with positive
`usize` constants `FIELDS` and `TRAIN_ROWS` and a row reader
`training_row(i: usize, layout: u8) -> [u64; FIELDS]`. Supply a parallel
`[u32; TRAIN_ROWS]` array of labels. The reader interprets `layout`.
Use the same layout for prediction. Only the first `count` observations
are read.

```mkt
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return None; }
predict(&model, &row)
```

`fit` takes the same arguments and returns readiness. A failed refit
clears readiness. A ready model may make mistakes or abstain. The report
counts all fields collected, candidate attempts and incorrect **whole
words** on the supplied prefix. On failure `errors` equals `count`.
`tried` counts pair checks after indexing and field fits after the
variation screen, including retries. It excludes internal sampling
rounds and intersections.

| Mode | Stored predictor |
| --- | --- |
| 0 | No model |
| 1 | One or two groups, each a literal or an intersection of affine maps |
| 2 | Exact pairwise XOR |
| 3 | Exact wrapping addition |

`model.used` counts map slots across groups or the two operands for a
pair identity. Zero slots can represent a literal. For export include
[export.mkt](export.mkt) and call `export_model(&model)` with the
`io` effect. It writes a Makoto `restore` function for a ready model.
Deployment needs only `FIELDS`, the original record encoding,
`predict.mkt` and the emitted function. Initialize an `empty_model()`,
call `restore(&mut model)` once and reuse it across observations.

## How a map is learned

A full map stores a scalar origin, directions in u64 space, a u32
offset and one u32 image per direction. All differences are XORs.
An incoming direction is reduced by the previous directions. XOR a
direction into the remainder when that lowers its unsigned value.
A nonzero remainder becomes a new direction. This is binary elimination
without a prescribed input coordinate grid.

At inference, reduce the difference from the origin in the same order.
For each accepted direction XOR its image into the running answer,
starting from the learned offset. A residual outside the training span
causes abstention.

Each observed one in an intersection requires a one in every factor.
This constraint gives the following construction for each candidate
field in a group.

1. Record constant output positions. Combine varying positions with
   identical patterns of ones across the training rows into one trace.
   The traces are derived by refining sets of output positions with each
   complete label. They are used only in fitting.
2. For a trace, collect the field values whose labels include it.
   Suppose the full field has affine rank r. A nonconstant affine
   predicate on this space is true on a translated subspace of
   dimension r−1. When the positive examples span exactly that
   dimension, their affine hull determines this predicate.
3. Evaluate membership at the field origin and test each direction for
   membership in the positive subspace of differences. The first result
   determines the offset for this trace. Each direction outside that
   subspace toggles the trace in its image. This compiles all traces
   into a single map. A candidate must support every varying trace.

The strict pass requires more than r positive examples for each trace.
It rejects an underdetermined hull or any positive outside the proposed
hyperplane. This condition alone does not force the predicted zeros.
The search compares intersections against complete observed words.

## Selection and noisy examples

The learner caches every input field. A constant response immediately
gives a literal. It also checks two built-in whole-word identities,
XOR and wrapping addition, using a first-row index followed by exact
verification on every supplied row. Both identities use the low 32 bits
of the result. A successful identity ends the search.

For affine models try one group first, then every field taking exactly
two observed values as a possible gate. A gate compares the whole u64
and an unknown value causes abstention. Each group can have its own
maps. Three passes are available in order.

1. Fit strict positive hulls as above.
2. Fit translations `(x as% u32) ^ offset`. This special case fixes
   the linear part and can work with fewer examples. Each observed one
   constrains an offset position. Accumulate compatible constraints in
   up to 64 deterministic shuffles. Keep the proposal preserving all
   required ones on the most complete rows. Unspecified positions stay
   zero.
3. Fit general maps again with up to 512 sampled hyperplanes per trace.
   Require at least 2r positive rows. Use r affinely independent
   positives to define a plane, maximize its positive support and
   require at least four fifths. For an imperfect fitted group, try
   one strict refit with rows whose Hamming error is at most the group's
   mean. This retains the original trace classes and variation screen.
   Only a strict decrease in whole-word errors on the full group can
   replace the candidate.

Within a pass each group compares singles, pairs and triples of maps by
the number of wrong words. Some exact single maps return immediately.
A nonconstant group needs at least one exact training word. Across
candidate gates and passes the lower error wins, then fewer map slots.
The search ends at the first exact fit. Other ties follow scan order.
Deterministic sampling still depends on row order. There is no vote
at prediction time.

## Limits

The number of varying scalar positions must be at least the number of
distinct varying output traces in a group. The general affine model
also requires at least that much affine rank. These are screening
heuristics. A lower-rank factor could still be useful. Storage holds
32 candidate maps per group. Overflow fails that group and the two
retry passes skip groups with more than 32 eligible fields. The search
also assumes at most one binary gate and up to three maps per group.
The code is specific to binary vector spaces and a u32 output.

The stack holds a full u64 input cache, approximately
`8 * FIELDS * TRAIN_ROWS` bytes plus column metadata, map candidates,
their predictions and scratch space. Provision sufficient stack space.
Failure to fit is not a proof of impossibility. Exact agreement on a
finite prefix does not determine all future responses.
