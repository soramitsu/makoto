# Learning input groups and output divisors

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

This native Makoto learner fits a u32 response to a complete record
of u64 scalars. It searches groups of inputs together. The output
encoding comes from differences between the supplied whole answers.

## Binding the data

Supply a deterministic `training_row(i: usize, layout: u8) -> [u64; FIELDS]`,
an array of `TRAIN_ROWS` u32 labels and the positive usize limits below.
Include the predictor, fitter and optionally the exporter.

```makoto
let mut model = empty_model();
let ok = fit(&mut model, &labels, count, layout);
if !ok { return false; }
let answer = predict(&model, &row);
```

The fitter reads only the first `count` records and labels. For diagnostics
use `fit_report` with the same arguments. Status 0 means success, 1 means
the search exhausted its candidates, and 2 means incomplete search,
invalid input or a resource limit. The report counts retained columns,
encoded channels in the most recent search, bases that hit a limit and
the number of times a failed suffix led back to an earlier choice.

## Searching the inputs

For each varying column with at most `LEVELS` distinct values, keep
the observed u64 alphabet. Values are indexed in order of appearance.
A column with more distinct values is eligible for numerical encoding
when its observed maximum minus minimum reaches the training count.
Other columns are discarded. These rules inspect no labels.

Try integer bases from `LEVELS` down to two. For each base, a numerical
column offers the remainder after dividing by any power of that base
and reducing modulo the base. Each such channel must exhibit every
level. Any channel can participate at any output step, including more
than one channel of the same column. A model has one input base.

Enumerate whole subsets in increasing order of size. The search first
considers observed alphabets, then numerical channels by increasing
scale, breaking ties in column order. There is no ranking of individual
features by their association with the answer. Prune tuples whose
Cartesian product exceeds the cell budget. Every possible combination
in an accepted tuple must appear in the sample.

## Discovering output factors

Initially the remaining quotient is the whole response. For each
tuple, group examples with the same key. In each group subtract its
first observed quotient from every quotient and take absolute values.
Compute one greatest common divisor d across all those differences.

- If d is zero, the key determines the remaining quotient directly.
  Store that whole value per key and finish.
- If d is one, no modulus above one makes all groups consistent.
- Otherwise every quotient in a group has the same remainder modulo
  d. Store one remainder per key and search again on the integer
  quotients divided by d. Skip factors with a constant remainder.

If the remaining quotient has no solution, resume the earlier subset
search. Return the first complete chain within the limits. Each tuple
offers only its greatest common divisor. Smaller divisors of that
number can produce other chains and are outside this search.

Inference visits the relations backwards. Start with the final
whole value. At each earlier step multiply by d and add the remainder
for that key. This reconstructs an integer with no class scores.
Each relation owns its own entries. An unknown whole-value category,
an overflowing answer or a failed fit gives `None`.

With the io capability, `export_model(&model)` writes a Makoto restore
function. Compile it with the predictor and matching `FIELDS`, `LEVELS`,
`CELLS` and `FACTORS`. Call `restore(&mut model)` on an empty model
before prediction. No training rows are needed.

## Limits and assumptions

- `FIELDS` and `TRAIN_ROWS` size the finite input table.
- `LEVELS` ranges from 2 to 255. `SOURCES` bounds retained columns
  and `CHANNELS` bounds their encodings at one base.
- `CELLS` bounds one relation. The product of its alphabet sizes must
  also be at most the training count and twice its square root.
- `FACTORS` bounds the chain length. A u32 needs at most 32
  nonconstant steps because each intermediate divisor is at least two.
- `WORK` bounds traversal steps per input base, including backtracking.
  An unsuccessful base can exhaust its budget before a later base fits.

The range filter can omit useful columns. Requiring complete coverage
can exclude real interactions. The arithmetic decomposition, order of
search and assumption that observed relations extend to new records
are inductive biases. A fit gives no proof outside the finite sample.
