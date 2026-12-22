# Exact whole-word expressions from a finite table

[Search](fit.mkt) · [Evaluation](predict.mkt) · [Export](export.mkt)

This native Makoto learner predicts one u32 from a record of u64
scalars. It has no access to a label provider. It never extracts a
bit position as a feature, groups examples by an output bit, or
assembles the predicted word from independently fitted parts.

## Using the learner

Declare positive usize constants `FIELDS`, `TRAIN_ROWS`, `RULE_LIMIT`
and `CANDIDATE_LIMIT`. Provide a repeatable function
`training_row(i: usize, layout: u8) -> [u64; FIELDS]` and aligned
`labels: [u32; TRAIN_ROWS]`. The layout passes through to the record
reader. Use the same layout for later queries.

```makoto
let mut model = empty_model();
let ok = fit(&mut model, &labels, count, layout);
if !ok { return false; }
let word = predict(&model, &row);
```

`fit` uses the first `count` examples. For another contiguous range
use `fit_range(&mut model, &labels, start, count, layout)`. On failure
the model is cleared and prediction returns `None`. Successful fits
can still abstain on a new input.

For deployment, call `export_model(&model)` with the io capability.
Compile the emitted definition with the predictor and the same field
count and storage limits. Call `restore(&mut model)` on an empty model
once. Inference needs no training examples.

## What is searched

First seek a single expression for the entire table. Within any set
of examples, search the following levels in order. Keep *every* exact
match at the first successful level.

1. A constant observed word.
2. One scalar cast to u32, optionally complemented or negated.
3. A binary integer operation on two such operands. All ordered
   column pairs, including repeated columns, are eligible.

If there is no global expression, try every single column with at
least two distinct values and at least two examples of each. Treat
its entire u64 value as a key. Fit each group independently using the
same procedure above. Keep every key column for which all groups have
solutions. Keys need no prescribed alphabet, order or special values.

The first example permits a search shortcut. Columns having the same
operand value there produce identical results on that example. Test
each pair of distinct-value classes once per operation, including
pairs of a class with itself. Expand successful pairs back to all
their actual column pairs. Up to four examples cheaply reject
candidates before a scan checks the survivors against all examples
in the group. Grouping never merges columns permanently.

## Model format and operations

A rule stores its key column and value, code, operand indices and
literal. A key column of `FIELDS` denotes a global expression. Code
zero uses the literal. Codes 1 through 3 are identity, complement and
wrapping negation. For a binary rule, subtract four from the code.
The quotient on division by nine identifies the operation in this
zero-based order.

| Index | Operation |
| ---: | --- |
| 0–2 | Wrapping addition, subtraction, multiplication |
| 3–4 | Unsigned division and remainder |
| 5–7 | Whole-word AND, OR and XOR |
| 8–9 | Left and right shifts, with the shift distance modulo 32 |

The two base-three digits of the remainder select the left and right
unary transformations in the order above. A zero divisor invalidates
an expression. All operations consume u32 operands. The numeric cast
takes the low word of wider scalars. Only context keys use all 64 bits.

The predictor returns `Some(word)` if every retained key column covers
the query and every applicable rule is defined and agrees. Missing
keys, undefined expressions and disagreements give `None`. No votes
or learned preferences break ties.

## Limits

The expression language, preference for global and lower-arity fits,
and repetition requirement for keys are inductive assumptions. A
higher-arity solution can be missed, as can a rule requiring multiple
context columns. Exact consistency has no tolerance for noisy labels.
The finite data do not establish that the surviving identities hold
on all unseen records.

The scratch pool holds at most `CANDIDATE_LIMIT` rules after the
initial probes. The model pool holds at most `RULE_LIMIT` rules,
including a context currently being checked. Exhaustion fails the
fit rather than silently dropping alternatives. The boolean failure
result also covers invalid ranges and absence of an exact fit.
