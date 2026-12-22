# Whole-word partitions from finite examples

[Search](fit.mkt) · [Prediction](predict.mkt) · [Export](export.mkt)

Learn a single u32 function on records of u64 scalars. A model chooses
a subset of the fields as its key. Every observed tuple of complete
key values gets one formula for the entire response. An empty key
gives one global formula. No digit positions or output trees appear
in the model.

## Interface

Supply positive usize constants `FIELDS`, `TRAIN_ROWS` and `SLOTS`, a
repeatable `training_row(index: usize, layout: u8) -> [u64; FIELDS]`
and a parallel u32 label array. Include the prediction and search
fragments in one module. Only the first `count` rows enter a fit.

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let answer = predict(&model, &row);
```

`fit` takes the same arguments and returns the ready flag. Invalid
counts and exhausted working storage invalidate the previous fit.
Readiness means the search completed. It says nothing about accuracy.
An unseen key or malformed reference returns `None`.

The report gives the winning cost, number of wrong whole words, number
of candidate key columns surviving the initial cost bound (`keys`) and
number of partitions reaching formula evaluation (`partitions`).
These counts do not bound the columns available as formula operands.

## Model class and cost

A formula uses one of the following codes. Scalar operands are cast
to u32. Equality of context keys compares all 64 bits.

| Code | Whole-word result |
| --- | --- |
| 0 | An observed literal |
| 1 | Copy the left operand |
| 2 | Wrapping addition |
| 3 | XOR |
| 4 | OR |
| 5 | AND |
| 6 | Left AND complement of right |
| 7 | Right AND complement of left |

The operations are a fixed vocabulary. They act on intact words.
Bitwise operations give the model a bias toward functions on masks.
The learner never extracts individual digits, estimates per-position
scores or assembles an answer from separate predictions.

For k key fields, g observed groups, b binary formulas and e incorrect
whole-word answers, minimize

```text
k + g * (3 + 2 * k) + b + e
```

This is a description-length heuristic in 32-bit words. Charge one
word per key index. A group costs one header, one opcode, one literal
or operand, two words per u64 context value and one additional word
for a second operand. Each wrong answer costs one word. These charges
are a modeling choice. They omit the cost of locating errors and need
not equal the in-memory size of the exported code. There is no
minimum agreement percentage. The first strict minimum wins. Ties
can depend on traversal order.

## Search and bounds

1. Intern complete u64 values for compact, lossless training storage.
   Hash collisions are resolved by comparing the original values.
   Fit the empty key first. A constant always costs at most n + 2
   on n positive examples, since at least one example matches.
2. A constant key component cannot improve any partition. If a field
   has d observed values, every key containing it costs at least
   1 + 5d even with no mistakes. Skip a key field only if it is
   constant or cannot improve on the incumbent under this bound.
   Every field remains eligible as an operand.
3. Enumerate increasing subsets of the remaining fields using a
   backtracking stack. Group records by equality of the whole tuple.
   An extension cannot reduce the group count. Prune a branch when
   even the structural charge of a perfect extension cannot win.
   Poor predictions for a partial key never exclude its extensions.
   The search has no preset number of context fields or lookahead
   depth. It runs to completion or reports failure.
4. For a fixed key, the optimal formula in one group is independent
   of the choices in other groups. Count errors for observed constants
   and copies. Consider every unordered pair of fields, including
   repeats, with both orders of the asymmetric operation. Leave a
   candidate as soon as its accumulated cost cannot win. The extra
   operand charge makes a binary formula unnecessary once the current
   best group cost is zero or one.
5. For faster pair search, bucket operands by the union of their
   observed u32 values under OR. Every result is at most the widened
   sum of the two bucket masks. For a left operand x, target y and
   right mask m, a logical operation must yield either zero or x
   outside m. For wrapping addition, y minus x must be contained
   in m. Rows violating all of these conditions are unavoidable
   misses for the whole bucket. These bounds can reject candidates
   without excluding a strict improvement.

This optimization is global within the specified key and formula
language. There is no search for arbitrary nested expressions.
Worst-case cost grows exponentially in the number of useful context
columns and quadratically in the number of operands per group.

## Storage and deployment

The training matrix uses a u16 slot per field per example. Set
`SLOTS` to cover distinct u64 values across the **entire** sample,
up to the Makoto array limit of 65,535. Exhaustion fails the fit.
The traversal uses a machine-word counter and rejects an unfinished
search on exhaustion. Allocate native stack space for the table,
temporary copies, keys and cases. At most n context values need to
be saved, since the structural charge alone is at least twice their
count plus three and the constant model costs at most n + 2.

With io enabled, call `export_model(&model)` to emit a Makoto
`restore` function. Compile the predictor and emitted function with
the same `FIELDS` and `TRAIN_ROWS`. Restore once into an empty model.
No training data, hash pool or scoring code is needed at inference.
