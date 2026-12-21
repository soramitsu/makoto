# Generating examples from source reads

These native Makoto modules turn a function and its record encoder
into a plan for sampling full objects. A separate optional step learns
how to read the same scalar fields in another observed representation.
The caller supplies the function to label generated examples and
chooses the learner. The example in the sibling checkout at
`research/learn_spots/guided` uses the MK-50 lexicographic learner.

## Discover the fields

Provide a positive constant `FIELDS: usize`. Pass the bytes of one
function declaration and its encoder to [readset.mkt](readset.mkt).

```makoto
let reads = analyze(&source, &codec, b"query");
if !reads.valid || reads.count > FIELDS { return 1; }
let n = design_rows(&reads.fields[0..reads.count], &limits);
```

The scanner records each distinct path from the function argument
in first-read order. It resolves that path against literal-index
assignments to `row` in the encoder, allowing a direct scalar copy,
a widening `as u64` cast or a Boolean conversion with branches 1
and 0. Names of the two arguments may differ. The tokenizer skips
comments and quoted strings. Unresolved reads, ambiguous assignments
or whole-argument use invalidate the result.

This is a lexical analysis of a restricted source form. The input
should already be valid Makoto. There is no alias analysis, name
resolution for shadowed variables, indexing of arrays, or tracing
through helper functions. A read may be redundant or unreachable.
The scanner extracts no output formula.

## Generate a balanced panel

[design.mkt](design.mkt) expects inclusive low-bit masks in `limits`.
For `k` distinct read fields and widest bit width `w`, use the next
power of two at least `w` as the group count. Each group contains
all `2^k` choices of independently complementing the fields.
At position `b` in group `g`, the starting bit is the parity of
`g & b`. Two different positions agree in half the groups. The
result balances within-word pairs and crosses the polarity choices
without enumerating every word.

Use a new full background record per group. Copy that background for
each row and call `vary(&mut row, &fields, &limits, i)` with the
zero-based panel index. The background outside the selected columns
is preserved. Apply the schema's own canonicalization and rebuild
the typed object before labeling. `design_rows` returns zero for an
invalid design or a size overflow. `vary` returns false without
mutation on an invalid design or out-of-range index.

The number of labels grows exponentially with the number of fields.
The design can leave interactions between positions unobserved.
Choose array shapes and stack space for the resulting sample size.

## Learn a paired representation

This optional step requires paired observations of the same object
in both representations. It assumes scalar columns stay in the
same order and each source scalar can be recovered from its
corresponding observed scalar. No output labels enter this step.

Supply `READ_COUNT` and `CAL_ROWS` as positive usize constants.
Include [view.mkt](view.mkt) and [calibrate.mkt](calibrate.mkt).
For each selected column, give `calibrate(&mut channel, &xs, &ys)`
two arrays of `CAL_ROWS` u64 values. The observed values are `xs`
and the desired source values are `ys`. A successful return is one
plus the largest window span used, including zero span for a
constant. Zero return indicates failure, including any identical
observations with different desired values. Check the return value
before setting the view's readiness flag.

The fit starts with a constant. For increasing window spans it
tries equality tests for each observed pattern, skipping duplicate
patterns and constant endpoint positions. A feature is the vector
of rows satisfying the test. Elimination over binary vectors keeps
independent features and records how to express them using the
original tests. A pivot eliminates its entire u64 residual at once.
When every residual is zero, the retained tests with nonzero word
coefficients define the channel. Prediction combines the matching
coefficients by XOR. A full-width window distinguishes all distinct
observed values. Accurate reconstruction on new values depends on
the learned relationships extending beyond the pairs.

Use [export.mkt](export.mkt) to emit `restore_view`. For inference,
include the frozen comparison model, [view.mkt](view.mkt) and
[infer.mkt](infer.mkt). Pass the transformed record to
`view_predict(&view, &model, &observed)`. It checks that every
column used by the comparison model has a calibration. Only those
stored functions reconstruct the required values. The paired
records and the source function are absent.

Calibration needs quadratic workspace in `CAL_ROWS`. Each column
can store at most one independent feature per example. Wide
interactions or nearly unique observations can lead to memorization
and high fitting cost.
