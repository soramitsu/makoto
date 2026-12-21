# Learning a shared digit table from examples

[Search](fit.mkt) · [Prediction](predict.mkt) · [Export](export.mkt)

This native Makoto learner fits one u32 response per complete record.
The model is a table of observed symbols accessed by a tuple of
variable length. There is no grammar of candidate expressions. An
axis can represent a whole context value or the current digit of a
numerical input. There is no special context slot.

## Binding a finite table

Supply positive usize constants `FIELDS`, `TRAIN_ROWS`, `LEVELS`,
`SOURCES`, `CAPACITY` and `WORK`. Provide a stable
`training_row(i: usize, layout: u8) -> [u64; FIELDS]` and an array of
u32 answers in the same order. Use the same layout for prediction.

```makoto
let mut model = empty_model();
let ok = fit(&mut model, &labels, count, layout);
if !ok { return false; }
let word = predict(&model, &row);
```

The learner reads only the first `count` records and answers. It
uses the first pass to measure every field and a second pass to
cache the candidate columns. The empty model and a failed fit return
`None`. A constant table has no axes and returns its observed word.

## Learning the alphabet and the axes

The initial radix is the smaller of `LEVELS` and the integer square
root of the sample count. A varying scalar with no more distinct
values than this limit can supply a whole-value context. Its alphabet
is the list of observed u64 values. Contexts keep their values at
every place in a numeral.

The learner tries successively smaller integer bases down to two.
For each base it computes the number of places needed by the largest
observed answer. A varying input can supply a stream of digits if it
reaches the highest such place. Integer division and remainder give
successive digits. A column can qualify for both roles.

For each radix, search candidate subsets in increasing order of size.
The product of the alphabet sizes is the number of table cells. The
search skips tables larger than the number of complete fitting records.
Every place in every fitting row contributes a key and an observed
symbol to the *same* table. Reject a key with contradictory responses
and reject a table with any unobserved cells. Accept the first complete
consistent table. Column order breaks ties within an arity.

Prediction uses the same arithmetic to take a digit from each selected
stream. Combine those digits and the indices of all context values
into one mixed-radix index. Look up the symbol, multiply by the current
place value and accumulate the word. An unknown context or a result
outside the u32 range gives `None`.

For deployment, `export_model(&model)` writes a Makoto restore function
with the io capability. Compile it with the predictor and the same
field count and limits, then call `restore(&mut model)` on an empty
model. The saved model contains the radix, place count, axes,
context values and output symbols. It needs no training rows.

## Limits

A common radix, aligned places, one reusable table and full observed
coverage are assumptions. A rule involving carries or shifts across
places may not fit. If a new input contains additional high digits,
the predictor considers only the fitted number of places. A missing
context is different from a new combination of known digits.

`SOURCES` bounds cached axes. `CAPACITY` must cover the number of
fitting rows. `LEVELS` should be between 2 and 255 because symbols
are stored as u8 values, with 255 reserved for an unobserved cell.
`WORK` limits subset traversal steps per radix and arity. The search
can grow combinatorially. The algorithm has no separate limit on the
number of context fields. For diagnostics, call `fit_status` with the
same arguments as `fit`. It returns 1 on success, 0 when no table fits,
and 2 for an invalid request or a resource failure.
