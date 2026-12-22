# Learning an indexed read from intermediate values

These Makoto source fragments learn two tables from a trusted local
function. They use source access to identify a single indexed byte read.
During fitting the learner can observe its array index, even when the
function returns a constant on almost every object.

## Interface

1. Include `guided/readset.mkt`, `paths/codec.mkt`, `paths/analyze.mkt`
   and [analyze.mkt](analyze.mkt) with the object schema. Call
   `cut(source, encoder, target)` on the source bytes, record encoder
   and entry name. Check `valid`, column widths and the training budget.
   `render` emits a training-only function called `observe_address` using
   the original parameter, prefix and bound index.
2. Supply `FIELDS`, `BASE`, `WIDTH`, `KEY_A`, `KEY_B`, `AUX`, `ADDRESSES`
   and `ANSWERS` as constants. An absent second key or auxiliary column
   uses the sentinel `FIELDS`. Each table has 256 entries for one input
   byte or 65,536 entries for two. Bind `training_row(serial)` to a local
   record generator. Bind `address_label(row)` to the observer and
   `answer_label(row)` to the unmodified target, using the record decoder.
3. Include [predict.mkt](predict.mkt), [fit.mkt](fit.mkt) and
   [export.mkt](export.mkt) for training. Start with `empty_trace_model()`
   and zeroed `Coverage`. Call `fit` once. Export only on status zero.
   Codes 1 through 4 indicate an invalid plan, an out-of-range address,
   no independently writable slot or a failed composition check.
4. Include the record layout, plan constants, [predict.mkt](predict.mkt)
   and generated `restore()` in the prediction module. Restore once,
   then call `predict` for each encoded object. The page encoding stores
   every value exactly, including arbitrary wrapping changes in u32 words.

## What the fit assumes

The input is a pure deterministic function. A straight-line prefix of
immutable bindings reads one or two byte columns at static locations.
It computes a local index for one contiguous array of at most 256 bytes.
The read may be direct or go through a helper that forwards the array
and index unchanged. The analyzer accepts an optional matching upper
bound guard returning zero. Every observed index must be in bounds.

After the read, the answer depends only on the selected byte and
optionally one other byte distinct from the key columns. The analyzer
discards earlier scalar bindings and traces the remaining reads through
aliases. This is a restricted source scanner. Keep the record layout
faithful to the schema and use independently writable byte columns.

The fitter records every key's address and saves a witness key for each
reachable position. At least one such position must be independent of
the keys and auxiliary input. Holding that address fixed, training covers
the full response domain. The same response function applies at every
address, including positions occupied by key bytes. A fresh object at
each reachable address checks the composition.

Let k count the key bytes, a count the auxiliary bytes and R count the
reachable positions among N. Training takes `256^k + 256^(1+a) + R` calls.
The linear bound in N holds for fixed byte domains and these arity
limits. Expanding the number of local inputs would make exhaustive
coverage expensive. This approach needs the intermediate values during
training and makes no claim about learning arbitrary functions solely
from final answers.
