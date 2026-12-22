# Learning a lookup from final answers

These Makoto fragments use a restricted source analysis to design
examples. During fitting the only label is the function's returned
`u32`. No instrumentation, index trace or partial execution is needed.

## Integration

1. With the schema, include `guided/readset.mkt`, `paths/codec.mkt`,
   `paths/analyze.mkt`, the static part of `traces/analyze.mkt` through
   `cut`, then [analyze.mkt](analyze.mkt). Call `analyze_layout` on
   source, encoder and entry name bytes. Validate the layout and widths
   against the trusted record codec before compiling a training package.
2. Supply `FIELDS`, `BASE`, `WIDTH`, `KEY_A`, `KEY_B`, `AUX`, `DIV_A`,
   `MOD_A`, `DIV_B`, `MOD_B`, `GATE_Z`, `GATE_Y` and `DEGREE` from
   the plan. Absent columns use `FIELDS`. Absent equality literals use
   256. The divisors and moduli must be positive. The second axis of
   a one-key lookup has divisor and modulus one.
3. Include [predict.mkt](predict.mkt), [fit.mkt](fit.mkt) and
   [export.mkt](export.mkt). Supply a positive `MAX_TRAIN_ROWS`,
   `training_row(serial)` returning an encoded record and
   `answer_label(row)` returning the final word on its decoded object.
   Start with `empty_model()` and `empty_ledger()`. On status zero from
   `fit`, call `export_model`. Failure statuses 1 through 5 indicate
   invalid layout, budget or diversity limit, missing contrast,
   unresolved column, and failed composition check respectively.
4. The inference package needs the layout, [predict.mkt](predict.mkt)
   and the exported `restore()`. Restore once and call `predict` on
   each encoded object. Neither the original function nor its indexing
   expression is included.

## Supported source

Use pure, deterministic, total functions over independently writable
record bytes. The static walker follows immutable aliases and one
indexed read, either direct or through a forwarding helper. An optional
matching upper-bound guard may return zero. All actual subscripts must
be valid for the supported model.

One or two byte reads produce groups via unsigned division or remainder
by a positive decimal literal. Later immutable bindings may combine
these groups. The analyzer retains how each input is grouped and discards
the expression combining groups. The product of group counts must equal
the array width, currently 2 through 128.

The final word is a wrapping u32 polynomial in the selected byte and at
most one extra byte outside the array and distinct from the keys. The
analyzer accepts degree up to four and one optional equality conjunction
on the two inputs with literal branch results. It keeps the comparison
values and degree bound, discarding the branch results and polynomial
coefficients. This is a conservative scanner for the specific syntax
in the examples, with the normal record-layout and type assumptions
of the source walker.

## Why the probes work

The fitter sets free array entries to a common value while holding the
key bytes in one class. It learns the two-dimensional Newton forward
differences on consecutive points, reflecting each axis if necessary
to keep the equality exception outside the sample grid. For a polynomial
of degree d, differences above d vanish. Integer binomial coefficients
are computed before multiplying by learned wrapping differences. A query
at the exceptional pair measures the jump. Mixed terms are allowed.

A change between two final answers with the keys fixed identifies a
class that selects a free column. The learner tries further classes
when the selected value is itself a fixed key. It needs some reachable
free column and a response that can change with the selected byte.

The resulting pair of values is reused to test individual columns.
The previous spacing prioritizes candidates. Every selected free column
must reproduce the contrasting answer. When a class selects a key,
the learner looks for a distinguishing assignment within that class.
It can use either key if their responses are indistinguishable there.

A single pooled allowance of twice the width covers column searches.
A sufficiently irregular order may exhaust it. The learner returns a
failure in that case. It also stops before collecting every possible
value of any read byte. The ledger records training calls and the
observed byte counts, including final composition checks.
