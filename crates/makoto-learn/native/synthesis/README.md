# Learning a lookup from a layout and example results

This native Makoto learner separates **where to sample** from **what to
fit**. The source reader can guide sample generation. The solver has no
source, graph, operator assignments, list of constants, trace or teacher.
It receives five layout numbers plus example data. The same solver handles
an unchanged payload, a conditional response and a sparse exception.

## Interfaces

Use the source fragments together in the module that owns the record
codec. The record is an array of `FIELDS` unsigned 64-bit scalars. Absent
columns use the sentinel `FIELDS`. All columns used here hold bytes.

1. **Analyze the source.** Include the scanner from `guided/readset.mkt`,
   `paths/codec.mkt`, `paths/analyze.mkt`, the static part of
   `traces/analyze.mkt` through `cut`, and `templates/{ir,parse}.mkt`.
   [sampling](analyze.mkt) invokes the parser on the source, encoder and
   entry name. Check validity and byte widths. Pass `KEY_A`, `KEY_B`,
   `BASE`, `WIDTH` and `AUX` to both the provider and the solver.
   Give only the provider the Cartesian product of the two sets of
   three sample values. These are local neighbors of a live comparison
   on each axis, or default marks when no direct comparison was found.
2. **Make examples.** Bind `training_row(serial)` to a deterministic
   full record generator, `fetch_label(row, serial)` to the local target's
   final u32 result and `coverage(i)` to the nine input pairs. Define
   `MAX_TRAIN_ROWS`. Include [data](data.mkt) and [generate](generate.mkt).
   Call `gather` with `blank_points()` and storage for `ROUTE_ROWS` words.
   Require exactly `ROWS` calls. A smaller budget is rejected before the
   first call. Never send the reason for sampling a point to the solver.
3. **Solve in a separate module.** Include the same deterministic row
   generator, [data](data.mkt), [routing](routing.mkt), [prediction](predict.mkt),
   [regression](regression.mkt), [fitting](fit.mkt) and [route search](route.mkt).
   Call `solve(&points, &words, &mut model)` on an `empty_model()`.
   The generator seed and the observed contrast regenerate each varying
   record in order. Discard the model on failure. Include [export](export.mkt)
   and [route export](route_export.mkt) to write a successful fit as Makoto.
4. **Predict.** Include the layout, `routing.mkt`, `predict.mkt` and the
   exported model. Call `restore()` once, then `predict(&model, &row)`.

## What is learned

The first 128 examples set the entire array to z. Even a key that is
itself a payload cannot change the value returned by that read. This
produces response samples (z, y, word), with y the optional auxiliary
byte. The next 4N + 64 examples alternate independent records and
contrasts between two z values that produced different words at one y.
If there is no contrast they all use independent records. Keys are left
free on this second pass. Training uses **4N + 192** final answers.
The number of calls and stored scalar observations is linear in N.
Constructing and checking N payloads on each varying record costs
quadratic work even before candidate search.

The response is an ordered list of up to 16 regions. On each pass the
solver sorts the remaining distinct points in each direction on each
axis. It takes the largest exact prefix, including all ties at a cut.
A region can use the following models.

| Candidate | Parameters inferred from the points |
| --- | --- |
| Newton interpolation | Forward differences on the observed 5 by 5 grid, or its unary restriction |
| Constant or scaled feature | Bias and gain on either byte, sum, difference, product, XOR, OR or AND |
| Product of powers plus bias | Independent exponents from 0 through 7 and a wrapping bias |
| Integer quotient | Orientation, byte slope and positive byte denominator in `floor((a*x+y)/d)` |

Arithmetic wraps at u32. An odd feature difference determines an affine
gain uniquely. Unit gain is tried separately. New local formulas need
three distinct points. Constants and the independently fitted grid can
cover smaller regions. Conflicting words at one coordinate fail the fit.

For each varying record, keep **every** slot whose modeled response
equals the observed word. [Route search](route.mkt) first tries bit
projections with replacement, either direction and every offset at
power-of-two widths. It tests partial assignments against the possible
residues, allowing one million prefix visits per offset and direction.
A second search enumerates accumulator programs up to four operations.
The starting value is either raw key. Each instruction adds, subtracts,
multiplies, XORs, divides or takes the remainder with a key or a shared
learned byte parameter. The final slot is reduced modulo the width.
Division and remainder must be defined even when a key is zero.
The first consistent route wins. The fitter rechecks its varying rows.

## Scope

This is a bounded search with explicit modeling choices. It supports
one indexed byte read of width 2–128, one or two key bytes and at most
one additional response byte outside the array. It assumes the result
depends on the selected value and that extra byte. The parser accepts
a subset of Makoto with aliases, scalar bindings, simple forwarding
helpers and conditionals. Its temporary programs have 96 registers.
Coverage uses the first live direct comparison with an in-range literal
on each axis. Indirect comparisons or additional branches can go
unobserved. The planner can therefore affect the result through **which
inputs appear**. A consistent fit does not establish equivalence on
every record, and neither the training budget nor the search guarantees
a fit for arbitrary code.
