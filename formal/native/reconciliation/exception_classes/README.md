# Exception classifier extraction

Run the portable test with a Kamotsu built from this checkout, `jq`,
`gzip` and `shasum`.

```sh
sh formal/native/reconciliation/exception_classes/test.sh
```

Set `KAMOTSU` to choose a compiler or pass a checker path as the first
argument. For an independent kernel check, supply Lean 4.30.0's executable
directory and the five pinned modules from the corrected wrapper proof.

```sh
sh formal/native/reconciliation/exception_classes/test.sh --lean "$lean_bin" "$reference"
```

The optional check builds the five modules after comparing their hashes
with [the depth inventory](../top_depth.json), followed by the local
depth, width and classifier modules. It checks the two table equalities
by definitional equality, runs leanchecker and requires five changed C
definitions to fail at the corresponding theorem.

## What the reader checks

* [`tags` and `sail`](src/sources.mkt) recover the 41 ordered exception
  tags, compare the emitted enum including escaped identifiers, check
  the EL2 initializer and the catch-all assertion, and read each Sail
  arm. An arm records its tag, class number, instruction-length validity
  and allowed origin. The three adjustments retain their ordered
  comparisons, guards and increments.
* [`c`](src/generated.mkt) checks the emitted signatures, initialization,
  all discriminator edges, scratch assignments, origin tests, catch-all
  calls, common joins and the copy of the resulting class into the tuple.
  It reads 22 AArch32 rules and 39 AArch64 rules. The [host](../top_variant.py)
  uses the existing C syntax reader and [typed arithmetic evaluator](../top_variant_reader.py)
  to project the statements and evaluate the adjustment blocks.
* [`lean` and `edits`](src/observations.mkt) preserve separate Sail and C
  definitions, render the declarations consumed by [TopVariant](../TopVariant.lean),
  and apply the nine historical C changes. Four changes should be rejected
  by the reader. Five produce different tables for Lean to reject.

The compressed fixture contains declarations, procedure fragments,
statement projections and the projected edits. The comparison used
authenticated Sail inputs and a reconstructed C emission. Both readers
rejected an additional unreachable `sail_match_failure` after each
selector's catch-all. Private comparison copies omit these two calls.
The fixture checks the extracted declarations and failure behavior.
The [full variant procedure](../top-variant.md) still requires the exact
published C digest and checks the rest of the wrapper execution.
