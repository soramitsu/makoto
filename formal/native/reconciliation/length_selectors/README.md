# Decoder selectors

Run `sh formal/native/reconciliation/length_selectors/test.sh` with the
checkout's `kamotsu` and `makotoc` on PATH. A positional argument selects
a previously built checker. The [packet replay](../inner-lengths.md)
uses `operand_proofs.sh --run-lengths`. The decoder join rebuilds the
same projection before importing it.

The shared guarded-write parser supplies lexical paths in both languages.
[The native readers](src/main.mkt) separately parse terminal Sail matches
and the generated C comparisons. Each reader derives a path of previous
misses and successful tests and checks it against the lexical paths.
Only then are the two decision trees compared. The packed insert decoder
has a separate check for its two empty labels and four source-only calls.

The checker takes a mode and a JSON file. It writes JSON on success and
leaves stdout empty on a failed check.

* `reduce` reads the generated function and its statement array, verifies
  that the two adjacent empty labels have no incoming branches and
  returns the reduced function and the erased label names.
* `records` reads batches of source lines, lexical source call paths,
  C statements, lexical C paths, pruned counts and labels, and the raw
  length reader counts and initial source line. It returns both trees,
  call and assertion locations, transfer paths, default branches, aliases
  and ordered shapes. [The fixture](case.jq) gives a two-call example.
* `history` checks projected writes and shadow-copy positions from the
  [guarded-write reader](../predicate_terms/README.md), or checks the packed insert widths and index
  expressions. Scalar guard evidence comes from the scalar proof reader.
* `inventory` [joins](src/join.mkt) those results to the sealed signatures,
  labels and gate bits. It checks both argument lists, field projections
  and assertion positions, then emits the ordinal tables and the ordered
  inputs to the [Lean table generator](../write_traces/).
* `mutations` applies the [15 packet controls](edits.json). Every edit must
  change the input and fail the normal reader.

For the port comparison, the older Arm revision `f7e11ae` and generated C
with SHA-256 starting `d65d3d27` supplied all 1,769 multi-call bodies.
The comparison normalized one-line branch spacing and removed unreachable
terminal match failures in **temporary inputs**. It used reconstructed
ordered labels and gate bits. The previous and current projections matched
on all five JSON tables and seven Lean modules. Lean 4.30.0 and leanchecker
accepted those modules with 103 audited declarations. The helper checks
also matched on the original older inputs. This fixture does not qualify
the repaired model or authenticate its packet. The packet replay retains
the original model and report pins.
