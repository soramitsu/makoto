# Guarded argument replies

The [reader](src/main.mkt) checks the source declarations and builds
the ordered argument list for the [reply proof](../execution-replies.md).
The host passes the exact byte ranges from the pinned model and uses the
scalar checker for the generated highest-set-bit scan.

* `sources` extracts 14 helper definitions. It compares three enum
  declarations with the generated C model, checks the default choice,
  requires the FPCR rounding field at bits 23 and 22, and matches the
  [nine primitive definitions](primitives.json).
* `sites` compares each binding with its parent trace and ordered
  requirements. It checks field bounds, slices, concatenation widths and
  the accepted input shapes for six helper families. An FP register read
  can only supply a rounding projection. Carry expansion has its own
  [proof](../execution-carry.md).
* `render` writes both independently evaluated [banks](../reply_tables/README.md)
  and all 550 trace references into the [Lean template](ExecutionRepliesRows.lean.in).
  Lean checks table equality, the common choice witness and the statement
  for each trace.

Run the reader with synthetic sources, the six argument families and
the original byte digests from the repository root.

```sh
sh formal/native/reconciliation/reply_rows/test.sh
```

This fixture exercises 17 rejection cases. The complete replay requires
the pinned write archive, Sail inputs, repaired model and Lean 4.30.0.
Use [the packet commands](../execution-replies.md#proof-boundary-and-replay)
for that check.
