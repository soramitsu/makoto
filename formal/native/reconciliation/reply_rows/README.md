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
* `carry-sites` pairs the 34 history positions by decoder, call and
  argument. It checks traces 27 through 30, rejects the swapped ordinal
  for each position and requires both fields to come from one source line.
* `carry-transfer` locates the tuple producer and both component writes.
  The host checks the selected block against its [template](carry_blocks.json)
  with the independent [generated-token reader](../compiler_views).
* `carry-render` writes separate Sail and C wire tables and all 17 sites
  into the [carry module](CarryRows.lean.in). `carry-c` checks the concrete
  tuple ABI and fills the [trial driver](carry.c.in).
* `helper-sources` extracts 19 immediate helpers, verifies four enum
  declarations and checks the primitive Sail definitions. The host
  compares the generated [reserved exit](reserved.c.in) and uses
  `helper-fixed` and `helper-scalable` to select the VFP width blocks.
  Each width check binds the exceptional jump to its final return.
* `helper-render` checks the recovered [writer trees](src/helper_rules.mkt),
  partitions 372 positions into 270 deterministic and 102 choice arguments,
  then writes both [lookup tables](src/helper_tables.mkt) to
  [HelperRows](HelperRows.lean.in). The [helper replay](../execution-helpers.md)
  checks the proof source and all native observations.

Run the reader with synthetic sources, the six argument families and
the original byte digests from the repository root.

```sh
sh formal/native/reconciliation/reply_rows/test.sh
```

This fixture exercises 17 reply, 14 carry and 19 helper rejection cases.
The complete replay requires
the pinned write archive, Sail inputs, repaired model and Lean 4.30.0.
Use [the packet commands](../execution-replies.md#proof-boundary-and-replay)
for that check.

During the port, the previous readers and Makoto produced the same
40,565-byte helper module and 27,581-byte carry module from reconstructed
bindings. Lean 4.30.0 and `leanchecker` accepted the modules. The dependency
checks covered 41 and 70 declarations respectively. All 372 changed helper
trees and all 34 swapped carry ordinals were rejected.

The available model had different exception formatting in 22 SIMD
decoders, a different FMOV failure path and different throw locations.
The original and native readers rejected those differences. The positive
comparison used a disposable copy adapted to the pinned spellings and
controlled runtime and executable metadata. A full replay against the
pinned archive and linked object remains open.
