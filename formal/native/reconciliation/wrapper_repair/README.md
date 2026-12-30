# Arm step repairs

Run `sh formal/native/reconciliation/wrapper_repair/test.sh` from the
repository root with Kamotsu from this checkout, jq and shasum. The
optional first argument is the reader executable. For a pinned model
and a full Lean replay follow [the step experiment](../top-control.md).

* `both PLAN BODY` changes the T16 increment and restores the jump on
  a pending exception. Each anchor must be unique. Undoing the pair
  in reverse order must recover the original body. The `width` and
  `rethrow` commands each apply just one change.
* `emission PLAN MODEL START STOP` applies both edits to the half-open
  byte range. It checks the full derived SHA-256 before returning the
  unified diff with file-relative line numbers, a zero byte and the model.
* `corrected PLAN SOURCE CANDIDATE SUFFIX` compares ordered acyclic
  decision graphs. Children must precede their parents. Structural
  interning permits different numbering and sharing. On the Sail side,
  an unmatched handler propagates the exception and a sequential
  advance tests the encoding. All fourteen roots must agree. In
  `rollback` mode only the instruction execution root must differ.
  Both modes render an independent Lean input. Lean must reject each
  single-edit rollback by definitional equality.

The reader pins the [plan](plan.json) and [Lean suffix](corrected.lean.in).
The [Sail graph](fixtures/source.json) and [corrected graph](fixtures/fixed.json)
were obtained from the previous reader with pinned Arm sources and a
reconstructed C translation. The latter reproduces the recorded
`TopCorrected.lean` digest. The fixtures do not establish provenance
of the reconstructed C file or validate a complete model emission.
