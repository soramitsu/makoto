# Decoder exits

Run `sh formal/native/reconciliation/decoder_exits/test.sh` with jq,
shasum and a Kamotsu built from this checkout. The script also accepts
a frozen executable as its first argument. It reads the C fixture as
data and compares the generated Lean bytes against an independent
reference digest.

The [archive host](../operand_proofs.sh) invokes the following modes.

- `earlier LINES` reads arrays of C statements. Each decoder has its own
  block stack, forward label map and set of unit locals. The reader checks
  allocation, payload, source span, cleanup, flag assignment and pending
  transfer for each exception. It also records helper calls followed by a
  pending check. `transfers LINES` adds the normal and pending exit paths of
  execution calls.
- `flags EVENTS SETTINGS` classifies the erased FP16 and packed insert
  alternatives. It checks each source guard before erasing an event.
- `batch INPUT SETTINGS MODEL` compares the transfers with the original
  source spans, live calls and generated assertions. The input pairs
  decoder rows with the name and byte bounds of each generated function.
  The model supplies the original C bytes for the unchecked-call graph.
  The first traversal starts from unchecked execution calls. The second
  adds the remaining decoder dependencies. Both reject internal uses of
  the pending flag and unsupported indirect calls.
- `audit INPUT SETTINGS MODEL` also requires all 3,909 decoders, 11,235
  calls, 398 unchecked transfers, 199 direct roots, 740 reachable bodies,
  872 total support functions, 501 helper checks, 875 assertions and
  6,082 exceptions in the repaired model.
- `render ROWS TEMPLATE` numbers the graph in name order and emits one
  Lean summary per distinct exit in first-use order. It returns the count,
  a newline and the full module. The [completion reader](../exit_index/README.md)
  independently resolves each ordered label to a ticket.

For the pinned replay run `check_inner returns` in the
[inner audit](../inner-paths.md#reproduction). This selects
`operand_proofs.sh --run-returns`, validates the report identity and
checks the [transfer theorem](../InnerReturns.lean) and generated rows.
The theorem assumes that external calls preserve the pending flag and
the specified destructor preserves the projected state.
