# Primitive requests on early decoder paths

The [Makoto reader](src/main.mkt) checks the provenance of 24 IT reads and
12 five-bit scans. The [host](../operand_proofs.sh) opens the pinned
predecessors, checks the native trial observations and supplies independent
Sail and C projections. Run [the full packet commands](../inner-primitive.md)
with `--run-primitive` to replay those inputs.

* `route` compares the two fetch and dispatch trees. It checks the IT mode
  definitions, the halfword test, encoding tag, wrapper links, both decode
  attempts and the argument passed to T16. The host extracts the wrapper
  call indices with [the fetch reader](../thumb_predicates/README.md) and
  checks the C mode definitions.
* `tickets` resolves each use against the guarded, builtin or reply row
  selected by the availability partition and the decoder's path index.
* `bind` matches the actual call arguments, instruction group and body
  fragments. Five-bit scans also require the correct parameter slice and
  early event. The host checks the scan guards with the scalar reader.
  The output contains the decoder groups and the generated Lean rows.

Run `sh formal/native/reconciliation/primitive_sites/test.sh` with Kamotsu,
jq and shasum on PATH. The fixture uses a compact fetch route and 36
synthetic records. It checks the Lean bytes against the original generator
and rejects sixteen changes to the trees, row indices and body bindings.
The fixture does not supply the archived trials or prove that nRW is
preserved from fetch to the IT consumer.
