# Arm step probes

From the repository root run `sh formal/native/reconciliation/top_probes/test.sh`
with Kamotsu from this checkout, jq and shasum. An optional first argument
selects a built executable. Follow the [step experiment](../top-control.md)
to build fresh C observations and ask Lean to check the resulting claims.

The reader checks the [ABI](abi.json) before generating 41 callbacks
and instrumenting the spans of 14 wrappers. The `instrument` command
creates a new file and reports the inserted declarations. The `witnesses`
command parses the complete traces in order and emits a Lean module and
the names of its claims. The `wrong-payload` control alters one SError
argument in that module. The host runs Clang against the pinned Sail
runtime and passes both propositions to Lean.

The small [C declarations](fixtures/procedures.c) exercise the insertion
boundaries. The two [generated](fixtures/generated.txt) and
[corrected](fixtures/corrected.txt) traces came from compiled wrappers
with the previous callback renderer. The reconstructed model already
contained the two edits. A private copy undid them for the ten-scenario
run. The eleven-scenario digest matches the published corrected trace.
Those fixtures check trace parsing, C generation and proof spelling.
Reproducing the original model identities requires the emissions in the
[step experiment](../top-control.md).
