# Operand proof stages

The [operand driver](../operand_proofs.sh) uses this package for its command
line and for the small projections between two readers.
[`stages.json`](../operand_audit/stages.json) records the inputs, parents,
false claims and report digest of each stage.

Run `sh formal/native/reconciliation/operand_stages/test.sh` with `KAMOTSU`
pointing to a compiler built from this checkout, or pass a built executable.
The expected projections and the status of each command line were recorded
from the original driver.
