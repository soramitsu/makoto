# Operand proof stages

The [operand driver](../operand_proofs.sh) uses this package for its command
line and for the small projections between two readers.
[`stages.json`](../operand_audit/stages.json) records the inputs, parents,
false claims and report digest of each stage.

Run `sh formal/native/reconciliation/operand_stages/test.sh` with `KAMOTSU`
pointing to a compiler built from this checkout, or pass a built executable.
The expected projections and the status of each command line were recorded
from the original driver.

`PROOF_READERS=DIR sh formal/native/reconciliation/operand_stages/replies.sh`
gives the driver replies with missing or surplus rows and other forms that no
reader may send. The driver must refuse each one. It also checks that a failed
copy, a missing or killed reader and a time limit stop the driver and do not
count as the refusal of a changed input, and that a program that prints nothing
and ends with status 0 is refused. `DIR` holds built copies of `json_rows`
and `proof_archive`.
