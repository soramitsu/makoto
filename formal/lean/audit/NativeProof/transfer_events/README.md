# Replaying table transfers

The [scheduler](src/plan.mkt) predicts operations from the previous
bucket, search result and owner ledger. It accounts for successful
growth, a failed request, replacement and removal. A zero-width shift
still has two checked endpoints. Local-route reports use the slot
from the selected table. Physical replay computes the slot from the
original query bytes.

[Replay](src/main.mkt) starts with no live allocations. It walks the
observations in order with the allocation and release clock for each
call, including teardown. It checks the kind, phase, byte count, local
and bucket operands, permitted overlap and all input bytes before
committing the destination. For each of 35 calls it compares the
reconstructed bytes to that call's independently captured fields.
A later table image never supplies bytes for an earlier step.

Run from NativeProof with the table history and Kamotsu built from
this checkout.

```sh
bash transfer_events/test.sh "$history"
python3 -B arena_capture.py --transfer --history "$history"
python3 -B arena_capture.py --transfer --history "$history" --sanitize
bash capture_proofs/test.sh "$history"
```

The smoke test checks the plan for 35 known decisions and rejects a
hit before any insertion. The live commands require `process.c`,
`table_cases.json` and `payload_owners.json`. Each build exercises system
allocation, immediate reuse and a fresh slot per grant. Each layout
covers 45 transfers totaling 1,872 bytes, 50 releases and 306 field
images. The six operation counts are three growth copies, ten appends,
six replacements, ten removals, ten shifts and six saves.

`decode` takes the two ledgers and a JSON array of five observations
in order. They are allocation calls, cleanup, search results, captured
fields and [transfer records](../transfer_records/README.md). It emits
the transfer and release rows. `controls` applies thirteen isolated
[record changes](src/edits.mkt) and requires each specific diagnostic.
`refuse` checks five independent C executions with changed operands.
The host retains changed observations for the separate
[Lean proof renderer](../transfer_proofs/README.md). The final smoke
test checks evidence generation. A proof claim also requires the Lean
replay in the qualification procedure.
