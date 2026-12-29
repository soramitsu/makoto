# Grouped Sail results

The [native checker](src/main.mkt) binds both ordered image pairs and
their batch hashes. Each link must cover 1,949 instructions. The caller
adds 479. The reader checks each region, the 66-register count, the
trial seed, all twelve required batch outcomes, the two counter paths,
the complete ordered trial arrays and all 327 conditional sites. The
host passes compact JSON with sorted keys. The returned summary keeps
the original link records.

Run `sh formal/native/reconciliation/sail_results/test.sh` to replay the
synthetic short and extended reports and 19 observations recorded at
the transport and emulator boundaries. The synthetic links use the
published image and batch identifiers to exercise the binding checks.
They establish no execution claim about those images.

The [live controls](../grouped-arm64.md#reproduction) repeat these
observations using the independent stream transport, Unicorn, Capstone
and the bit-vector model. Set `SAIL_ARCHIVE` for the separate report
checks. The reader validates `sail-single.json`, applies five changes,
and, when available, checks `sail.json` and one missing branch outcome.
With `chain.json` and `slices.json` it also compares the independent
image identities, region hashes and caller word counts. Fresh executions
never use those archived verdicts.
