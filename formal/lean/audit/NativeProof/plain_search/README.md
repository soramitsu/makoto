# Direct search observations

The [installer](src/source.mkt) adds complete C lines at ten
[reviewed anchors](anchors.tsv). It skips the read-only lookup that
shares a statement with remove. Each anchor must occur exactly once
among eligible lines, and erasing marked lines must recover every
byte of the translation unit.

Run from NativeProof with Kamotsu built from this checkout and the
history containing `process.c`, `table_cases.json` and `payload_owners.json`.

```sh
bash plain_search/test.sh "$history"
python3 -B arena_capture.py --plain --history "$history"
python3 -B arena_capture.py --plain --history "$history" --sanitize
```

Without a history argument the smoke test still checks the slab and
dispatch rewrites, the fresh and reused layouts and eight failures.
With a history it checks the hashes of both rewritten process files too.

[Replay](src/main.mkt) reads the logical row and owner ledgers, the
current process's allocation events and observations decoded by
[observer_stream](../observer_stream/README.md). The `decode` command
takes three files, namely the rows, the owner object and a JSON pair
of call groups and search records. Replay looks up addresses by live
owner, checks stack separation, hashes the key and visits each selected
entry until the first match. It checks each observed read against the
expected descriptor, index and byte. Each layout covers 35 searches,
56 probes and 136 reads. Replay returns the eight ordered projections
used by the [proof renderer](../capture_proofs/README.md).

Both builds exercise system allocation, immediate reuse and a separate
slot for each grant. Owners 9 and 11 have the same address in the reuse
run. A stale address substituted into the fresh trace must fail. The
nine recording changes never dereference stale pointers. Five executions
of the control binary change one C operand each. Every control requires
the diagnostic for the intended operand and call. The independent Lean
checks of submitted observations are a separate step.
