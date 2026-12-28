# Inline header observations

The [installer](src/source.mkt) adds four store observations to the
transfer-instrumented translation unit and two full images to the
harness. It checks unique anchors in [the program](writes.json)
and [the caller](harness.json), then removes the added lines to check
that every original byte survives.

Run from NativeProof with Kamotsu built from this checkout. The optional
history for the smoke test supplies the pinned `process.c`. The live runs
also use `table_cases.json` and `payload_owners.json`.

```sh
bash header_records/test.sh "$history"
python3 -B arena_capture.py --headers --history "$history" --readback
python3 -B arena_capture.py --headers --history "$history" --readback --sanitize
```

[The reader](src/main.mkt) consumes the complete shared log before
separating the table events from the [transfer records](../transfer_records/README.md).
It checks call boundaries and a nondecreasing allocation clock. Each
free advances the clock before the next observation. A write records
the number of completed transfers, including saves and empty shifts.
At each boundary the reader decodes all four triples from 96 bytes
in little-endian order.

`parse` emits one JSON line of frames followed by the original transfer
records. `markers` keeps the tag, row, clock and operation site for all
242 observations. `controls` moves five records across file boundaries,
requires the original phase or clock refusal and returns each changed
timeline for the Lean evidence. The separate [header replay](../header_events/README.md)
checks the contents of every frame.

Without a history the smoke test checks the harness, dispatch and eight
failures. With a history it checks both full translation units and the
actual caller used by the shared observer.
