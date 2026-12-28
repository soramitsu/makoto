# Shared arena replay

[Replay](src/main.mkt) computes the grant and release plan directly from
the table cases and logical owner ledger. Each grant needs a positive
aligned address, its requested size and a range disjoint from every
live allocation. In the shared arena it also needs the first free
384-byte slot. A release must match the live owner, address and extent.
Each prefix ends with a separate cleanup. Replay checks that cleanup on
a copy of the heap before continuing the longer history.

The byte check walks the table in bucket order and decodes the pointer,
length and capacity in each 24-byte field. It checks the field's position
and matches its descriptor to the current logical owner. This covers
306 fields per complete run, including two distinct cells for an empty
key and value.

From NativeProof, use Kamotsu built from this checkout and the history
from the direct C run. The smoke test takes the four-file history with
`arena.json`. Without a path it tests release and ledger diagnostics.

```sh
bash arena_replay/test.sh "$history"
python3 -B arena_capture.py --history "$history"
python3 -B arena_capture.py --history "$history" --sanitize
```

The live runs need `process.c`, `table_cases.json` and `payload_owners.json`.
They check one system allocation run and all 36 shared arena prefixes.
The `collect` command translates each observed address relative to its
slab base, checks that every earlier call agrees with the previous run
and emits the portable ledger. The `portable` command independently
replays the supplied ledger with the common non-null slab base 384.

[Controls](src/edits.mkt) change fourteen portable records, including
a stale owner at a reused address, and six field observations. Four
additional builds change the extent or alignment passed to a release.
The harness must stop at the expected C check. These observations feed
the [Lean submission renderer](../capture_proofs/README.md).
