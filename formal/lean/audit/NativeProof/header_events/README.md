# Inline table header replay

[Replay](src/main.mkt) starts with a zeroed 96-byte table at the address
recorded by the first search. It checks the address and all incoming
words, derives the bucket and required stores from the key, previous
image and owner ledger, then applies exactly those stores. Both ends
of every nonempty transfer and every new allocation must stay outside
the inline table. Each outgoing image must agree with the live storage
addresses, chain lengths and capacities from the logical history.

Run from NativeProof with Kamotsu built from this checkout and the direct
C history. The plan smoke test also requires `arena.json`.

```sh
bash header_events/test.sh "$history"
python3 -B arena_capture.py --headers --history "$history"
python3 -B arena_capture.py --headers --history "$history" --sanitize
bash capture_proofs/test.sh "$history"
```

Add `--readback` to either live command to check each stdio submission.
Every layout has 42 writes and 70 complete images across 35 calls.
The write counts are seven capacity stores, fifteen pointer stores,
ten increments and ten decrements. A failed reserve still writes its
pointer. Removing the last pair still follows a zero-width shift.

The [controls](src/edits.mkt) change fourteen frames and redirect four
local operands across the table. The independent [transfer replay](../transfer_events/README.md)
must accept each redirected operand before the table check rejects
the overlap. Five further executions temporarily alter the actual
C store and restore the intended state before the next use. Replay
requires the expected rejection, repairs just the observed word from
the image of that process and checks the repaired frames again.

The host forwards every accepted and refused pair to
[the evidence renderer](../capture_proofs/README.md). Its smoke test
checks evidence emission. Independent Lean replay remains part of
the qualification run.
