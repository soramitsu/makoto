# Byte RAM observations

Set `KAMOTSU` to an absolute path to Kamotsu built from this checkout.
Run from the repository root with `jq` on the path. Pass an optional
prebuilt `ram_trials` executable to either command. The second command
also uses Lean 4.30.0 and leanchecker on the path.

```sh
sh formal/native/reconciliation/ram_trials/test.sh
RAM_CHECK_LEAN=1 sh formal/native/reconciliation/ram_trials/test.sh
```

The reduced runtime in `fixtures/` tests the source reader. The observer
starts with the pinned public signatures, checks the three byte loops
and both adapters, rejects six changed loops and wraps only the two
byte definitions. The parent flushes a request header before each fork.
The observer records the endpoint file length at every read and write.
The [reader](src/main.mkt) recomputes those offsets and checks exact
duplicate requests, completed children and identical event order. A
separate sparse memory starts empty for every child. The proof generator
checks the zero-load restriction, coalesces consecutive bytes across
address wraparound and emits the certified Lean rows and ten controls.

The small fixture checks independent byte digests. The Lean fixture
repeats synthetic rows to reach the runner's required 4,180 children
and 8,666 events. For the measured traces, follow the [packet replay
instructions](../concrete_ram.md). The [host](../concrete_replay.sh)
binds the model, C inputs, memory and report identities, links the
observer and invokes Lean. The [plan](proof.json) lists the original
report and memory digests, twelve false claims and the order of edits.
