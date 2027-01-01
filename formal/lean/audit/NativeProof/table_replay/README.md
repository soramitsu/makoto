# Linked table observations

The linked store audit runs the interpreter and the compiled C program, then
this Makoto reader to generate the inputs for `TableReplay`, `TableCapture`
and `DemoTable`. The [demo projection](../demo_projection/README.md) supplies
the caller and display branches. Lean and leanchecker check the declarations in the same
order as the surrounding proofs. Raw addresses and their declarations live
only in the temporary capture directory.

Use a retained `table_cases.json` and its corresponding generated `process.c`.
Run `./test.sh TABLE_CASES_JSON PROCESS_C` from this directory to compare the
command list, allocation requests and replay declarations against the reviewed
bytes. The test also checks malformed observations and runs the compiled
C controls. The capture step rebuilds the owner map separately for each
of the 35 operations, so a later allocation may use a released address.
The 306 raw descriptors from one run must be replayed with that run's map.

## Compiled C controls

Run these commands from the audit directory with the linked store's
retained Core and C observations.

```sh
bash table_c.sh --c DIR/process.c
bash table_c.sh --c DIR/process.c --sanitize
bash table_replay/test.sh DIR/table_cases.json DIR/process.c
```

[The qualification module](src/qualification.mkt) reads the nine
independent [C projections](../table_reader/README.md), checks the
omission counts and binds the three changed dispatch projections.
Both cleanup paths must agree on the omitted lines of `mk_heap_free`.
The ordinary and sanitized commands run the search, dispatch and
destruction harnesses and compare their complete replies.

The linked store driver passes a prepared Lean directory and the execution
observer to `table_c.sh --history DIR --observer PATH`. This runs the
direct calls, the same compiled controls, three ABI checks and the
descriptor and payload replays in dependency order. It retains the
operation, request, omission and ownership files. Only the temporary
capture module contains run-specific addresses.

Set `KAMOTSU` to a compiler from this checkout. For repeated runs, set
`TABLE_READER` and `TABLE_REPLAY` to the absolute paths of matching
executables. The linked audit can also reuse `RETRY_LEDGER` for its
Lean imports and `PAYLOAD_TRACE` for the ownership evidence.
