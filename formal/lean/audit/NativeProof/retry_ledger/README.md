# Store retries and allocation identities

Use a disposable linked-store history directory containing the original
`process.c` and the `retries.json` and `clean.json` that the modes `retries`
and `retries --clean` of [`production/execution.mkt`](../production/execution.mkt)
print. From the audit directory, run

```sh
bash retry_ledger/check.sh --history DIR
bash retry_ledger/check.sh --history DIR --sanitize
bash retry_ledger/check.sh --history DIR --module ObservedHistory
bash retry_ledger/test.sh DIR
```

The first two commands write `allocations.json` and
`clean_allocations.json` after all checks pass. The second enables address
and undefined behavior sanitizers for the original generated C. The test
uses a separate temporary directory and compares the generated ledgers,
three altered C programs and all four Lean proof bodies with the original
reference digests. Use `KAMOTSU` for the compiler or set `RETRY_LEDGER` to
a prebuilt executable.

Makoto validates the interpreter protocol before the C harness runs. For
each of 60 allocation refusals it requires the original store and the
exact request prefix of the corresponding successful retry. It checks
every reply, bucket, capacity and history entry across the 83 calls.
Only a granted 72-byte allocation creates a history-node identity.
The 23 successful calls must reproduce the clean process after the six
discarded identities are removed and the other eleven are renumbered.

`controls.json` changes ten retry observations and nine clean observations.
Each must produce the specified diagnostic. Three independent C edits
omit denied-insertion cleanup, lose the prior undo head or leak a popped
node. Each changed process must reproduce the earlier output and fail
the ownership assertion at its assigned row.

`--module` uses the checked ledgers and interpreter snapshots. It writes
one of `ObservedHistory`, `ObservedOwnership`, `HistoryReplay` or
`CleanReplay`. The first includes four false snapshots of a failed undo.
The linked audit runs [the retry driver](../retry_execution.sh). To repeat
that stage, use the disposable directory with its original `core.json`
and `process.c`, the compiled audit dependencies and the compiled
`GetAllocation`, `ReadReserve`, `SearchRead`, `SearchExecution` and
`TableUpdates` modules. Keep that directory and the project's Lean library
on `LEAN_PATH`. Supply the [interpreter observer](../production/execution.mkt)
compiled from the same checkout.

```sh
bash retry_execution.sh --history DIR --observer FILE --sanitize
```

The driver runs the observer twice and then checks both C traces.
Makoto orders all 35 modules, checks the history, edit and table coverage,
and supplies the Lean imports. The shell invokes the
[projection](../table_projection/README.md) and ledger tools, Lean and
leanchecker. It stops at the first failure. Set `TABLE_PROJECTION` and
`RETRY_LEDGER` to use prebuilt tools. Without them the driver builds
temporary packages.
