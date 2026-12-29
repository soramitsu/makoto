# Demo execution and caller paths

Use the `core.json`, `process.c` and `traces.json` files from the same linked
store observation. Run these commands in the audit directory.

```sh
bash demo_projection/check.sh --history DIR --traces
bash demo_projection/check.sh --history DIR --module DemoExecution
bash demo_projection/check.sh --history DIR --module DemoTable
bash demo_projection/test.sh DIR
```

Set `KAMOTSU` to a compiler from this checkout. To reuse previously built
executables set `DEMO_PROJECTION` and `TABLE_REPLAY`. Otherwise each command
builds in a temporary copy. The test pins all three outputs and checks
refusal of a duplicated marker, an altered translation and a stale trace.

The trace check rebuilds the normal run and the 28 allocation failures.
It compares every observation with the expected record, including the
identity of the unmodified Core bytes. It then adds the generated C identity
and emits canonical JSON. Both module projections repeat this check.

`comparison.json` records the independent model used by the comparison
induction. The projection checks each loop instruction and the invariant
and rank, then tests four changed operands for `DemoExecution`. The caller
interpreter follows moves, tags and returns, explores every admissible
reply, and keeps hit bytes symbolic in all six display cases. This closed
example uses at most 24 local slots, 16 prints and depth 64. Unsupported
instructions, missing returns or exhausted bounds fail the projection.

`DemoExecution` includes the changed error reply and ignored read for the
Lean counterexamples. `DemoTable` checks the reviewed C digest and gives
the stateful caller and display to [table replay](../table_replay/README.md).
The surrounding driver supplies imports, compiles each module and replays
it with leanchecker.
