# Assignment and branch controls

From `formal/lean` with a Kamotsu built from this checkout and an
[exported table history](../payload_trace/README.md), use a new path for
the first guard index.

```sh
a=audit/NativeProof
bash "$a/local_controls.sh" --assignments --history history --observe
bash "$a/local_controls.sh" --branches --history history --write guards.tsv
bash "$a/local_controls.sh" --branches --history history --check guards.tsv --observe
```

The [edit list](edits.tsv) records the relation to the original value,
containing function, old and new statement, path, site, old and new
operands and expected error. A dash denotes an unused column. Each edit
must apply exactly once in its own C function. The independent
[C reader](../descriptor_paths/README.md) returns five paths
and a scalar decision tree, or the reason a malformed projection failed.

Makoto checks each affected and unaffected path, tracing both fields back
to their original sources. Twelve edits affect 15 paths. Only the seven
edits preserving the original sources enter the live harness. It checks
each of the 35 calls independently and reaches 58 changed statements in
each build. Three ill-typed or out-of-scope descriptor operands and ten
malformed scalar projections must fail for their specified reasons.

The two changed decision trees preserve all descriptor paths. Makoto
uses the preceding table contents to choose the projected path for each
command, then emits the 262 guard rows in evaluation order. Observation
mode compares every marker to all three live layouts with and without
sanitizers and runs the [inverted branch](../branch_variants/README.md).
