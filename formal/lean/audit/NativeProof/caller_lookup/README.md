# Caller lookup observations

From `formal/lean/audit/NativeProof`, run `bash caller_lookup/test.sh` for
the pinned C prelude, 25 source changes and the wire-format examples.
The script builds a disposable copy unless `CALLER_LOOKUP` names a
binary. For the complete direct-table history run

```sh
bash local_controls.sh --caller --history "$history"
bash local_controls.sh --lookup --history "$history"
```

The first command observes the System, Reuse and Fresh layouts in
ordinary C and ASan/UBSan. The second checks swapped comparisons,
overshot search misses and changed replacement tests on fresh slots.

The package reads files supplied by the C bridge in [`arena_inputs/headers.sh`](../arena_inputs/headers.sh).

* `predicate` checks the complete block between the adjacent statements
  against `prelude.c.inc` and quotes the actual break condition for
  `LocalPredicate`. `prepare` applies `probes.jsonl` and verifies that
  erasing the seven hooks restores the original. `source-edits` checks
  each mutation in `edits.jsonl` against the same block reader.
* `parse` reads the raw lookup log after separation of the short-circuit
  observations. `comparisons` retains the actual operand addresses and
  their order, including in deliberately changed executions.
* `check` reconstructs the expected records from the 35 published rows
  and independently decoded headers, local samples, queries, bucket
  descriptors, table addresses, probes, search results and guard paths.
  It reports the first changed event and its call number. `controls`
  additionally checks 46 hash steps, 56 candidates and 38 comparisons
  and rejects 24 changed fields and five order edits in every layout.

The reader retains process addresses for immediate comparison. The
separate Lean checks use the emitted evidence and their own model of
the generated search.
