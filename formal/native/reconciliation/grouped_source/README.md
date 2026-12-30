# Grouped C source

This program applies the [grouping pass](../../../../crates/makoto-cgen/benchmarks/reconciliation/blocked.md) to the emitted reconciliation C. It inserts the C header with the grouped code before the public batch entry and replaces the entry's scalar call. The two digests bind the emitted release and the result.

```sh
sh formal/native/reconciliation/grouped_source/test.sh [EXECUTABLE]
```

[`grouped_observe.sh`](../grouped_observe.sh) runs it for [`vector_verify.sh`](../vector_verify.sh).
