# Table translation units and memory sites

From `formal/lean/audit/NativeProof`, supply the
[exported table history](../payload_trace/README.md).

```sh
bash local_memory_sites.sh --history "$history" --controls
bash local_memory_sites.sh --history "$history" --readback --stdio --controls --sanitize
bash local_c_preservation.sh --history "$history" --reverse --reuse
```

The [reader](src/main.mkt) carries Clang's declaration indices through
the syntax pass, the reachable call graph and the typed body pass.
It rejects missing and repeated bodies before combining the projections.
The [driver](replay.sh) checks each layout against the memory-site
inventory, probe locations and stream operations. Changed C is examined
in a disposable directory. A control must fail at its intended check.

The [paired execution](simulation.sh) keeps the original declaration
objects for the [interpreter](../table_machine/README.md), checks each
translation unit's layouts in the C compiler and compares the complete
simulated and live reports. Only that step executes the selected trees.
