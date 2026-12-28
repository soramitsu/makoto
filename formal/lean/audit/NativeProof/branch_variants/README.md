# Changed branches and lookup observations

From `formal/lean` with a Kamotsu from this checkout and an
[exported table history](../payload_trace/README.md), run both modes.

```sh
bash audit/NativeProof/local_controls.sh --guard --history history
bash audit/NativeProof/local_controls.sh --lookup --history history
```

Makoto edits one C source and computes the exact changes allowed in the
observations. The capture host compiles and runs each source with fresh
slots, both ordinarily and under ASan/UBSan. Each modified program must
pass the 35 existing reply, descriptor and address checks. Each decoder
first checks the corrected trace. The host then restores one discrepant
observation at a time and requires rejection at its original call.

The guard variant inverts the final test in `mk_fn29` and exchanges the
returns. Only the site 5 bit may change, on ten appends and five refusals.
The lookup variants separately reverse the arguments of 38 comparisons,
advance the cursor past 19 misses and force six replacements to take a
fallback with the same index. The records forwarded for the Lean checks
retain the changed operands, exit cursors and conditions.
