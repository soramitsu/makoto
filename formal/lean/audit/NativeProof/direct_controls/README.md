# Direct C source controls

From `formal/lean/audit/NativeProof`, run the diagnostic smoke test.
Pass the [exported table history](../payload_trace/README.md) to also
stage the original and observed C translation units and compare the
complete 96-edit plan with the reference digest.

```sh
bash direct_controls/test.sh
bash direct_controls/test.sh "$history"
```

For the full proof run, supply the exported Lean history for the same
revision. The [driver](../local_c_direct.py) rebuilds the dependencies
from source before checking the 60 live modules.

```sh
python3 -B local_c_direct.py --history "$history" --jobs 4 --controls
```

The [native checker](src/main.mkt) reads the
[251 dependencies](../capture_proofs/direct.txt), [live inventory](live.txt)
and [edits](edits.jsonl). Each edit names one file, the unique original
spelling, its replacement and the exact Lean module and theorem expected
to fail. Four edits also require re-elaborating `LocalCDirect` to reload
a changed file. The driver copies both source trees into a fresh directory
and asks the C compiler to accept the altered unit first. A Lean error
counts only on a line within the named theorem and only for an expected
mismatch or `rfl` failure. An import failure or a diagnostic on a different
theorem cannot stand in for a source rejection.

Separate controls check the registry layout assertion and five invalid
inputs to `cSource%`. The [positive input](Lines.lean.inc) checks an
empty line and exact whitespace across the 64-line block boundary.
The smoke test checks the inputs and diagnostic parser. Only the full
command runs all of the corresponding Lean theorems and leanchecker.
