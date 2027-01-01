# SVE vector effect tables

[`effect_vector.sh`](../effect_vector.sh) uses this program to select the
SVE targets, bind their call sites and summarize the rows. The program does
not decide a transfer. The Sail and C readers in
[`vector_reader`](../vector_reader) and
[`helper_syntax`](../helper_syntax) derive both sides independently, and
[`vector_projection`](../vector_projection) compares the lanes.

| Mode | Result |
| --- | --- |
| `candidates` | The integer vector targets that one guarded lane loop describes, without the deferred ones. |
| `bind` | One row for each reached call of a selected target, with its program and operand row. |
| `rows` | The row of each target from the source tree, the C tree and the projected lanes. |
| `edits` | The changed source and C bodies for the negative controls. |
| `verdict` | The number of refused edits by label. An edit with the same transfer is refused. |
| `summary` | The archived tables and the report line. |
| `select` | The predicate or remaining targets. The Sail and C comparison order must agree. |
| `stage-rows`, `stage-bodies`, `stage-summary` | The same steps for these two families. |
| `ordinary` | The remaining calls with a complete operand row. |

[`plan.json`](plan.json) has the pinned counts, the deferred targets, both
report digests and the false claims for Lean. The comment at the top of
[`main.mkt`](src/main.mkt) lists the arguments of each mode.

Run `sh formal/native/reconciliation/effect_vectors/test.sh` with `KAMOTSU`
pointing to a compiler built from this checkout, or pass a built executable.
The fixtures contain seven recorded targets with a small number of modeled
call sites. The expected results come from the functions of the
original `effect_vector.py`.
