# Effect graph tables

[`effect_graph.sh`](../effect_graph.sh) uses this program to check the
coverage of the instruction signatures and to write the archived tables of
the effect graph. [`effect_terms`](../effect_terms) reads the Sail and C
bodies, [`effect_flow`](../effect_flow) derives the graph and
[`word_checks`](../word_checks) checks the widths. This program joins their
replies.

| Mode | Result |
| --- | --- |
| `coverage` | `covered` when the call sites name exactly the signatures. |
| `vocabulary` | The names, the writes and the targets that the graph omits. |
| `evidence` | The shared graphs, the folded guards and the pending widths. |
| `graph` | The graph tables and the report line. |
| `remaining` | The targets that an earlier stage did not cover. |
| `sources` | One graph for each remaining target. |
| `values` | The value tables and the report line. |
| `casts` | The number of machine integer casts in each C body. |

[`plan.json`](plan.json) has the pinned counts, the object digest and the
report digests of the graph, value and joint stages.

Run `sh formal/native/reconciliation/effect_tables/test.sh` with `KAMOTSU`
pointing to a compiler built from this checkout, or pass a built executable.
The fixtures contain seven recorded targets. The expected results come from
the functions of the original `effect_graph.py`.
