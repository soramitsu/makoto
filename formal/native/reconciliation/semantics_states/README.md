# States for the compiled and the interpreted bodies

[semantics_bodies.sh](../semantics_bodies.sh) and
[semantics_flags.sh](../semantics_flags.sh) run the Lean interpreter and
compiled code on the same states. That comparison is a test of the model. It
is not part of a proof. This reader makes the states, writes the C program
that loads them and checks what both sides print.

| Call | Result |
| --- | --- |
| `inputs bodies`, `inputs flags` | 2,344 or 668 states, one per line |
| `fields pinned\|extracted MODEL.C` | the 32 fields of the register structure |
| `clauses KIND PLAN SAIL` | nothing if each Sail clause occurs once |
| `layout KIND PLAN IMAGE FIELDS [EARLIER MODEL.C]` | nothing if cells and fields match |
| `program KIND PLAN IMAGE FIELDS TEMPLATE` | the C program |
| `stops KIND OUTPUT ERRORS [LISTING]` | the number of stops, if each has its message |
| `results KIND INPUTS OUTPUT MODEL` | the facts for the report, if both sides agree |
| `recorded flags REPORT` | nothing if a report names these states |

The pseudorandom part of the states is the sequence that Python's
`random.Random` gives for the seed of the retired drivers, so the recorded
digests still hold. The C templates [bodies.c.in](bodies.c.in) and
[flags.c.in](flags.c.in) and the Lean programs [bodies.lean](bodies.lean) and
[flags.lean](flags.lean) also come from those drivers.

## Check

From the checkout, with a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/semantics_states/test.sh
```

[The recorded calls](cases.json) hold altered clauses, layouts and results
with the answers of the Python drivers.
