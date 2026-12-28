# Direct table syntax and event clock

The [clock audit](src/clock.mkt) checks the Clang translation unit used
by the table harness. It compares declarations, validates both operations
on the event array, checks every counter update and verifies the log
opens and closes. It allows ordinary reads through parentheses. Each
reference must bind to the original global declaration. A write or an
array decay must occur inside a reviewed syntax span, even if a copied
node reuses a Clang ID. This check is specific to this harness. It assumes
Clang resolves the declaration IDs and implicit conversions correctly.

The [expression reader](src/expr.mkt) preserves control flow, calls,
operands and explicit casts. The [unit reader](src/main.mkt) also records
each byte load, function signature and the declaration and body indices.
The host uses these indices to select the original syntax trees for the
[interpreter](../local_c_preservation.py). The typed pass retains
lvalue conversions and the operand types of the three read wrappers.
Volatile and atomic loads fail this projection.

All modes take one file containing a compact JSON array. The host
serializes Clang's parsed values. The reader expects this validated input,
with at most 32 MiB per file, 512 definitions and 256 levels of syntax.

| Mode | Input | Output |
| --- | --- | --- |
| `plain` or `observed` | The top-level `inner` array | Rejection count and projected functions |
| `plain-controls` or `observed-controls` | The same declarations | The same projections after rejecting seven independent edits |
| `typed` | Selected function bodies | Typed expressions in input order |

Run the small regression fixture from the NativeProof directory with
a Kamotsu built from this checkout.

```sh
bash table_syntax/test.sh
```

To compare the original and observed C on System, Reuse and Fresh,
run the live audit with a history directory containing `process.c`,
`table_cases.json`, `payload_owners.json` and `arena.json`. Repeat both
commands with `--sanitize` for the instrumented build.

```sh
python3 -B local_memory_sites.py --history "$history" --controls
python3 -B local_memory_sites.py --history "$history" --controls --readback
```

Each variant exercises the seven clock mutations in both translation
units and 43 changed System translation units. These checks are about
the compiled fixture's syntax. They leave the interpreter and Clang's
C semantics as separate assumptions.
