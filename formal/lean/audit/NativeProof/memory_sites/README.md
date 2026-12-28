# Memory observer sites

This [reader](src/main.mkt) checks the same normalized Clang definitions
as the [memory projection](../memory_walk/README.md). Run both passes
together from NativeProof with a Kamotsu built from this checkout.

```sh
python3 -B local_memory_sites.py --history "$history" --controls
python3 -B local_memory_sites.py --history "$history" --controls --readback
```

The history contains `process.c`, `arena.json`, `table_cases.json` and
`payload_owners.json`. Repeat both commands with `--sanitize`.
The [host](../local_memory_sites.py) keeps the original and observed C in
separate directories. It invokes Clang on the exact sources and restores
each edited file before trying the next mutation. It never executes an
altered translation unit.

The `check` and `readback` modes consume two function arrays and three
reviewed inventories, in this order.

* [Expectations](expectations.jsonl) specify the wrapper types, parameter
  names, lengths, statement paths and exact operands. A `check` compares
  the asserted expression after requiring the full diagnostic and exit
  path. A `prefix` leaves one final statement for a separate check. A
  `suffix` checks the end of a body. A `call` requires exactly one
  matching call anywhere in the named function.
* [Loads](loads.jsonl) specify every direct one-byte lvalue conversion
  by caller and operand. The reference has eight such loads. The observed
  build has fifteen, or sixteen with readback.
* [Decisions](decisions.jsonl) specify eleven local guards, four bounds
  and three short-circuit predicate calls. They must match as a multiset,
  with the caller and each operand intact.

The `controls` mode takes the original files and [43 isolated edits](controls.jsonl).
Each row names a C file, one unique anchor, a replacement and a required
diagnostic substring. In each of the two readback configurations, two
edits fail syntax checks, fifteen fail the call or body projection, and
twenty-six fail the observer checks. This is structural evidence about
the harness. It leaves compiler behavior, helper semantics and execution
of the original program to separate checks.
