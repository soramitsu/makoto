# Table probe placement

Run the pre-build check from the NativeProof directory with a Kamotsu built
from this checkout and a table history containing `process.c`, `arena.json`,
`payload_owners.json` and `table_cases.json`.

```sh
python3 -B local_guard_capture.py --sites --history "$history"
python3 -B local_guard_capture.py --sites --history "$history" --sanitize
```

The [host](../local_memory_sites.py) prepares a separate directory for the
reference harness. It checks the original and instrumented Clang trees,
then calls [the placement checker](src/main.mkt) before compiling System,
Reuse and Fresh. The C inputs must remain byte-identical during the audit.

The native command takes a mode (`check` or `controls`), the
[descriptor sites](../local_probes/sites.tsv), [reviewed rules](rules.jsonl)
and a compact JSON array. Each array entry holds the function name, ordered
parameter names, normalized body from [table_syntax](../table_syntax/README.md)
and a Boolean denoting reachability from `main`.

* The first 13 rule lines specify emitter names, rejection messages,
  parameter lists and statements. A `check` pattern requires the entire
  failure arm and compares the guarded operand. A `null` skips one argument
  list or statement checked separately by the clock or memory audit.
* The next 17 lines specify all watched header and search calls with
  caller names and placement requirements. An array in the final column
  requires the immediately preceding statement in the same block.
* The last 11 lines fix the local sample order within each caller.
  Both branches are visited, including both occurrences of site 3.
  Each of the 42 samples must have the expected address and `sizeof`
  operands. Five guarded samples have additional condition checks.

With `controls`, the [mutation pass](src/control.mkt) constructs ten
independent altered trees and checks the exact reason for each rejection.
This runs on the System tree in both builds. The host also compares the
stdio observer against 173, 179 and 178 write sites respectively and
checks 475 lvalue conversions per layout. These are structural checks on
the reviewed C harness. Clang's preprocessing and the call graph supplied
by the memory audit remain assumptions.
