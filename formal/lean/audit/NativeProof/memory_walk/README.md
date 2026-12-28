# Direct table memory projection

[The graph reader](src/main.mkt) starts from `main`. It walks each call,
including both arms of conditionals and calls in arguments, and counts
each directed edge. It visits a definition only once. Unknown external
operations fail the check. The [reviewed edge inventory](moves.jsonl)
covers library moves and comparisons, releases, journal operations
and explicit transfer observers.

The [projection](src/erase.mkt) compares 27 reached generated definitions,
`main` and two release helpers. First it checks signatures, all four
bracketed assignments and the two release observations. It compares the
original and observed expressions again with lvalue conversions retained.
Removing a probe from the [catalog](probes.json) requires checking
the discarded operands for calls and side effects. The interpreter uses
the same catalog to classify operations. The [observer body checks](../memory_sites/README.md)
separately validate helper semantics and exact operands.

Run these checks from NativeProof with Kamotsu built from this checkout.
The live commands require the table history from the direct C run.

```sh
bash memory_walk/test.sh
python3 -B local_memory_sites.py --history "$history" --controls
python3 -B local_memory_sites.py --history "$history" --readback --controls
```

Repeat both live commands with `--sanitize`. Each layout has 475 typed
lvalue conversions, including 85 member, subscript or dereference reads,
and eleven updates. Counts of reached definitions depend on the allocator
and instrumentation.

| Layout | Reference | Observed | With readback |
| --- | ---: | ---: | ---: |
| System | 52 | 91 | 101 |
| Reuse | 56 | 95 | 105 |
| Fresh | 56 | 95 | 105 |

The `closure` mode reads [table_syntax](../table_syntax/README.md)
function rows. It returns the sorted reached names, counted calls,
byte-load count and indices for the typed pass. The host attaches the
typed trees and reachability flags to those rows. The paired modes
`system`, `reuse`, `system-readback` and `reuse-readback` take both units,
`probes.json` and `moves.jsonl`. They recompute reachability, require
each transported flag to agree, and compare the bodies. The `project`
mode displays the untyped and typed projections for one unit and the
probe catalog. Bounds are 511 definitions, 1,024 distinct edges, 4,096
pending call visits and 256 levels of syntax. Exhaustion fails the audit.
These checks assume Clang's resolution of the original expressions.
