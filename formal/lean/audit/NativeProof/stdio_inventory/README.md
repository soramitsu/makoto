# Direct C stdio inventory

The [reader](src/main.mkt) checks the preprocessed Clang syntax of every
local function, including failure paths and dormant generated functions.
It keeps the source file, expression types, operands, implicit conversions
and flags. Macro expansion locations identify the source file, including
when Clang omits a repeated filename. Only the reviewed observer calls
may redirect writes. The pass removes the final `output_finish` and
adjusts the one-line shift in table-driver diagnostics.

Run these checks from the NativeProof directory with Kamotsu built from
this checkout. The history needs `process.c`, `arena.json`,
`table_cases.json` and `payload_owners.json`.

```sh
bash stdio_inventory/test.sh
python3 -B local_memory_sites.py --stdio --history "$history" --controls
python3 -B local_memory_sites.py --stdio --history "$history" --readback --controls
```

Repeat the two live checks with `--sanitize` to include sanitizer headers.
The [host](../local_memory_sites.py) isolates the sources, reinstalls the
observer, invokes Clang and compares the installation byte for byte.
The [eight edits](src/edits.mkt) change a forwarding call, event operands,
a log destination, a macro, an untracked write, standard output, an
indirect call and a format. Each edited file is parsed separately on
System and restored before the next test. The edits are never executed.

| Layout | Caller bodies | Writes | Driver diagnostics |
| --- | ---: | ---: | ---: |
| System | 110 | 173 | 91 |
| Reuse | 114 | 179 | 96 |
| Fresh | 114 | 178 | 96 |

The `source`, `journal` and `readback` modes take the
[reviewed edges](observer_edges.jsonl) and Clang's compact `inner` array.
Each edge row gives a helper name, ordered callees without and with
readback, and optional forwarding operands. The nine journal functions
and eleven readback functions are checked separately. The resulting
sorted projections include every caller and the stdio counts by operation
and destination. The layout modes take both projections and `arena_observe.c`
to check equality and inventory. The frontend limits input trees to 32 MiB,
256 callers and 256 syntax levels.

This is a syntactic check. It assumes Clang, the SDK, the semantics of
stdio and the bodies of the separately inventoried helpers.
