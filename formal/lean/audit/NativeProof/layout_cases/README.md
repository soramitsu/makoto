# Element layout audit

Use the linked store's unmodified `core.json` and `process.c` together.
With the proof library built, run these commands from `formal/lean`.
The export directory must be new.

```sh
lake env bash audit/NativeProof/layout_cases/check.sh --store "$store" --export "$output"
lake env bash audit/NativeProof/layout_cases/test.sh "$store"
```

The first command exports the source program, its validated Core, the
checked and release C translations, `ObservedLayouts.lean` and `layouts.json`.
The test compares these six files with their reviewed digests and checks
three additional changes to the checked, release and store translations.

## What runs

- `corpus.mkt` generates 160 vector element cases. The compiler front end
  checks this program, the C emitter translates it for checked and release
  builds, and each release translation is compared with its Core's emission.
- `inventory.mkt` reads the ordered reserve calls and checks the identities
  of their elements. It also checks the 14 nominal store types, both
  reservation specializations and the six sites in their owning functions.
  The C probes measure the actual emitted names with `sizeof` and `_Alignof`.
  The [layout observer](../production/layouts.mkt) of the interpreter derives
  alignment independently by comparing wrapper strides.
- `layout_graph.mkt` follows by-value dependencies and records references to
  earlier nodes. It keeps the refined atomic payload in the graph and stops
  at pointer boundaries.
- The layout observer with `--table` reads the interpreter's table of named
  layouts. It asks for the store's named types and for those of
  `types.mkt` in two interleaved orders. Every answer and every entry is that
  of a new table, and none is lost. Its controls cover a type that is too
  large, an empty array, a pointer option and a table used for another program.
  [LayoutTable.lean](../LayoutTable.lean) proves that the answers from any
  such table are the emitted C layouts.
- An atomic cell of `u32` and one of a refinement of `u32` both have the
  layout (4, 4) in the interpreter and in the C of `atomic.mkt`. The second
  takes it from the table entry of the refinement. A changed interpreter that
  reads the width from the payload without this entry is right for the first
  and wrong for the second.
- `main.mkt` checks all measurements, including five edited C layouts.
  Additional controls cover two growth sites, three swaps of equal-size
  types and a by-value cycle. The two templates generate size and cache
  theorems for each element and two reservation theorems. The cache theorems
  use the recursion of the Rust interpreter of revision 48cecfbf. Lean and
  leanchecker run before any export. These checks apply to the observed
  native ABI and the supported graph constructors.

Set `KAMOTSU` to a compiler from this checkout. The script builds in a
temporary copy. The parent store audit uses `--models DIR` to reuse the
six Lean models it has just compiled and replayed. For repeated runs
with frozen tools, `LAYOUT_CASES` and `RESERVE_AUDIT` select previously
built Makoto executables. `MAKOTOC`, `CORE_EMIT_C` and `LAYOUT_OBSERVER`
select built production programs. Use absolute paths.
