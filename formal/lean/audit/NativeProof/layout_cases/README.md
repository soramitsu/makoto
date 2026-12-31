# Element layout audit

Use the linked store's unmodified `core.json` and `process.c` together.
With the proof library built, run these commands from `formal/lean`.
The export directory must be new.

```sh
lake env bash audit/NativeProof/layout_cases/check.sh --release --store "$store" --export "$output"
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
  at pointer boundaries. The [cache observer](../layout_cache.rs) checks the
  interpreter's private entries in a temporary copy of its layout module.
- `main.mkt` checks all measurements, including five edited C layouts.
  Additional controls cover two growth sites, three swaps of equal-size
  types and a by-value cycle. The two templates generate size and cache
  theorems for each element and two reservation theorems. Lean and
  leanchecker run before any export. These checks apply to the observed
  native ABI and the supported graph constructors.

Set `KAMOTSU` to a compiler from this checkout. The script builds in a
temporary copy. `--release` selects release-mode Cargo libraries for the
cache observer, which still inspects the Rust interpreter. The parent store audit uses `--models DIR` to reuse the
five Lean models it has just compiled and replayed. For repeated runs
with frozen tools, `LAYOUT_CASES` and `RESERVE_AUDIT` select previously
built Makoto executables. `MAKOTOC`, `CORE_EMIT_C` and `LAYOUT_OBSERVER`
select built production programs, and `LAYOUT_CACHE` a built cache observer.
Use absolute paths.
