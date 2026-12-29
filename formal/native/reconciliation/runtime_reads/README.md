# Runtime register reads

Use a Kamotsu built from this checkout. The [offline test](test.sh)
accepts an optional path to a built executable. It checks both Clang
outputs for every recipe, altered rows and changed generated C.

```sh
d=formal/native/reconciliation
sh "$d/runtime_reads/test.sh"
```

The [experiment](../runtime-reads.md) uses the four original compiler
recipes. The [shell host](../runtime_reads.sh) stages a private copy of
the release through [sail_library](../sail_library/src/main.mkt), applies
the checked patch with Git, and invokes local compilers. It hashes the
executables and ten plugins with [sail_generation](../sail_generation/src/main.mkt)
before and after each run.

The [Makoto reader](src/main.mkt) checks the patch, compares both modified
OCaml files to the caller's fixed source tree, supplies the Sail flags
and parses the harness rows with `std::json_matrix::decimal_rows`.
Each translation must produce four expected observations at both
optimization levels. The reader also checks the presence of a dynamic
width test, the unmatched exception assignment and the cleanup transfer
in the outer function. It binds each result to the emitted C bytes.

For offline verification, set `prior` to the original Sail packet and
`reads` to its compiler experiment directory in the dispatch archive.

```sh
sh "$d/runtime_reads.sh" --packet "$prior" --archive "$reads"
```

Replay requires the pinned report, both release and patch identities,
the fixture and harness, and all four C outputs. It reconstructs the
canonical report and compares its bytes. It never runs archived programs.
Fresh builds may differ in tool and output hashes. Their reports are
local results and cannot replace the authenticated archive.
