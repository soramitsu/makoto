# S1 package replay

Run `sh formal/native/s1_package/test.sh` with `KAMOTSU` from this checkout.
For a full run use the [package instructions](../../lean/audit/S1/data_package.md#reproduce).
Lean and leanchecker must come from the pinned toolchain. The full replay
writes to a new tree and keeps its source files, Lean objects and final
report. The helper scripts use a separate temporary directory for logs.

The [source selector](sources.sh) supplies the shared modules to
[s1_calls](../s1_calls/README.md). The [scheduler](src/plan.mkt) checks the
resulting import graph and restricts module paths. The shell only runs
ready modules, in groups no larger than the requested worker count.
A failed compiler, checker or theorem audit stops publication. The tool
rereads each staged source and matches it to the original selection
before computing the report.

* `stage SOURCES TREE` writes fresh Lean sources and prints their dependency
  layers. Each line can be processed after the previous line completes.
* `imports SOURCE` prints local module names in source order, including
  repeated imports. `closure SOURCES ROOTS` walks only the selected roots
  and their transitive dependencies in first-use order.
* `incremental SOURCES TREE` stages a new group of modules after its
  parents have been checked. Only imports inside the group affect the
  schedule. Lean must resolve all external imports in the checked tree.
  Run `replay.sh TREE LOGS JOBS --modules-only` with the schedule saved
  as `LOGS/layers`. Then `transcript SOURCES TREE LOGS` rechecks every
  source and emits the diagnostics by module.
* `parent REPORT TREE TABLE` reads the shared and table-specific modules
  of a validated archive, checking their digests and refusing name
  collisions. `digests SOURCES` returns the SHA-256 map for a source set.
  `encode JSON` writes the sorted, ASCII-escaped two-space report format.
* `affected SOURCES CHANGED` takes one stale module per line and returns
  those modules plus every transitive dependent in the source graph.
* `postorder SOURCES ROOTS` visits the given root modules, one per line,
  and their imports in declaration order. It lists dependencies before
  importers and rejects missing modules or cyclic imports.
* `collect ROOTS S1 TREE` uses the same order for a private directory of
  generated modules. It copies missing dependencies from the S1 source
  tree, Lean library and fixed support files, then lists each module and
  its relative source path. It does not copy Lean objects.
  `layers ROOTS S1 TREE` materializes the same closure and lists batches
  that can be replayed in parallel.
* `report SOURCES TREE LOGS` checks the package and its optional Escape,
  Octet and Transfer observations.
* `audit SOURCES TREE LOGS PREFIX` checks the full source closure and
  collects logs for the selected module prefix. The
  [transfer proof](../s1_transfer/README.md) uses this mode after checking
  its package parents.

Use only trusted object directories for programs that allow cache reuse.
Source comparisons bind the expected source bytes. They rely on the
provenance of the supplied objects.
