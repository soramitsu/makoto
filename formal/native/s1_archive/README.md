# CoreVC proof archives

Run `sh formal/native/s1_archive/test.sh` from the repository root with
`KAMOTSU` set to a compiler built from this checkout. For a complete replay,
use the [archived proof commands](../../lean/audit/S1/CORE-VC-NATIVE.md#rebuild-the-archived-proofs-without-rust)
with the matching sources, Lean 4.30.0 and `leanchecker`.

The driver hashes the sorted names and exact bytes before selecting roots.
It uses the checked source inventory and import graph to separate table
dependencies from shared modules. The generated declarations with the
same name in different tables have independent import paths.

* `--copy` selects both field slices instead of the four direct tables.
* `--tree DIR` retains sources, logs and the new Lean objects. Use an empty
  directory. A pre-existing module directory is refused.
* `--inventory` emits the ordered source hash map without executing Lean.
  It validates provenance and reachability only.
* `--report NEW` writes a new file. Otherwise the inventory goes to stdout
  in inventory mode, and a full replay prints progress.

The historical archive and cold reports require their matching proof
sources. A regenerated kernel or a changed proof dependency changes the
qualification. Keep independent controls for changed source, stale evidence
and insufficient execution budgets.

## Mixed and structured callers

The [mixed driver](../../lean/audit/S1/CORE-VC-MIXED.md) and
[structured driver](../../lean/audit/S1/CORE-VC-STRUCTURED.md) use
[the same scheduler](build.sh) for generated proof modules and their
shared imports. The mixed check binds each positive release to the base,
ordered obligations and evidence bytes of its public fixture. The
structured check includes all six releases and two rejected sources. It
also checks that every evidence store has exactly the expected contents.

Use `--check-report FILE` to rederive the pinned source inventory,
assumption scripts and report from the supplied bundle without Lean.
Supply `--tree NEW_DIR` to retain that source tree for downstream proofs.
Use `--report NEW_FILE` for a fresh replay through Lean and leanchecker
followed by the assumption audit and interpreter exercises. Only the
structured driver accepts `--native-tools DIR` for the separately pinned
compiler, observer and harness.

`structured.sh --native-tools DIR` repeats the recorded structured
releases. It accepts only the three programs whose SHA-256 values are in
the [structured record](../../lean/audit/S1/CORE-VC-STRUCTURED.md):
`kamotsu` 397fa13b…, `observe` cfd30c10… and `harness` 1220c484…. They were
built from the Rust sources. The record does not give the source revision,
and the programs were not found in the repository or its target directory,
so this mode cannot run from a checkout. `--check-report` needs none of
them. New records of the native checker are written by
[observe.sh](../../../toolchain/nativeproof/observe/observe.sh).

The [OpenCore driver](../../lean/audit/S1/OPEN-CORE.md) imports the
shared and Count modules from the checked mixed archive. The archive
service combines those sources with the new proof group, binds the
three sets of interpreter inputs and collects the fresh transcript.
The separate loan cases service checks the dependencies, VM outcomes
and module coverage against its proof plan before publication.
