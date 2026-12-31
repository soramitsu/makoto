# Native proof inputs

The checked-build, release and composition drivers read their input
inventories from the same [Makoto program](src/main.mkt).

```sh
sh formal/native/proof_sources/test.sh
```

Run `proof_sources checked ROOT`, `proof_sources release ROOT` or
`proof_sources composition ROOT` with the repository root. Each scope
includes the preceding one and prints sorted JSON mapping repository
paths to SHA-256 digests. The package selector includes `Kamotsu.toml`
and all nested `src/**/*.mkt` files. Locks, evidence and compiled
objects stay outside the inventory. The individual template and runner
selections live alongside the package names in the source. The checked
inventory includes the [checked replay driver](../checked_replay/),
both checksum observers, the UTF-8 machine and the
[Saniwa entry readers](../saniwa/native_entries/README.md), their entry
selections, the [program that makes and replays their
evidence](../saniwa/linked_proofs/main.mkt) and the drivers for mutations
and archive replay. The release inventory adds the linked
CRC memory driver, [stack checks](../release/slot_stack/README.md),
[scalar proof drivers](../release/slot_claims/README.md),
[array checks](../release/array_entries/README.md),
[copy observations](../release/copy_paths/README.md),
[UTF-8 callers](../release/tagged_paths/README.md),
[signed writer and string receipts](../release/string_evidence/README.md),
[dependent readers](../release/reader_paths/README.md),
[prefix checks](../release/slot_paths/README.md) and proof templates.
The composition inventory also
includes the [saved-slot checker](../release/slot_package/README.md),
its input tables, the [Darwin memory driver](../release/memory_domains.sh)
and the compressor templates. Portable test data is excluded.

Change the corresponding selector when a proof moves into another
package or starts relying on a new template. The test checks the three
inventories, then adds and removes files in a disposable copy. The
release verifier also compares the initial and final source sets during
a run.
