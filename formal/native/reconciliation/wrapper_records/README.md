# Replaying the wrapper and T16 receipts

Run from the repository root with Kamotsu from this checkout.

```sh
d="$PWD/formal/native/reconciliation"
sh "$d/wrapper_records/test.sh"
```

The portable test uses synthetic files. It checks flat and nested manifests,
prepared inputs, recovered source slices, positive and negative Lean inputs,
both T16 compiler profiles, and changes to the archived and fresh runs.
The [variant instructions](../top-variant.md) and [condition instructions](../thumb-condition.md)
identify the external packets and the commands for replaying their reports.

To check the [classifier](../exception_classes/README.md) inputs against
an unpacked historical variant receipt, append `--class-archive "$receipt"`.
This verifies the archived script and the current package and input
adapter, then checks six changed files, manifest entries or source names.

The [Makoto reader](src/main.mkt) verifies the archive file hashes and
regenerates the binding tables from the recovered C and Sail bodies. It checks
the two predicate tables, statement trees, instrumentation, helper arithmetic
and theorem inventories against the corresponding receipts. The matrix mode
compares the independent source and emitted wrapper trees, verifies the model,
object, setup links and observations, and reproduces the complete report.
It checks the saved ABI in archive mode.

The [reader list](readers.json) separates archived scripts from the current
ones. The dispatch list retains the issued Python reader hashes and
checks the current Sail, [C](../dispatch_decode/README.md) and
[predicate](../thumb_predicates/README.md) packages separately. The reset
audit retains the original reader hashes and verifies the [new width
reader](../thumb_width/README.md) and its host. The SHA-256 of the
list is pinned in the reader. A changed file or an extra source
in any listed package fails replay. The [depth check](../wrapper_depth/src/main.mkt)
also reconstructs the specific edit that replaced the historical depth script.
All packet directories must be private during the check.

The [archive host](../dispatch_archive.py) authenticates the report and
calls the independent expression readers. The [matrix host](../terminal_boot.py)
also drives fresh C observations when requested. Archive mode does not run
packet programs or repeat the Lean kernel checks. The source readers and
the translation from source to the supplied trees remain trusted.
