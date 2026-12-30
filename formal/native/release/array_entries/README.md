# Linked array proof inputs

Use [the progress and saved-slot commands](../array_paths/README.md)
with the compiler and Lean version pinned for the checkout. The small
fixture exercises selection, mutation, overlapping visit sets and
modified proof files without an archived image.

```sh
sh formal/native/release/array_entries/test.sh
sh formal/native/release/array_read_progress.sh --containers --image "$IMAGE" --core "$CORE" --out "$OUT"
```

The [entry reader](src/main.mkt) orders the complete Core for the
fragment selector, keeps the original bytes for the receipt, and
extracts the selected routines from checked linked ranges. The
[container plan](../array_plans/README.md) and the symbolic array
checker remain separate observations. The encoder proof reads the
writer's source, compiled object, report and current machine bytes.

The `--containers` command replays the independent lane plans and
encoder caller through the checked buffer theorem generator. It checks
that every encoder instruction was visited before compiling and replaying
`ArrayCandidate.lean`. On the selected image the plans visit 99 distinct
writer words and 70 reader words, with 50 encoder words. The counts
remain in dependency order for the release composition.

For `--slots`, the [store proposal](src/static_stores.mkt) classifies
non-stack stores from the original instructions independently of the
symbolic writer and the Lean proof. The driver also changes one register
in the Compact path. It requires the specific register or buffer-offset
refusal before replaying the saved-slot theorem. A missing executable
or an unrelated failure does not count as a successful control.

On the selected image both progress checks covered 76 reader words and
153 writer words. The store report accounts for one reached reader
store, six reached writer stores and five unreachable writer stores.
The reports include separate digests for the Lean source and compiled
object.
