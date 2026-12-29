# Linked field backpatch progress

`field_paths` generates the Lean walks and return bounds for
`payload::finish_field` and its caller `encoder::finish_field`.
The [field command](../fields.sh) binds Core and extracts both routines.
The [independent interpreter](../field_trace) follows the payload's
symbolic branch predicates. The [caller checker](../../checked_calls)
checks the descriptor and register handoff in 48 writer states, including
both results of the payload call. The Lean decoder checks the actual
instruction paths and the combined credit table.

From the repository root, use a Kamotsu built from this checkout and
Lean 4.30 on the executable path.

```sh
FIELD_CHECK_LEAN=1 formal/native/release/field_paths/test.sh
sh formal/native/release/fields.sh --progress "$IMAGE" "$CORE" "$OUT"
sh formal/native/release/fields.sh --encoder "$OUT" "$IMAGE" "$CORE" "$WRAPPER"
```

The script accepts an optional prebuilt checker path. It uses the 145-word
payload and 57-word wrapper from the linked optimized library and the
original symbolic observations. With `FIELD_CHECK_LEAN=1` it compiles and
replays all six modules. The two image commands regenerate the observations
from the actual library and emit `field-progress.json` and
`field-wrapper.json`.

| Checker command | Output |
| --- | --- |
| `progress OBSERVATIONS PAYLOAD WALK` | `FieldProgress` source and payload receipt |
| `compose OBSERVATIONS PAYLOAD RECEIPT SOURCE WRAPPER WRITER` | `FieldTotal`, `FieldWriter` and caller receipt |

The generator checks the order and shape of the 48 cursor, reservation,
width and capacity classes before sharing the 23 distinct concrete walks.
The longest costs 236 instructions including return. Composition checks
the payload identity, proof source and all 48 recorded costs before
ranking the caller. The combined bound is 271 instructions. The fixture
checks each cost individually, changes the image, address and source,
redirects and removes the payload call and truncates the wrapper.

The input rows and Lean templates are trusted products of the local
observers. Running the checker alone compares the generated sources and
receipts. A fresh qualification also requires the image bindings, ABI
assumptions and Lean replay performed by the host.

## Overlap and store checks

`field_paths cases` enumerates the same 48 input classes and their Lean
hypotheses for the independent interpreter and prefix-slot proof.
`field_paths guards ROWS` combines those hypotheses with the observed
predicates. It keeps the first theorem for each distinct pair. The
[Darwin memory checks](../copy_paths/README.md#darwin-memory-domains)
use these 24 lemmas when checking the overlapping field move.

`field_paths edits FACTS PAYLOAD WRAPPER SEAL` resolves the two linked
Darwin imports, checks the visited instruction offsets and generates nine
altered routines. The interpreter follows each altered routine, and
`field_paths rejected OUTCOMES` requires a rejection for every edit.
The [signed observations](effects.json) cover 105 reached payload words,
57 encoder words and 29 seal words on the `2b1150f4` image. The isolated
fixture compares every altered body and rejects 13 stale observations
and nine changed verdicts. The release effect check runs the independent
lifter on all edits before publishing `mutations.json`.

For the store proof, start with a fresh output directory and use the
same image and Core throughout.

```sh
release=formal/native/release
python3 -B "$release/link_slot_memory.py" "$IMAGE" "$DIRECT"
python3 -B "$release/link_slot_memory.py" --prefix-slots "$CORE" "$DIRECT" "$IMAGE" "$PREFIXES"
```
