# Linked field backpatch progress

`field_paths` generates the Lean walks and return bounds for
`payload::finish_field` and its caller `encoder::finish_field`.
The [host](../fields.py) binds Core, extracts both routines and follows the
payload's symbolic branch predicates. The existing marker interpreter
checks the descriptor and register handoff in 48 writer states, including
both results of the payload call. The Lean decoder checks the actual
instruction paths and the combined credit table.

From the repository root, use a Kamotsu built from this checkout and
Lean 4.30 on the executable path.

```sh
FIELD_CHECK_LEAN=1 formal/native/release/field_paths/test.sh
python3 -B formal/native/release/fields.py --progress "$IMAGE" "$CORE" "$OUT"
python3 -B formal/native/release/fields.py --encoder "$OUT" "$IMAGE" "$CORE" "$WRAPPER"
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
