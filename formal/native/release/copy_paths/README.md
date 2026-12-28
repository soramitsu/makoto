# Slice copy walks and saved return addresses

The [driver](../link_slot_memory.py) runs the existing [copy
observer](../../text_copy.py) for the payload and Text routines. It
replays each symbolic proof before asking Makoto to produce the return
bounds or saved-address proofs. The Text assignment path also uses the
separate [object observer](../../text_object.py).

From the repository root, use a Kamotsu built from this checkout and the
Lean toolchain pinned by `formal/lean`. Build `Makoto.NativeLoops` there
before the first replay.

```sh
(cd formal/lean && lake build Makoto.NativeLoops)
COPY_CHECK_LEAN=1 formal/native/release/copy_paths/test.sh
python3 -B formal/native/release/link_slot_memory.py --copy-progress "$CORE" "$IMAGE" "$PROGRESS"
python3 -B formal/native/release/link_slot_memory.py --copy-slots "$CORE" "$IMAGE" "$SLOTS"
python3 -B formal/native/release/link_slot_memory.py --assign-progress "$CORE" "$UTF8" "$CONTROL" "$IMAGE" "$ASSIGN"
```

The fixture script accepts an optional prebuilt checker. It compares the
five generated proof sources and both reports with the original linked
library run. With `COPY_CHECK_LEAN=1` it also compiles and replays the
independent candidate modules and the generated theorems. The image
commands regenerate the candidates and bind them to the supplied Core.

| Entry | Zero-length instructions | Positive-length instructions | Indirect stores |
| --- | ---: | ---: | ---: |
| `payload::copy_bytes` | 14 | 22 | 1, unreachable on both paths |
| `text::copy` | 11 | 23 | 1, unreachable on both paths |
| `text::assign` | | | 1 reached, 4 unreachable |

`copy_paths progress OBS PAYLOAD TEXT PAYLOAD_PROOF TEXT_PROOF WALK`
emits the two `CopyProgress` modules and the receipt. Every branch
appears at its own PC. Repeated predicate and outcome pairs share the
last matching simplification lemma. The counts include RET and the
branch to the returning Darwin memcpy call.

`copy_paths slots OBS PAYLOAD TEXT ASSIGN TEMPLATE` emits two
`CopySlot` modules, `AssignSlot` and the store inventory. The checker
classifies stores from the actual words, interprets copy visits as word
indices and assignment visits as byte offsets, and rejects any reached
scalar fallback store in either copy. The tests remove the branch list
and introduce a fallback store on each of the four copy paths, then
exercise an unaligned assignment visit.

`copy_paths assign OBS BODY MODEL AUDIT` walks the four Text assignment
paths. The linked caller takes 14 instructions for an oversized input,
19 for invalid UTF-8, 23 for an empty string and 35 for a copied string.
Adding the [public validator](../utf8_bounds/README.md) at the maximum
permitted length gives 5,767,519 instructions including RET. The checker
rejects repeated program counters and verifies returning call targets.

Use the same linked image for every input to `--assign-progress`.
Prepare `$UTF8` with the validator's `--mode complete` and
`$CONTROL` with `python3 -B formal/native/release/control_bounds.py
--image "$IMAGE" --core "$CORE" --out "$CONTROL"`. The host checks
the input reports and validator source before compiling and replaying
`TextAssign.lean`. Separate public directories can be selected with
`--vector DIR` and `--scalar DIR`.

The standalone fixture compares the generated module and report and
rejects eight cycles and five changed observations. Its assignment
body differs from the store fixture by the linked validator call.
Replay of this particular module requires the full public proof and
control directory via the image command above.
