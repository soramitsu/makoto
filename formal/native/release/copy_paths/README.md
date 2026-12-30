# Slice copy walks and saved return addresses

The [driver](../copy_progress.sh) runs the existing [copy
observer](../../text_copy) for the payload and Text routines. It
replays each symbolic proof before asking Makoto to produce the return
bounds or saved-address proofs. The Text assignment path also uses the
separate [object observer](../../text_object).

From the repository root, use a Kamotsu built from this checkout and the
Lean toolchain pinned by `formal/lean`. Build `Makoto.NativeLoops` there
before the first replay.

```sh
(cd formal/lean && lake build Makoto.NativeLoops)
COPY_CHECK_LEAN=1 formal/native/release/copy_paths/test.sh
sh formal/native/release/copy_entries/test.sh
sh formal/native/release/copy_progress.sh --image "$IMAGE" --core "$CORE" --out "$PROGRESS"
sh formal/native/release/copy_progress.sh --slots --image "$IMAGE" --core "$CORE" --out "$SLOTS"
sh formal/native/release/copy_progress.sh --assign "$UTF8" "$CONTROL" --image "$IMAGE" --core "$CORE" --out "$ASSIGN"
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

Use the same linked image for every input to `--assign`.
Prepare `$UTF8` with the validator's `--mode complete` and
`$CONTROL` with `sh formal/native/release/control_bounds.sh
--image "$IMAGE" --core "$CORE" --out "$CONTROL"`. The
[entry checker](../copy_entries) checks the input reports and validator
source before the driver compiles and replays
`TextAssign.lean`. Separate public directories can be selected with
`--vector DIR` and `--scalar DIR`.

The standalone fixture compares the generated module and report and
rejects eight cycles and five changed observations. Its assignment
body differs from the store fixture by the linked validator call.
Replay of this particular module requires the full public proof and
control directory via the image command above.

## Darwin memory domains

Use the same signed image and Core for all commands. The
[driver](../memory_domains.sh) reads the linked image and runs the
independent [field](../field_trace), [slice](../../text_copy)
and [finalizer](../../sha_wrappers/) observers. The
[entry checker](../memory_entries) combines the checked function
IDs, linked ranges, copy traces, typed clear operations and finalizer
walks into eight ordered observations. The [Makoto
checker](src/darwin.mkt) decodes the import calls and generates
`MemoryDomains.lean`. The host checks that module with Lean and
`leanchecker` before writing `memory-domains.json`.

```sh
release=formal/native/release
sh "$release/memory_entries/test.sh"
sh "$release/memory_domains.sh" --image "$IMAGE" --core "$CORE" --out "$OUT"
sh "$release/memory_domains.sh" --image "$IMAGE" --core "$CORE" --out "$RECHECK" \
    --replay "$OUT/memory-domains.json"
```

* `copy_paths memory OBS MODEL` checks eight routines and emits the
  combined theorem. The payload copy reports instruction indices and
  the field observer reports byte offsets. The checker validates these
  units separately. It reconstructs the empty and nonempty bulk paths
  and checks all 64 short-block and 516 long-block finalizer traces.
* `copy_paths memory-report OBS MODEL IMAGE CORE MAIN FIELD PREFIX SLICE`
  regenerates the combined source and fingerprints the image, Core and
  four compiled sources. To compare an existing archive, append the
  previous receipt and the same four archived sources in order.
* `bulk`, `clear` and `finalize` expose the same partial checks to the
  prefix-slot and [mutation drivers](../controls/README.md). The bulk
  result includes the symbolic declarations, guards and byte offsets.

For the signed image beginning `2b1150f4`, both replays produced the
same twelve calls, eight reached and four unreachable, and the same
Lean sources and objects as the original. This assumes initialized,
nonwrapping typed loans, a disjoint private stack and the Darwin libc
contracts. It does not verify the internals of libc.

The [captured observations](fixture/memory.json) cover those twelve
calls. The isolated receipt fixture substitutes small files for the
image, Core and two prerequisite modules and checks each hash. It also
rejects 22 changes to the observations, five changed archives and both
padding controls. The full commands above regenerate the prerequisites
from a real library.
