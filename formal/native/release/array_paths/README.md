# Linked array reader, writer and saved return addresses

The native checker reads the little-endian AArch64 body of
`payload::write_array`. Its symbolic interpreter follows the actual
instructions for six paths per layout and two Dense paths with a changed
backedge. Concrete inputs select the paths. Every symbolic branch, cursor
comparison and data access adds an obligation to the generated Lean
module. The independent [progress model](../array_write_progress.lean.inc)
and [machine model](../array_write_progress_machine.lean.inc) check the
result for arbitrary admitted inputs.

| Mode | Result |
| --- | --- |
| `reader-core CORE`, `writer-core CORE`, `encoder-core CORE` | Entry and callee indices, fragment digest and ordered Core declarations for the binding checker |
| `rows BODY` | Twenty instruction traces, destinations and effect lemmas |
| `stores BODY` | Store definitions and instruction indices for the stack slot proof |
| `compact BODY` | Compact nonfinal item, used to check the out-of-bounds control |
| `progress BODY METADATA MODEL MACHINE COMPLETION` | Full Lean module and progress report, after checking the writer code and Core digests |
| `bound-writer` with the same arguments | Also checks all three header plans supplied by the separate container lift |
| `encoder WRAPPER METADATA BODY REPORT SOURCE OBJECT MODEL COMPLETION` | Lean module and report for the encoder call to the replayed writer |
| `bound-encoder` with the same arguments | Also checks the full array Core binding, including the Writer type |
| `reader BODY METADATA MODEL MACHINE COMPLETION` | All 76 reader instructions, header layout, Lean module and progress report |
| `slots READ WRITE METADATA MODEL` | Reached and unreachable indirect stores in both routines, their progress identities and the Lean proof of separation |

The checker limits a row to 100 steps, 10 data accesses and 512 distinct
scalar terms of at most 8,192 bytes each. A rejected path emits no partial
output. The [selector](src/selection.mkt) receives the complete,
key-sorted Core and keeps the original declaration order. The
[entry reader](../array_entries/README.md) looks up the selected indices in the
image’s Core ABI table and supplies the qualified binding digest and
container plan. It uses `reader`, `bound-writer` and `bound-encoder`
for the signed runs, compiles the generated Lean module, replays it with
`leanchecker` and adds both proof digests to the receipt.

From the repository root, use the current checkout's Kamotsu and Lean 4.30.
The fixture script accepts an optional prebuilt checker path.

```sh
ARRAY_CHECK_LEAN=1 formal/native/release/array_paths/test.sh
sh formal/native/release/array_read_progress.sh --write \
    --image "$IMAGE" --core "$CORE" --out "$OUT"
sh formal/native/release/array_read_progress.sh --encoder "$OUT" \
    --image "$IMAGE" --core "$CORE" --out "$ENCODER_OUT"
sh formal/native/release/array_read_progress.sh \
    --image "$IMAGE" --core "$CORE" --out "$READER_OUT"
sh formal/native/release/array_read_progress.sh --slots \
    --core "$CORE" --image "$IMAGE" --out "$SLOTS"
sh formal/native/release/array_entries/test.sh
```

The fixture contains the 153 words and observed metadata of the linked
optimized library. The script compares the original 20 rows, six live
store sites, generated source and report. It checks a changed Core
digest, a redirected Compact store, truncated input and a low-bit change
at each word. Of those 153 changes, 79 fail the path checks, 71 leave the
traces unchanged and three yield different traces. The full progress
mode pins the entire body, including words outside the 99 reached sites.
Use the image commands to bind new evidence to its Core and linked image.

The encoder fixture adds the 50-word caller. The checker matches the
payload's address, entry name, image and machine digests, Lean source and
compiled object to the payload report. It requires a single call and
checks the instruction passing the input descriptor. The independent
[encoder model](../encoder_array_progress.lean.inc) checks the linked
target and arguments on the reached paths. The wrapper proof includes
the closed-writer path, which skips the call, and the combined bound
`50 * input_count + 91`. With `ARRAY_CHECK_LEAN=1` the script checks both
receipts and replays both modules. It also tries a changed descriptor,
wrong callee and unrelated compiled object.

The [container lift](../array_plans/README.md) observes 70 reader
instructions. The reader progress check adds the six instructions in
the two division and remainder arms. It checks that the union covers
all 76 words exactly once, and that the observed header byte lanes
match all three layouts. The bound is `123 * output_count + 37`. The
original image comparison rejected a one-bit change at each of the
76 words, an extra word, a changed header plan, an incomplete visit set
and a different Core binding.

The [saved-slot driver](../array_read_progress.sh) reruns both progress
checks. Makoto compares their image, entry and body identities with
the linked observations and projects the writer's store addresses.
The [Lean proof](../link_slot_memory_arrays.lean.inc) checks every static
store against the code. One reader store and six writer stores can
execute, and five other writer stores are unreachable. The fixture
removes each of the seven live sites and crosses the address, image and
body fields in each progress report. Its reader and store metadata come
from a linked variant with the same writer bytes at a different address.
