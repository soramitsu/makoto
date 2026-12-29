# Span and Text writer progress

`bulk_paths METADATA SPAN TEXT LOOP` reads the two linked AArch64
routines, their entry addresses, the observed Darwin copy imports, the
image digest and the [loop theorem template](loop.lean.inc). It emits a
one-line JSON report followed by the Lean source for `BulkEntries`.

For each of four loops per routine the generator follows one iteration
from the head to the backedge or exit. It checks that every instruction
in the region appears in the tree. A second graph joins the loops to the
outer control flow. The generator computes the bound for each graph
node in dependency order using `std::graph::batches`. It keeps the large
instruction counts in `u128`.

The independent [Lean model](../BulkProgress.lean.inc) checks instruction
decoding, the descent argument and the bound for every loop. The
[execution-bounds driver](../progress_audit/README.md) checks the image and source hashes,
compiles the four Lean modules, replays them with `leanchecker` and
publishes `bulk-progress.json`. The result assumes valid memory, stack
and returning Darwin copy calls.

Run from the repository root with the current Kamotsu and Lean 4.30.

```sh
BULK_CHECK_LEAN=1 formal/native/release/bulk_paths/test.sh
sh formal/native/release/control_bounds.sh --mode bulk \
    --image "$IMAGE" --core "$CORE" --out "$OUT"
```

The fixture uses the original 122-word span body and 143-word Text body.
The checked bounds include the return instruction and the branch to each
external call.

| Entry | Instruction bound | Word edits rejected by the generator |
| --- | ---: | ---: |
| `payload::put_span` | 590295810358705651808 | 6 |
| `text::write` | 682529530727253409894 | 5 |

The script accepts an optional prebuilt checker path. It checks the
original source and receipt, one low-bit change at every instruction,
eight early returns and four truncations. The 254 edits that still
produce source are compared to the original generator by digest.
With `BULK_CHECK_LEAN=1`, the script additionally replays the original
module and checks that changing the first shift destination in each
routine leaves the descent proof incomplete.
