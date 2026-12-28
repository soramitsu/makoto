# Frame fixture and encoder returns

The [Makoto renderer](src/main.mkt) specializes the callee propositions
for the stack slots and descriptor lengths at each recorded call. The
[host](../frame_seal_progress.py) supplies the linked instructions,
symbolic values, branch outcomes and transfer arguments. The shared
[dependency pass](../term_bindings/src/term_bindings.mkt) selects the
assignments needed by the guard expression. Lean checks the trace against
the linked words and requires each reached callee to finish under its
own preconditions.

The encoder uses the same host to exercise all 48 ABI inputs. Makoto
requires every instruction offset, decodes the unique direct call and
checks its target before emitting the [encoder module](Encoder.lean.inc).
Lean checks the wrapper and imports the matching seal proof.

Run with a checkout build of Kamotsu, the Lean toolchain pinned in
`formal/lean` and a fresh work directory. Use the linked library and
Core from the same release. The standalone test covers argument order,
both header layouts, unused bindings, a leaf with no callees and a
backward call. It also checks malformed observations.

```sh
release=formal/native/release
sh "$release/frame_paths/test.sh"
python3 -B "$release/control_bounds.py" --image "$IMAGE" --core "$CORE" --out "$work/bounds"
python3 -B "$release/crc64_progress.py" --image "$IMAGE" --core "$CORE" --out "$work/crc64"
python3 -B "$release/link_slot_memory_header.py" --progress "$work/bounds" \
    "$IMAGE" "$CORE" "$work/header"
for name in write_frame seal_frame
do
    python3 -B "$release/frame_seal_progress.py" --entry "$name" \
        "$IMAGE" "$CORE" "$work/$name" "$work/header" "$work/bounds" "$work/crc64"
done
python3 -B "$release/frame_seal_progress.py" --entry fixtures --frame-proof "$work/write_frame" \
    "$IMAGE" "$CORE" "$work/fixtures" "$work/header" "$work/bounds" "$work/crc64"
python3 -B "$release/frame_seal_progress.py" --entry encoder --frame-proof "$work/seal_frame" \
    "$IMAGE" "$CORE" "$work/encoder" "$work/header" "$work/bounds" "$work/crc64"
```

On library `2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`,
the seven closed fixtures execute 626 caller instructions and reach
34 transfers. The encoder wrapper covers all 29 instructions.

## Private frame calls

The [loan renderer](src/loans.mkt) decodes direct transfers between
Core entries and checks each against the observer's visited instruction
offsets. A reached transfer must have private-slot evidence. Lean checks
the call instruction, stack range and alignment for each supplied slot.
The runtime helper calls are covered by the separate progress proof above.

```sh
python3 -B "$release/frame_seal_progress.py" --entry domains \
    "$IMAGE" "$CORE" "$work/domains"
python3 -B "$release/frame_seal_progress.py" --entry domains \
    --replay "$work/domains/fixture-domains.json" "$IMAGE" "$CORE" "$work/recheck"
```

On the same image all 29 Core calls in the seven fixtures were reached.
They contributed 141 private slots. The standalone test exercises the
older five-fixture layout with one reached and one unreachable call.
