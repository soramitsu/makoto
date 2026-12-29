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
sh "$release/control_bounds.sh" --image "$IMAGE" --core "$CORE" --out "$work/bounds"
sh "$release/crc64_progress.sh" --image "$IMAGE" --core "$CORE" --out "$work/crc64"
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

## Bounded header reader

The [reader renderer](src/bounded.mkt) checks the instruction coverage,
the two calls to the word reader at byte offsets 23 and 31 and the
default wrapper target. It selects the live symbolic assignments and
generates the refinement and linked progress modules. The
[observer](../link_slot_memory_header.py) checks the Core layout and
records the returned tag at the exact size limit for both the inclusive
comparison and its strict control.

```sh
python3 -B "$release/link_slot_memory_header.py" --streaming "$work/bounds" \
    "$IMAGE" "$CORE" "$work/streaming"
```

On the same library, 28 symbolic path guards cover all 149 instructions.
The user-supplied maximum is an inclusive 64-bit value. The default
wrapper supplies 67,108,864. The equality control uses size and limit
three and checks that only the inclusive comparison accepts.

## Public frame calls

The [transfer renderer](src/transfers.mkt) walks the instruction words
and matches the observed call sites to the frame entries, private stack
records and Darwin imports. It checks the default reader wrapper when
present. The [observer](../frame_seal_progress.py) supplies the loan
propositions from its symbolic executions, including separate plain and
padded cases for the header writer. Replay regenerates each module and
checks the corresponding SAT instance before using a recorded proof.

```sh
python3 -B "$release/frame_seal_progress.py" --entry public \
    "$IMAGE" "$CORE" "$work/public"
python3 -B "$release/frame_seal_progress.py" --entry public --replay "$work/public" \
    "$IMAGE" "$CORE" "$work/public-replay"
```

The five public bodies on this library produce six domain proofs, plus a
proof for the default wrapper. The inventory records all ten internal
calls, including one unreachable word write in the header. The three
Darwin calls consist of a reached `_bzero` and two unreachable copies,
`_memcpy` and `_memmove`. The standalone test also exercises the older
nine-call layout without the wrapper.

## Public frame writers

The [writer renderer](src/writers.mkt) connects each observed guard to
its assignment, selects the live terms and emits the [partition](Partition.lean.inc)
and [return theorem](NativeWriter.lean.inc). Each call must match its
instruction word and callee. The environment lists callee addresses in
ascending order, while each path retains its original execution order.
The linked library above has six seal paths and seven write paths. Each
writer calls three distinct callees across its paths.

Replay both partitions from the archives created above with the following
commands.

```sh
for name in seal_frame write_frame
do
    python3 -B "$release/frame_seal_progress.py" --entry "$name" \
        --replay-arguments "$work/$name/arguments" "$IMAGE" "$CORE" \
        "$work/$name-replay" "$work/header" "$work/bounds" "$work/crc64"
done
```
