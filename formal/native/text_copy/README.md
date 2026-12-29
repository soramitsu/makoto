# Text and payload copy paths

From the repository root, use a Kamotsu built from this checkout and
Lean 4.30. The independent memory proof imports `Makoto.NativeLoops`.

```sh
(cd formal/lean && lake build Makoto.NativeLoops)
COPY_CHECK_LEAN=1 sh formal/native/text_copy/test.sh
sh formal/native/text_copy.sh --image "$IMAGE" --core "$CORE" --output "$OUT/text"
sh formal/native/text_copy.sh --payload --image "$IMAGE" --core "$CORE" --output "$OUT/payload"
sh formal/native/text_copy.sh --mutations --image "$CHECKED_IMAGE" --core "$CORE"
```

The [command](../text_copy.sh) selects the two routines through the
retained Core table. For `text::copy` the checker binds the executable
and its single called postcondition after resolving the specification
index to its name. For `payload::copy_bytes` it separately checks the
[forward copy loop](../copy_loop/src/main.mkt). Both paths require
disjoint readable and writable loans and valid ABI and stack conditions.

The interpreter visits the linked instructions for zero and positive
counts, tracks descriptor loads, stack spills, conditional comparisons
and register transfers, and resolves the call to Darwin `_memcpy`.
The Lean candidate contains branch obligations and an equality at
every memory address between the observed effect and the scalar loop.
The command publishes the JSON result after compiling the [copy
theorem](../TextCopy.lean) and candidate and replaying the latter with
`leanchecker`. Omit `--output` to use a temporary proof directory.

The test accepts an optional prebuilt checker. It replays the four
[original linked observations](../release/copy_paths/fixture), checks
the exact generated sources and rejects a changed call target, wrong
import, cycle, early return and extra argument for each routine.
The zero and positive paths reach 11 and 23 instructions for Text,
14 and 22 for the full payload. `zero` and `positive` take the routine
PC, import table and payload flag as JSON followed by the raw bytes.
The [saved-address and progress checks](../release/copy_paths) consume
their instruction indices and branch predicates.

The eight image mutations use checked-build instruction offsets. The
two optimized layouts have a shorter Text copy routine. At the seventh
edit the checked offset no longer changes the copy-length argument and
the command reports an accepted mutation. The optimized layouts are
covered separately by the source and path comparisons.
