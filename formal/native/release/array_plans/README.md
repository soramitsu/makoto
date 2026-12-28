# Linked array layout checks

The container proof checks the direct-address paths of the array reader
and writer separately from the [symbolic writer](../array_paths/README.md).
The checker decodes the little-endian instruction bytes, follows the
Fixed zero-fill loop or read order and returns the three header plans
and sorted instruction offsets. A null in a writer plan denotes the
next payload byte. Only the progress checks cover the other paths.

Run from the repository root with a Kamotsu built from this checkout.

    sh formal/native/release/array_plans/test.sh

The fixtures are the 76-word reader and 153-word writer from the linked
2,810-obligation Norito source built with Makoto revision 3c40b9a8.
The original and native lifts rejected edits at the 70 reader and 99 writer
words used by the container checks. The other 60 single-bit edits left the
plans and instruction offsets unchanged.

To replay the progress proofs with the matching linked image and Core,
use the repository Lean toolchain on PATH.

    python3 -B formal/native/release/array_read_progress.py --image "$image" --core "$core" --out "$out/reader"
    python3 -B formal/native/release/array_read_progress.py --write --image "$image" --core "$core" --out "$out/writer"
