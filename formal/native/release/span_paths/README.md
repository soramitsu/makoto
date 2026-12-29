# Linked span writers

The Makoto checker consumes instruction words from the linked image and
resolves the copy import by address. It follows the compact-width loop and
the fixed-width path, records stores and arithmetic guards, and interprets
the zero and positive copy branches. The prefix witness chooses a path.
Lean checks the guard over the whole interval. A private helper returning
a tag and a cursor provides the call boundary for the two public wrappers.

Run from the repository root with a Kamotsu built from this checkout and
the repository's Lean toolchain on PATH.

    SPAN_CHECK_LEAN=1 sh formal/native/release/span_paths/test.sh

The fixture uses the original instruction words and four Core postconditions
with source locations and type metadata omitted. It compares the observed
paths, generated Lean sources and diagnostics against the original Python
outputs. On the linked sample, 92 span and 104 Text instructions contributed
to the observations. The two public wrappers cover another 28 instructions.
Of 293 low-bit edits, both implementations rejected 223. They accepted
69 edits outside the admitted paths and one altered Text width counter
whose generated guard list changed identically in both implementations.
The standalone Lean check covers 14 width and four copy lemmas.

The container proof in [the shared host](../span_writer_result.py) uses
`bulk-span` and `bulk-text` to generate 14 prefix guard lemmas. The slot
proof uses `preflight-span` and `tail-span` (and their Text equivalents)
around its own store observations. All 530 phase checks on single-bit
edits matched the original verdicts, instruction offsets and diagnostics.
The standalone Lean run checks the 14 guard lemmas and the capacity,
fixed Text encoding and disjoint copy statements in `container.lean.inc`.

For full archive replay use the signed image, validator receipt and paths
from [the release instructions](../../README.md). The shared host authenticates
the inputs, renders signed clauses from the original and changed Core and
runs the Lean modules against the exact dependency closure.

    python3 -B formal/native/release/span_writer_result.py "$validator" "$out/span"
    python3 -B formal/native/release/span_writer_result.py --callers "$validator" "$out/span/span-writer.json" "$out/callers"
    python3 -B formal/native/release/span_writer_result.py --text "$validator" "$out/text"

The pinned source comparison and standalone arithmetic checks leave the
signed archive replay as a separate qualification step. The independent
collection and container interpreters continue to exercise the same
instruction families in the normal-effects audit.
