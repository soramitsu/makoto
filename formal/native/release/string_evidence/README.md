# Signed string and writer proof receipts

The [writer driver](../span_writer_result.sh) binds the linked addresses,
machine words, postconditions and mutation inputs to one snapshot. The
[writer paths](../span_paths/) and [encoder traces](../writer_trace/) use
those inputs to replay the signed operations. For owned Text, the
[independent encoder interpreter](../../encoder_calls/) checks both flag
values and must reject each changed instruction. The driver compiles and
checks the emitted Lean modules before publishing the native receipt.

The [string driver](../string_results.sh) rebuilds the signed identity
from the retained image, Core, canonical artifact, Ofuda and source replay.
The Makoto reader checks that identity against both receipts and independently
checks the signed definition bytes. The validator can resolve modules from
four archive directories. An absent or ambiguous module fails the check.
The reader also binds the exact prefix and span bodies to their linked
addresses and checks the hashes of the reflected assertions.

[Archive replay](objects.sh) asks the [dependency reader](../module_identity/)
to resolve every compiled module. It rebuilds project support modules under
the pinned Lean installation, using their Lake setup when present. A changed
source or object invalidates the dependency. The stale-object control pairs
a different compiled object with the original source and checks the reason
for rejection. The native RUP checker also replays the DIMACS and LRAT files.

Run the synthetic receipt controls from the repository root with a Kamotsu
built from this checkout. An optional first argument supplies a frozen
string_evidence executable.

    bash formal/native/release/string_evidence/test.sh

For a full replay, build the Lean project and prepare the UTF-8 validator
using the [signed library instructions](../../README.md).
The Lean search directory must include the matching audit support modules,
including audit.Norito.Utf8Machine. Use the same artifacts for all modes.

    bash formal/native/release/span_writer_result.sh "$validator" "$out/span"
    span=$out/span/span-writer.json
    bash formal/native/release/span_writer_result.sh --callers "$validator" "$span" "$out/callers"
    bash formal/native/release/span_writer_result.sh --text "$validator" "$out/text"
    bash formal/native/release/encoder_span_result.sh "$validator" "$span" "$out/callers/span-callers.json" "$out/encoder-span"
    bash formal/native/release/string_results.sh "$validator" "$span" "$out/strings"
    bash formal/native/release/encoder_span_result.sh --string "$validator" "$span" "$out/strings/string-results.json" "$out/encoder-string"
    bash formal/native/release/string_results.sh --readers "$validator" "$span" "$out/readers"
    bash formal/native/release/string_results.sh --lengths "$validator" "$span" "$out/lengths"
    bash formal/native/release/string_results.sh --tagged "$out/strings/string-results.json" "$validator" "$span" "$out/tagged"

Both reader modes rebuild the prefix proof within their own proof archive.
The tagged proof imports the signed string proof and checks its fixed-width
assertion again. The [synthetic controls](test.sh) exercise input binding
and rejection. Only the archive commands run Lean and the assertion checkers.
