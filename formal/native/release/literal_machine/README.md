# Linked literal proofs

The [native observer](src/main.mkt) traces the parser and formatter using
[typed symbolic words](../../word_terms/README.md) and the
[ARM64 instruction interpreter](../../frame_machine/src/frame_machine.mkt).
The [Core selection](codec.json) pins the literal functions and ABI types
after resolving call references. The image reader obtains the retained ABI
entries, named instruction bodies and Darwin imports from the same bytes.

Samples choose a path through the machine code. The Lean claim includes the
branch predicates, argument equalities, bounds, observed public stores,
success and failure results and restoration of the caller's frame. The
proof also covers the union of the selected paths on the declared domain.
The cache claim checks both initially ready and initially empty slots.
The saved-byte checker repeats the execution separately from the path
partition. See [slot claims](../slot_claims/README.md) and
[caller domains](../literal_loans/README.md).

Run from the repository root with this checkout's Kamotsu, the pinned
Lean toolchain, jq, and matching linked library and Core files.

```sh
release=formal/native/release
sh "$release/literal_machine/test.sh"
for name in parse format cache; do
    sh formal/native/literal_io.sh "$IMAGE" "$CORE" --entry "$name" --output "$work/$name"
done
sh "$release/literal_format_progress.sh" "$IMAGE" "$CORE" "$work/formatter" \
    "$work/utf8" "$work/prefix" "$work/bounds"
sh "$release/literal_format_progress.sh" --parse "$IMAGE" "$CORE" "$work/parser" \
    "$work/utf8" "$work/prefix" "$work/bounds"
sh "$release/literal_format_progress.sh" --slots "$IMAGE" "$CORE" "$work/slots"
sh "$release/literal_format_progress.sh" --domains "$IMAGE" "$CORE" "$work/domains"
```

The UTF-8 and prefix directories must already contain their completed
[callee proofs](../parse_paths/README.md). The bounds directory supplies
`Flow` and `ControlBounds`. Supply `--vector DIR` and `--scalar DIR` for
separate UTF-8 module roots. To replay parser arguments supply
`--replay "$work/parser/arguments"` and a fresh output directory.
The domains command accepts `--replay "$work/domains"`. Every reused
refutation must match the regenerated DIMACS bytes.

The package test exercises the packet interfaces on small synthetic inputs.
The full linked-image run on SHA-256
`2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`
covers 16 parser paths and 101 words, nine formatter paths and 150 words,
and 36 cache cases and 145 helper words. Six parser, seven formatter and
four helper instruction changes are required to fail. The progress and
caller checks use their own independent Lean programs and control cases.
