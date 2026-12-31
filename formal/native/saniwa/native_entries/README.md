# Saniwa entry projection

The [launcher](../verify.sh) takes a linked Mach-O image and its signed
Core. Use a Kamotsu from this checkout. The optional `--kamotsu` on
source verification selects the historical verifier separately.

```sh
sh formal/native/saniwa/native_entries/test.sh
sh formal/native/saniwa/verify.sh --emit scalar "$IMAGE" "$CORE" >scalar.json
sh formal/native/saniwa/verify.sh --emit guards "$IMAGE" "$CORE" >guards.json
```

The [driver](../goals.sh) takes a single private snapshot of each input.
The native image reader supplies the text section, symbol and export
tables and the checked ranges for each retained Core ID. Makoto projects
the [entry profile](../entries.json) onto those ranges and derives the
closed Unit signatures, entry body and byte offsets. The independent
[Core and ARM interpreters](../../core_verify.sh) lift only the requested
scalar, width or CRC entries. Makoto rejects missing, extra and reordered
IDs before the [goal emitter](../../portable_goals/README.md) substitutes
the terms into its Lean templates.

For guards the [stack observer](../../release/guard_observer/README.md)
derives the complete protected inventory and each spill site from the
linked control flow. Makoto reads the six instructions and failure call
at those addresses and checks the resulting 64-bit displacement in the
generated claim. The [loop](../length_loop.sh) and [tail](../tail_goals.sh)
drivers use the retained ranges directly. They preserve full-width Core
integers even when no external JSON tool is installed.

The focused tests exercise the projection with synthetic observations.
For linked checks use the [mutation suite](../counterexamples/README.md),
the [span replays](../span_checks/README.md) and the
[full evidence replay](../evidence_bundle/README.md).
