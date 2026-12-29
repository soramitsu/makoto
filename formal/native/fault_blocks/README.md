# Linked diagnostic verification

Use a Kamotsu built from this checkout, the Lean toolchain pinned in
`formal/lean`, and jq. The image is read as data. Supply the checked
Darwin ARM64 library and the Core and Ofuda that passed independent
source verification. The certificate summary and Core hash alone
cannot establish source verification or identify the emitter.

```sh
sh formal/native/fault_blocks/test.sh
sh formal/native/fault_guards/test.sh
sh formal/native/faults/verify.sh --image "$archive/library.dylib" \
  --core "$archive/norito.core" --ofuda "$archive/norito.ofuda" --out "$work"
sh formal/native/faults/mutations.sh --image "$archive/library.dylib" \
  --core "$archive/norito.core" --ofuda "$archive/norito.ofuda"
```

The [driver](../faults/verify.sh) stages the input bytes privately.
The [catalog](src/catalog.mkt) uses statement IDs, file offsets and
proved obligation classes to recover the diagnostic messages. It checks
that the emitter's Core function can reach the function owning the
message. The [control scan](src/control.mkt) enumerates incoming targets
and requires paired calls to the write and exit stubs. No branch may
enter the middle of a block.

[Block generation](src/blocks.mkt) reads addresses and lengths from
the ten-word windows. It checks the message against the constant
section and emits a Lean decoding theorem per block. [Rotate guards](src/rotations.mkt)
check all five executable statements for both widths against the
[typed operand profiles](rotations.json). The [guard](../fault_guards/)
and [window](../diagnostics/) generators use the same linked instructions
and site table. The length reader independently decodes the prefix actions.

[Coverage](src/coverage.mkt) requires exact equality of the observed and
explained address sets. The generated module checks theorem dependencies.
The launcher runs Lean and leanchecker over the 18 support modules and
the candidate before publishing a fresh `proofs-*` directory and an
identical top-level `diagnostics.json`. A failed rerun cannot replace an
earlier good report. Compare the rule hashes when using stored receipts.
Regenerate both proofs with the same rules for a [checked-image comparison](../checked_diagnostics/).

The historical profile uses inline diagnostic blocks. The signed source
revisions and the corresponding emitter are listed in the [proof tasks](../../../docs/native-proof-tasks.md#checked-faults-terminal-proofs-and-s1-exports).
A layout using the shared diagnostic helper needs a separate proof.
The portable tests use synthetic input and exercise the coverage and
rejection paths independently of the archived library.
