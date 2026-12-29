# Linked SHA wrappers

Run the portable regressions with a Kamotsu built from this checkout.

```sh
sh formal/native/sha_wrappers/test.sh
```

For a retained Darwin image, use the Core that was linked into that
image. The caller supplies the JSON array of qualified entry names
whose callee effects have already been checked for this release.

```sh
d=formal/native/sha_wrappers
sh "$d/check.sh" "$image" "$core" "$work/sha-final"
sh "$d/check.sh" --digest "$image" "$core" "$work/sha-digest"
sh "$d/check.sh" --tests "$image" "$core" "$available" "$work/sha-tests"
```

All three commands snapshot their inputs, read the index, linkage and
entry ranges through [image](../image), and run Lean and leanchecker
before publishing a report or copying proof files into the output.
The default commands build the tools in temporary directories. For
repeated audits, set `MAKOTO_IMAGE_READER`, `MAKOTO_SHA_WRAPPERS`
`MAKOTO_INITIAL_EFFECTS` and `MAKOTO_CORE_TABLES` to matching immutable executables.

## Finalizer effects

The first command checks the source digest without location spans,
executes 64 SHA-256 residues and 128 SHA-512 residues for each of
four tags, and tests the excluded output size for each wide tag.
[The machine](src/machine.mkt) represents arbitrary state and counter
bits with [symbolic bit vectors](../../../std/symbolic_bits.spec.mkt).
It checks the blocks passed to the certified compressor, models fresh
result labels and checks the digest byte order, stack and preserved
registers. `ShaFinal.lean` equates the observed residue and tag classes
to the expected enumeration for an arbitrary effects function.

The release checks use separate observer modes. `final-trace` records
the reached words and call counts. `final-zero` records zeroing
arguments before the call and deliberately leaves the padding equations
to its consumer. This lets the negative test expose a changed span.
`final-guard` checks writes between the save and reload, including every
residue for failed widths. `final-overlap` requires the changed zero
destination to cross the saved guard.

## Digest effects

The `--digest` command binds the four Core definitions without spans.
[The source model](src/digest.mkt) uses the constructor baselines
from [initial_effects](../initial_effects) and reads the SHA-224 words
and schema prefix from the respective Core bodies. The instruction
interpreter checks the initial state, stream cut, compression call,
finalizer arguments and result. It explores both legal placements for
the SHA-224 result, empty and nonempty inputs, and all four wide tags
at matching and mismatched capacities. The generated `ShaDigest.lean`
uses [ShaUpdate](../ShaUpdate.lean) to prove the masked or unmasked
stream equation and checks both lists of output classes.

`digest-guard` checks private stores and the ranges borrowed by callees.
`digest-overlap` requires the changed result pointer to cross the saved
guard. `digest-domains` scans every linked function for incoming branches
and matches the destination and caller of each reached call. It reports
distinct live loans in execution order. This mode deliberately leaves
the disjointness of the context and result to the separate
[loan proof](../release/sha_loans). The portable test retains the
overlapping loan pair so a premature refusal cannot pass that control.

## Closed test entries

The `--tests` command checks the six closed Unit tests and, when
`sha512::update_prefix` exists, its folded test. It validates every
called entry against the supplied array, checks argument ranges and
non-overlap, and gives private padding and callee outputs independent
labels. The changed Unit return in the folded test is executed too.
[The proof generator](src/fixtures.mkt) preserves the execution order of
all writes, including individual result bytes. It emits groups of at most
20 stores for kernel evaluation. [PrivateWrites](../PrivateWrites.lean)
lifts those bounds to a confinement theorem for arbitrary memory.

`fixture-writes` exports the ordered trace and Unit result.
`fixture-loans` reads each descriptor at the call before changing memory.
`fixture-guard` groups the live private stores by instruction, base and
index, keeping paired stores together. `fixture-overlap` requires the
shifted SHA-224 indirect result to cross the guard. Failure to execute
the body or resolve a branch is an error in every mode.

## Linked controls

Run `sh formal/native/sha_mutations.sh --release "$image" "$core"`
to check seven recorded sites in a release. The
[edit generator](../image_controls/src/sha_cases.mkt) checks each word.
For either recorded link order it also resolves the call displacement
to the retained compressor. Each changed image must produce its
specific diagnostic from the independent proof worker.

Omit `--release` for the older nine-edit symbol layout. This mode
first checks the unchanged image once per proof worker. If the
original is unsupported, the command stops without crediting edits to
that routine. Run `sh formal/native/image_controls/test.sh` to test
both edit tables without a linked image.

## Coverage and limits

The small [test inputs](fixture) retain the needed instructions, constant
spans, loader records and Core fields from the image beginning
`2b1150f4`. The reduced projection retains the four SHA-512 initializer
tables. The expected reports, traces and proofs were compared with the
previous interpreter. The normal-return check does not execute the
failure call after each return. Guard and failure-flow checks cover those
instructions separately. The test exercises both positive traces and changed words
without a Darwin linker or a Lean installation. The full commands above
also check image extraction and Lean replay.

The observed parts of these checks depend on the image reader, the
instruction model and their linkage to the certified callees. The Lean
theorems concern the supplied projections. They do not establish a
general ARM64 semantics or the correctness of a compression function.
See the [qualification inventory](../../../docs/arm64-qualification-inventory.md).
