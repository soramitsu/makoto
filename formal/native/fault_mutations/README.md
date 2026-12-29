# Checked diagnostic mutations

Run `sh formal/native/fault_mutations/test.sh` with a current Kamotsu, jq,
xxd and shasum. The sparse fixture is data only. The 35 Core entries
and two symbol bindings use artificial byte ranges. The original driver
supplied the ordered case names, SHA-256 digests and expected diagnostics
in [expected.json](tests/expected.json). The test exercises the mutation
generator and verdict checker without assuming a local Lean build.

For the checked Darwin ARM64 library emitted with inline diagnostics, use

```sh
sh formal/native/faults/mutations.sh --image "$archive/library.dylib" \
  --core "$archive/norito.core" --ofuda "$archive/norito.ofuda"
```

Use `--source-guards-only` to skip the five diagnostic block controls.
Repeat `--case NAME` to select individual cases. Unknown and disabled
names fail. The [image reader](../image/) supplies the symbol index and
retained entry ranges for the same private image copy. The launcher calls
the [source and Lean verifier](../faults/verify.sh) for each change.
A successful control requires a failure carrying the expected diagnostic
and no published `diagnostics.json`. A missing dependency alone cannot
satisfy that check.

Each [rule](cases.json) gives a label, function, word selector, relative
word displacement, operation, argument and diagnostic. A selector is
a word ordinal, an exact eight-digit hexadecimal word, a mask and value,
or two successive mask and value pairs. The offsets and diagnostic PCs
come from the input image. The special span edit resolves the original
ADRP and ADD operands and checks the source prefix before changing a
digit. The rule file is pinned in the checker. Recheck both the fixture
and the corresponding real image before updating its digest.

The original layout has a 136-byte `_mk_fn11` with separate diagnostic
blocks. Compilers that emit calls to a common `mk_checked_fault` have
a different layout and require a separate proof.
