# Reproducing the linked Norito image

Run on Darwin ARM64 with the source package, sibling dependencies and
compiler matching the signed Ofuda. Use a Kamotsu built from this checkout
for the [Makoto checker](src/main.mkt) and [Mach-O reader](../image/).

```sh
sh formal/native/linked_library.sh --package "$package" --compiler "$compiler" \
    --ofuda "$ofuda" --artifact "$artifact" --out "$out"
sh formal/native/linked_library.sh --package "$package" --compiler "$compiler" \
    --ofuda "$ofuda" --artifact "$artifact" --release --image "$candidate" \
    --out "$release"
sh formal/native/linked_library/test.sh
```

The default build keeps the compiler’s checked runtime. The release
variant passes `--release` to the C emitter. The optional `--image`
requires byte-for-byte reproduction before publishing the files.

The checker compares the exact emitted Core with the canonical artifact
plus its final newline. It checks the two domain-separated digests, the
proved summary and the empty assumptions list. Each emitted obligation
must match its signed ID, class, span, dependencies and goal in order.
The Ukehi status must give the same definition digest and an empty ledger.

The generated `all.c` includes `library.c`. It keeps a public table with
one function pointer per concrete Core entry and zero for each intrinsic.
The [host linker](link.sh) uses [the recorded options](flags.txt), sets
the final install name, signs the library and checks the exported table
in a fresh loader process. The final receipt binds those bytes and
the observed Mach-O counts to the source identities. It does not replay
the source certificate or establish the linked instruction semantics.
The enclosing verification stages perform those checks.

The test fixture exercises the source and table checks, altered
statements and exact receipt format. It runs without a signed package or
Apple tools.
