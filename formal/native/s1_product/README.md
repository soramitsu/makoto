# Product receipt proofs

The [S1 process host](../../lean/audit/S1/product_bounds.py) binds all
18 production goals to a proof report or verified release, checks
the pinned Core of the arithmetic kernel and calls this package. See
the [reproduction commands](../../lean/audit/S1/data_cert.md#replay-all-18-product-receipts)
for the full proof and the three stage names.

The native program accepts three file arguments in order.

1. A compact JSON request with the stage name, base digest, Ukehi
   transcripts, original receipt strings and templates from this package.
2. The exact program Core, before any parsing or reserialization.
3. The Lean declaration of the checked arithmetic kernel.

The templates are trusted checkout files. Keep them separate from the
archive. The generator checks the selected receipt identities and
components, reads the signed coefficients and compares the observed
kernel calls. It emits a complete Lean module only after all checks
succeed. The host compiles that module, runs leanchecker, audits the
assumptions and runs the matching observation program.

For the matrix examples alone, use a disposable package and a compiler
built from this checkout.

```sh
pkg=$(mktemp -d)
cp -R formal/native/s1_product/src formal/native/s1_product/Kamotsu.toml "$pkg/"
target/release/kamotsu --package "$pkg" test --native
```
