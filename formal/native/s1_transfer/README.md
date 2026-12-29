# Transfer receipt proofs

Run `sh formal/native/s1_transfer/test.sh` with `KAMOTSU` set to a compiler
built from this checkout. This test uses the golden transfer Core, synthetic
receipts and small matrices. It checks the generator and refusal paths.
Use the [package instructions](../../lean/audit/S1/data_package.md#reproduce)
to establish the Lean conclusions for a specific release.

```sh
audit=formal/lean/audit/S1
sh "$audit/transfer_kernel.sh" --checked "$package" --work "$fresh" \
  --transfer "$reviewed/transfer.zip" --core "$cores/transfer.json" --jobs 1
```

The [driver](../../lean/audit/S1/transfer_kernel.sh) uses the trusted
objects from a completed package run. It checks the source of each
dependency. Allow up to 15 GB per concurrent reduction. To repeat a
successful transfer run in a new directory, supply the previous trusted
directory as `--reuse DIR`. A changed source or missing object invalidates
every dependent module. Each run checks the final module and audits all
the requested declarations.

The [generator](src/main.mkt) accepts the single pinned transfer Core and
receipt layout. The literal program and the five function rows in the
[templates](templates) belong to that revision. `TransferFull` requires
the decoder to recover the literal from the exact bytes. The independent
[probe](../../lean/audit/S1/TransferProbe.lean) supplies the questions,
binder counts and branch matrices. Every receipt contributes its own
bytes, base, goal, weights and identifier. The generator checks receipt
order and matrix shapes and selects rows through
[json_array::select_mask](../../../std/json_array.spec.mkt). It ranks
distinct matrices by decreasing size, retaining the first occurrence
on ties. Repeated calls share a proof, while every branch remains in
the receipt proof.

The [kernel](../../lean/audit/S1/TransferKernel.lean) checks those
proposals. The final theorem connects the Core, five bodies, 20 direct
receipts and four scalar examples to the package predicate under its
stated assumptions. The release packet supplies the comparison inputs.
Review authenticity and a PE execution proof are separate concerns.
