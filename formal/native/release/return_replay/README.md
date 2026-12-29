# Linked return replay

The [stage runner](../return_sites.sh) calls the [Makoto controller](src/main.mkt),
the [return generator](../return_sites/) and the [link register checker](../link_marks/).
The standalone stages take the same inputs as the release proof. Run these
commands from the root on Darwin with Kamotsu, Lean, leanchecker, jq and
Apple's LLVM tools available.

```sh
run=formal/native/release/return_sites.sh
sh "$run" probes "$image" "$guard_report" "$out/probes"
sh "$run" links "$image" "$out/return-address"
sh "$run" pairs "$image" "$out/link-pairs"
sh "$run" frames "$image" "$out/return-address" "$out/linked-returns"
sh "$run" physical "$image" "$out/return-address" "$out/link-pairs" \
    "$out/linked-returns" "$guard_dir" "$out/physical-returns"
sh "$run" loans "$slots" "$out" "$guards"
```

Use a fresh output tree. The `physical` stage reads `GuardModel.lean` from
the supplied guard directory and the pair proof. Supply the compiled
guard update tree, including `GuardShaModel` and its `ShaLoans` import.
The controller compares the two copies of `GuardModel.lean`, ignoring
trailing line feeds only. It checks the image hashes in all three
input receipts and the exact link-register digest in the frame proof.
The stage includes the store checks from `sh "$run" stores "$image" DIR`.

The `loans` stage additionally needs the compiled guard update and slot
proofs, including the complete ABI argument and joint footprint reports.
The controller matches each receipt digest in the physical return report
to a directory under the progress root. It writes the checked proof under
`$slots/physical-call-windows`.

The controller feeds the Mach-O observations to the linked Flow checker
for `links` and `pairs`. Each stack-depth word is an unsigned little-endian
32-bit value. The `frames` stage checks that the imported link proof
covers each routine once. Keep the generated Lean sources and object
files with the report for dependent stages. The evidence concerns normal
execution with the stack and ABI assumptions listed in each report.

```sh
sh formal/native/release/return_replay/test.sh
```

This test checks layouts, packed depths, missing and duplicate routines,
mismatched receipt and model bytes, dependency selection and JSON output.
It needs no signed image or Lean archive. For the instruction checks,
run the [generator tests](../return_sites/README.md) separately.
