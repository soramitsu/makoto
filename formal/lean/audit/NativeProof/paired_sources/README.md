# Cross-profile verification

Supply the same source package to each archive's own immutable verifier.
The executable or Core artifact and the evidence directory must be siblings
of each Ofuda.

```sh
bash formal/lean/audit/NativeProof/cross_profile.sh --package "$pkg" \
  --native "$native_verifier" "$native_ofuda" \
  --reference "$lean_verifier" "$lean_ofuda" \
  --selector-report "$work/selectors.json" --mutations
```

The driver requires successful independent verification and a single
acceptance event bound to each archive's exact bytes. It checks source
fields, the complete ordered obligation list, proof status and allowed
foundations. The optional report measures both verifier executables before
and after replay. It classifies the independently addressed witness for
each matched goal. A native fallback stays in the native replay count,
even in a Saniwa release. The historical selector report supports native
profiles 1 through 3 and Saniwa 0.1.

Use `KAMOTSU` to select the compiler for building the temporary reader, or
`PAIRED_SOURCES` for a frozen reader. `bash paired_sources/test.sh` from
this audit directory checks a small synthetic report with two proof terms
and one fallback. Its model events and evidence exercise the classifier
only. Use the complete command above for verification of real releases.
