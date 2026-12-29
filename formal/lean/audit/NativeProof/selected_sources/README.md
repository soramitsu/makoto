# Original bounds and service proofs

From this audit directory, with the Lean audit modules built, run the
corresponding command on a disposable package and its matching archive.

```sh
bash bounds_sources.sh --package "$pkg" --ofuda "$archive" \
  --verifier "$verifier" --harness "$harness" --mutations
bash service_sources.sh --package "$pkg" --ofuda "$archive" \
  --verifier "$verifier" --harness "$harness" --mutations
```

The verifier and observer must match the release. The package, artifact,
Ofuda and adjacent evidence directory must remain available. Without
`--harness` the script runs the checkout's Kamotsu library test. Use
`--lean-path DIR` and `--lean-bin DIR` to select an isolated Lean build.

For signed service verification supply both `--policy FILE` and
`--reviews DIR`. The verifier must confirm reviewed status. Otherwise the
driver uses the verifier's local rehearsal mode when available. It stops
on rejection. The pinned Echo source is the 142-obligation tree, including
its sibling net package, available at revision `90acedb9`.

The receipt reader regenerates every statement from the independent Lean
printer, then checks the ordered goal and evidence digests and the base.
This package pins the ordered bounds set for each source tree, checks
canonical witness bytes, and emits Lean propositions using original
premises. In split, two of the 28 bounds also belong to the three
contiguous goals, giving 29 distinct proofs. The Norito control changes
a quotient bound in the raw syntax and proves its negation. The driver
only reports completed proofs after Lean and leanchecker accept both
modules.

`bash selected_sources/test.sh` checks a recorded settlement inventory,
verifier event, evidence files and expected proof hashes. It exercises
the readers without claiming a live verification of that fixture.
`KAMOTSU` selects the compiler for temporary builds. `RECEIPT_IDENTITY`
and `SELECTED_SOURCES` may point to frozen audit executables.
