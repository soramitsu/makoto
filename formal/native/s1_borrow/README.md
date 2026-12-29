# Nested-loan certificate audit

Use [the certificate commands](../../lean/audit/S1/nested_loan/BORROW-CERTIFICATES.md)
to check a release archive, replay its Lean proofs, or capture the six
destinations with the original compiler and observer. Use the separate
[identity audit](../../lean/audit/S1/nested_loan/BORROW-CERTIFICATE-LINK.md)
to check all seven groups of release links and export the checked sources.

Run the standalone tests with a checkout-built Kamotsu, Bash, jq and gzip.

```sh
bash formal/native/s1_borrow/test.sh
```

The process adapters build the services in disposable trees. To reuse a
trusted installation, set `S1_BORROW` to this binary and `S1_LOAN_OBSERVER`
to the [independent observation and proof generator](../../lean/audit/S1/nested_loan/observer/src/main.mkt).
The evidence directory supplies neither executable. The release compiler,
test harness and six Ofudas must match the fixed [observation plan](../../lean/audit/S1/nested_loan/observer/observations.json).

* [Capture](src/capture.mkt) checks the ordinary and locked release
  events and gzip round trip. [Controls](src/controls.mkt) checks each of
  the six verifier refusals against its expected goal and diagnostic.
* [Observation](src/observation.mkt) preserves the original statements
  and raw evidence. The field-slice and matrix readers receive their
  own copies of the observations. [Proof requests](src/render.mkt)
  share reductions only when every release has the same weights, signed
  rows and host calls.
* [Modules](src/modules.mkt) binds the exact source and conclusion lists.
  The replay reader checks each transcript against the regenerated import
  graph. A fresh replay runs Lean and leanchecker per module and repeats
  the independent identity VM exercise.
* [Reports](src/report.mkt) cover release and witness bytes, replay logs
  and source digests. The [link reader](src/links.mkt) independently
  reconstructs seven kinds of tagged payloads. Its counts distinguish
  ordered occurrences from distinct byte strings.

The archive check validates the recorded evidence. Choose `--replay` for
a fresh Lean check. Choose `--save` with the matching binaries on the
certificate driver to rerun production and the negative controls.
