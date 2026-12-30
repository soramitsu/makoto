# Thumb width audit

Run the portable comparison with Kamotsu from this checkout, `jq`,
`gzip` and `shasum`.

```sh
sh formal/native/reconciliation/thumb_width/test.sh
```

Set `KAMOTSU` to choose the compiler or pass an existing checker path as
the first argument. The full [reset instructions](../thumb-reset.md)
include Clang, the pinned model and Lean 4.30.0.

## Inputs and outputs

* [`width`](src/width.mkt) locates the ten Sail definitions and checks
  the four width uses across all seven sources. For each C model it reads
  the encoding order and instruction wrapper. The [reset reader](../thumb_trials/src/width.mkt)
  independently recovers the return address and both exception bodies.
  The audit follows each offset from its initialization to its addition,
  and checks both branches assigning the instruction-length flag before
  it is returned.
* [`traces`](src/traces.mkt) checks the four choices for each model.
  It decodes the 42 trials in [plan](../thumb_trials/plan.json) order,
  verifies the field set and unsigned 64-bit range of every observation,
  rejects changes during boot and identifies the cases that differ
  between profiles. It assigns a row number on first appearance. For
  each of the nine negative observations it changes one field and
  regenerates the row numbers before selecting the false theorems.
* [`checks`](src/checks.mkt) verifies the collection identities and
  returns the list of files to authenticate. It checks the ordered
  axiom reports against the generated names and binds each failure
  to its theorem line and expected Lean diagnostic.
* The [host](../thumb_reset.py) checks source and recording hashes,
  reconstructs the patches and supplies the program bodies. It runs
  Lean and leanchecker, returning their logs for the native checks.
  The [archive reader](../dispatch_archive.py) reconstructs the same
  statement bytes and profile differences without executing the
  archived programs.

The compressed fixture contains synthetic source excerpts, a miniature
manifest, all 570 measured rows and the proof logs. The recording hashes
match the three original trace pins. To compare the two implementations
without the archived C emission, a reconstructed model was compiled
with and without the width repairs. The comparison aligned six generated
PC temporary names in private copies of the bodies. Production retains
the original model and patch hashes. The portable test compares the
Lean inputs, reports and differences to the prior reader and exercises
changed sources, traces, profiles, manifests and proof diagnostics. It
does not certify the reconstructed model or run the Lean kernel.
