# Integrated retail evidence

Use Kamotsu built from this checkout and jq. The portable test uses a
synthetic 33-segment report with the original step and byte totals. It
checks all six rendered documents against a combined digest from the
previous renderer. A second test replaces the per-file hashes with hashes
of small files to exercise both complete recording directories, changed
and missing files, a symlink and a surplus file. The optional history
test assembles 80,444,388 bytes of synthetic PC and state records.

```sh
d=formal/native/reconciliation
sh "$d/retail_views/test.sh"
MAKOTO_TEST_RETAIL_HISTORY=1 sh "$d/retail_views/test.sh"
```

The [launcher](../integrated_runner.sh) runs [the Makoto checker](src/main.mkt)
in a private directory. `issued` checks [the original profiles](profiles.json),
the reference, build and observation digests. `publish` creates the six
files only after both sets of recordings have been checked.

For `--retail`, `stage` authenticates the model, object and twelve runtime
files. [The adapter](../sail_snapshot/src/observer.mkt) generates instrumented
sources for the continuous or segmented observer. `manifest` measures the
compiler inputs and executable. `check-build` requires the issued digest before
the [Unicorn and packet observer](../regenerated_run.py) runs. Archive
mode skips compilation and execution of the Sail recorder. The other
modes work without Python.

The independent replay checks the seven printed dependency reports
before linking the five Lean modules. `history` authenticates the independently
reconstructed schedule. `fresh` and `compare` require the issued digest of
the final report, including the sources and both executions. The lower-level
transformations are also available separately.

* `expected PROFILES REFERENCE BUILD` derives the two recorder manifests,
  two reports, 105 stream names and hashes, and the observation summary.
  The outer object maps filenames to their exact JSON text, including
  final newlines.
* `archive BUNDLE DIRECTORY` checks all six files and the directory
  inventory. `recording PROFILE BUNDLE DIRECTORY` checks the recorder
  metadata and hashes each stream in a private unpacked recording.
  Traversal rejects links and special files. Keep the directory private
  until the check finishes.
* `observed PROFILE PROFILES BUILD VERSIONS STATS` checks the recorder,
  model, object, runtime and packet extents, then renders the live report.
  The two profiles are `integrated` and `constraint-policy`.
* `schedule DIRECTORY` reconstructs the input to the independent runner
  from the 33 state and PC pairs. This implementation reads the original
  recording separately from [the step replay reader](../step_controls).
* `runner REFERENCE SOURCES REQUEST RUNS OBSERVATIONS` checks both
  independent executions, their counters, results and 20 controls. It
  binds the five source hashes and the exact observation summary.

Use the launcher to enforce all release pins in order. The tests exercise formats and refusal paths. See
[the full reproduction](../integrated.md#uninterrupted-retail-execution)
for booting the retail image and replaying the archived instructions.
