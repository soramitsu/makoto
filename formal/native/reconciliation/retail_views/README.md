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

The [host](../integrated_runner.py) authenticates the original reference,
build and final report digests, opens the current Lean sources and runs
the independent proof and execution tools. It uses the following modes
of [the Makoto checker](src/main.mkt).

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

These input transformations require the host's release pins to identify
the issued evidence. The tests exercise formats and refusal paths. See
[the full reproduction](../integrated.md#uninterrupted-retail-execution)
for booting the retail image and replaying the archived instructions.
