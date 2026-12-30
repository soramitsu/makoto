# Norito encoder checks

Use a Kamotsu built from this checkout. Supply the linked image and both
Core files from the same release. Run each machine proof in a fresh stage.
The commands below use the build transcript and a directory of existing
frame witnesses from a String benchmark run.

```sh
release=formal/native/release
mkdir -p "$work"
sh "$release/benchmark_core.sh" "$archive/string-benchmark" \
    "$archive/library.core.json" "$archive/benchmark.core.json" \
    "$archive/string.log" "$work/benchmark.json" --kamotsu "$KAMOTSU"
sh "$release/encoder_contracts.sh" "$work/proof" "$work/contracts.json" \
    --image "$archive/string-benchmark" --core "$archive/library.core.json" \
    --replay-frame "$archive/frame" --kamotsu "$KAMOTSU"
sh "$release/encoder/test.sh"
```

The [driver](drive.sh) freezes the image and library Core for the run.
[The binder](src/main.mkt) rejects duplicate Core fields and binds
[the ten frame observations](observe.sh) by name before publishing the
receipt. It checks the original program, benchmark log and instruction
identities. The [independent interpreter](../../prepared_frame.py) still
supplies the preflight equations and execution paths. The driver invokes
the [CRC proof](../../crc64_edges.sh) and
[progress check](../crc64_progress.sh) directly.
Replacing the transcript path with `--no-log` requests the encoder binding
used by the prepared-library build. This omits the benchmark build-log
claim. Omitting `--replay-frame` requests fresh frame proofs.

The standalone test uses generated inputs and exercises changes to the
Core projections, machine proofs, frame witnesses, transcript and
duplicate fields in the archived report. It requires no archived release.

The [transfer driver](../benchmark_equivalence.sh) calls the
[image reader](../../image/src/main.mkt) in `model` mode for both
executables. It records the segments and sections, dynamic bindings,
rebases, function starts, exports, encoder and CRC instructions, and CRC
table address. The [transfer checker](../equivalence/src/main.mkt)
compares the loaded models, normalizes the permitted file differences
and checks the separate symbolic preflight obligations.

```sh
formal/native/image.sh model "$archive/string-benchmark"
sh formal/native/image/test.sh
```

## Prepared call sequence

Run `sh formal/native/release/encoder/prepared.sh` for a standalone
test of the initializer, Text and seal operands, Option match, signed
minimum and machine edits. The script accepts a prebuilt
`encoder_binding` executable as its only optional argument.

The [Core projection](src/prepared.mkt) resolves the actual local IDs
in the three calls. It follows the returned Option through the copy,
switch, both pattern bindings and the common scalar return. The
[encoder witnesses](src/witness.mkt) identify the signed bounds and
instruction sites. The [receipt checker](src/receipt.mkt) ties the image, source,
benchmark program and prerequisite proofs to the three stages. It checks
the compiled modules and publishes a report for each stage. The
[driver](../prepared_seal.sh) supplies the files and templates. The
[projection driver](project.sh) compares the original and changed entries
using the [ARM interpreter](../../core_verify.py) for the 40-byte
initializer and [frame observer](../../frame_trace) for the callee refusal.
The [replay driver](replay.sh) resolves the transitive imports, compiles
the Lean modules, checks the retained and regenerated SAT evidence, and
rejects a substituted proof object.

For the signed proof, follow the [release instructions](../../README.md)
to prepare the validator, owned Text and benchmark receipts. Use the
same library Core and image throughout.

```sh
release=formal/native/release
sh "$release/encoder_start_result.sh" "$validator" "$text" "$benchmark" \
    "$work/start" --benchmark-core "$program"
sh "$release/encoder_seal_result.sh" "$inputs" "$work/seal"
sh "$release/prepared_seal.sh" "$validator" "$text" \
    "$work/start/encoder-start.json" "$work/seal/encoder-seal.json" \
    "$benchmark" "$program" "$work/entry"
```

A standalone consumer binding can be obtained by running
`benchmark_core.sh` as above, then using
`jq '{benchmark_program: .}' "$work/benchmark.json" > "$work/binding.json"`
for the benchmark receipt. This verifies the build log and both Core
identities. The separate timing qualification covers the optimized
benchmark image.
