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
[The binder](src/main.mkt) checks their identities against the
[independent proof results](engines.py) before publishing a report.
Replacing the transcript path with `--no-log` requests the encoder binding
used by the prepared-library build. This omits the benchmark build-log
claim. Omitting `--replay-frame` requests fresh frame proofs.

The standalone test uses generated inputs and exercises changes to the
Core projections, machine proofs, frame witnesses and transcript. It
requires no archived release.
