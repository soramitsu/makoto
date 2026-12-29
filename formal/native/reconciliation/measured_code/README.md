# Measured receipt code

From the repository root, use the same `delta-run` directory for both
readers. Supply the measured executable as data.

```sh
audit=formal/native/reconciliation
bash "$audit/capture_code.sh" --run "$run"
bash "$audit/seed_image.sh" --run "$run" --controls
sh "$audit/measured_code/test.sh"
```

The launchers build local packages in temporary directories. To use
verified tools, set `MEASURED_CODE`, `MAKOTO_IMAGE_READER` and, for the
capture controls, `CAPTURE_ROWS` to absolute executable paths.

The [snapshot reader](src/snapshot.mkt) requires the exact measured
manifest, four Rust sources and executable. It writes a private copy of
the measured bytes. The [image checker](../../image/) extracts its
Mach-O index and the unique function bodies selected by
[symbol suffix](symbols.json). The [layout reader](src/layout.mkt)
checks fixups, mapped constant ranges, allocator binding and vtables.
The [instruction matcher](src/arm.mkt) builds the expected encodings
from operands, resolves branches against the selected symbols and
compares every word. Capture and generator reports use those same
bytes. The generator reader rechecks the handoff and receipt stores.

With `--controls` the capture command returns the labels for the eight
image changes supplied by the independent [edit producer](../capture_rows/src/reader.mkt).
The generator command adds 16 control labels to its report. The
separate Rust probes and Lean projections still check execution
and model assumptions independently.

The test uses `jq`, `xxd` and a sparse model of the measured code,
selected functions, constants and link metadata. The code addresses and
loader tables are fixture data. No instructions from the model run.
The fixture reproduces the previous readers' output digests, rejects
8,288 column and handoff bit changes plus 4,640 generator bit changes,
and checks failed mutations of its inputs. The production snapshot
reader rejects the model's manifest. Use the pinned original directory
to qualify a release.
