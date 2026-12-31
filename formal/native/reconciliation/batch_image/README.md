# Linked batch reader

[batch_image.sh](../batch_image.sh) answers every question that the proof
hosts ask about a linked `record_batch`. It runs the native
[image](../../image/src/main.mkt), [closure](../timed_closure/README.md) and
[adapter](../batch_adapter/src/main.mkt) readers on one private copy of the
image. It never runs the image.

It replaces the functions of the retired `arm.py`.

| `arm.py` | Command |
| --- | --- |
| `linked(path)` | `batch_image.sh body IMAGE` |
| `unique(image, suffix)` | `batch_image.sh entry IMAGE '*SUFFIX'` and `batch_image.sh body IMAGE '*SUFFIX'` |
| `image.symbol` and `unique` of several functions | `batch_image.sh code IMAGE SYMBOL...`, one row `[entry,"hex"]` each |
| `image.data` of the section `image.text` | `batch_image.sh text IMAGE` |
| `frame_bytes(path)` | `batch_image.sh frame IMAGE` |
| `grouped_frame(image, raw)` | `batch_image.sh grouped-frame IMAGE FILE` |
| `compare_images(a, b)` | `batch_image.sh relink A B` |
| `adapter(path)` | `batch_image.sh adapter IMAGE` |
| `adapter(path, controls=True)` | `batch_image.sh adapter-controls IMAGE` |
| `timing_calls(...)` of a linked closure | `batch_image.sh calls IMAGE` |
| `timing_lift(path)` | `batch_image.sh lift IMAGE`, or `lift-controls` |
| `timing_calls(raw, base, wrapper, panic)` | `timed_closure read RAW BASE WRAPPER PANIC` |
| `batch_frame(raw)`, `frame_controls(raw)` | `timed_closure batch-frame RAW`, `timed_closure frame-edits RAW` |
| `extract_caller` and `caller_source` | the `caller-*` modes used by [adaptive_caller.sh](../adaptive_caller.sh) |
| `CALLER_BODIES`, `CALLER_SITES` | [caller-links.json](../timed_closure/caller-links.json), checked by `timed_closure caller-fixture` |
| `llvm_listing`, `entry_axioms` | `llvm_batch listing`, `rows` and `entry-axioms` |
| `lift(raw)`, `generated`, `module` | `batch_walk baseline` and `batch_walk emit-*` |
| `batch_module` | `batch_controls MODE` |
| `prove_projection` | [projection/compile.sh](../projection/compile.sh) |

The raw body and the text section have no framing. An entry is a decimal
address. The other modes print the reader's JSON. `code` reads all its
functions from one copy of the image and refuses two names for one address.
The symbol is `record_batch` unless the command names another one, where a
leading `*` selects a unique suffix.

The column order is `kind scheduled collected waived count assessedCount
assessedFee flags`, abbreviated `k s c w n ac af f`. The ledger order is
`m sh sl ch cl wh wl p qh ql ph pl`.

## Test

```sh
MACHO_IMAGE=image TIMED_CLOSURE=timed_closure BATCH_ADAPTER=batch_adapter \
    bash formal/native/reconciliation/batch_image/test.sh
```

Without the three variables the test builds the readers with `KAMOTSU`. The
fixture is a small ARM64 library with the modeled closure of the
[closure test](../timed_closure/test.sh), the adapter of the
[adapter test](../batch_adapter/test.sh), a batch with a recognized frame, one
fallback function and an assertion handler. `arm.py` recorded each digest and
each refusal in the test from the same bytes. The grouped frame needs the
pinned grouped batch, so the test covers its refusal only. Every mode is also
run with one reader call after another [silenced](../batch_paths/silent.sh),
and none of these runs may succeed.

The [benchmark scripts](../../../../crates/makoto-cgen/benchmarks/reconciliation/mixes.md)
call this host through their launcher
[native.sh](../../../../crates/makoto-cgen/benchmarks/reconciliation/native.sh).
