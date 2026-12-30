# Grouped vector observations

All image fragments here are data. No fixture is a loadable program.

* `caller.gz` places 479 original instruction words in a zero-filled
  307,288-byte buffer. It retains the real gaps between the five grouped
  chain regions. The expected list of 12 moved addresses and digest of
  all 479 edited-word rejections came from the preceding Python reader.
* `caller-isa.json.gz` contains Capstone fetches, Sail matches, per-word
  SLEIGH costs and 17 certificate receipt pairs from a fresh symbolic
  replay of `caller.gz`. The sparse fixture tests the instruction reader
  and report writer with a modeled batch. Replaying the proof bytes and
  checking the image and batch identities require the
  [live instruction comparison](../../grouped-arm64.md#reproduction).
  The independent interpreter treats LDADD as two sequential memory
  events. This leaves atomicity and concurrent interference open.
* `accesses.json` contains the 146 accesses reported by the independent
  symbolic interpreter on this sparse caller. Each row gives the owner,
  instruction index, object, relative offset, size and write flag.
* `caller.json`, `selector.json` and `result.json` hold the 36 live
  observations of the external architecture tools. The replay compares
  the request digests separately from the answers. Run the matching
  `--controls` modes to repeat the symbolic and SLEIGH work.
* `before.gz`, `chain.gz` and `slices.gz` are 64 KiB synthetic layouts
  for the Rust control comparison. Each has an unchanged loop address
  at offset 0x1200 and a failure routine originally at 0x3440. Calls,
  address calculations, eight selfcheck.rs location records and three
  formatter targets use the AArch64 encodings. All other instruction
  words are placeholders. Both candidates move the failure path and
  strings by 0xf00. Only the slices layout moves constants by 0x4000.
  The corresponding JSON files give projected sections, symbols and
  fixups. The two report files came from the previous independent reader.

The synthetic layouts exercise structural comparison only. Checking the
actual image identities and ad hoc signatures requires the retained pair
of archives for each timing driver.

* `linked.gz` adds segment and symbol names to the sparse caller.
  `linked.json` is a synthetic index in the output format of `image index`.
  The layout check binds all five extents to named code in the text
  section and excludes data-in-code ranges from all 479 fetches.
  The previous and native readers agreed on a valid index, two permitted
  thunk name changes and 550 rejected changes.
* `bodies.gz` gives the sparse test batch and fallback in `image code`
  format. The production digest rejects the test batch. Only a disposable
  comparison replaced the batch digest to exercise the 7,818-byte transfer
  of addresses and code. On real images `timed_closure grouped-frame`
  additionally checks the fallback digest, branch target, stack allocations
  and both frame releases. The original images are required for that run.

## Scalar dispatch

Run `sh formal/native/reconciliation/vector_checks/test.sh` to replay
the portable controls. From the repository root, use the environment in
[the grouped reproduction guide](../../grouped-arm64.md#reproduction)
for the independent symbolic checks.

```sh
"$py" -OB "$d/vector_scalar.py" --selector --controls
for kind in chain slices; do
  "$py" -OB "$d/vector_scalar.py" --selector --kind "$kind" --mutations \
    --image "$e/niuepay-vector/$kind/measure"
done
```

The [Makoto checker](../src/selector.mkt) keeps register and spill
bindings for words 350 through 926. Positive handles name symbolic
expressions held by the Z3 host. Only initialized cells can be read.
Each input read must lie inside the 257-byte sample. After substitution
the independent sum check must account for every adjacent pair exactly
once. The native reader checks the three feasible loop entries, counts
paths, selects the three instruction edits and checks the reasons for
rejection. The solver and decoder still run through
[the scalar observer](../../vector_scalar.py).

* `selector-wire.gz` records a synthetic 577-word transfer with 17
  column reads and a 16-byte store and reload at offset 464. The test
  checks the digest of every returned binding and the final x8 handle.
* `selector-code.gz` contains a 6,108-byte scalar fixture followed by
  the 1,688-byte caller. It preserves the three original edited words
  and the call. The synthetic paths use Z3 terms for all 256 comparisons.
  The two JSON files record the observations and expected report.
  The previous and native drivers matched in both layouts with and
  without mutations. The measured links are required to establish
  coverage of the original paths.
