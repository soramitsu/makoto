# Public frame source checks

This Makoto package checks the two public primitive equations, assembles
their Lean modules and binds the streaming and copying CRC proofs to
the frame receipts. [The linked projection](../term_projection/README.md)
provides the instruction-derived terms. The ARM observers and the Lean,
leanchecker and LRAT replays run independently.

- `primitives` selects `frame::payload_start` and `frame::extend_crc` in
  Core order. Each result must equal its corresponding specification
  applied to the declaration's original locals. The offset proof depends
  on the order of the three Layout constructors.
- `modules` builds the shared projection, two SAT-backed equalities and
  the source join. The [saved terms](PrimitiveTerms.lean.inc) came from
  image `2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`.
  The fixture compares the exact four Lean source digests to the previous
  generator.
- `range-entry` selects the unique streaming routine. `range-source`
  checks the pinned routine and definitions digests, the full regenerated
  receipt and the exact Lean bytes before and after replay. See the
  [seeded CRC commands](../streaming_crc/README.md).
- `caller` checks the image, source, Core, Ofuda, public writer receipt,
  linked helper address and length, the ten required proof sources and
  objects, the machine proof and the exact caller relation. The resulting
  frame metadata only includes the five prerequisite receipts. Later
  proofs can be added to the aggregate without making it depend on itself.

- The [frame driver](../frame_contracts.sh) checks the retained build,
  source certificate and linked image before running the dependent proofs.
  The [caller replay](replay.sh) binds every generated source and compiled
  CRC dependency again before publication. It replays the SAT certificates
  for writer admission and reader execution and checks the three missing
  call controls per writer.
- The [header writer](../header_writer.sh) checks the primitive projections,
  the two layouts of the header writer and the private word store. It binds
  the checked entry ranges to the signed postconditions and replays both
  public writers' rejection paths. The `changed-magic` and `word-change`
  controls edit the signed Core and linked store independently. The
  [ARM interpreter](../../core_verify.py) supplies only the primitive and
  word execution terms while its native port is in progress.
- `primitive-report`, `writer-report` and `word-report` record the generated
  Lean sources, mutation controls, DIMACS and LRAT digests. Each proof is
  compiled, checked by Lean and replayed before the driver publishes its
  receipt.

From the repository root, run the fixture with a Kamotsu built from the
checkout. The script also accepts a prebuilt executable as its first
argument.

```sh
sh formal/native/release/frame_checks/test.sh
```

The full signed replay needs the release archive and the matching source
verifier. To repeat the CRC caller alone, use the completed frame proof
directory containing `inputs`, `success` and `native`. Supply fresh output
directories.

```sh
release=formal/native/release
bash "$release/frame_contracts.sh" "$archive" "$work/frames" --kamotsu "$kamotsu" --package "$package"
frame="$work/frames/$(jq -er .proof_directory "$work/frames/frame-contracts.json")"
bash "$release/header_writer.sh" "$frame" "$frame/writers" "$work/word"
sh "$release/frame_success_crc.sh" "$frame" "$frame/native/crc-copy" "$work/writer-crc"
sh "$release/frame_open_source.sh" "$frame" "$work/reader"
```
