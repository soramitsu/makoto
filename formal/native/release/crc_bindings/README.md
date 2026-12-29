# Linked checksum projections

The Makoto generator reads the linked little-endian instructions and the independent symbolic traces.

* `prefix` emits the CRC16 path model, progress proof and nonterminating backedge control. The model checks its projection against the independent Lean decoder.
* `span` and `linked-span` check the signed Core checksum clause and the CRC64 helper identity before generating the wrapper theorem.
* `lanes` maps the machine checker's block extents and register schedules to equivalences for the physical CRC64 lanes and final reductions.
* `columns` checks that each pair of read and copy traces gives identical affine bits, rejects unexpected free inputs and transposes each output register into a table of byte coefficients.
* `memory` reconstructs the source reads and destination writes, emits the observed scalar register forms and generates four changed-store checks.

Run the standalone archive regression with `./crc_bindings/test.sh "$image" "$core"` from `formal/native/release`. It compares the first three generated sources and runs eleven negative controls on the pinned ARM64 fixture. The release verifier also compiles the proofs and invokes the independent Lean object checker.

```sh
./crc16_progress.sh --image "$image" --core "$core" --out "$out"
./crc16_progress.sh --image "$image" --core "$core" --out "$recheck" --replay "$out/progress.json"
```

The [CRC16 driver](../crc16_progress.sh) feeds the same Core selection
to the affine interpreter and `prefix-linked`. After Lean and
`leanchecker` accept the theorem, `prefix-report` checks its source and
binds it to the image and the historical sorted, spaced Core encoding.
Replay requires both the original report and the matching Lean source.
The portable `memory.sh` test also checks this encoding and rejects eight
changes to instruction words, counts, addresses and prior evidence.
It also compares the two CRC64 span inputs and rejects seven changes
to the linked helper receipt and selected Core declaration. Run the
[linked wrapper check](../crc_loans/README.md) with a matching image,
Core file and verified helper receipt.

## CRC64 copy and returned checksum

From the repository root, run the self-contained fixture or replay a linked
image with the corresponding directory of compiled stack-slot proofs.

```sh
sh formal/native/release/crc_bindings/memory.sh
sh formal/native/release/crc64_memory.sh "$image" "$direct" "$work/crc64"
```

The [memory pass](src/memory.mkt) recovers the vector control flow from
the little-endian words. It tracks how many bytes have been processed
ahead of each physical cursor. Every predecessor must agree on the
count and both cursors must reach the end of the processed interval.
The [scalar pass](src/scalar.mkt) checks all 96 write paths and the
dimensions of the 48 register maps supplied by the independent symbolic
[observer](../../crc64_machine/src/edges.mkt). Lean checks the coefficients against its byte update and
proves the copied bytes and returned checksum for normally returning
executions with stable input, disjoint buffers and the stated stack bounds.

The fixture pairs the [original code](../link_marks/crc.hex) with
[observed paths and registers](memory.json). It compares five generated
Lean files and four changed-store sites and rejects fourteen changes to
the linked code, control flow, layout, store paths and register columns.
Eight more changes exercise the independent symbol and store inventory,
the assembled register tables and the source digests. The separate
column check covers all 48 register maps and eleven invalid inputs.
The [receipt checker](src/receipts.mkt) derives the two instruction
projections from the [machine layout](copy-layout.json). It checks that
the vector and scalar store lists partition the independent inventory
and binds the copy and machine reports to the same image and helper.
The fixture uses small files to test the receipt format and seventeen
changes to coverage, evidence and image identity. The full replay runs
Lean and `leanchecker`, then rereads the ten memory modules and their
compiled objects together with the linked machine object. Pass
`--copy-only` before the image argument to stop after checking the three
footprint modules. The pinned library covers 38 vector and 14 scalar stores.
