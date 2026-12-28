# Linked checksum projections

The Makoto generator reads the actual little-endian instructions for three Lean projections.

* `prefix` emits the CRC16 path model, progress proof and nonterminating backedge control. The model checks its projection against the independent Lean decoder.
* `span` checks the signed Core checksum clause and the CRC64 helper identity before generating the wrapper theorem.
* `lanes` maps the machine checker's block extents and register schedules to equivalences for the physical CRC64 lanes and final reductions.

Run the standalone archive regression with `./crc_bindings/test.sh "$image" "$core"` from `formal/native/release`. It compares all three generated sources and runs eleven negative controls on the pinned ARM64 fixture. The release verifier also compiles the proofs and invokes the independent Lean object checker.

```sh
./crc16_progress.sh --image "$image" --core "$core" --out "$out"
./crc16_progress.sh --image "$image" --core "$core" --out "$recheck" --replay "$out/progress.json"
```
