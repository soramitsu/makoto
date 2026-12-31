# Unit return proofs

Run `formal/native/unit_proofs/test.sh` to exercise the two encodings,
Core shape checks and frame prerequisites with Kamotsu and jq. The
[native suite](../checked_workers/replay.sh) supplies the retained function table,
the checked Core fields and the original image bytes after source replay.

* `adapter` checks that the exported address matches the symbol and the
  Core entry is a single, effect-free Unit return. Lean interprets the
  two actual instructions using [EntryAdapter](../EntryAdapter.lean).
* `leaves` selects no-argument total Unit entries without requirements or
  effects and emits one checked MOVZ and RET theorem per qualifying leaf.
  The source certificate and empty capability closure are prerequisites.
* `frame` checks all seven earlier proof names before the host invokes
  the closed frame fixtures, literal operations and private cache proof.

The first two modes return a JSON report followed by Lean source. The
host only publishes the report after Lean and leanchecker accept it.
