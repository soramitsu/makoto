# Transported allocation IDs

[This observer](src/main.mkt) predicts the key reads from the pre-call
buckets, the current query and the owner ledger. It generates the
ordered C initializer and the corresponding substitutions for
[ProvenanceReads](../ProvenanceReads.lean.inc). The
[untagged search observer](../plain_search/README.md) separately
follows the physical operands of the original descriptors.

Run from NativeProof with Kamotsu built from this checkout. Supply
`process.c`, `table_cases.json`, `payload_owners.json` and `arena.json`
in the same history directory.

```sh
bash provenance_tags/test.sh "$history"
python3 -B arena_capture.py --origins --history "$history"
python3 -B arena_capture.py --origins --history "$history" --sanitize
```

Two [declaration edits](types.json) store a 32-bit serial in the upper
half of the length word. The pointer, capacity, offsets and strides
stay fixed. The [allocation hooks](before.json) and [table hooks](table.json)
are applied on opposite sides of the first table definition. All
anchors must be unique within their region. The [harness](driver.json)
and [payload observer](observer.json) check serials transported by
ordinary assignment, copy and move operations.

Both builds exercise system allocation and all 36 slab prefixes.
The [arena replay](../arena_replay/README.md) first checks the original
portable ledger. The tagged execution must give the same address
schedule at every prefix. Each complete run covers 136 key reads,
56 probes, ten appends, seven entries copied on growth, six replacements,
ten removals and six shifted entries. Each of the [seven changes](controls.tsv)
must stop at the expected call, site, owner and reason. These controls
alter IDs without dereferencing an invalid pointer.

Without a history the smoke test checks the two rewritten observers,
the coverage vector and the failure protocol. With a history it also
checks the rewritten translation unit, read plan and generated Lean
source against the reviewed digests. Lean replay runs separately.
