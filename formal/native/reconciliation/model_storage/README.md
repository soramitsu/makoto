# Static register storage

Run `sh formal/native/reconciliation/model_storage/test.sh` from the
repository root with a Kamotsu built from this checkout. Pass an existing
checker executable as the first argument to reuse it.

[vector_storage.py](../vector_storage.py) reads pinned generated C and
Darwin ARM64 Mach-O files. It maps object symbols to linked bodies, checks
the relocation inventory, and supplies observations to this checker.
The checker receives little-endian records.

* `layout` folds field sizes and alignments into an unpacked C record.
* `ranges` checks address order, alignment, overlap and containment of
  named common symbols, including any extra linked names.
* `targets` checks batches of branch and page-relative addresses against
  linked targets. Each row contains a kind, PC and target as 64-bit words,
  then the original and linked pairs of 32-bit instruction words. Kind 0
  is BL, 1 is ADRP/ADD and 2 is ADRP/LDR. The single-row `target` command
  returns the computed address for fixture comparisons.
* `graph` unpacks the C calls and register readers and checks the compiled
  observations against both support sets. Duplicate references count once.

The standalone cases use synthetic data. Run
`python3.12 -OB formal/native/reconciliation/vector_storage.py --controls`
for the four file-pin controls. The [linked checks](../grouped-arm64.md#register-storage-and-the-linked-model)
require the retained object, link and support report. They mutate private
copies after checking the input digests. The scope is static storage and
direct references, excluding dynamic pointees and execution semantics.
