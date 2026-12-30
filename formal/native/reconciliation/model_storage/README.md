# Static register storage

Run `sh formal/native/reconciliation/model_storage/test.sh` from the
repository root with a Kamotsu built from this checkout. Pass an existing
checker executable as the first argument to reuse it.

[The launcher](../vector_storage.sh) takes a generated model or its
compressed snapshot, a support report, the model object and one or
both pinned Darwin ARM64 links. It uses [heap_sources](../heap_sources/src/registers.mkt)
to reconstruct C layouts from the uncompressed source. The
[object reader](src/mapped.mkt) matches all 1,391 C declarations to
common symbols. It checks the function tiling from unwind records,
resolves indirect symbols and permits folding only for equal ranges.
The [relocation reader](src/scan.mkt) checks every linked instruction,
including unrelocated words and all the original callers of folded code.
It sends targets in batches of 32,768 records. Set `MODEL_STORAGE` and
`HEAP_SOURCES` to reuse existing executables.

The individual checks accept little-endian records.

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
`sh formal/native/reconciliation/vector_storage.sh --controls`
for the four file-pin controls. The [linked checks](../grouped-arm64.md#register-storage-and-the-linked-model)
require the retained object, link and support report. They mutate private
copies after checking the input digests. The scope is static storage and
direct references, excluding dynamic pointees and execution semantics.
