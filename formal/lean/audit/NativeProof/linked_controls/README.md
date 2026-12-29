# Linked store qualification

From `formal/lean`, use Kamotsu from this checkout and an unused
destination for the full history.

```sh
a=audit/NativeProof
bash "$a/kvstore_controls.sh"
bash "$a/kvstore_controls.sh" --sanitize
lake env bash "$a/kvstore_controls.sh" --release --lean --export-history history
```

The [observer](../linked_text/observe.sh) regenerates checked Core,
the linked goal inventory and the raw declarations. The
[mutation reader](src/main.mkt) edits temporary copies, checking the
original spelling or obligation identity at each site first. The
[driver](check.sh) requires the intended rejection and reproduces the
original theorem types after restoring each input. The controls cover
16 store, 8 String and 18 collection changes, an omitted obligation
sharing a digest with another ID and overlapping selections.

The full driver also compares storage and cleanup traces, runs the C
harness and submits the checked source and observation modules to Lean
and leanchecker. `--release` builds optimized Rust observers.
`--sanitize` selects ASan and UBSan for the C checks. Only a completed
`--lean` run can export the history. The independent
[direct C check](../direct_controls/README.md) rebuilds the source
dependencies in a separate working directory.
