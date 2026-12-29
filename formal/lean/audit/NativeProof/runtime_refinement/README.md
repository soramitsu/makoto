# Runtime refinement reader

From the repository root run

```sh
bash formal/lean/audit/NativeProof/runtime_refinement.sh
cd formal/lean
lake env bash audit/NativeProof/runtime_refinement.sh --mutations
```

The second command needs the imported Lean modules. For an isolated
build and `leanchecker` replay, follow the [frame replay](../../S1/FRAME-REPLAY.md).
Use Kamotsu from this checkout. Set `RUNTIME_REFINEMENT` to reuse an
already checked executable. Pass `--write` to replace
`RuntimeRefinementSource.lean` after reviewing a source change.

The reader scans Rust tokens in every Core and interpreter source file.
It matches the reviewed entry and ghost bodies shared with
[the frame checks](../runtime_frames/README.md), plus the cache, test
reduction and thread wrapper in `guards.rs.in`. It translates the final
match in `kernel::check` to Lean after checking the invocation and the
early return forms.

Mutation mode rechecks each changed file. Every one of the 31 refusal
cases must fail extraction. One extra early rejection must yield identical
Lean bytes. Each of the five changed outcome conversions must produce
a distinct module that elaborates before its consumer fails. The source
checks and proof mutations leave the relation
[`RuntimeRefinement.Refines`](../RuntimeRefinement.lean) as a separate
assumption about real interpreter calls.
