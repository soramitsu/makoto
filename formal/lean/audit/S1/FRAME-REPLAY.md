# Interpreter checks for the embedded arithmetic kernel

[frame_replay.sh](frame_replay.sh) runs five Makoto source readers, builds
the 43 Lean modules reachable from `RuntimeRefinement` and checks each
module again with `leanchecker`. The [Makoto replay package](frame_replay/src)
collects the reviewed sources, orders their imports and validates both
fresh and archived evidence. The source projections leave the generated
Lean definitions and audited kernel digest unchanged.

## Interpreter checks

* [runtime_rvalues](../NativeProof/runtime_rvalues.sh) follows the
  lifetime-bearing slot type. Borrowed values are read through an
  immutable reference and are cloned before mutation.
* [runtime_frames](../NativeProof/runtime_frames.sh) checks that
  taking a borrowed slot clears the old slot and clones its value,
  while a shared snapshot detaches on write. It checks the split
  between root lookup and projection, shared argument binding,
  writeback, the call path and the continuation stack.
* [runtime_entry](../NativeProof/runtime_entry.sh) checks the
  complete validation work list and the shape and type-stripping
  functions. It checks how explicit depth limits reach the machine.
* [runtime_refinement](../NativeProof/runtime_refinement.sh) checks
  initial depth settings, explicit overrides and cache invalidation.
* The [arithmetic reader](../NativeProof/runtime_arithmetic.sh) compares
  symbolic word operations with the independent Rust harness. It checks
  the optional comparison observer and its disabled initial state.

A recursive child call can now reuse a frame for certain borrowed
structs. The frame audit checks the eligibility guard, the initially
empty fold stack, the depth calculation, the fresh eligibility cache
and the dispatch that can create or resume suspended folds.
[CoreDecode.type](../NativeProof/CoreDecode.lean) permits only scalars,
word arrays and word slices as locals of the four decoded functions.
The first-local struct test therefore rules out the fold path for
this fragment. This reasoning specializes the audit to the kernel.
It does not verify the compact recursive implementation on trees.

## Measured checks

* All 43 modules imported by or including
  [RuntimeRefinement](../NativeProof/RuntimeRefinement.lean) compile
  with warnings as errors and pass `leanchecker`.
* The frame reader rejects 17 frame changes and four fold changes.
  The slot reader refuses nine slot changes and a changed carrier.
  Entry checks reject 19 changes. Bounds, shifts and the step gate
  also produce deliberately different models.
* The current refinement reader refuses 31 source changes. An extra
  early rejection gives the same acceptance rule. Each of five changed
  outcome conversions builds its source module and then fails in
  the downstream `RuntimeRefinement` proof.

The theorem still assumes `RuntimeRefinement.Refines` about actual
Rust calls. Source matching, the fragment argument above and
mutation checks provide evidence about that boundary. They cannot
establish the assumption or a general interpreter simulation.

## Reproduction

For a fresh run use Kamotsu built from this checkout, Rust with the
2024 edition, Lean 4.30.0 and `leanchecker`. Run from the repository
root using a new working directory.

```sh
work=$(mktemp -d)
bash formal/lean/audit/S1/frame_replay.sh --work "$work/replay" --jobs 2
bash formal/lean/audit/S1/frame_replay.sh --archive "$work/replay"
```

The driver snapshots the 168 reviewed source files and its launcher,
then compares them again after execution. These include the Rust files
in Core and the interpreter, the kernel entry point, the 43 proof modules,
the reader packages and their fixtures. The report binds the five reader
logs, proof records and mutation transcript. Each changed proof gets a
fresh temporary directory. The current report SHA-256 is in
[current.sha256](frame_replay/current.sha256).

To verify the original published recording, use the same archive mode.

```sh
bash formal/lean/audit/S1/frame_replay.sh \
  --archive target/services-02/qualification-semantics-20261222/frames
```

The original digest is
`ec933f3323306b8f5da0094b3832aec4dbf6976c78e2a4ab39455b15cd44da99`.
It identifies 80 historical inputs, the normalized driver and four
helper definitions, 25 extraction refusals and five changed proofs.
The historical path reads source bytes from local Git revision
`75826d8bebaf4d58fb26e4975809433e58be82864cdcf63fac33b1cf3953cb5f`.
No archived program runs. Both archive paths check the recorded
hashes, statuses and mutation counts without running Rust or Lean.
Set `FRAME_REPLAY` to a previously checked executable to skip the
local Makoto build as well.
