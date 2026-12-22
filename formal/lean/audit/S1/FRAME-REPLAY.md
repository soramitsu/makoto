# Interpreter checks for the embedded arithmetic kernel

[frame_replay.py](frame_replay.py) rechecks five source extractors
against the current interpreter. The projected word arithmetic,
bit operations, slots, entry checks and final outcome still yield
the existing generated Lean modules. No kernel digest or generated
Lean source changed.

## What changed in the checks

* [runtime_rvalues](../NativeProof/runtime_rvalues.py) follows the
  lifetime-bearing slot type. Borrowed values are read through an
  immutable reference and are cloned before mutation.
* [runtime_frames](../NativeProof/runtime_frames.py) checks that
  taking a borrowed slot clears the old slot and clones its value,
  while a shared snapshot detaches on write. It checks the split
  between root lookup and projection, shared argument binding,
  writeback, the call path and the continuation stack.
* [runtime_entry](../NativeProof/runtime_entry.py) checks the
  complete validation work list and the shape and type-stripping
  functions. It checks how explicit depth limits reach the machine.
* [runtime_refinement](../NativeProof/runtime_refinement.py) checks
  initial depth settings, explicit overrides and cache invalidation.
  The [arithmetic extractor](../NativeProof/runtime_arithmetic.py)
  is unchanged.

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
* Frame checks reject 13 scheduling, projection and frame changes,
  two slot-take changes and four fold changes. Five additional slot
  changes and eleven entry controls are rejected. The arithmetic,
  bounds, shift and tick controls still exercise the changed models.
* The refinement extractor rejects 25 source changes. An extra
  early rejection gives the same acceptance rule. Five changed
  outcome conversions build their source module and then fail
  the downstream `RuntimeRefinement` proof at the expected stage.

The theorem still assumes `RuntimeRefinement.Refines` about actual
Rust calls. Source matching, the fragment argument above and
mutation checks provide evidence about that boundary. They cannot
establish the assumption or a general interpreter simulation.

## Reproduction

From the repository root, compare the current sources and the
per-module proof records, extractor logs and mutation transcript
without launching Rust or Lean.

```sh
python3.12 -OBS formal/lean/audit/S1/frame_replay.py \
  --archive target/services-02/qualification-semantics-20261222/frames
```

For independent regeneration, place Rust with the 2024 edition,
Lean 4.30.0, `leanchecker` and Lake on the tool path. Use a new
working directory. The driver copies every reviewed input, checks
it again afterward and builds all dependencies locally. Each
proof mutation uses a fresh temporary directory.

```sh
work=$(mktemp -d)
python3.12 -OBS formal/lean/audit/S1/frame_replay.py \
  --work "$work/replay" --jobs 2
```

The archive consists of `report.json` and `logs/`. The report binds
the source bytes, including all interpreter and Core Rust source,
the host kernel entry and the 43 proof modules. It also binds
the review scripts and proof records. The portable check hashes
these files and validates the recorded statuses. A fresh run
executes the extractors and proof checks.
