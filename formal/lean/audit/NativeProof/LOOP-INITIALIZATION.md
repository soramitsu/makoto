# Initialization at a loop cut

[The production cut](../../../../toolchain/obligations/ob_exec.mkt),
`while_loop`, calls `pre_head` of
[the initialization analysis](../../../../toolchain/obligations/ob_init.mkt)
before allocating fresh versions of modified locals. A local must have a
current version and pass `ob_init::keeps` to receive a fresh one. A
modified local that fails this test loses its version. Root liveness and
the holes within a partially consumed root are separate properties.

## Proof and assumptions

[LoopInitialization](LoopInitialization.lean) models a single location
in the map. Absence preserves the incoming bit. A stored false kills
it. A stored true initializes it. Composition uses the last explicit
write. Intersection keeps a true entry only when both sides generate
it and kills a location killed by either side. The proof establishes
these equations by cases on all three possible transfers. It then
intersects arbitrary lists of back edges with the identity at entry.

`allBackEdges` proves that a slot survives the pre-head mask exactly
when all summarized back edges preserve an initialized input.
`initialized` lifts the one-iteration coverage premise to every state
reachable by any number of complete modeled iterations. `cutWithMask`
then supplies the initialization condition to the existing
[cut simulation](LoopCut.lean). The witness valuation can vary by
iteration. The construction does not check the truth of the stated
invariant.

The proof still requires a summary covering each completed iteration
in the local-slot relation, the source-to-slot translation, coverage
of the modified set, a valid loop condition and a scoped initial
simulation. It does not prove the entire traversal correct.
The earlier relation covers the rules-1 fragment. The analysis
also accounts for nested jumps. The claim for a list of masks does
not establish that every target depth in a given raw program was
translated to the correct edge.

## Source review

The [inventory](lowering/loop_cut.json) reads the toolchain only. It
checks 98 items from 16 modules of the obligation generator, the front
end, the validator and the interpreter, and the complete modules
`ob_init.mkt` and `int_body.mkt`. This covers the construction of the
mask, its meet, nested edge propagation, the definite hole and
convergence tests of the validator, slot lifetimes, projected shared
arguments, borrowed-value handling and the fold test of `int_body.mkt`.
Field drops are outside the rules-1 gate. A borrowed snapshot observes
the same value when moved or materialized.

The toolchain takes the same decisions as the Rust text that this
inventory read before. Four places are built differently:

- The front end validates Core again in `fr_program::whole`.
- The walks of the generator have a nesting limit. A loop that nests
  deeper makes the generator fail.
- A direct fold runs like any other call. Its eligibility only lifts the
  default limit on the call depth.
- A mutable loan empties its slot during the call. The value is written
  back before the result reaches its destination.

The 41 Lean flags are the same as before. Each recognized mutation must
generate a model that elaborates but fails the proof in `LoopCut.lean`.
Another 22 changes must fail the source comparison. These edits are
applied to selected source text. The check does not compile the edited
modules. The [initialization check](loop_initialization.sh) builds and
runs five changed copies of `ob_init.mkt`.

## Reproduce

Use a Kamotsu and a seed compiler built from this checkout, Lean 4.30.0,
`leanchecker` and Lake. Set `kamotsu` to the path of the package compiler
and `MAKOTO_SEED` to the seed.

```sh
d=formal/lean/audit/NativeProof
bash "$d/loop_cut.sh" --mutations
bash "$d/loop_initialization.sh" --out "$(mktemp -d)/masks"
bash "$d/loop_cut_cases.sh" --kamotsu "$kamotsu"
```

The mask check compiles a copy of
[ob_init.mkt](../../../../toolchain/obligations/ob_init.mkt) with
[an observer](production/initialization.mkt.in) of its masks. It compares
both locals across all 81 pairs of two-local maps to a Lean program and an
independent truth table. Each of the 162 rows also checks that recording
another continue depth does not affect the selected summary. Five
[changed copies](loop_audit/changes.tsv) of the module must give other
rows. The script rechecks all three Lean modules with the kernel and
audits the new proofs' dependencies.

The compiler test accepted a release with unchanged locals and
verified the executable independently. Seven false variants left
the required assertion open.

```sh
p=target/services-02/qualification-semantics-20261222
bash formal/lean/audit/NativeProof/loop_initialization.sh --archive "$p/loop/masks"
```

The [Makoto reader](loop_audit/src/init.mkt) generates an independent
truth table. The Lean probe is checked in separately. A recording holds
four files: the module with its observer, the 162 rows, the
Lean probe and the audited dependencies. The archive check compares them
with a new recording and validates the
[current seal](loop_audit/current.sha256).

The current seal is from 2027-01-01. It covers these files:

- the four files of the recording, and through them
  `toolchain/obligations/ob_init.mkt` with its observer
- `LoopInitialization.lean`, `LoopCut.lean` and `LoopCutSource.lean`
- `loop_cut.sh`, `lowering.sh` and `lowering/loop_cut.json`
- `main.mkt`, `items.mkt` and `projection.mkt` in `lowering/src`
- `loop_audit/changes.tsv` and `loop_audit/src/init.mkt`

It does not cover `runner/listing.sh` and `runner/build.sh`, which
`lowering.sh` calls for the loop cut. The seal before it, `6a97d890...`,
was from revision 4c20e5d12 and covered the Rust masks, their probe and
the readers of that revision.

The command above names a recording of revision 48cecfbf or older. Its
probe observed the Rust generator, so the archive check validates only the
original seal
`0f1e640b9717e73d980d67b996c6eb2a8b30f9a12c66165778ce3c66de8eb342`
and executes nothing. The seal also binds the old reader source and Lean
files. The driver reads those bytes from local Git revision
`dd9e59ed110400b330c935c16e287d1cfd8b60ffb71cf1cd9c77e0a72ba24156`.
This check was not run for the current seal, because the recording at the
path above was not available.
