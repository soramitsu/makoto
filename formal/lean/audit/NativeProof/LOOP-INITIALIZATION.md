# Initialization at a loop cut

[The production cut](../../../../crates/ukehi/src/symex.rs) calls
[the initialization analysis](../../../../crates/ukehi/src/symex/initialization.rs)
before allocating fresh versions of modified locals. A local must have a
current version and pass `cut_mask.keeps` to receive a fresh one. A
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
simulation. It does not prove the entire Rust traversal correct.
The earlier relation covers the rules-1 fragment. The Rust analysis
also accounts for nested jumps. The claim for a list of masks does
not establish that every target depth in a given raw program was
translated to the correct edge.

## Source review

An earlier [source reader](loop_cut.sh) expected `init_after`. Its
original digest is reproducible from the parent of `287f4b55`. The
review compared the selected functions at that revision to this
checkout. It found the new pre-head call, the validator's definite
hole and convergence tests, slot lifetimes, projected shared arguments,
a separate projection walker, compact fold continuations and the
field-drop repair. The reader now resolves the methods on `Slot`
inside their implementation, includes `project`, and covers the entire
mask and fold modules in addition to the selected Rust items. This
also guards the call to the mask constructor, its meet, nested edge
propagation and borrowed-value handling. The fold eligibility check
excludes loop bodies and mutable loans. Field drops are outside the
rules-1 gate. A borrowed snapshot observes the same value when moved
or materialized.

The current [inventory](lowering/loop_cut.json) checks 74 Rust items and
two complete modules. Relative to the 73 selected items at `8ff9569e`,
the change in the selected text is equality observation in
`Machine::rvalue`. The interpreter evaluates the left and right operands
in order, passes their shared references to `observe_equality` and then
tests equality. The observer has no frame argument. It records at most
32 comparisons of same-typed narrow integers when explicitly enabled.
The inventory includes that method as the 74th item. Its recording bound
is one of the 21 changes that must fail the source comparison.

The 41 Lean flags are unchanged. Each recognized mutation must generate a
model that elaborates but fails the proof in `LoopCut.lean`. These edits
are applied to selected source text. The check does not compile the
edited Rust.

## Reproduce

Use a Kamotsu built from this checkout, Lean 4.30.0, `leanchecker`, Lake
and Rust. Set `kamotsu` to the path of the release compiler.

```sh
d=formal/lean/audit/NativeProof
bash "$d/loop_cut.sh" --mutations
bash "$d/loop_initialization.sh" --out "$(mktemp -d)/masks"
bash "$d/loop_cut_cases.sh" --kamotsu "$kamotsu"
cargo test --locked --offline -p ukehi
```

The mask check builds a disposable Rust module from the actual
`Mask`, `Jump` and `record` definitions using `u32` for local indices.
It compares both locals across all 81 pairs of two-local maps to a
Lean program and an independent truth table. Each of the 162 rows
also checks that recording another continue depth does not affect
the selected summary. The script rechecks all three Lean modules
with the kernel and audits the new proofs' dependencies.

The compiler test accepted a release with unchanged locals and
verified the executable independently. Seven false variants left
the required assertion open. All 228 Ukehi tests passed.

```sh
p=target/services-02/qualification-semantics-20261222
bash formal/lean/audit/NativeProof/loop_initialization.sh --archive "$p/loop/masks"
```

The [Makoto reader](loop_audit/src/init.mkt) generates the Rust probe
and an independent truth table. The Lean probe is checked in separately.
The four recorded files reproduce the published mask recording byte for
byte. The archive check validates the [current seal](loop_audit/current.sha256)
and the original seal
`0f1e640b9717e73d980d67b996c6eb2a8b30f9a12c66165778ce3c66de8eb342`.
The original seal also binds the old reader source and Lean files. The
driver reads those bytes from local Git revision
`dd9e59ed110400b330c935c16e287d1cfd8b60ffb71cf1cd9c77e0a72ba24156`
without executing the historical reader.
