# Ukehi — implementation notes

Ukehi follows `kotowari/04-verification.md` and `kotowari/A1-logic-encoding.md` as revised
through review round 5 (`docs/design/2026-12-01-round5-closure.md`, with the lead's
decisions). Where a rule left a choice, the reading below was chosen; per the TCB rule, the
choice that emits **more obligations and weaker hypotheses** was taken whenever the two
differ. Each entry says what was chosen and why. Entries marked *(confirmed)* were later
fixed by the spec text in the same sense.

## Spec questions

1. **Order of the outcome binders of a contract's declaration goals.** A1 §8.2 names them
   (entry values version 0, `r0`, final referents version 1) but does not order `r0` against
   the version-1 referents. Chosen: parameters' version 0 in parameter order, then `r0`, then
   each `RefMut` parameter's version 1 in parameter order (mirroring `cr<s>` before
   `cw<s>_<j>` at calls). Facts: parameters' `wf`, all `requires`, `wf(r0)`, the referents'
   `wf`, then `ensures[0..j]`.
2. **Shape preservation in `ensures` definedness** — *decided by the lead; 04 §2.9 now
   says so.* The definedness goals of `ensures` clauses assume, for each `&mut` parameter of
   slice type in formal order and immediately after the outcome's `wf` facts,
   `Makoto.Seq.len <final> = Makoto.Seq.len <entry>`. Nothing is added for an array referent
   (its length is in its `wf`). Inside a body no such hypothesis is needed: stores are
   `Makoto.Seq.update`, which preserves length, and call summaries carry the equation. At a
   loop cut, likewise decided by the lead (04 §2.6 step 2): after the `wf` of the fresh
   versions and before the invariants, each fresh version of a slice-typed local gets
   `Makoto.Seq.len <fresh> = Makoto.Seq.len <version at loop entry>`, in increasing
   `LocalId`; array-typed locals get nothing.
3. **Measure definedness at a self-recursive call** — *confirmed by the lead as normative.*
   The measure's `spec_wf` goals at the callee snapshot are emitted after the preconditions
   and before `termination`, with their own ordinals, for functions and lemmas.
4. **Hypotheses of precondition, measure and descent goals at a call** are the facts before
   the call only (04 §2.4 "from the facts before the call only"); earlier `requires` of the
   callee instantiated at the snapshot are *not* hypotheses of later ones (weaker; anything
   provable with them is provable without, since the path facts imply them).
5. **Ghost arguments.** Their definedness goals are raised at the call; the "established
   `wf` at the formal's type" is not added as a path fact (weaker; it is not needed by any
   later claim, which only instantiates the callee's clauses).
6. **Allocation order at a call.** `cr<s>`, then `cw<s>_<j>`, then the new versions of the
   destination and of the written roots *together* in increasing `LocalId` (A1 §8.2:
   versions needed at one point are allocated in increasing `LocalId`). Facts are in the
   order of A1 §8.5 (written roots in formal-position order, then the destination).
7. **Facts local to a definedness traversal.** After a `Coerce` node's refinement goals the
   destination's nontrivial `wf` is a fact; after a spec-function call's `requires` goals,
   the result's nontrivial `wf` (on its data rendering for a Boolean carrier) is a fact
   (04 §2.2). Such facts stay available to later goals of the same traversal but are
   discarded with the guard scope (branch condition, short-circuit left operand, match arm,
   quantifier) they were established in, and at the end of the traversal — a fact never
   outlives the condition it was established under.
8. **Spec-call `requires` goals** are one `spec_wf` goal per clause in clause order, whatever
   the clause's origin (*confirmed*, 04 §1.3); an earlier clause is not a hypothesis of a
   later one (weaker).
9. **Loop entry (04 §2.6 step 1).** An invariant made "available to the checks of the
   remaining clauses" is available only within step 1; it is not carried into the
   arbitrary pre-head state (it speaks of pre-loop versions; weaker).
10. **"Identical" expanded refinement clauses at a `Return`** (raised once, 04 §2.5) are
    recognized by structural equality of the `Spec` with spans ignored, among clauses of
    origin `Refinement` only.
11. **Atomicity of projections.** A1 §8.1 counts "an identifier or qualified name" as
    atomic; a projection chain from a variable (`x0_p.f_a.f_b`) is printed and treated as
    such a dotted name, while `(e).f` of any other term is not atomic.
12. **List-literal elements, structure-literal field values and the value of `{ e with f :=
    v }`** are printed as such (they are not in A1 §8.1's list of operands printed atomic);
    the source `e` of a structure update is printed atomic.
13. **Domain guard `D` of a recursive spec function.** The parameters' `wf` components that
    are syntactically `True` are dropped (A1 §5 erasure), the `requires` clauses are kept
    verbatim, and the list is one right-associated conjunction (`True` if empty, giving
    `if g0 : True then … else …`). `D`, the refinement predicates inside any inline `wf`,
    and the `termination_by` measure are rendered with the non-recursive rules: they are not
    part of the body, contain no self-call, and consume no `c<n>`/`m<N>` numbers.
14. **Native `match` in a recursive definition.** An `Option`/enum match is a Lean `match`
    on the `let`-bound scrutinee; Lean's well-founded recursion may not see the arm's tag
    as a hypothesis of a self-call in the arm. That can only make admission reject a
    definition whose source descent holds (never accept a bad one); the `#d.termination`
    goals carry the arm facts regardless.
15. **`result` replaced by a Boolean literal.** At `return false` the claim `result ==> …`
    renders as `(false = true) → …`: `result` is a stored value, replaced by the returned
    operand's data term (A1 §4, §6.2 `Result`).
16. **Ledger identities and order.** An axiom's ledger id is its item name `<module>::<name>`;
    an `assume`'s is its statement identity `<module>::<item>#s<site>`. The ledger lists the
    lemma table (each axiom, then the `assume`s of each lemma body in site order) and then
    the function table (`assume`s in site order). `statement` is a source-level rendering
    (`makoto_validate::pretty`). `depends_on` is in ledger order.
17. **Which items are conditional.** Functions and lemmas, transitively through `Call`s and
    `LemmaCall`s (axiom calls are direct entries). Examples, spec functions, refinement
    types and an axiom's own contract goals depend on nothing (an example checks the
    callee's contract, not its body).
18. **Modified set of a loop** also includes ghost-`let` destinations anywhere in the head or
    body, including inside `assert … by` steps (conservative: fewer facts survive).
19. **Hints** attach to the `assert` obligation of an `Assert` only, not to the `spec_wf`
    goals of its proposition.
20. **An empty structure literal** is printed `({} : T)`, and a struct with no fields is
    declared `structure m_<m>.T_<S> where` followed directly by `deriving DecidableEq`.
21. **The AI-protocol request and the proof report** have no normative schema yet; their
    shapes are documented in `src/report.rs` (`makoto.ai_request.v0`,
    `makoto.proof_report.v0`) and are provisional.
22. **Constants** raise nothing and get no definition (round 5, lead's decision);
    `Program.consts` is ignored.

## Requests

1. *Resolved:* a lowered comparison chain's conjunction is right-nested in textual order
   (ch. 03). `makoto-validate::build::Locals::chain` still builds it left-nested for three
   or more operands; its owner has been told. Ukehi renders the Core tree faithfully, and
   its own hand-built chain (`tests/common/mod.rs::search_sorted`) is right-nested and
   matches A1 §7 byte for byte.
2. *Resolved:* spec question 2 (decided as above).
3. *Resolved:* spec question 3 (confirmed).

## Integration notes

- `enumerate` runs `makoto_validate::validate_partial` first and returns its diagnostics
  unchanged on failure; everything after assumes valid Core and reports any remaining
  inconsistency as `U0002` (an internal error), never a panic.
- `PRELUDE_LEAN` embeds `formal/lean/Makoto/Prelude.lean` at compile time (`include_str!`);
  a prelude change changes every goal digest, and the golden goal lists must be written anew.
  `sh toolchain/obligations/check.sh target/toolchain/makoto-seed programs goldens` compares the lists in
  `toolchain/obligations/golden` with the generator in Makoto. The termination-support module is
  *not* embedded: the driver passes its digest (`support_digest`) and the kernel component
  to `base_digest`.
- The generated modules must be elaborated with exactly `LEAN_OPTIONS`
  (`-DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096`); any
  diagnostic is a rejection.

<!-- BEGIN milestone 8 A -->
## Comparing two typed interfaces

`compat::build` takes both validated programs, their module owners and the changed semantic
entries selected by the front end. The returned program contains disjoint definitions for
both sides. A synthetic unit entry supplies the binary entry required by full Core validation.
Contracts and observations generate goals directly against the merged definition tables.
Construct both the native unfolding table and the emitted goal list from this same program.

Entries and goals have the same order. Parameter indices are zero-based. The outcome tuple
starts with the result (including unit) and continues with the final mutable referents in
parameter order. OLD entry values also supply the environment for the entire operand of
`old`. OLD example tuple expressions retain their original definitions. The polarity tests
the NEW conjunction after its arguments, outcome shape and requirements have been checked.
An OLD negative sealed example whose stated outcome falls outside NEW's narrowed
result type is reported as invalidated. The language requires that outcome to be
well-formed before applying the example's polarity.
An error in carrying an entry across worlds is recorded in `Context::unknown`.

Use `compat::provenance` for ordinary qualification. Specification definitions and their
well-formedness belong to declaration checking. The function and lemma body, their exits
and examples have distinct provenance. For semantic red the driver qualifies all of OLD,
the specification-level part of NEW, and the closed witness. Only rules accepted by
`Rule::is_public_preservation` admit a refutation. `Rule::is_narrowing` identifies
ensures-equivalence rows. They supply the informational narrowed list and never decide
the verdict.

An executable function's result type is invariant (D-113). A client can reassign an
inferred result inside a loop and then use its refinement at the loop cut. Widening
that refinement can invalidate the proof even when every OLD member remains assignable
in NEW. The one-way assignment rule misses this case. `TypeCorrespondence` compares
full OLD and NEW membership in both directions, including hidden struct fields.
Specification results have immutable ghost bindings.

If two source slots differ only in refinements over the same recursively computed
base, the front end reports `unknown` (D-114). A client may prove the coercion.
For constants, the front end first applies the erasure used at a constant use,
including array and option elements (D-115). Erased private leaves alone produce
no membership goal. Struct and enum types of constants retain their invariant
comparison.

Pass a full comparison obligation id and the decoded JSON array elements to
`compat::refutation`. Nominal values use the original `owner/module::name` tag. Replay
the single closed goal against the definitions in the returned context. A tuple satisfying
its antecedents and disproving its conclusion provides evidence only after successful
independent native replay. Bounded computation, native-proof limits, unsupported nominal
sequence transport, and unavailable recursive unfolding can leave the comparison open.
`Context::qualified_type` returns the tag for a nominal type id in the merged program.
<!-- END milestone 8 A -->
