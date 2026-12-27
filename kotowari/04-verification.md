# 04 — Verification

## 1. Obligations and goals

An **obligation** is something the program owes a proof of. Ukehi enumerates obligations from
a Core program and gives each exactly one **canonical goal**: a closed proposition in the
logic, fixed by the rules of §2, the encoding of appendix A1 and the Ukehi rule version. A
verifier regenerates every canonical goal from the sources and compares; it never accepts a
goal from a certificate, and an implementation has no latitude to emit a different (even
stronger) goal. A producer is free to *prove* something stronger and derive the canonical
goal from it.

| Field | Meaning |
| --- | --- |
| `id` | `<module>::<item>#s<site>.<class>.<n>` for an obligation raised by the statement at `<site>`; `<module>::<item>#d.<class>.<n>` for one raised by the item's declaration. `n` counts from 1 among the obligations of that class raised by that statement (resp. declaration), in the order its rule lists them. The item component of an example is `@example<k>` (ch. 03 §3.1) |
| `class` | one of the classes below |
| `site`, `span` | the site of the Core statement that raised it (absent for an obligation of a declaration) and the source location |
| `goal` | the canonical goal |
| `goal_digest` | digest of the goal: over the Ukehi rule version, the prelude digest, the definitions digest and the goal's statement — the canonical text of its right-hand-side proposition, without its name or number (appendix A1 §9) |
| `depends_on` | the assumption-ledger entries the obligation is conditional on (§2.12) |
| `status` | `proved`, `assumed` or `open` |

The enumeration is **total and ordered**: Ukehi emits a goal for every obligation, including
trivial ones and ones at sites no execution reaches, and the same Core program always yields
the same list. A verifier compares the whole list, not a count — a count of 1,842 says
nothing about whether obligation 1,843 was dropped. Two obligations with the same proposition
at different sites are two obligations.

### 1.1 Classes

| Class | Raised by | Family |
| --- | --- | --- |
| `bounds` | `BoundsCheck` — the only construct that checks an index; loads and stores through a checked index cannot fault | memory_safety |
| `overflow` | `Add Sub Mul Neg`, the fit of `Shl`, value-preserving `Cast` | arithmetic_safety |
| `div_zero` | `Div`, `Rem` (including signed `MIN / -1`) | arithmetic_safety |
| `shift` | shift amount of `Shl ShlWrap Shr` | arithmetic_safety |
| `unreachable` | `Unreachable` | functional_correctness |
| `precondition` | call of a function, lemma or axiom, per `requires` clause | functional_correctness |
| `postcondition` | each `Return`, per `ensures` clause | functional_correctness |
| `invariant_entry` | loop entry, per invariant | functional_correctness |
| `invariant_preserved` | loop back edge, per invariant | functional_correctness |
| `refinement` | `Coerce` to a refinement or `nat`, in executable and in specification code; the result `wf` of a spec function; aggregate output `wf` at a `Return`; clauses expanded from refinements (ch. 02 §7) | functional_correctness |
| `assert` | `Assert`, `AssertBy`, `AssertForall` | functional_correctness |
| `lemma` | each `ensures` clause of a lemma | functional_correctness |
| `termination` | loop back edges; self-recursive calls of functions and lemmas; every syntactic self-call of a recursive spec function (§2.9) | termination |
| `spec_wf` | well-definedness of specification expressions (ch. 02 §5) | spec_wellformedness |
| `example` | `example` items (ch. 02 §10.2) | specification_evidence |

[0.2] Rules version 2 add `variant`, `disjoint` and `impl_contract` (§9.1).

Ownership, loans, typing, modes, initialization, exhaustiveness, effect confinement and the
acyclicity of the call graph are **static checks**: decided by the front end and Shimenawa,
they produce errors, not obligations, and tools report them separately from goals. Struct and
enum definitions, `use` and `mod` raise no obligations, and neither does a constant: its
initializer is evaluated and checked by the front end at compile time (ch. 02 §7).

### 1.2 Status

- `proved` — Saniwa accepted evidence for the canonical goal (§4), and the obligation is not
  conditional on the assumption ledger (§2.12).
- `assumed` — Saniwa accepted evidence, but the obligation is conditional on the ledger.
- `open` — no accepted evidence, with a reason: `no_evidence` (production failed or was not
  attempted), `rejected` (Saniwa refused the evidence) or `inconclusive` (a resource bound or
  the host ran out — including a producer stopped by the host watchdog of §5, which is never
  reported as `no_evidence`: it says nothing about the goal).

Compiler and verifier acceptance require every obligation of the linked program to be
`proved` and the ledger to be empty. A callee postcondition or lemma can support the
package guarantee only once its own obligations have been discharged. Runtime guards
in the checked back end remain a defense against faults in trusted components.

### 1.3 Emission order

The goal list — and with it the goal numbers of appendix A1 — is ordered as follows. Items
are processed in Core definition order: refinement types, spec functions, lemmas, functions,
examples (constants raise no obligation). Within an item:

1. the obligations of its declaration (§2.9), in the order listed there;
2. the obligations of its body, statement by statement in site order (ch. 03 §3.1). A
   statement emits **all** its obligations at its own site, in the order its rule in §2 lists
   them — a loop's back-edge obligations included — whatever the order in which a symbolic
   execution meets them;
3. for a lemma, its `lemma` obligations, one per `ensures` clause; they are declaration
   obligations.

An obligation's *identity* (§1) does not depend on its position in the list: its ordinal
counts only the obligations of the same class at the same statement or declaration.

The rules say where the well-definedness of each specification expression is owed. Its
`spec_wf` and `refinement` obligations are emitted there in the left-to-right order in which
the judgment of ch. 02 §5 visits its sub-expressions, and before the obligation whose claim
is that expression. An operation's domain obligation is always emitted before any fact about
the operation's value is added.

The number and shape of these subsidiary goals are fixed. Operands are traversed first. A
specification index or `update` emits one `spec_wf` claim, `0 ≤ i ∧ i < len`; a `subrange`
one claim, `0 ≤ a ∧ (a ≤ b ∧ b ≤ len)`; a spec `/` or `%` one claim, `b ≠ 0`; a checked
specification left shift its count claim and then its fit claim; `<<%` and `>>` their count
claim. A checked specification cast to a machine type emits one `spec_wf` claim for
representability at the destination width. Wrapping casts are total. At a spec-function call: for an actual that is already at the formal's complete type
its typed derivation is reused and nothing is emitted; where an explicit coercion introduces
the type, the coercion's `refinement` goals are emitted at that node; then the callee's
instantiated `requires`, one `spec_wf` claim per clause in clause order. Every such goal
closes over the scoped binder context of appendix A1 §2. No implementation-dependent
simplification, deduplication or proof search selects which goals, binders or facts exist.

The context of a subsidiary goal is fixed as well. For the definedness of a specification
`Let`, the initializer is visited first, then the body with the bound identity mapped to the
initializer's data value at that point; no extra goal binder or equality is introduced for
that substitution. For a specification conditional's definedness traversal, and for a ghost
`If`, the condition is rendered in proposition position and `P` or `¬P` is appended; for
specification and ghost matches the tag and payload facts of appendix A1 §8.3 are used, on
the data-rendered scrutinee. For a `Coerce`, the missing predicates are visited base to
outermost: after each claim is emitted it is appended to the local context for the remaining
predicates of that coercion, and the destination-`wf` rule (§2.2) applies after the last
claim.

## 2. Obligation rules

The rules are stated over Core, as a symbolic execution of each item that yields, at every
site, a list of facts and one claim.

### 2.1 Versions, facts and joins

- **Versions.** The state maps each initialized local to its current *version*, a logical
  variable. `Let`, `BoundsCheck`, `Assign`, a call's write-back, a loop cut and a join
  introduce a fresh version of the affected local; an assignment to a projected place makes
  the new version of the root equal to the old one with that component replaced, every
  sibling preserved, rebuilt from the current root down the saved path. A moved local has
  no version until it is assigned as a whole again. **One allocator serves the whole item**,
  across every branch-state copy: arms are visited in Core order, versions needed at one
  point are allocated in increasing `LocalId`, and no version name is ever reused, so a fact
  exported from an arm still names the versions it was learned about (appendix A1 §8.2).
- **Facts.** A fact is a proposition over versions, recorded in the order it is learned and
  bound to the versions current when it was learned. Facts are never retracted; a fact about
  a historical version stays true and simply no longer speaks about the current one. A `wf`
  fact that reduces to syntactic `True` is omitted; explicit clauses, established
  assertions and call-summary clauses are retained as facts even when they are `True`.
- **The entry snapshot.** The versions of the parameters at function entry are immutable.
  `old(e)` is `e` evaluated over them, as a whole (ch. 02 §2.2).
- **Goals.** An obligation with claim φ raised at a point with facts Γ has canonical goal
  `∀ x̄. Γ₁ → … → Γₙ → φ`, with x̄ every version allocated on the paths reaching that point,
  in allocation order, followed by every logical variable opened on the way to the claim —
  for a quantifier's or pattern's definedness, or by a proof step — appended at the point it
  is opened, together with its range, `wf` and pattern facts in rule order (appendix A1
  §2). Binders local to a subsidiary specification-expression check are discarded on leaving
  that check. At a ghost-match join a payload binder leaves source-name lookup but stays a
  historical goal binder wherever guarded arm facts refer to it, and its equality and
  nontrivial `wf` are exported under the arm tag. The definitions of spec functions are not hypotheses: they are
  carried by the trusted definitions the goal is stated over (§3.2). Appendix A1 fixes the
  exact text: nothing is inlined or dropped, and each statement contributes its facts in one
  prescribed order.
- **Joins.** For `If` and `Switch`, every arm is processed from the same incoming state with
  its *entry condition* `cᵢ` added — the branch test or its negation, or the tag test of the
  arm's pattern; a wildcard arm has the conjunction of the negations of the preceding arms'
  tag tests, independently of their payload binders. A `Some(p)` arm is selected by its
  constructor tag, and its payload is bound separately by the fact `scrutinee = some p`.
  **Normal successors are computed structurally**, never by constant folding, feasibility
  or proof search: `Return` and `Unreachable` have none; a block composes its statements'
  successors; an `If` or `Switch` has a normal successor iff one of its arms has; a `While`
  has its symbolic false edge iff its head falls through; every faultable operation keeps
  its symbolic success edge. No edge is pruned: in `if b { if b { return; } } else {}` the
  outer `then` arm keeps its edge, with its guarded facts. An arm without a normal successor
  contributes no edge to the join. Let *S* be the arms that have one. At the join, in this
  order:
  1. initialization is intersected: a local is initialized after the join only if it is
     initialized on every edge in *S*; join versions are allocated, in increasing `LocalId`,
     only for locals in that intersection whose current versions differ between the
     incoming normal edges. A local initialized or moved on one edge only gets none. Every
     historical version an exported fact mentions stays among the binders;
  2. the fact `⋁_{i ∈ S} cᵢ`: some arm completed normally, so the arms that did not are
     excluded. After `if b { return; }` the fact `¬b` is known;
  3. every fact learned inside arm *i* ∈ *S* **after its entry test** — the join facts of
     the statements nested in it included, which accounts for an early return nested inside
     an arm — exported as `cᵢ → fact`, arms in order;
  4. for each join version `v` of step 1, in increasing `LocalId`, one fact `cᵢ → v = vᵢ`
     per edge *i* ∈ *S*, in arm order.

  The entry tests of an executable Boolean branch on `b` are `b = true` and `b = false`.

  The entry conditions are mutually exclusive and exhaustive, the arm that was entered is
  the one that completed, and so each exported implication is true at the join. Each site
  is processed once and has one goal. If *S* is empty the join is unreachable, and Core
  contains no statement after it (ch. 03 §3).
- **`Unreachable`** raises the claim `False` under the incoming facts.

### 2.2 Well-formedness facts

`wf_T(v)` is defined by recursion on the type:

| Type | `wf` |
| --- | --- |
| `()`, `bool`, enum, `int` | true |
| machine integer *T* | `min_T ≤ v ≤ max_T` |
| `nat` | `0 ≤ v` |
| refinement `A = T where φ` | `wf_T(v)` and `φ(v)` |
| `[T; N]` | `len(v) = N`, and `wf_T` of the element at every valid position |
| slice `[T]` | `0 ≤ len(v) ≤ 67108864` for bytes, `0 ≤ len(v) ≤ 65535` for other element types, and `wf_T` of the element at every valid position |
| `Seq<T>` | `wf_T` of the element at every valid position |
| `Option<T>` | if `v` is `Some(w)`, `wf_T(w)` |
| struct | `wf` of every field at its type |

Elements are constrained only at valid positions; nothing is said about the carrier's
default.

**A `wf` fact is added for a value only at the point that establishes it**, and after any
obligation that the establishing step raises:

- *assumed* at entry, for every parameter and referent, at its declared type;
- for the result of a Core operation, after the operation's domain obligation (a checked
  operation's result is in range because its `overflow` obligation says so; a wrapping or
  bitwise result by definition);
- for a `Coerce`, in executable or specification code: after the `refinement` obligation of
  every predicate the destination type has and the source type lacks, visited from the base
  outward. Every expected-type coercion is such an explicit node of typed Core, with its
  source type, destination type and span — at a `let`, a constructor field, a `Some`
  payload, a sequence literal, a `push` or `update` operand, an argument, a return;
- for a constructed aggregate (`Struct`, `Array`, `Repeat`, `Some`, sequence literal) and for
  a type-preserving aggregate operation (`update`, `push`, `concat`, `subrange`): derived
  from the established `wf` of its operands, each of which has exactly its component type;
- for a loaded component: from the `wf` of its root; for a store: from the `wf` of the old
  root and of the stored value;
- for a call's result and the fresh referents of its `&mut` arguments: licensed by the
  obligations the callee owes at every `Return` (§2.5); for the result of a spec-function
  call: licensed by the function's result obligation (§2.9), and only under its domain;
- a join version gets **no `wf` fact of its own**: a join emits exactly the facts listed in
  §2.1, and the join version's well-formedness follows from its guarded equations and the
  incoming versions' facts; for a loop-cut version: as part of the arbitrary pre-head state
  (§2.6).

No rule treats a value as having a type before every predicate of that type has been
established for it. The inline form of `wf`, its internal binders and their hygiene are
fixed by appendix A1 §5.

A fact established *during* a definedness traversal — the destination `wf` after a
`Coerce`, the result `wf` after a spec-function call's `requires` goals — is available to
the later goals of the same traversal, and is discarded together with the guard scope in
which it was established (a branch condition, the left operand of a short-circuit operator,
a match arm, a quantifier) and at the end of the traversal. A fact never outlives the
condition under which it was established.

### 2.3 Statements and operations

Each statement, in exactly this order: raises its obligations from the facts before it;
then adds the equation that defines the value or the updated root; then adds the nontrivial
`wf` fact that the step has established for its destination. No temporary is inlined or
dropped: a comparison's Boolean destination has its own equation, and a branch tests that
destination against `true`.

- **`Let`** with an operation raises, at its site, the obligation that the operands are in
  the domain of ch. 01 §6. Executable `Div` and `Rem` are the truncating operators; their
  domain obligation is `b ≠ 0`, and for signed types also `¬(a = min ∧ b = −1)`, as one
  `div_zero` goal. `Shl` raises `shift` (the count is below the width) and then `overflow`
  (the product fits); `ShlWrap` and `Shr` raise `shift`. A value-preserving `Cast` raises
  `overflow` with the bounds of the destination type. `Coerce` raises its `refinement`
  obligations (§2.2).
- **`BoundsCheck { dst, index, place }`** raises `bounds` — `index` is below the length of
  `place` — then adds `dst = index`, the `wf` of `dst`, and the fact that `dst` is below
  that length. It is the only source of `bounds` obligations: a `Load` or `Assign` through
  a checked index raises nothing. Because the front end emits the check of an indexed
  assignment before the statements of its right-hand side, the obligation is raised, and
  the fault would occur, before any effect of the right-hand side (ch. 03 §2).
- **`Assign`** raises nothing; it adds the equation of the root's new version, then its
  `wf`.

### 2.4 Calls: the in-out rule

The compiler-owned `os_wipe` transition preserves the length of its exclusive byte
slice, sets each in-range byte of its final value to zero and returns integer zero.
Its frame condition is the ordinary single-mutable-parameter rule.

A call-scoped scratch argument of capacity `n` is a fresh, exclusive byte slice whose entry
snapshot is `List.replicate n 0`. Introduce its final referent with the usual well-formedness,
length and callee postcondition facts. It has no caller-owned destination, so only ordinary
mutable actuals are written back to the caller frame.


For the `Call { dst, callee f, args, ghost_args }` at site *s*, in this order:

1. **Bind the callee's entry snapshot.** Each executable value actual was captured in an
   immutable operand at its source evaluation point, by an earlier statement. Each by-value
   formal is bound to its operand's value, each reference formal to the current value of the
   **entire projected place**, under the loan conversion validated by ch. 03 §3 — the
   permitted scalar refinement weakening for `Shared`, or the whole-array view with its
   saved entry length for either mode; otherwise the place has exactly the formal's
   referent type — and each ghost formal to its specification expression, evaluated in the
   state at the call (raising its `spec_wf` and `refinement` obligations, and establishing
   its `wf` at the formal's complete type; that `wf` is not carried as a path fact — nothing
   after the call needs it). Loans are taken here, after all value arguments exist.
2. **Entry obligations**, from the facts before the call only: for each `requires` clause of
   `f` in order, instantiated at the snapshot, raise `precondition` — or `refinement` if the
   clause was expanded from a refinement. An earlier instantiated clause is not a hypothesis
   of a later one: the path facts must imply each on their own.
3. **Descent**, if `f` is the enclosing function: raise the `spec_wf` obligations of `f`'s
   measure at the snapshot, with their own ordinals, and then `termination` — that measure
   is below the measure at the caller's own entry snapshot, in the order of ch. 02 §3.2. Neither the callee's postcondition nor anything not yet proved at this point
   is available for steps 2 and 3.
4. **Post-state.** Introduce distinct fresh symbols, named after the site so that two calls
   never share one: first `cr<s>` for the result, exactly when `f` returns a non-unit
   value — also when the source discards it; then `cw<s>_<j>` for the final referent of each
   mutable formal, in formal-position order. A unit call introduces no `cr<s>`, no result
   `wf` and no destination equation; it still introduces every applicable mutable output and
   summary fact. `PrintStr` consumes its literal bytes directly and introduces no typed
   input binder. (`r0` is reserved for the enclosing contract's own result.) The
   new version of the root of each `Mut(pᵢ)` argument is the **pre-call** root rebuilt with
   exactly the component at `pᵢ` replaced by its `cw` symbol, every sibling preserved.
   Distinct `Mut` arguments have distinct roots, so the updates are simultaneous and
   independent.
5. **Summary facts.** Add `wf` of the result (for a non-unit result) and of each final
   referent at its declared type; for an array or slice referent, its length equal to the entry length; and each
   `ensures` clause of `f`, substituted capture-avoidingly: `old(·)` and by-value, shared
   and ghost formals are read in the snapshot of step 1, each `&mut` formal outside `old`
   is its `cw` symbol, `result` is `cr<s>`.
6. **Destination.** `dst` — a fresh, owned, executable temporary of exactly the return type,
   present exactly when `f` returns a non-unit value (ch. 03 §3) — gets its version, equal
   to `cr<s>`; a unit call has neither. A store of the result into a source place is a subsequent `Assign`, on the root
   as it is after the write-back.

The order in which the symbols are bound and the facts enter a goal is fixed by appendix
A1 §8.2 and §8.5: `cr<s>`, then the `cw<s>_<j>`, then the new versions of the destination
and of the written roots, allocated together in increasing `LocalId`; the facts for the
written roots in formal-position order, then the destination's.

Everything not reachable through a `Mut` argument keeps its version: that is the frame rule,
and it holds because Core calls can write nothing else (ch. 03 §4.1).

`ReadByte` has no `requires` or `ensures`. Its fresh `cr<s>` is constrained only by
the well-formedness of `Option<u8>`. The caller must establish its obligations for
both clean EOF and every byte. Separate calls may yield different responses. All
concrete Core input streams satisfy this abstraction.

The summary used in step 5 is the callee's whole total-correctness statement: under its
entry obligations it terminates without fault, its outputs are well-formed with preserved
shape, it changes nothing outside its `&mut` referents, performs only its declared effects,
and satisfies its `ensures`. It is licensed by the callee's own obligations being proved
(§1.2), and for a self-recursive call by step 3.

Inside `f`, a `RefMut` parameter is an ordinary mutable local whose entry version is the
snapshot's.

### 2.5 Functions and returns

Core has no implicit exit: every path through a function body ends in an explicit `Return`,
in `Unreachable`, or in a fault (ch. 03 §3).

For a function `f`: the initial facts are `wf` of every parameter at its declared type and
then the `requires` clauses in order. At **every** `Return { value }` — wherever it occurs:
in a loop head, a loop body, a nested branch — raise, in order:

1. for each `ensures` clause, `postcondition` (or `refinement` if the clause was expanded
   from a refinement), with `result` ↦ `value`, each `&mut` formal ↦ its current version,
   and `old(·)` and the other formals read in the entry snapshot;
2. `refinement`: `wf` of `value` at the return type, if that is an aggregate type containing
   a refinement; then likewise `wf` of the current version of each `&mut` formal whose
   referent type is such an aggregate, in parameter order.

The full `wf` of the result and of every mutable output is thereby established at each
`Return`: its machine ranges and shapes by typing, the rest by previously established facts
and the obligations just listed. An expanded refinement clause that is identical to one
already raised at the same `Return` is raised once; identical means structurally equal with
source spans ignored, among clauses expanded from refinements. Array and slice referents keep their
length by construction: there is no whole-slice assignment, and a whole-array assignment has
the declared length by typing.

### 2.6 Loops

Invariants and the measure are statements about the **pre-head state**. For
`While { head, cond, invariants I, decreases m, body }`:

The **modified set** *M* is every local that, anywhere in `head` or `body` and transitively
through nested statements, is assigned, bound by `Let`, by `BoundsCheck` or by a pattern,
bound by a ghost `let` (also inside the steps of an `assert … by`), moved, used as a call
destination, or is the root of a `Mut` argument or of an assigned place. Initialization at the pre-head is
the intersection over the entry edge and every back edge; invariants and the measure may
mention only locals definitely initialized there.

1. **Entry.** At the state before the loop — the first pre-head state — visit the clauses
   of *I* in declaration order: for each, check its definedness (`spec_wf`), raise
   `invariant_entry` for it, and only then make it available to the checks of the remaining
   clauses. These facts speak of the pre-loop versions and are available within this step
   only; they are not carried into the arbitrary pre-head state.
2. **Arbitrary pre-head.** Give every local in *M* that is definitely initialized at the
   pre-head a fresh version; locals in *M* that are not are uninitialized. Add `wf` of the
   fresh versions, and then, for each such local of slice type in increasing `LocalId`,
   the equation that the fresh version has the length of the version it replaces: a slice
   is only ever changed element by element or lent to a callee, neither of which changes its
   length, so the equation holds at every pre-head state and need not be restated as an
   invariant. For each clause of *I* in order, raise its `spec_wf` obligations and add
   the clause as a fact. Raise the `spec_wf` obligations of `m` and record its value `m₀`.
3. **Head.** Process `head` from that state.
4. **True edge.** Add `cond = true` and process `body`. Its normal end is the next pre-head state —
   the destination of the back edge. There, visit the clauses of *I* in declaration order:
   check each clause's definedness, raise `invariant_preserved` for it at that state, then
   make it available to the remaining checks on that edge. Then check the definedness of the
   measure **at the destination state**, under the re-established invariants, and raise
   `termination` — `m` at the destination is below the saved `m₀` of the source pre-head, in
   the order of ch. 02 §3.2. A `head` or `body` that returns contributes no back edge.
5. **False edge.** Continue after the loop from the state produced by step 3 with
   `cond = false` added. What is known there is: the facts from before the loop, the
   invariants *of the pre-head version*, the equations of the head, and `cond = false`. An
   invariant is not re-asserted of a state the head has changed.

If `head` has no structural normal successor, the well-formed `While` has an empty `body`
and `cond = Const(Bool(false))` (ch. 03 §3): process the entry (step 1), the arbitrary
pre-head (step 2) and the head (step 3), then end the path. There is no condition read, body
edge, back edge or continuation. Otherwise both Boolean edges are processed structurally.
Each visited site emits its rule's ordered list of zero or more obligations.

Every `termination` claim — here, at a self-recursive call (§2.7) and at a self-call of a
spec function (§2.9) — has one canonical form: a right-associated disjunction in increasing
component order, whose disjunct `j` is the right-associated conjunction of `new[k] = old[k]`
for `k < j` in increasing order, then `0 ≤ old[j]`, then `new[j] < old[j]` (appendix A1
§8.1).

All of these obligations are attributed to the `While` statement's site, in the order: the
entry obligations of step 1, the definedness obligations of step 2, the back-edge
obligations of step 4.

Locals outside *M* keep their versions and all their facts through the loop. Locals bound
inside the loop are fresh in every iteration. A `Return` inside `head` or `body` is handled
by §2.5.

### 2.7 Recursion and induction

Items are processed in dependency order. The call graph of functions, of lemmas and of spec
functions is acyclic apart from direct self-recursion; a cycle through helpers, or through
the specification dependencies of contracts, refinement predicates and measures, is a static
error. A self-recursive function or lemma MUST declare `decreases`.

A directly recursive function or lemma is proved by well-founded induction on its measure at
its immutable entry arguments. At **every** recursive call — including calls of a lemma
inside `AssertBy`, `AssertForall`, ghost `If` and ghost `Match` — the order of §2.4 applies:
arguments' well-formedness, preconditions, definedness of the measure and strict descent are
proved from the facts before that call, and only then is the induction hypothesis — the
callee's summary at those arguments — added. A call with an equal measure fails on any
reachable path. A fact obtained from an earlier, justified recursive call may be used to
justify a later one.

### 2.8 Ghost statements

Each rule first raises the `spec_wf` obligations of the specification expressions it
evaluates, under the facts at that point.

- `Assert φ`: raise `assert` with claim φ; add φ. A hint belongs to that `assert`
  obligation only, not to the `spec_wf` obligations of φ.
- `AssertBy φ { S }`: process `S` in a copy of the state and raise `assert` for φ there; add
  only φ to the outer facts.
- `AssertForall x̄. G ⟹ P { S }`: in a copy of the state, visit the binders left to right.
  For a bounded binder (`Binder.range`), check its lower and then its upper endpoint in the
  preceding scope, open its `Int` variable and assume `lo ≤ i ∧ i < hi`; for a typed
  binder, open its variable under its nontrivial `wf`. In that context check the
  definedness of the optional guard `G` and add it; then check the definedness of `P`;
  process `S` and raise `assert` for `P`. Add to the outer facts only the closed nested
  universal with exactly those binder guards — the range or the `wf` of each binder, in
  order — and then the source guard: `∀ x̄. guards(x̄) → G → P`. No fact about the opened
  variables escapes. The ranges stay on the binders, so the interpreter enumerates them.
- `Assume φ`: add φ; it is a ledger entry (§2.12).
- ghost `Let`: an equation for the new ghost local, after the obligations of its value —
  `spec_wf`, and `refinement` for each `Coerce` in it — which establish its `wf` at the
  declared type.
- `LemmaCall`: as §2.4 without results. **Before the summary is instantiated**, `wf_T` of
  every actual is established at the formal's *complete* source type — aggregates included,
  not only top-level refined or `nat` formals: the actual's established typed-value fact is
  reused, or the missing introduction obligations (§2.2) are raised. Then `precondition` per
  `requires` clause, `termination` for a self-call, and only then the `ensures` clauses as
  facts. A call to an `axiom` is the same, and is recorded in the ledger. The same premise
  applies to every other use of a callable summary and to ghost actuals.
- ghost `If`, ghost `Match`: as `If` and `Switch` (§2.1); a fact established in one branch
  escapes guarded by that branch's condition. The entry tests of a ghost `If` are its
  condition rendered in proposition position, `P` and `¬P`; a ghost `Match` uses the tag and
  payload facts of appendix A1 §8.3 on the data-rendered scrutinee.

Quantifiers are typed (ch. 02 §4): `forall |x: T| P` is `∀ x, wf_T(x) → P` and
`exists |x: T| P` is `∃ x, wf_T(x) ∧ P`, in every position, including instantiations.

### 2.9 Declarations

Declaration obligations have identities `…#d.<class>.<n>` and are emitted in the order
below. A clause is never available while its own definedness is checked.

- **Contract** of a function, lemma or axiom: for each `requires[j]` in order, its `spec_wf`
  (and `refinement`) obligations under the parameters' `wf` and `requires[0..j]` —
  excluding `j` itself; then for each `ensures[j]` in order, under the parameters' `wf`,
  all `requires`, the `wf` of an arbitrary outcome (result and final `&mut` referents),
  the equation that each final `&mut` slice referent has the length of its entry value (a
  call cannot change a slice's length, so every actual outcome satisfies it), and
  `ensures[0..j]`; then the measure, under the complete precondition. The binders of such
  a goal are the parameters' entry values in parameter order, then the result, then each
  `&mut` parameter's final referent in parameter order; its facts are the parameters' `wf`,
  the `requires`, the result's `wf`, the final referents' `wf`, the slice-length equations
  and then the earlier `ensures`.
- **Spec function**: `spec_wf` for `requires[j]` under the parameters' `wf` and
  `requires[0..j]`; then for the measure and the body, under the complete domain `D` — the
  parameters' `wf` and all `requires` (only the measure and the body receive the complete
  precondition). Then the result obligation: compute `W = wf_ret(body)` by appendix A1 §5,
  with its erasure of syntactic `True`; for a Boolean-carrier result use the data rendering
  of the body. Emit exactly one declaration `refinement` goal, `W` under the domain facts,
  **iff `W` is not syntactically `True`**. The test applies to every result type — a
  machine word, an array shape and a `Seq<u8>` have a nontrivial `wf` as much as `nat` or a
  named refinement — and does not depend on whether an earlier fact makes the proof
  immediate (`spec fn id(x: u8) -> u8 { x }` has such a goal). That result
  fact is licensed at a use only under `D`; a recursive use of it inside the body is
  available only after the recursive actuals' domain and descent have been established
  (§2.7).

  A **recursive** spec function additionally raises one declaration `termination`
  obligation per syntactic self-call of its typed Core body, in syntactic pre-order,
  emitted after the body's `spec_wf` obligations and before the result obligation:
  `<module>::<spec fn>#d.termination.<n>`. Its claim is the descent of ch. 02 §3.2 — the
  measure at the call's arguments below the measure at the parameters, in the canonical
  form of §2.6 — under the domain facts `D` and the evaluation-context facts of ch. 02 §5 at
  that call: the conditions of enclosing branches and match arms, the left operand of an
  enclosing `&&`, `||` or `==>`, the range or `wf` of an enclosing binder. A call in the
  initializer of a `let` is judged at the initializer, and a later use of the binding
  contributes no guard to it; a match scrutinee is judged before any arm. These are ordinary
  goals: proved by a producer, replayed by Saniwa. A self-call does not occur inside the
  arguments of another self-call, in the measure or in a `requires` clause (ch. 03 §3).
  Independently, the emitted definition must be admitted by the fixed termination procedure
  (§3.2 item 6). The goals make soundness independent of the rendering: a definition whose
  emitted text loses or weakens a strict self-call still has an open, unprovable
  `termination` goal.
- **Constant**: none. The front end evaluates every initializer at compile time and rejects
  a domain failure or a false refinement predicate met during evaluation as a compile-time
  error (ch. 02 §7); `Program.consts` is informational. A use of a constant is its evaluated
  literal tree at the erased base types; where the context expects a refined type the use
  passes through an ordinary `Coerce`, which raises its obligation there like any other. A
  constant needs no generated definition in the logic.
- **Lemma**: its body is processed like a function body with no executable statements; at
  its end raise `lemma` for each `ensures` clause.
- **Refinement type**: `spec_wf` for its predicate over all values of the base type — an
  arbitrary base value, named `self0` in the goal, under the `wf` of the base.

### 2.10 Examples

For `example f(ā) == v` / `!= v`, with no hypotheses. Visit the arguments in formal order,
each `before` followed by its optional `after`, then the optional result; the subsidiary
`spec_wf` and `refinement` goals of those expressions are emitted first, with their own
declaration-class ordinals. Then, all of class `example`:

1. exactly one goal, the conjunction — by the rule of appendix A1 §8.1, `True` for an empty
   list — of: the nontrivial entry `wf`s in formal order; the nontrivial result `wf`, if
   there is a result; then, for each `&mut` formal in order, its nontrivial final `wf`
   followed by the equation that its final length equals its entry length, where the
   referent is an array or slice;
2. one goal per `requires` clause, at the entry tuple;
3. one goal: the conjunction of all `ensures` clauses at the entry tuple and outcome, or for
   `!=` the negation of that conjunction.

They are declaration obligations of the example: `<module>::@example<k>#d.example.<n>`.

### 2.11 Propositions and Boolean values

A `bool` value used as a proposition means that it equals `true`. A proposition used as a
`bool` value is its classical decision. Appendix A1 specifies both conversions; they add no
obligation.

### 2.12 Assumptions

The **ledger** lists every `axiom` item and every `assume` statement of the package, by id,
exact statement and span, used or not, reachable or not.

An assumption never becomes an axiom of the logic. An `assume φ` adds φ to the facts of its
path, so φ is a hypothesis of the canonical goals that follow it; an axiom's `ensures`
enters the facts at each call of it, in the same way. A proof of such a goal is a proof of
an implication, and the kernel's axiom set does not show the dependence. So conditionality
is computed from the source, conservatively and by item: an obligation is **conditional** if
its item contains an `assume` or a call to an `axiom`, or transitively calls a function or
lemma that does. Its `depends_on` lists exactly those ledger entries — every `assume` in, and
every `axiom` called by, its item and the items it transitively calls. A conditional
obligation with accepted evidence has status `assumed`.

Only the obligations of functions and lemmas can be conditional. The obligations of an
example, a spec function, a refinement type and an axiom's own contract depend on nothing:
an example is checked against the callee's contract, not against its body.

A ledger entry's id is, for an axiom, its item name `<module>::<name>`, and for an `assume`,
its statement identity `<module>::<item>#s<site>`. The ledger is ordered: the lemma table —
each axiom, and the `assume`s of each lemma body in site order — then the function table,
`assume`s in site order; `depends_on` follows that order. The recorded statement is a
source-level rendering of the proposition.

The compiler and verifier require an empty ledger, independent of reachability and use.

## 3. The logic and its encoding

### 3.1 Logic and prelude

The logic is the Calculus of Inductive Constructions as implemented by the Lean 4 kernel, with
the axioms `propext`, `Quot.sound` and `Classical.choice`. The **logic prelude** is a small
library shipped with the toolchain, identified by digest in every Ofuda, that fixes the
meaning of Makoto's specification vocabulary. It is trusted, and is kept small and free of
automation; lemma libraries and tactics used by proof producers live in a separate, untrusted
*proof library*. **Appendix A1 is normative** for carriers, `wf`, operator encodings, the
encoding of names and the shapes of generated definitions and goals. In outline:

| Makoto | Logic |
| --- | --- |
| `int`, `nat` | `Int`; `nat` adds the fact `0 ≤ x` |
| machine integer of type *T* | an `Int`, with the type fact `min_T ≤ x ≤ max_T` |
| checked `+ - *`, checked `<<`, and lifted arithmetic | `Int` operations |
| spec `/`, `%` | Euclidean division and modulus (`Int.ediv`, `Int.emod`) |
| exec `/`, `%` | truncating division and remainder (`Int.tdiv`, `Int.tmod`); on unsigned types, where the operands are non-negative, rendered by the Euclidean pair with which they then coincide |
| `>>` | floor division by a power of two |
| `& \| ^ !`, `+% -% *% <<%`, `as%` | functions on `Int` defined through `BitVec N` with the signed or unsigned projection back, or by modular arithmetic |
| `bool` | `Bool` where a value is stored; a proposition where a formula is expected |
| `Seq<T>`, arrays, slices | `List` of the element carrier, with total, `Int`-indexed prelude operations |
| struct | structure |
| enum, `Option` | inductive type |
| `spec fn` | definition |
| `lemma` | a proposition proved as a goal |
| `axiom`, `assume` | a hypothesis of the goals that use it — never an axiom of the logic |

Executable and specification operators have distinct identities in Core. Their encodings
coincide only where the emitter's rule fixes that their values do — unsigned division — and
one is never otherwise rewritten into the other.

**Why bounded integers rather than bit-vectors as the canonical word.** Nearly every
obligation is linear arithmetic over indices and lengths. On the bootstrap kernel's
automation, the bounded-integer statement of the binary-search midpoint
(`0 ≤ lo < hi < 2^64 ⊢ lo ≤ lo + (hi − lo)/2 < hi`) is discharged by linear arithmetic
directly, while the same fact stated over 64-bit bit-vectors through unsigned projections is
not, and neither is signed addition within range. A word is still a *single* logical
variable — an integer constrained by its type fact — and bitwise operators are functions of
that integer, so the two views cannot drift apart. The cost is that type facts are explicit
hypotheses that Ukehi must supply, under the discipline of §2.2.

**Carriers and defaults.** Several source types share one carrier (`u8`, `nat` and every
refinement of an integer are all `Int`; sequences of them are all lists of `Int`); the source
type is what `wf` adds. Every carrier used by the total logical operations has a specified
default — zero, false, unit, the first enum variant, `None`, the empty list, and structures
of defaults. A default need not satisfy source `wf`: `type Empty = u8 where false;` has a
carrier default and no values. No rule infers `∃ x, wf_T(x)` or `wf_T(default)` from the
formation of `T`; an out-of-range `get` returns the carrier default, and every source use
owes its well-definedness obligation; a positive example supplies an actual admissible
witness where one is needed.

The exact prelude definitions are normative for an implementation and versioned with it.
A change to the prelude changes every `goal_digest`.

### 3.2 Trusted definitions and goals

For a package, Ukehi generates two things in the logic, from typed Core:

- **Definitions**: the package's struct and enum carriers with their instances, and its
  spec functions. Constants and `wf` are inlined where they are used; they have no
  definitions.
- **Goals**: one proposition-valued definition per obligation, `G : Prop := …`.

Both are *trusted inputs to the kernel's environment*: every verifier regenerates them from
the sources and elaborates them itself with the pinned kernel toolchain; they are never taken
from a certificate. Their construction obeys:

1. **Closed emitter.** The text is produced by a fixed emitter from Core structure alone.
   Names are produced by an injective encoding into a reserved namespace (appendix A1).
   No source identifier, string, comment, hint or other source text is ever interpolated as
   syntax of the logic — not as a name, attribute, option, import, command or tactic.
2. **Assumption-free.** No axiom is ever generated. Source axioms and assumptions exist only
   as hypotheses inside goals (§2.12).
3. **Stratified.** Carriers are emitted first, then spec functions; within each phase the
   emitter repeatedly emits the dependency-ready item with the smallest Core table index,
   dependencies being traced through types, refinement predicates, `requires` clauses, spec
   bodies and measures. The only recursion is the direct self-recursion of a spec function.
   The module prologues, footers and separators are fixed (appendix A1 §1).
4. **Total on the whole carrier.** A spec function is defined for every value of its
   parameters' carriers. A source `requires` is a call obligation, never a hypothesis of the
   definition. A recursive spec function is emitted behind its **domain guard** `D` — the
   complete inline `wf` of its parameters and then its `requires` clauses, in order — with
   the *entire* source body inside `if h : D then … else default`, the default being the
   result carrier's default, or `False` for a proposition-valued definition. The written
   `requires` of a recursive spec function are quantifier-free; `D` may still be quantified
   through the `wf` of an aggregate parameter. The decision instance is the pinned
   structural one where one exists, and `Classical.propDecidable D` supplied explicitly
   otherwise; the same decision-instance rule — the structural instance where one exists,
   the classical one otherwise — applies to specification conditionals in definitions and
   goals (appendix A1 §6.2, §7). Source calls owe `D`; the source equation and the result `wf` are
   available only under `D`.
5. **Typed literals and total matches.** Every numeral of integer carrier is emitted as a
   literal explicitly ascribed to `Int` — the kernel toolchain would otherwise elaborate a
   closed numeral at `Nat`, where `0 - 1 = 0` is provable — and every emitted operation
   elaborates at its prescribed carrier (appendix A1 §3). A specification match that is
   exhaustive only on a machine-word type gets a final raw-carrier fallback arm (A1 §6.2).
   Inline `wf` is built with scoped binders and capture-avoiding substitution (A1 §5).
6. **Fixed termination procedure.** The termination of a recursive spec function is checked
   by a procedure that is part of the toolchain — the pinned termination-support module —
   and takes no input from the package. For each syntactic recursive edge, under the domain
   guard and the enclosing branch conditions, it **first proves the source judgment on the
   raw measure components**: the disjunction over `j` of equal earlier components,
   `0 ≤ old[j]` and `new[j] < old[j]` (ch. 02 §3.2). Only from that does it derive, by a
   pinned embedding theorem, the well-founded decrease of the rank `ρ(z) = (z + 1).toNat`
   taken componentwise and ordered lexicographically. (The rank alone is not enough: under
   it an earlier raw component could increase while its rank stays 0.) Branches are emitted
   in a form that keeps the branch condition available. The tactic performs only the
   declared branch simplifications, rewriting with named lemmas about sequence length
   (`subrange`, `update`, `push`, `concat`), selection of the disjunct in component order,
   and linear arithmetic on the leaves. No source hint, no assumption, not the equation
   being defined and no fallback tactic may close it. A definition it does not accept is
   rejected.

   Admission is one of two independent termination checks. The other is by proof: every
   syntactic self-call of the typed Core body raises an ordinary `termination` goal (§2.9),
   so the soundness of a recursive definition does not rest on its rendering. The emission
   nevertheless keeps Lean's own termination obligations aligned with the source edges, so
   that a definition the goals justify is also admitted: inside a recursive spec function
   every `Let` is rendered as a `let` binding in place — never substituted and never
   dropped; every match scrutinee is bound once in a typed `let` before its arms are
   selected or expanded, a sole wildcard arm included; the endpoints of a bounded
   quantifier are bound once, lower then upper, in the preceding scope; the short-circuit
   operators `p && q`, `p || q`, `p ==> q` are rendered as dependent conditionals
   equivalent to `if p then q else False`, `if p then True else q` and
   `if p then q else True`; and under a binder with a nontrivial guard `G` (its range or
   `wf`) the body of a universal is `if cN : G then P else True` and that of an existential
   `if cN : G then P else False`, by the decision rule of item 4. The synthetic match and
   endpoint bindings are named `m<N>`, from 0 in emission preorder (appendix A1 §7). Each
   resulting obligation is discharged by the fixed raw-decrease procedure, or the
   definition is rejected.
7. **No recovery.** The driver elaborates the generated text with exactly three fixed
   frontend options: `autoImplicit := false`, `linter.unusedVariables := false` and
   `maxRecDepth := 4096` (a wildcard-free 256-arm match on `u8`, rendered as the conditional
   chain of A1 §6.2, exceeds the default depth). Every remaining
   diagnostic — error or warning — every recovery declaration and every unresolved
   metavariable is a rejection of the package, and the resulting declarations are audited:
   they have exactly the expected names and kinds, and depend on no axiom beyond the three
   of §3.1.

No producer-supplied text runs while the trusted environment is being built. (Lifting the
restrictions on recursive spec functions — by treating one as any function satisfying its
defining equations, with a kernel-checked existence proof as evidence — is [future].)

The **definitions digest** is the digest of the generated definitions text. The **goal
digest** covers the Ukehi rule version, the prelude digest, the definitions digest and the
goal's statement: the canonical text of its right-hand-side proposition, without the
declaration's name, the surrounding command or a terminal line break (appendix A1 §9). Both
are computed from Ukehi's own generated text — never from a rendering by the kernel
toolchain — so two verifiers agree on them exactly, and two obligations with identical
propositions at different sites have equal goal digests and distinct ids.

For `saniwa/0.1` the verifier's **base** is the pinned private import closure of the goals module: the
pinned kernel library, the prelude, the pinned termination-support module, the definitions
and the goals. The portfolio and the rest of the proof library are not part of it. The
**base digest** is over the kernel build — the tool-domain digest of the installed kernel
distribution's file inventory (A1 §9) — the termination-support modules, the prelude
digest, the definitions digest and the complete ordered list of `[id, goal digest]` pairs
(A1 §9); it identifies the base exactly, and no goal digest depends on it.

## 4. Saniwa: the checking protocol

This section specifies the `saniwa/0.1` Lean proof-term profile. New packages
select `makoto-linear/3`, which checks arithmetic witnesses against the same
regenerated Ukehi obligations. Its verifier interprets the pinned prelude
operations under the rules in appendix A3 and checks recursive declarations
against the applicable bounded schemas before admitting the base. The 0.2
profile also supports a fold over an owned link with a strict depth invariant.
[Native replay and admission](A3-native-linear.md)

Saniwa answers one question: *is this evidence a proof of this goal, using only admitted
axioms?* It treats evidence as hostile input, and **never executes producer code**: no
tactic, script, solver, plugin or package-provided module runs or is loaded inside Saniwa.

```
Saniwa.check(base, goal_id, evidence) → accepted(used_axioms) | rejected(reason) | inconclusive
```

- `base` — the verifier's own environment (§3.2): the pinned kernel library, the prelude,
  the pinned termination-support module, and the package's trusted definitions and goals,
  regenerated and elaborated by the verifier. It is loaded from artifacts the verifier built
  or authenticated, with a sanitized module search path, no plugins and no extensions; an
  unapproved import or artifact digest is a rejection.
- `goal_id` — chosen by the verifier, which looks up the goal's definition `G` in `base`.
- `evidence` — a closed, self-contained **proof-term DAG** in the format of appendix A2:
  tables of names, universe levels and kernel expressions; an ordered list of auxiliary
  declarations; one proof term; and an envelope binding it to a format version, a base and
  a goal.

A conforming Saniwa MUST, in this order:

1. **Decode strictly.** Reject malformed, non-canonical or oversized input, and an envelope
   whose format, base digest, goal id or goal digest is not the one the verifier expects.
   Bounds on bytes, table sizes, literal sizes and binder depth are fixed, deterministic and
   checked before allocation (appendix A2 §5). Everything in the evidence must be reachable
   from the proof term: an unused declaration or table entry is a rejection.
2. **Screen before admission.** The selected goal `G`, every base constant the evidence
   names and every structure it projects from must lie in the *permitted base*; an auxiliary
   declaration may otherwise refer only to earlier auxiliary declarations. The permitted
   base excludes the kernel's native-reduction hooks, every axiom outside the admitted set,
   every declaration the kernel library reports as unsafe or partial (`ConstantInfo.isUnsafe`,
   `ConstantInfo.isPartial` — definitions, opaque declarations, inductive types,
   constructors and recursors alike), and every base constant that depends on one of them —
   dependence traced through everything the kernel can inspect: types, the bodies of
   definitions, theorems and opaque declarations, projection structure names, an inductive
   type's whole mutual group and its constructors, a constructor's parent, a recursor's
   inductive types, constructors and rule right-hand sides (appendix A2 §6). A violation is
   a rejection, before the kernel sees anything: an axiom audit after checking would be too
   late to guarantee that replay never invoked native evaluation.
3. **Admit only safe auxiliary declarations.** Each is a safe definition or a theorem — no
   axiom, inductive type, opaque, quotient, mutual, partial or unsafe declaration — under a
   fresh name assigned by Saniwa in a reserved namespace. Each is type-checked by the
   kernel, in order, in an environment that starts from `base` afresh for every goal, each
   admission on a fresh worker under its own deterministic share of the kernel-work budget
   (A2 §5). A proof that needs a new inductive type is unsupported.
4. **Supply the goal type itself.** Saniwa adds the final theorem with *its own* statement —
   the constant `G`, applied to nothing — and the supplied term as proof. The statement is
   never taken from the evidence, and never from the *type* of `G`, which is merely `Prop`.
   The kernel decides whether the term proves `G`, by its own definitional equality.
5. **Audit axioms.** Compute the axioms the final theorem transitively depends on, through
   types and bodies. Admitted: `propext`, `Quot.sound`, `Classical.choice` — exactly, by
   internal name. Anything else is a rejection; in particular `sorryAx` and every
   native-evaluation axiom, including freshly named ones.
6. **Report.** `accepted` with the exact axiom set used; `rejected` with a reason, for
   structural invalidity or a failed check; or `inconclusive` if a deterministic resource
   bound or the host ran out during checking. `inconclusive` is never evidence either way
   and cannot satisfy a compile-time proof obligation.

A consequence for bit-vector reasoning: decision procedures that certify their answer by
compiled evaluation introduce a native axiom and are therefore not admissible as evidence.
They remain useful for *discovery*; the evidence must be a kernel-reducible term, in practice
built from the proof library's bit-vector lemmas.

For `saniwa/0.1`, Saniwa is a small replay program over the pinned Lean 4 kernel's API,
built once as part of the toolchain and invoked directly; it is never built or configured by
a package. The long-term kernel is an independent, minimal, verified implementation; since
the evidence format contains only kernel-level terms, replacing the kernel changes nothing
upstream.

## 5. Producing evidence

For the Lean profile an untrusted producer generates evidence outside Saniwa,
in the Shimenawa process sandbox. Its pipeline is

```
goal ──▶ proof script (stored, or the baseline portfolio) ──▶ elaboration ──▶ proof term
     ──▶ export as evidence ──▶ Saniwa.check ──▶ evidence store + lock
```

- **Proof scripts** are source. They live in `proofs/<module>/<item>.proof`, one entry per
  obligation that needs one, headed by the obligation `id` and the `goal_digest` it was
  written for (appendix A2 §7, which also fixes how a script is normalized before hashing). They are committed and covered by the package's source
  digest. They are the only package-provided text in the language of the logic, and they are
  elaborated only by producers, only in the sandbox.
- A script whose recorded `goal_digest` no longer matches is **stale**: it is retried against
  the new goal, and on success `kamotsu prove` updates the recorded digest; otherwise the
  obligation is `open`.
- An obligation with no script is attempted with the baseline portfolio (§6).
- The **exporter** elaborates a theorem whose statement is the verifier-generated goal,
  requires a clean elaboration, and writes the proof term together with the definitions and
  theorems it transitively needs that are not in the base — renamed into the evidence's own
  numbering, dependency first — in the format of appendix A2. It never exports an
  environment, and a term that needs anything other than safe definitions and theorems
  beyond the base cannot be exported.
- **Evidence** is derived data, stored content-addressed under `target/` and bundled with a
  release as a directory with one file per evidence digest (appendix A2 §2). The stock producer is expected to be deterministic — the same goal, script and
  toolchain yielding the same evidence bytes — and that is tested, not relied on: what
  verification requires is that the evidence presented replays.
- `Kamotsu.lock` records, per obligation, the `goal_digest` and the digest of the script (or
  `portfolio/<version>`) that proved it (ch. 05 §4).
- **A release never rewrites a source file.** A stale script that is accepted again keeps
  its recorded digest during `kamotsu build --release` — rewriting it would certify bytes
  other than those on disk afterwards; `kamotsu prove` is what updates the header. A script
  entry whose obligation id no longer exists is an **orphan** and an error before any goal
  is attempted (appendix A2 §7); since ids contain site numbers, an edit that renumbers an
  item's statements orphans that item's scripts, which must then be re-keyed.
- **The sandbox** (ch. 00 §4.3) is a deny-by-default operating-system profile. Before any
  script text is elaborated, production starts the producer programs under the profile and
  requires the expected answer; otherwise it stops with an infrastructure error and nothing
  is elaborated. A script is never elaborated outside the sandbox. Producer outputs are
  opened only after the producer has exited, and must be regular files.
- **Resource bounds of a producer.** The elaborator's step counters and memory settings are
  cooperative — a script can raise them — so they bound honest scripts only. The hard bound
  is a host watchdog on each producer step. Its default is 120 seconds. The host may set
  `SANIWA_PRODUCER_SECONDS` to a whole number of seconds from 1 through 1800. Missing,
  invalid or out-of-range values select the default. Sandbox startup probes always have
  a 120-second limit. This scheduling setting leaves proof identity and replay unchanged.
  A confined worker running a fixed batch of tool-owned scripts may renew the deadline
  once when it starts each new goal. Arbitrary scripts run in separate processes with no
  renewal. If the watchdog or host stops a producer, the attempt is `inconclusive` (§1.2,
  §7). On a loaded host a slow but valid proof must not be reported as a failed one.
- **Parallelism and caching.** Producers for different goals may run in parallel; results
  are ordered by goal, so output does not depend on scheduling. An evidence cache may skip
  *production* only: every status comes from a fresh replay of the evidence bytes, cached or
  not (§7).

## 6. Automation

### 6.1 The baseline portfolio

`ukehi_auto` is a fixed, versioned proof script shipped with the toolchain as part of the
untrusted proof library. Same goal and toolchain, same outcome. It SHOULD cover at least:

1. propositional structure: introduce hypotheses, split conjunctions, case-split
   disjunctions, conditionals and matches in goal and hypotheses;
2. linear integer arithmetic, with division and modulus by literals;
3. rewriting with the proof library's sequence and word lemmas and with unfolding of
   non-recursive spec functions;
4. **quantifier instantiation by ground-term saturation** (§6.2);
5. closed-term evaluation, for `example` goals and `compute` hints;
6. bit-level identities from the proof library, for goals in the bitwise fragment;
7. the facts every goal has but none states: `0 ≤ len` of each sequence, and the sign of a
   product of signed factors, added before the arithmetic leaf;
8. backward chaining: a universal hypothesis whose conclusion unifies with the target, when
   unification fixes every value binder — the step that carries a quantified invariant
   across a single-element write;
9. enumeration of an index into a closed sequence literal, and of the cells of a literal
   under a universal hypothesis; opening of existential hypotheses, and literal cells and
   ground terms as witnesses for existential claims.

Its proofs must export: it may leave behind only safe auxiliary definitions and theorems
over the base (in practice: matchers, auxiliary `_proof_` lemmas and the arithmetic
certificate terms of the linear-arithmetic procedure, all over datatypes already in the
base). The proof library therefore introduces no inductive types of its own that a proof
term could mention; any datatype a strategy needs belongs in the versioned base.

### 6.2 Ground-term instantiation

On the bootstrap toolchain the general-purpose automation does not instantiate a sortedness
hypothesis at the midpoint on its own, whereas explicit instantiation followed by linear
arithmetic closes the goal. The portfolio therefore does this step itself, deterministically:

1. introduce the goal's outer binders and hypotheses;
2. collect, in a fixed pre-order over the target and then the hypotheses in context order,
   the value sub-terms that are closed relative to the current context — eigenvariables are
   eligible; terms with loose bound variables or metavariables, and proof, type and instance
   arguments, are not — and freeze the de-duplicated pool;
3. for each universally quantified hypothesis in context order, enumerate type-compatible
   tuples from the pool in pool order, apply the hypothesis one argument at a time, and add
   each resulting instance to the context; an instance whose guard is not yet proved is kept
   as an implication;
4. retry the rewriting and arithmetic pass.

The pool is not fed with terms the instances create. The numbers of terms, of tuples per
hypothesis and of instances are bounded by published constants of the portfolio version; on
exhaustion the goal is left open, deterministically. For `ukehi_auto/1`: 64 distinct ground
terms per pool, 1,024 compatible tuples per universal hypothesis, 2,048 instances per
branch, traversal and binder depth 128, 64 cells of a literal and 1,024 enumerated cases or
literal instances per goal, 64 length and sign facts per arithmetic leaf, 64 witness
candidates per existential claim, and 100,000 elaborator heartbeats per invocation. The sorted-slice midpoint goal of binary
search is the conformance test.

### 6.3 Hints

A hint (ch. 02 §8.4) selects or parameterises portfolio strategies for one obligation. A
source-level `assert` is the instrument for instantiation: it places the needed terms in a
goal (ch. 02 §4).

### 6.4 External provers [future]

SMT and SAT solvers may be added as producers provided their certificates are reconstructed
into kernel-reducible terms. A solver's "unsat" is never itself accepted. The first such
route is the first-order certificate kernel shared with Kotodama (ch. 07 §4.2).

## 7. Determinism

1. **Verdicts do not depend on time.** Limits are expressed in deterministic units (input
   bytes, table entries, binder depth, kernel/elaborator step counters). A host timeout or
   out-of-memory condition yields `inconclusive`. That verdict leaves the goal open.
2. **Search is not part of verification.** `kamotsu verify` regenerates definitions
   and goals and replays the selected profile's evidence using the pinned procedure.
   The compiler may produce evidence offline. The Lean profile runs its baseline
   portfolio or committed proof scripts. The linear profile searches for weights and
   rechecks them against the regenerated branches (appendix A3). Non-deterministic or networked search — Omoikane, Naobi, a
   `prove --search` mode — is [future]; its output would be committed as scripts or source
   edits.
3. **Pinned toolchain.** A package pins an exact toolchain: compiler, prelude digest, proof
   library and portfolio version, kernel build. A different toolchain is a different build.
4. **Caches are advisory.** A cache may skip production. The compiler and independent
   verifier require evidence to replay for every goal. A cached verdict cannot satisfy an
   obligation.
5. **What is reproducible.** The same sources and toolchain give identical Core, an
   identical goal list and identical executable bytes. They give identical Ofuda bytes when
   the selected evidence bytes are identical.

## 8. Omoikane and Naobi: the AI protocol

Omoikane (synthesis) and Naobi (repair) are defined by a protocol, not by a model. Any
provider can implement it; nothing it returns is trusted. 0.1 ships the protocol's request
writer (`kamotsu prove --export`) only; invoking a provider (`kamotsu repair`,
`prove --search`) is [future].

**Request** (one per open obligation, or batched): the obligation record; the goal in the
logic with named hypotheses; the source of the enclosing item with the span marked; the
relevant contracts and spec-function definitions; the residue of the failed attempt (unsolved
subgoals); the attempt history.

**Response**: any of

- a proof script for the obligation;
- *annotation edits*: added or strengthened loop invariants, `assert`s, `proof` blocks,
  lemma calls, new lemmas in `*.proof.mkt`, `decreases` clauses;
- *implementation edits* (Naobi only): changes to exec code in `*.mkt`;
- a *counterexample claim*: the obligation is false, with a concrete witness state.

**Rules**:

1. Every response is validated by re-running the full check on the whole post-edit package;
   an edit that opens other obligations is rejected unless the same response closes them.
2. The paths a response may edit are validated against an allowed set. Edits to `*.spec.mkt`,
   `Kotowari.toml`, or the manifest's `[capabilities]` and `[verification]` tables, and to
   contract clauses of functions declared in spec files, are outside the protocol. A provider
   that believes the specification is wrong returns a *spec change proposal*, which is shown
   to the user and never applied automatically.
3. Introducing `assume` or `axiom` is forbidden unless the user enables it for that
   invocation; such edits are always listed in the summary.
4. A counterexample is reported as **refuted** only when it is confirmed against the
   identified obligation: every hypothesis of the canonical goal is true of the witness and
   the claim is false. A witness that is also reachable — the reference interpreter, run from
   the entry point, arrives at that state — is labelled as an execution witness; a witness
   that satisfies the hypotheses of, say, a loop invariant without being reachable is
   labelled as an arbitrary-state witness. An unconfirmed claim is not reported as a
   refutation.
5. The protocol is a JSON exchange over a subprocess's standard streams, so that providers
   are pluggable and sandboxable. The toolchain ships no model and requires none.

## 9. Rules for the 0.2 extensions [0.2]

Ukehi rules version 2 (D-193) are the rules of §1 to §8 together with this section. A
program that uses no 0.2 construct gets exactly its rules-version-1 goals, with the new
rule version recorded in the base. Each rule below names the Core construct of ch. 03 §6.

### 9.1 New classes and families

| Class | Raised by | Family |
| --- | --- | --- |
| `variant` | `VariantCheck`: the place holds the named variant | memory_safety |
| `disjoint` | a call whose argument list lends two index or range paths of one root (§9.3) | memory_safety |
| `impl_contract` | an impl method that states its own contract: it must refine the trait method's (§9.6) | functional_correctness |

`RangeCheck` raises `bounds`. Write-backs into refined roots and loans at refined slice
formals raise `refinement`. Partial functions raise no `termination` for loops and
self-calls (§9.10). The Ofuda's class vocabulary (ch. 05 §6.2) and the obligation-id
grammar of ch. 03 §3.1 accept the new classes unchanged.

### 9.2 Well-formedness of the new types

The table of §2.2 extends:

| Type | `wf` |
| --- | --- |
| `u128`, `i128` | `min_T ≤ v ≤ max_T` |
| enum with payloads | for the active variant, `wf` of each payload field at its type |
| `Box<T>`, `Shared<T>` | `wf_T(v)` |
| `Vec<T>` | `len(v) ≤ cap(v) ≤ 2^64 − 1`, and `wf_T` of every element at a valid position |
| slice `[T]` | `0 ≤ len(v) ≤ 2^64 − 1`, and `wf_T` of every element at a valid position. This replaces the 0.1 bounds, which existed because 0.1 slices came only from arrays and scratch storage |
| `Mutex<T>`, `Atomic<T>`, `Task<T>`, function-type enums' payload-free part | true. These carriers have no logical content beyond their payload captures |
| `Map<K, V>`, `Set<T>` | finiteness, and `wf` of every key and value in the domain |
| aggregate refinement | `wf_T(v) ∧ φ(v)` (ch. 02 §11.4) |

The rules of §2.2 for when a `wf` fact is added apply unchanged.

### 9.3 Tags, variant checks, ranges and projected loans

- **Tag.** `Let { dst, Tag(p) }` adds `dst = tag(p)` and `0 ≤ dst < k`, where `k` is the
  number of variants. A `Switch` on a tag adds `tag(p) = j` on arm `j`'s path.
- **VariantCheck.** At site *s* it raises `variant`: `tag(p) = k`, from the facts before
  it. A read through `Proj::Variant(k)` then `Field(i)` yields `field_k_i(p)`, the
  projector of A1 §11.2. Its `wf` comes from the `wf` of `p` together with the checked
  tag.
- **Binding patterns.** On arm `k` of a `Switch` with `Bind`, each bound local gets the
  version `field_k_i(scrutinee)` and its `wf`, and the arm's path has `tag = k`.
- **RangeCheck.** It raises `bounds` twice, in order: `lo ≤ hi`, then `hi ≤ len(p)`. The
  checked ends then have versions equal to `lo` and `hi`.
- **Unbox, Deref.** `Unbox(Move b)` yields the value of `b`, since `Box` is erased.
  `Deref` is the identity projection on values.
- **Entry snapshot of a projected loan.** Step 1 of the in-out rule (§2.4) binds a
  reference formal to the current value of its entire projected place: `list_get(r, i)` for
  an index, `list_slice(r, lo, hi)` for a range, and the projector for a payload.
- **Disjointness** (a new step 1b of §2.4, after the snapshot and before step 2). For
  every pair of loans `(a, b)` on one root, with `a` before `b` in argument order and at
  least one exclusive, compare the two paths at the first depth where they differ. At
  that depth there may be two indices, an index and a range, or two ranges. Then raise
  `disjoint`:
  - for index `i` and index `j`: `i ≠ j`;
  - for index `i` and range `[lo, hi)`: `i < lo ∨ hi ≤ i`;
  - for range `[lo₁, hi₁)` and range `[lo₂, hi₂)`: `lo₁ = hi₁ ∨ lo₂ = hi₂ ∨ hi₁ ≤ lo₂ ∨
    hi₂ ≤ lo₁`.

  Different fields or tuple fields at that depth raise nothing. A pair on which Shimenawa
  already decided disjointness statically raises nothing. Pairs are visited in increasing
  `(a, b)` order, and each raises at most one goal.
- **Write-back** (step 4 of §2.4). The new version of the root replaces the component at the
  projected place: through an index by `list_set(r, i, cw)`, through a range by
  `list_splice(r, lo, hi, cw)` = `take lo r ++ cw ++ drop hi r`, through a payload by the
  variant's constructor applied to the old fields with one replaced, and through `Deref`
  by `cw` itself. Step 5 adds `len(cw) = hi − lo` for a range. A slice's length is
  preserved (D-39), so the splice preserves the root's length. Disjointness makes the
  updates of distinct loans commute, and they are applied in argument order.
- **Vec loans.** A `Vec` lent at a `[T]` formal is snapshotted as `v@`, and its write-back
  replaces `v@` with the capacity unchanged. A `Vec` lent at a `&mut Vec<T>` formal is an
  ordinary whole-value write-back of the vector, capacity included.

### 9.4 Refinements of aggregates

- A store into a place below a refined root at site *s* raises, after the store's own
  obligations, `refinement` for the predicate of each refined type on the path from the
  root to the stored component, outermost last, evaluated on the updated value. Only then
  is the updated root's `wf` a fact.
- A call that writes back into a component below a refined root raises the same
  obligations at the call, after step 5, for each written root in formal-position order.
  They are discharged from the callee's postcondition.
- A loan of a place of type `T` at a formal of refined type `A = T where φ` (`&str` from
  `&[u8]`, for instance) raises `refinement` for `φ` of the snapshot, after step 1b and
  before step 2. This is permitted only for shared loans (D-39).

### 9.5 Function values

A coercion of a function item or closure `g` to a function type `F` adds a variant to `F`'s
generated enum and an arm to its dispatch function `{fn#d}::call` (ch. 03 §6.1). The
dispatch function carries `F`'s contract and is verified like any function. Its arm for
`g` calls `g`, raising `g`'s `precondition` goals from `F`'s `requires` and `wf`, and its
`Return` raises `F`'s `postcondition` goals from `g`'s `ensures`. These goals are
attributed to the dispatch function's sites, but their spans are those of the **first
coercion** of `g` to `F` in canonical order, so that a failure is reported where the
programmer coerced. A call through a value of type `F` is an ordinary call of the dispatch
function. A closure's body function is verified against its own contract. The automatic
`ensures result == e` of ch. 01 §8.8 is proved like any written clause.

### 9.6 Traits

For an impl method `m` that states its own contract, against the trait method `m*`, and with
parameters `x̄` at the impl's types, Ukehi emits declaration goals of class `impl_contract`
on the impl method's item:

1. for each `requires` clause `ρ` of `m`, in order: `∀ x̄. wf(x̄) ∧ requires(m*)(x̄) → ρ(x̄)`;
2. for each `ensures` clause `ε` of `m*`, in order: `∀ x̄ r ȳ. wf(x̄, r, ȳ) ∧
   requires(m*)(x̄) ∧ ensures(m)(x̄, r, ȳ) → ε(x̄, r, ȳ)`, where `r` is the result and `ȳ`
   the final referents of the `&mut` formals.

An impl method without its own contract inherits `m*`'s and raises nothing. A trait lemma's
proof in an impl is an ordinary lemma (§2.9 and class `lemma`). Trait spec functions in an
impl are ordinary spec functions. Instances of generic code are verified by the rules of
§1 to §8 with calls resolved to concrete functions (D-166). A goal's id names the instance
item, so two instances never share an id.

### 9.7 `Break` and `Continue`

Extend §2.6. In `body` or in a nested statement of `body` of the `While` at depth `d`:

- `Continue { depth: d }` at site *s* ends its path. At the state there, it raises,
  attributed to *s* and in the order of step 4, the `invariant_preserved` goals of the
  loop's invariants and the `termination` goal of its measure against `m₀`. In a partial
  function, the `termination` goal is omitted (§9.10).
- `Break { depth: d }` ends its path. Its state becomes an incoming edge of the **loop exit
  join**.
- The loop exit join has as incoming edges the false edge of step 5, then each `Break`
  targeting this loop, in pre-order of their sites. It is a join of §2.1 with the edge
  guards, under D-37's guarded single assignment. Facts true on only some edges reach the
  continuation only under their guard. In particular, `cond = false` is a fact of the
  false edge only.
- The modified set *M* of §2.6 includes everything modified on any path to a `Break` or
  `Continue`.

### 9.8 Heap operations and intrinsics

Every heap, host and synchronisation intrinsic is a callee with a trusted contract
(D-181), handled by the in-out rule. In particular:

- `vec_try_reserve(v, n)` yields `cr`, with `cw@ = old(v)@` and `cr ⇒ cap(cw) ≥ len + n`,
  and `¬cr ⇒ cap(cw) = cap(old(v))`;
- `vec_push(v, x)` raises the `precondition` `len(v) < cap(v)`, then `cw@ =
  old(v)@.push(x)`;
- `box_try_new(x)` and `shared_try_new(x)` yield `cr` with `cr = Some(y) ⇒ y = x`. No
  assumption says the result is `Some`.

**Environment observations.** `vec_env_copy` requires `env`. It measures the
required size and copies complete NUL-terminated `name=value` records into an
existing byte vector if capacity permits. The operation introduces a fresh
post-state. Neither this call nor `os_env_get` contributes an equality between
two live host observations.

For `env_lookup(image, name, out)`, Ukehi adds
`cr = Makoto.V2.Env.lookup(image, name)` at the input versions of the two byte
sequences. This opaque function models only the returned length or error.
The output loan keeps its length and has no content equation. Ukehi also
recognises a checked wrapper whose entire Core body forwards one byte-vector
field of a shared receiver, the whole name and the whole output loan to that
intrinsic and returns its result unchanged. This is how `Snapshot::get`
obtains the same equation. The primitive's return convention and the
translation of those inputs remain trusted.

`Drop` raises nothing and adds nothing. The dropped local simply has no later version.
`Unbox` is §9.3. Allocation failure is an ordinary outcome of these contracts. No fact
ever states that an allocation succeeded unless the program tested for it.

Host intrinsic contracts state only per-call shape, under the discipline of §9.12.
`os_recv(h, out, start, n, d)`, for example, ensures `−4095 ≤ cr ≤ n` and nothing
more about `cr`. Its buffer behaves as a subslice loan of `out[start .. start + n]` whose new
content is unconstrained, so `out` is unchanged outside that window. The received bytes
are arbitrary well-formed bytes. Two calls are never related. A program's correctness
therefore never rests on an input's content without a check in the program.

### 9.9 Tasks, locks and atomics

- **Spawn** at site *s*: raise the callee's `precondition` goals at the moved arguments,
  as step 2 of §2.4. Introduce `dst` with no fact beyond its type. The moved operands
  have no later versions. The spawning function's frame is otherwise unchanged.
- **task_join(t)** yields `cr` with `wf` at the result type only. A refinement on the
  result type is how a task returns a proved property (ch. 01 §8.12).
- **WithLock** at site *s*: introduce fresh `lk<s>_in` with `wf_T`, which includes the lock
  invariant. Raise the callee's `precondition` goals with the content formal bound to
  `lk<s>_in` and the other formals bound by §2.4. Introduce fresh `lk<s>_out` with `wf_T`
  and `cr<s>`. Add the callee's `ensures` with the content's final value `lk<s>_out`.
  Neither symbol is bound to any place: the content is a cell, not part of the frame.
  The callee's own goals establish `wf_T` of the content at each of its returns, so the
  lock invariant is preserved (ch. 02 §11.5).
- **Atomics**: each operation is a call with a contract whose results are fresh `wf`
  symbols. Store and compare-exchange operands raise `refinement` when the atomic's type
  is refined, by the ordinary argument coercion.
- **Blocking and switching.** A blocking intrinsic, `task_yield` and `task_park` change
  nothing in the frame except through their `Mut` arguments (frame rule). No fact about a
  cell exists to be invalidated, so other tasks cannot falsify a fact (D-187).

### 9.10 Partial functions

In a function with `partial = true`: §2.6 step 4 and §9.7 raise no `termination` goal,
the measure is absent and step 2 records no `m₀`, and §2.7 raises no descent goals for
self-calls. Every other obligation is unchanged. A total function's summary (§2.4, last
paragraph) is total correctness. A partial function's summary is partial correctness:
the facts of step 5 hold on return, and nothing is concluded about returning. The
validator guarantees that only partial functions use partial summaries (ch. 03 §6.3).

### 9.11 Encoding and proof profiles

Appendix A1 §11 fixes the carriers and helper functions used above: the Vec structure,
`list_get`, `list_set`, `list_slice`, `list_splice`, constructor-index `tag`, the
projectors, maps, sets and the 128-bit bounds. The Lean profile for rules version 2 is
`saniwa/0.2`, with prelude version 2. The native profile is `makoto-linear/4`
(appendix A3 §5). It extends version 3 with tag and projector facts, case splits on the
disjunctions of `disjoint` goals, and the length equations of `list_set` and
`list_splice`. Each profile leaves a goal it does not support open (AGENTS.md
qualification rules apply). §9.12 states exactly what replaces the `U0006` refusal. All
0.1 host operations, and every operation of ch. 01 §8.11, have contracts in 0.2.

### 9.12 Host intrinsic contracts: what lifts `U0006`

Rules version 1 refuses every program whose linked Core contains an external host record
(`U0006`), even when only an unused dependency function calls it. Rules version 2 replaces
that whole-program refusal with exactly three rules. Nothing else changes in Ukehi.

1. **Contract lookup.** Each intrinsic record carries the clauses of its declaration in
   `std::intrinsics` (origin `Intrinsic`). A record without one is refused with `U0007`,
   which names the record and its first caller. A host record whose clauses fall outside
   H1–H6 below is refused with `U0008`. A program under rules version 1 (manifest
   `0.1.0`) keeps the 0.1 behaviour, `U0006` included, so its goals and digests do not
   change.
2. **The ordinary call rule.** A call to a host record is §2.4 with the record's clauses: a
   fresh `cr<s>`, `wf` at `i64`; a fresh version of each lent buffer, encoded as in item
   H3; the `ensures` facts; and the frame rule for every other place. By H1 no host call
   raises a goal.
3. **Per-function generation.** Obligations are generated for every function of the linked
   closure, as in 0.1. A dependency function that calls a host operation and is never
   called is verified like any other, and it no longer blocks the program. Its effects
   still count against the capability ceiling of every package above it (ch. 01 §5.2,
   unchanged). A library that mixes pure and I/O modules therefore forces its consumers
   to grant the I/O effects. Such libraries are split: the I/O modules go in their own
   package.

**Contract discipline.** The clauses of every host record satisfy H1–H6. Ukehi checks the
shape conditions when it loads `std::intrinsics` (`U0008`). Review checks the rest (two
reviewers, plan §1.8). Conformance tests check that the runtime keeps each clause (plan
lane L10b).

- **H1 — no preconditions.** `requires` is absent. The runtime validates every argument
  itself. A count larger than its slice, a window outside the lent buffer, an unknown
  mode, or a closed, forged, wrong-kind or busy handle makes the call return a negative
  code without writing anything. No runtime check depends on a proof.
- **H2 — result range.** One clause `cr ∈ [−4095, −1] ∪ S`, where `S` is the success range
  in the table below, written with linear bounds over argument lengths and integer
  arguments. The runtime maps any error number outside `1..=4095` to `EIO`.
- **H3 — buffer window.** For each lent `&mut [u8]` the table gives a window `[a, b)`. The
  buffer is treated as a subslice loan of `[a, b)` to a callee that gives no fact about
  the subslice's final value: the write-back of §9.3, with `len` preserved, and `list_splice`
  over a fresh sequence `w<s>` of length `b − a` that is `wf` at `Seq(u8)`. When `[a, b)`
  is not within the buffer, the buffer is unchanged and `cr < 0`. In the file this clause
  is written `writes out[a .. b];`, and `written(out)` names `w<s>`. Both forms exist only
  in `std::intrinsics`.
- **H4 — determinism of pure crypto.** For the crypto records only, one clause
  `cr ≥ 0 ⇒ written(out) = F(x₁, …, x_k)`, where `F` is an uninterpreted spec function
  over the used prefixes of the input byte slices and the integer arguments. Two
  successful calls with equal inputs therefore write equal bytes. This is the only clause
  that relates two calls. It holds because each of these operations is a deterministic
  function of its inputs: X25519, ML-KEM-768 key generation from a seed and decapsulation,
  ChaCha20-Poly1305 with an explicit nonce, Argon2id, and BLS signing. ML-DSA-65
  verification promises its range only.
- **H5 — nothing else.** No clause about the content of the outside world, about success,
  about the order of clock readings, or relating two calls (except H4). In particular,
  steady-clock monotonicity is not promised. A program that needs it takes the maximum
  itself.
- **H6 — `os_wipe`.** It keeps its 0.1 contract: the buffer becomes all zeros. That is the
  only content clause, and it concerns memory the program owns.

Notation in the table: `(b, n)` is a byte slice with the length of its used prefix (the
runtime refuses `n > len b`), and `out` is a lent `&mut [u8]` of length `L`. "—" means the
record lends no buffer.

| Record | Effect | Success range `S` | Window |
| --- | --- | --- | --- |
| `os_arg(i, out)` | `env` | `0 ≤ cr ≤ L` | `[0, L)` |
| `os_env_get(name, out)` | `env` | `0 ≤ cr` (the value's full length) | `[0, L)` |
| `os_open(path, n, mode)`, `os_tempfile()` | `fs` | `cr ≥ 1` | — |
| `os_read(h, out, start, n)`, `os_read_at(h, out, start, n, pos)` | `fs` | `0 ≤ cr ≤ n` | `[start, start + n)` |
| `os_write(h, b, start, n)` | `fs` | `0 ≤ cr ≤ n` | — |
| `os_sync(h)`, `os_close(h)`, `os_mkdir(p, n)`, `os_unlink(p, n)`, `os_link(p, n, q, m)` | `fs` | `cr = 0` | — |
| `os_dir_next(h, out)` | `fs` | `0 ≤ cr ≤ L` (0 at the end) | `[0, L)` |
| `os_file_snapshot(h, out)` | `fs` | `cr = 64` | `[0, L)` |
| `os_steady_ms()`, `os_steady_ns()` | `time` | `cr ≥ 0` | — |
| `os_unix_seconds()`, `os_unix_ms()` | `time` | any `i64` (no clause beyond `wf`) | — |
| `os_sleep_ms(ms)`, `os_sleep_until(d)` | `time` | `cr = 0` | — |
| `os_random(out, n)` | `rand` | `cr = 0` | `[0, n)` |
| `os_connect(host, n, port, ms)`, `os_listen(host, n, port, backlog)`, `os_accept(l, d)` | `net` | `cr ≥ 1` | — |
| `os_local_port(h)` | `net` | `1 ≤ cr ≤ 65535` | — |
| `os_recv(h, out, start, n, d)` | `net` | `0 ≤ cr ≤ n` | `[start, start + n)` |
| `os_send(h, b, start, n, d)` | `net` | `0 ≤ cr ≤ n` | — |
| `os_shutdown(h, how)`, `os_net_close(h)`, `os_tls_connect(…)`, `os_tls_verified(…)`, `os_tls_client(…)`, `os_tls_server(…)` | `net` | `cr = 0` | — |
| `os_tls_peer_der(h, out)` | `net` | `1 ≤ cr ≤ L` | `[0, L)` |
| `os_tls_alpn(h, out)` | `net` | `0 ≤ cr ≤ min(255, L)` | `[0, L)` |
| `os_x25519_public(sk, out)`, `os_x25519_shared(sk, pk, out)`, `os_mlkem768_decap(seed, ct, out)`, `os_argon2id(…, out)` | none | `cr = 32` | `[0, 32)`, H4 |
| `os_mlkem768_public(seed, out)` | none | `cr = 1184` | `[0, 1184)`, H4 |
| `os_bls_sign(…, out)` | none | `cr = 96` | `[0, 96)`, H4 |
| `os_chacha_seal(key, nonce, aad, an, data, n, out)` | none | `cr = n + 16` | `[0, n + 16)`, H4 |
| `os_chacha_open(key, nonce, aad, an, data, n, out)` | none | `cr = n − 16` | `[0, n − 16)`, H4 |
| `os_mldsa65_verify(…)` | none | `cr ∈ {0, 1}` | — |
| `os_wipe(out)` | none | `cr = 0` | H6 |

In 0.2, `os_read`, `os_write` and `os_sync` accept file handles only. A socket or TLS handle
returns `−EBADF`, so network I/O is always charged to `net` through `os_recv` and `os_send`.
No 0.1 program could observe the difference, because `U0006` refused them all. A
blocking call on a handle that another task is blocked on returns `−EBUSY`.

**What stays trusted.** For each record: its clauses (the `std::intrinsics` digest is in the
toolchain identity, and each reachable record's contract digest is in the Ofuda), and the C
function that implements it on each recipe (the runtime components in the Ofuda).
`G-Core` for a program with host calls holds relative to these. The conformance suite of
plan lane L10b calls every `mk_os_*` function on every host recipe. It uses random
arguments, windows outside the buffer, forged, closed and busy handles, and canary bytes
around the window, and it checks H2 and H3 after every call. For crypto records it also
checks known-answer vectors and H4 by calling twice. This is evidence, not proof. The
runtime stays in the base, as at 0.1.

Soundness fixtures S2-16, S2-18 and S2-27 to S2-32 (ch. 09 §4) cover this section.

### 9.13 Obligation identities of instances

An instance's obligations use its canonical instance name (ch. 03 §6.1) as the item
component of the identity (§1.1). For example, `sorted::insertion_sort<u64>#s4.bounds.1`.
Adding or removing other instances, or other items, does not change an instance's
identities. Every instance's goals are regenerated and replayed in every build (D-166).
Evidence reuse across instances is a producer matter and never changes a verdict (ch. 05
§11.10).

### 9.14 Finite function contracts [0.2]

The optional `#[contract_cases(...)]` declaration adds a finite set of
input-guarded result and mutable post-state equations. See
[Appendix A3](A3-native-linear.md#finite-function-contracts) for the
grammar, eligibility, proof limits and evidence selector. Each callee
must establish all its equations independently. Under rules 2 an
eligible caller may use them as a disjunction of possible states at an
assertion. The caller retains its assertion, all ordinary call obligations
and all loop obligations. A replacement must satisfy the same guarantees
at those inputs. The rule alone gives no information about other inputs.

### 9.15 Pure contract models [0.2]

The alternative `#[contract_model("sha256:…")]` fixes the result and
mutable post-state for every admissible input by committing to the
[executable model](A3-native-linear.md#pure-contract-models). Under
rules 2 the compiler checks a transitive definition identity even for
an unused declaration. Eligible tests may specialize that relation at
concrete calls. A non-test function can [specialize it symbolically](A3-native-linear.md#symbolic-callers)
using the actual argument terms, the fresh call result and the ordered
mutable outputs. Two completed calls of the same model on equal input
tuples also give equal output tuples. A join guards facts established
inside an arm by the condition of that arm. Precondition, disjointness
and descent obligations precede these facts. Every function body retains
its ordinary obligations.

## 10. Closed test assertions under rules 3 [0.2, opt-in]

The root manifest may select `makoto-linear/5` as specified in
[appendix A3 §6](A3-native-linear.md#6-closed-test-assertions). Start with
the complete rules-2 enumeration, ledger, site numbers, statements and
definition checks. Keep every obligation, including assertions in untaken
branches. The only new proposition is for a direct assertion at an eligible
closed test site. Write `M` for its entire rules-2 implication and `P` for
the validated, linked Core. Its rules-3 proposition is

`M ∨ AllAssertVisits(P, test, site)`.

`AllAssertVisits` means there exists a complete finite Core reduction of
the test from its unique empty entry to a normal return of unit, and the
assertion evaluates to true at every visit to that site. The eligibility
conditions in A3 §6 ensure that the executable transitions have no external
inputs or choices. In particular, a path ending before a later loop iteration
cannot justify the proposition. A completed reduction that bypasses the site
establishes zero visits. Every other site retains its own obligation.

With the other program obligations discharged, either disjunct suffices
for the assertion on all reachable states of this closed test. The first
uses the ordinary modular reasoning of §2. The second uses determinism of the
specified fragment and the complete reduction. The second does not imply
`M`. For instance a contract guaranteeing a digest's length can permit
many results, even when the linked function called on a particular empty
input computes exactly the expected bytes. A different implementation with
the same contract requires regeneration and replay against its own Core.
