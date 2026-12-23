# 02 — Specification and proof

## 1. Modes

Every item and every statement has a **mode**, with a one-way information boundary: nothing
executable may depend on spec, ghost or proof data.

| Mode | Constructs | Compiled? | May use |
| --- | --- | --- | --- |
| **exec** | `fn`, ordinary statements | yes | machine types, ownership, effects |
| **spec** | `spec fn`, contract clauses, `example` | no — erased | mathematical types, quantifiers, any exec value *read-only* |
| **ghost** | `ghost let`, `ghost` parameters | no — erased | immutable bindings of spec values at a program point |
| **proof** | `lemma`, `axiom`, `proof { }` blocks, `assert … by` | no — erased | spec expressions, lemma calls, case analysis, induction |

Rules:

1. Ghost variables are immutable and may be read only in spec or proof code. Spec and proof
   code reads immutable snapshots of exec values: it never assigns, moves or mutably borrows
   an exec variable and never runs exec code. An executable branch, operand, index, effect or
   layout that depends on a ghost value is an error.
2. A `SpecBlock` is a sequence of immutable `let` bindings ending in one expression. Spec
   expressions are literals, variables, operators, `if`, `match`, spec blocks, calls to spec
   functions, quantifiers and the sequence operations. They are pure and total.
3. Exec functions MUST NOT be called from spec or proof code. Built-in observers are
   available in both modes: field access, indexing, `len()`, `match`.
4. A proof block contains only proof steps (ch. 01 §2 `ProofBlock`). `return`, `unreachable`
   and any transfer of control out of a spec or proof block do not exist there.
5. Ghost arguments are supplied in the order of the callee's formals, are specification
   expressions evaluated at the call, and are erased. Correctness of a function is quantified
   over all admissible values of its ghost parameters.
6. Erasure: deleting every spec, ghost and proof construct from a verified program leaves an
   exec program with identical behaviour.

## 2. Mathematical types

| Type | Meaning | Operations |
| --- | --- | --- |
| `int` | unbounded integers | `+ - *`, `/` and `%` (Euclidean: remainder always ≥ 0), comparisons |
| `nat` | the refinement `int where self >= 0` | as `int`; arithmetic on `nat` operands has type `int` |
| `bool` | truth values; classical logic | `&& \|\| ! ==> <==>`, quantifiers |
| `Seq<T>` | finite sequences, with no bound on length | below |
| structs, enums, `Option` | as in exec | construction, projection, `match`, `==` |

Sequence operations, with zero-based `int` positions:

| Operation | Meaning | Domain |
| --- | --- | --- |
| `s.len()` | length, an `int` | — |
| `s[i]` | the element at position `i` | `0 <= i < s.len()` |
| `s.update(i, v)` | replace position `i` by `v`, preserving length and a fixed array's type | `0 <= i < s.len()` |
| `s.subrange(a, b)` | positions `a` up to but excluding `b`; length `b - a` | `0 <= a <= b <= s.len()` |
| `s.push(v)` | `s` followed by `v` | — |
| `s.concat(t)` | `s` followed by `t` | — |
| `Seq::empty()` | the empty sequence | — |

`==` on sequences is extensional: equal length and equal elements. Outside its domain each
operation still denotes a fixed value, the same in every verifier (appendix A1); a
specification never gets to rely on it (§5).

A value of type `nat` is an `int`; using an `int` expression where a `nat` is expected is a
coercion to a refinement and raises the `refinement` obligation `e >= 0` (§7).

A proposition may be used wherever a `bool` value is expected — bound by `let`, returned by
a spec function, stored in a field. In the logic such a value is the classical decision of
the proposition (appendix A1); the interpreter can compute it only when the proposition is
executable (ch. 05 §8).

[future] `Set<T>`, `Map<K, V>`, `Multiset<T>`, function types, inductive predicates.
[0.2] `Map<K, V>` and `Set<T>` are added by §11.1.

### 2.1 Lifting of executable values

In a specification context:

- A value of machine integer type used as an operand of `+ - * / %`, unary `-`, or an ordered
  comparison is **lifted to `int`**, each operand individually — operands of different widths
  may be mixed — and the operator denotes the mathematical operation. Specifications never
  overflow: `ensures result == a + b` states an equation over ℤ.
- Spec `/` and `%` are **Euclidean** and are different operators from executable `/` and `%`,
  which truncate (ch. 01 §6.1). A contract about signed division states the relation it means
  (`x == q * y + r && …`) rather than reusing the operator.
- `& | ^ ! << >> <<%` and `+% -% *%` keep their machine meaning and their operands' machine
  type (operands of equal type, shift amounts `u32`). `<<` denotes multiplication by a power
  of two with a representable result; `>>` rounds toward negative infinity.
- An array `[T; N]` or slice `[T]` is viewed as `Seq<T>`: `a[i]`, `a.len()` and `==` denote
  the sequence operations; `a.len()` and sequence positions are `int`. The view keeps the
  element type: there is no implicit conversion between `Seq<u64>` and `Seq<int>`; an element
  is lifted where it is used arithmetically. Reference parameters are transparent, as in exec.
- `==` and `!=` between integer-like scalars of *different* source types — a `u32` result
  and an `int` sum, a `u8` and a `u64` — compare both operands as `int`: each operand whose
  type is not already `int` is lifted, and an `int` operand is used as it is, so
  `ensures result == a + b` is well-typed. Between two operands of the same
  type no lifting is needed. Aggregate equality requires identical element types after the
  array-or-slice view.
- `e as int` is permitted for every integer-typed `e`. For a plain machine integer type `T`,
  `e as T` requires the mathematical value to fit in `T`. The total operation `e as% T`
  reduces the value modulo the width of `T` (modulo 2^N for N bits) and interprets the
  resulting bits with the signedness of `T`. Both forms accept unbounded integer operands.
- Lifting happens **only** at an operand of arithmetic or of an ordered comparison, at a
  mixed `==` / `!=`, at a sequence position or range endpoint, in a measure, and in integer casts.
  At an argument, a `let` or a field the types must agree up to refinement (`nat` to `int`
  and the weakening of a refinement are implicit; `int` to `nat` and base to refinement are
  coercions with obligations): a `u8` passed where `int` is expected is written `x as int`.
- `==` / `!=` between a refinement and its base compares both at the base. `==` on arrays
  and slices always compares their sequence views, also when the two types are identical.
- A ghost or proof `let` of an array or slice value, with no annotation, binds its `Seq`
  view.

### 2.2 `old` and `result`

- `result` denotes the returned value in an `ensures` clause. It is an error where the
  function returns `()`, and anywhere inside `old`.
- Every function has one immutable **entry snapshot** of its parameters, taken at entry.
  `old(e)` evaluates the *whole* of `e` — including compound expressions such as
  `old(a[i])` or `old(f(x))` — under that snapshot. The free program variables of `e` must be
  parameters; logically bound variables (quantifier and `let` binders) keep their values.
- In an `ensures` clause, a `&mut` parameter `x` outside `old` denotes the referent's value
  **at return**. By-value, shared-reference and ghost parameters denote their entry values,
  even if the body moved them.
- In a loop invariant, `assert` or `proof` block, `old(e)` likewise refers to the entry
  snapshot of the enclosing function; a loop never resets it. A snapshot at any other point
  is taken explicitly: `ghost let before = a;` captures the value where it executes.
- A callee's contract is read under the callee's own entry snapshot, taken at the call.
- `old` is admitted in the `ensures` of an exec function and in the specifications inside
  its body (ghost statements, loop invariants and measures, ghost arguments). It is an error
  in `requires`, in a function's own measure, in spec functions, lemmas, refinement
  predicates, constants and examples.

## 3. Contracts

```
pub fn transfer(from: &mut u64, to: &mut u64, amount: u64) -> bool
    ensures result ==> from == old(from) - amount && to == old(to) + amount
    ensures !result ==> from == old(from) && to == old(to)
    ensures result <==> old(from) >= amount && old(to) + amount <= u64::MAX
```

- Multiple `requires` (resp. `ensures`) clauses are conjoined in order; later clauses may rely
  on earlier ones for well-definedness.
- `requires` is an obligation at every call site and an assumption inside the body.
  `ensures` is an obligation at every return and an assumption after every call.
- There are no frame (`modifies`) clauses: ownership determines what a call can change —
  exactly the referents of its `&mut` arguments. What is *preserved inside* a `&mut` referent
  must be stated in `ensures` (for a slice or array, its length is preserved by construction).

### 3.1 Loops

`while c invariant I₁ invariant I₂ decreases m { … }`. Invariants are conjoined in order.
Invariants and the measure are statements about the **pre-head state** — the state
immediately before the condition `c` is evaluated, on entry and after each iteration — not
about the state after `c` has run. An invariant must hold at the first pre-head state and be
re-established at the end of every iteration. It is the *only* information about
loop-modified variables that survives into an arbitrary iteration; variables the loop does
not modify keep everything known about them. After the loop, the program continues with what
evaluating `c` to false established from a pre-head state satisfying the invariants.

Invariants and measures may mention only variables that are definitely initialized at the
pre-head state.

### 3.2 Termination measures

`decreases e₁, …, eₙ` gives a tuple of `int`-valued spec expressions. Between a state and its
successor — two successive pre-head states of a loop, or the entry of a function and the
arguments of a self-recursive call — the tuples `old` and `new`, of the same arity, must
satisfy: there is an index `j` with `new[k] == old[k]` for all `k < j`, `new[j] < old[j]`,
and `0 <= old[j]`. Components may be negative; only the component that decreases must have
been non-negative.

### 3.3 Spec functions

```
spec fn sum(s: Seq<u64>) -> int
    decreases s.len()
{ if s.len() == 0 { 0 } else { sum(s.subrange(0, s.len() - 1)) + s[s.len() - 1] } }
```

Spec functions are total mathematical functions. They take `requires` and `decreases`
clauses only: a spec function has no `ensures` (a property of it is a `lemma`).

- `requires` on a spec function is a well-definedness obligation at call sites (§5). It is
  never a hypothesis of the definition: outside its `requires` the function still denotes a
  value, which no specification gets to rely on.
- A result type with a nontrivial `wf` raises one `refinement` obligation that the body's
  value is well-formed at it, for all well-formed arguments satisfying `requires`. That
  covers **every** result type whose well-formedness says anything — a machine word (its
  range), an array (its length), `nat`, a refinement, an aggregate containing one such as
  `Seq<nat>` — whether or not the proof is immediate; only a result type whose `wf` is
  trivially true (`int`, `bool`, an enum, `Seq<int>`, …) raises none (ch. 04 §2.9). Callers
  may rely on the result's `wf` only where they have established that domain.
- Recursion is direct self-recursion only and MUST carry `decreases`. A self-call MUST NOT
  occur inside the arguments of another self-call, in the measure, or in a `requires`
  clause. In 0.1 the written `requires` clauses of a recursive spec function must be
  quantifier-free. Termination is established twice, independently:
  - **By proof.** Every syntactic self-call of the body raises a `termination` obligation:
    the judgment of §3.2 between the measure at the parameters and the measure at the call's
    arguments, under the function's domain — the type facts of its parameters and its
    `requires` — and the facts of that call's evaluation context (§5). A call in the
    initializer of a `let` is judged where the initializer is evaluated — also when the
    binding is never used, and with no help from the conditions under which the binding is
    later used; the scrutinee of a `match` is judged before any arm is selected; the right
    operand of `&&`, `||` or `==>` is under the condition its left operand establishes; the
    body of a quantifier is under its binder's range or well-formedness. These are ordinary
    goals, proved and replayed like any other (ch. 04 §2.9), so a self-call that does not
    descend leaves a goal open whatever the rendering of the definition does with it.
  - **By admission.** The definition emitted into the trusted part of the logic must also be
    accepted there by the toolchain's fixed termination procedure, which proves the judgment
    of §3.2 on the raw measure components by linear arithmetic (ch. 04 §3.2); otherwise the
    definition is rejected. (A spec function becomes a definition in the trusted part of the
    logic, where nothing supplied by a package may run.)

  Outside its domain a recursive spec function denotes the default of its result type.

## 4. Quantifiers

`forall |x: T, y: U| φ`, `exists |x: T| φ`, and the bounded forms
`forall |i in a..b| φ` ≡ `forall |i: int| a <= i && i < b ==> φ` and
`exists |i in a..b| φ` ≡ `exists |i: int| a <= i && i < b && φ`. The two spellings mean the
same and are kept distinct: the endpoints of a bounded binder are evaluated once, in the
scope of the preceding binders of the same quantifier, and the reference interpreter
enumerates a bounded range, whereas it reports the unbounded spelling as uncheckable.

A binder ranges over exactly the well-formed values of its type: `forall |x: T| φ` means
"for every `x` with `wf_T(x)`, φ" and `exists |x: T| φ` means "there is an `x` with
`wf_T(x)` and φ" (`wf` is defined in ch. 04 §2.2). So a binder of type `nat` ranges over the
non-negative integers, one of type `u8` over `0..=255`, one of a refinement type over the
values satisfying its predicate. The same holds for lemma parameters and for the variables of
`assert forall`.

Instantiating a quantified fact is a matter for proof search and never affects soundness. The
author's instrument for steering it is `assert`: asserting the needed instance
(`assert a[i] <= a[mid];`) puts the relevant terms in front of the search, which instantiates
known quantified facts at the terms occurring in the goal (ch. 04 §6). There is no trigger
syntax in 0.1.

## 5. Well-definedness of specifications

Specification expressions are total in the logic, so an ill-defined specification can never
make the logic inconsistent. But a contract whose truth depends on an arbitrary default is
almost always wrong, and **must never be provable by accident**. Every specification
expression therefore owes its **well-definedness**, a judgment `WD(e)` defined
compositionally, whose proof obligations have class `spec_wf`:

| Expression | `WD` requires |
| --- | --- |
| literal, variable, `result` | nothing |
| `p && q`, `p ==> q` | `WD(p)`; `WD(q)` assuming `p` |
| `p \|\| q` | `WD(p)`; `WD(q)` assuming `!p` |
| `p <==> q`, `!p`, comparison chain, arithmetic and other strict operators | `WD` of every operand, unconditionally. A comparison chain is strict in **all** its operands: `1 < 0 < (1 / 0)` is ill-defined, though a short-circuit conjunction would not reach the division |
| `if c { a } else { b }` | `WD(c)`; `WD(a)` assuming `c`; `WD(b)` assuming `!c` |
| `match e { pᵢ => aᵢ }` | `WD(e)`; `WD(aᵢ)` assuming `e` matches `pᵢ` |
| `{ let x = e; b }` | `WD(e)`; `WD(b)` with `x` equal to `e` |
| `forall \|x: T\| p`, `exists \|x: T\| p` | `WD(p)` for every well-formed `x` — for **both** quantifiers; a bounded binder first owes `WD` of its endpoints, once, in the scope of the preceding binders, then `WD(p)` for every `x` in the resulting range |
| `old(e)` | `WD(e)` in the entry snapshot |
| `s[i]`, `s.update(i, v)` | operands; `0 <= i < s.len()` |
| `s.subrange(a, b)` | operands; `0 <= a <= b <= s.len()` |
| spec `a / b`, `a % b` | operands; `b != 0` |
| word shifts `a << k`, `a >> k`, `a <<% k` | operands; `k` less than the width; for `<<` also that the result is representable |
| `f(ā)` for a spec function `f` | arguments; well-formedness of each argument at the parameter's **complete** type; each `requires` clause of `f` at `ā` |
| a coercion to `nat` or to a refinement — wherever an expected type demands one: a `let`, a constructor field, a `Some` payload, a sequence literal, an operand of `push` or `update`, an argument, the result of a spec function | the operand; then the `refinement` obligation of every predicate the expected type adds, base to outermost |
| `[e; n]` | `WD(e)`, once, also when `n` is 0 |

Where it is owed, and under which assumptions — always only what has already been
established to the left or earlier:

- a `requires` clause: for all well-formed parameter values, assuming the *earlier*
  `requires` clauses only — `requires 1 / x == 1` cannot use itself to exclude `x == 0`;
- an `ensures` clause: for all well-formed entry values satisfying `requires` and all
  well-formed outcomes (result and final `&mut` referents), assuming the earlier `ensures`
  clauses — so that the postcondition has a meaningful truth value for every admissible
  outcome, which negative examples (§10.2) depend on;
- a loop invariant: at an arbitrary pre-head state, assuming what survives the loop and the
  earlier invariants; a measure: likewise, assuming all invariants;
- a refinement predicate: for all values of the base type; a spec function's measure and
  body: for all well-formed arguments satisfying all its `requires`; a constant owes
  nothing here — its initializer is evaluated and checked by the front end (§7);
- `assert`, `assume`, `ghost let`, ghost arguments, lemma arguments: under the facts at that
  point; for `assert forall`, the binders are visited left to right — a bounded binder owes
  its endpoints in the preceding scope and is then assumed in its range, a typed binder is
  assumed well-formed — then the guard is checked, then the conclusion under those binders
  and the established guard; an `example`: with
  no assumptions.

A clause is never assumed while proving its own well-definedness.

## 6. Struct invariants [future]

[0.2] Replaced by §11.4.

Invariants attached to struct types, with explicit opening for multi-field updates and
re-establishment at whole-value uses. Deferred from 0.1 because the open/close discipline
interacts with borrowing and deserves its own treatment; in 0.1 the same properties are
written as `requires`/`ensures` over a spec predicate.

## 7. Refinement types

`type Percentage = u8 where self <= 100;`

A refinement alias `A = T where φ(self)` denotes the values of `T` satisfying `φ`. In 0.1 `T`
is a scalar type and `φ` a quantifier-free spec expression over `self` and constants. `nat`
is the built-in refinement `int where self >= 0`.

**Subtyping, for scalars.** A value of type `A` is usable wherever `T` is expected with no
obligation. Using a value of type `T` where `A` is expected is a **coercion** and raises the
`refinement` obligation `φ(e)`. Aggregate types whose components differ in refinement
(`[u8; 4]` and `[Percentage; 4]`) are different types with no conversion between them.

**Well-formedness.** `wf_A(v)` is `wf_T(v)` together with `φ(v)`, and well-formedness of an
aggregate includes that of its components (ch. 04 §2.2). The discipline is that a `wf` fact
is never assumed of a value before the obligation that establishes it:

| Where a value enters a position of type `A` | Meaning |
| --- | --- |
| parameter `x: A`, by value or `&A` | a leading `requires φ(x)`: obliged at every call, assumed in the body |
| `&mut A` parameter | the lent place has type exactly `A` (ch. 01 §4.3 rule 6); `φ` holds at entry and is owed again at every return, as `ensures φ(x)` |
| return type `A` | `ensures φ(result)`, owed at every return |
| `let x: A = e;`, assignment to a place of type `A`, a struct field or array element of type `A` in a literal, `[e; N]` | `refinement` obligation `φ(e)`, from the facts preceding it; only then is the fact added |
| in specification and ghost code: a `let`, a constructor field, a `Some` payload, a sequence literal, an operand of `push` or `update`, an argument, the result of a spec function, at type `A` | the same `refinement` obligation, at that expression |
| `const C: A = e;` | **no proof obligation.** The front end evaluates the initializer at compile time, with the executable semantics of its operators; a reached domain failure is a compile-time error, and so is every refinement predicate met during evaluation — in strict evaluation order, including the element of a zero-length `[e; 0]` and a field that a projection discards — that evaluates to false. (Refinement predicates are quantifier-free, so on closed values they are decided by evaluation.) This holds whether or not `C` is used. A use of `C` is its evaluated value at the base type; where the use site expects a refined type it is an ordinary coercion there, raising its obligation at that use |
| store to a field or element of type `A` | `refinement` obligation for the stored value; well-formedness of the updated root then follows from that of the old root |
| the result of a call; a `&mut` referent after a call | a fact, licensed by the callee's obligations at its returns |

Every such coercion is explicit in Core, with its source and destination types. Where the
destination nests refinements (`type Small = Percentage where self <= 10;`), the predicates
the source type lacks are owed from the base outward, each available to the next.
Type-preserving aggregate operations — `update`, `push`, `concat`, `subrange` on operands of
exactly the element type — derive the result's `wf` from that of their checked operands; an
aggregate is never coerced.

Obligations expanded from a refinement on a parameter or result have class `refinement`
rather than `precondition` / `postcondition`, and each is generated once.

The expansion is fixed. For every parameter of an exec function — every mode, `ghost`
included — and for a result, whose declared type is a named refinement: one clause per
named refinement of its chain, from the base outward, the predicate applied to the value
weakened to that refinement's base. `requires` clauses are produced for the parameters in
order; `ensures` clauses for the result first and then for the `&mut` parameters in order.
All expanded clauses precede the written ones. `nat` is not expanded into a clause (it is
part of `wf`), and the parameters of lemmas, axioms and spec functions are not expanded:
they range over well-formed values.

A refinement predicate calls no spec function and uses no quantifier and no `old`: it must
be decidable by evaluation on a closed value (ch. 01 §3.2).

[future] Refinements of aggregates (`type Sorted = [u32; 8] where is_sorted(self)`), and
generic refinements (`NonZero<T>`). [0.2] Both are added by §11.4.

## 8. Proof constructs

### 8.1 Assertions

`assert φ;` is a proof obligation at that point and a known fact afterwards. It has no runtime
effect in a release build.

`assert φ by H;` attaches a hint (§8.4). With a block hint, the facts established inside the
block are used to prove `φ` and are not exported; only `φ` is.

`assert forall |x̄| G ==> P by { steps };` proves a universal statement: inside the block the
bound variables denote arbitrary well-formed values — for a bounded binder `i in a..b`, an
arbitrary integer of that range — `G` is assumed, and the steps must establish `P`. Only the
closed statement `forall |x̄| G ==> P` is exported, with the same binders, bounded ones
keeping their ranges; nothing about the arbitrary values escapes. The form is recognised
when the operand of `assert` is an unparenthesised `forall` and the hint is a block; `G` is
the left operand of a top-level `==>` in the quantifier's body, if there is one. A
parenthesised `(forall …)` with a block hint is an ordinary `assert … by` of the quantified
proposition.

### 8.2 Lemmas

```
lemma sum_push(s: Seq<u64>, v: u64)
    ensures sum(s.push(v)) == sum(s) + v
{ … }
```

A lemma is a proof-mode function with no return value and no effects. Calling it
(`sum_push(s, v);`, permitted in proof blocks, lemma bodies and hint blocks) first
establishes that every argument is well-formed at its parameter's **complete** type —
`Seq<nat>` means every element is non-negative, not merely that the argument is a sequence —
then obliges its `requires`, and only then yields its `ensures`.
A lemma body is a proof block. Lemma parameters are spec values ranging over the well-formed
values of their types.

**Induction** is direct self-recursion, justified by `decreases`: at a recursive call — also
one nested inside an `assert … by` block, a proof `if` or a proof `match` — the arguments'
well-formedness, the lemma's `requires` and the strict descent of the measure (§3.2) are
proved from the facts available *before* the call, and only then is the lemma's `ensures`
at those arguments added. The conclusion being proved is never available to prove descent; a
call with an equal measure fails.

### 8.3 Proof blocks

`proof { … }` inside an exec function contains proof steps. Facts asserted and lemma
conclusions obtained in it are available to the code after it, provided they mention only
names that are still in scope. A fact established in one branch of a proof `if` or `match`
escapes guarded by that branch's condition.

### 8.4 Hints

A hint narrows the search; it is never trusted.

| Hint | Intent |
| --- | --- |
| `auto` | the default portfolio (ch. 04 §6) |
| `arith` | linear integer arithmetic only |
| `bits` | bit-vector reasoning |
| `compute` | evaluation of closed terms by unfolding definitions |
| `unfold(f, g)` | unfold the named spec functions one step, then `auto` |
| `{ steps }` | prove the assertion from these nested proof steps |

### 8.5 Proof scripts

An obligation that neither the portfolio nor source-level proof steps discharge is given an
explicit **proof script**, stored in the package under `proofs/` and keyed by obligation
identity (appendix A2 §7). Proof scripts are untrusted; they are how Omoikane's work — and a
human expert's — enters the build. In the bootstrap the script language is the kernel's own
tactic language. A Makoto-native proof language that elaborates to kernel terms is [future].

## 9. The trusted boundary

Makoto has no `unsafe` block: a block-level marker gives a consumer no proposition to assess
and no implementation to revoke. Whatever is not proved is declared as an item or statement
with an identity, an exact statement, a place in the assumption ledger, and visibility to
policy.

| Construct | What is assumed | Ledger kind | 0.1 |
| --- | --- | --- | --- |
| `axiom name(…) requires … ensures …;` | the proposition; usable like a lemma in proof diagnostics | `axiom` | proof diagnostics only |
| `assume φ;` | `φ` at that point | `assume` | proof diagnostics only |
| `trusted fn` | the function's contract; record contract, effects, body hash, origin | `trusted` | future |
| `extern fn` | the contract of one ABI symbol in one provider artifact; record calling convention, layout, provider digest | `extern` | future |

An `axiom` and an `assume` never extend the logic. Each enters a goal only as an explicit
hypothesis of that goal — an inconsistent axiom can make the goals that use it provable, but
it cannot corrupt the definitions every goal is stated over, and it cannot hide: every
`axiom` item and every `assume` statement is in the ledger whether or not anything uses it,
and the compiler requires an empty ledger (ch. 00 §4.1). Dependence is tracked by item:
an obligation is `assumed` if its item, or anything its item transitively calls, contains an
`assume` or calls an `axiom`.

[future] Raw pointers. `*const T`/`*mut T` are plain addresses; dereferencing requires a
linear *ghost permission* describing allocation identity, extent, alignment, initialization
and contents, in the style of Verus's `PPtr`/`PointsTo`. Pointer code is verified with the
ordinary obligation machinery against the memory model; the model and its native
implementation are named trust dependencies. Hardware access is modelled by `trusted`
primitives with contracts over an explicit device-state ghost model.

## 10. Specification files and review

The risk particular to AI-written verified code is a specification that is vacuous or tailored
to the implementation. Makoto addresses it structurally, with three mechanisms that are each
mechanically enforceable.

### 10.1 Sealed interfaces

A module `m` may have a specification file `m.spec.mkt`. It may contain only: `spec fn`,
`type`, `struct`, `enum`, `const`, `use` and `example` items, and **contract declarations** —
exec function signatures with clauses and no body:

```
// search.spec.mkt
pub spec fn sorted(a: Seq<u32>) -> bool {
    forall |i: int, j: int| 0 <= i <= j < a.len() ==> a[i] <= a[j]
}

pub fn binary_search(data: &[u32], target: u32) -> Option<usize>
    requires sorted(data)
    ensures match result {
        Some(k) => k < data.len() && data[k] == target,
        None => forall |i in 0..data.len()| data[i] != target,
    };

example binary_search([1, 3, 5], 3) == Some(1);
example binary_search([1, 3, 5], 4) != Some(0);
```

Rules:

1. Each contract declaration has exactly one body, in `m.mkt`, with the same visibility,
   name, parameter names, order, modes and types, and result type. Every clause — `requires`,
   `ensures`, `decreases`, `uses` — comes from the declaration alone; the implementation MUST
   NOT state clauses of its own for it.
2. A spec file may refer only to items defined in spec files (its own or, via `use`, other
   modules'). It cannot mention anything defined in a `.mkt` or `.proof.mkt` file.
3. `m.proof.mkt` may contain only `lemma`, `axiom`, `spec fn` and `use` items.
4. The **interface digest** of a module is the digest of its spec file together with the
   interface digests of every module whose spec items it uses, and the language edition.
   Changing `sorted` changes the interface digest of everything specified in terms of it.

So the reviewed surface of a package is: its spec files, its policy, and its assumption
ledger.

### 10.2 Examples: non-vacuity evidence

An `example` states a concrete observation of a specified exec function and is checked
against the *contract*, not the implementation.

**Form.** Write `example f(a₁, …, aₙ) admits v;` or `example f(a₁, …, aₙ) forbids v;`.
The words `admits` and `forbids` are contextual after the argument list and remain legal
identifiers elsewhere. The original spellings `==` and `!=` mean `admits` and `forbids`,
respectively. The formatter preserves the chosen spelling.
Give exactly one argument per parameter of `f`, ghost parameters included.
The argument for a `&mut` parameter — and only for one — is
written `before => after`, giving the referent's entry value and its value in the outcome.
A non-unit result needs an explicit outcome `v`. For a function returning `()`, an admitted
example omits the comparison (`example f();`) and a forbidden one is written `forbids ()`.
Arguments and outcomes are closed, well-defined constant specification expressions; they may
call spec functions.

**Meaning.** Let `a` be the typed entry tuple and `o` the typed outcome — the result and the
final `&mut` referents in parameter order. The obligations, class `example`, in this order
and with no hypotheses:

1. `a` is well-formed at the parameter types, and `o` is well-formed at the result and
   referent types with the shape of each `&mut` array or slice preserved (same length);
2. each `requires` clause holds of `a`;
3. `admits` requires the conjunction of all `ensures` clauses to hold of (`a`, `o`).
   `forbids` requires the negation of that conjunction. The negation encloses the
   postcondition only. A negative example can never
   succeed by an ill-typed outcome, a changed slice length or an invalid refined value.

A positive example is a kernel-checked witness that the precondition is satisfiable and that
the specification permits the behaviour its reviewers expect; it need not be the only
outcome the contract permits. A negative example is a kernel-checked witness that the
specification actually excludes a legal outcome: a contract with `ensures true` has none.

**Policy** is per public exec function (ch. 05 §5): a minimum number of positive and of
negative examples for each. A function whose *outcome carrier* (the set of well-typed
outcomes) is statically a singleton cannot have a negative example. It is exempt from the
negative minimum and is recorded as a *safety-and-totality-only* interface.

The result type and every `&mut` referent must each be a singleton for this exemption.
The checker recognizes `()`, zero-length arrays, structs whose fields are all singletons
(including empty structs), and one-variant enums whose payload fields are all singletons.
All 0.1 variants are fieldless. In 0.2, `enum Value { Number(u8) }` has 256 possible values
and therefore needs a negative example when the policy requires one.
Output effects are outside the observation, so an `io` function returning `()` with no
`&mut` parameters also qualifies. A contract that admits every legal outcome of a
non-singleton carrier fails a non-zero negative minimum.

Arguments and outcomes are closed expressions; they may call spec functions and use
constants. The argument for a slice parameter is an array of any length. For a unit function
the admitted form omits the comparison. Both `example f(…) admits ();` and
`example f(…) == ();` are errors.

Examples also run under `kamotsu test` (ch. 05 §8). Consider a binary search whose
contract allows any matching index.

```
example binary_search([2, 2, 2], 2) admits Some(0);
example binary_search([2, 2, 2], 2) forbids None;
```

An implementation returning `Some(1)` satisfies that contract. Both examples pass and
the test report distinguishes the first example's stated index from the observed one.
To require the first matching index, add that property to `ensures`. To check a specific
call, use a `#[test]` with an assertion. The compiler must also prove that assertion.

```
#[test]
fn finds_the_unique_match() {
    let data: [u32; 3] = [2, 4, 6];
    let found = binary_search(&data, 4);
    assert found == Some(1);
}
```

### 10.3 Hash-bound review

A **review attestation** is a detached Ed25519 signature over one canonical JSON
subject tagged `makoto.specification-review.v1`. It binds the complete ordered set
of interface digests, package name and kind, edition, language, policy, grants
and dependency ownership and policies. Deleting a module also changes the subject.
Any byte change to a spec file changes its digest. Implementations and proofs can
be repaired under the existing approval while the subject stays identical.
The [review protocol](../docs/specification-review.md) specifies the signed bytes,
pin, operator trust list and threshold. Release and verification each reconstruct
the subject and verify the signatures independently. Identity separation between
submitters and reviewers is an external policy. Omoikane and Naobi MUST NOT
modify spec files or policy. A tool that believes the specification is wrong
produces a *spec change proposal* for human review.

### 10.4 Lints

Reported by Harae; never a release criterion on their own: a contradictory `requires`
(reported only when a proof of its negation is found; silence otherwise), a public exec
function with no `ensures`, an unused `requires` conjunct [future], surviving implementation
mutants [future]. No numeric "spec quality score" is defined, because none could bear the
weight of a release decision.

None of this establishes that a specification is *right*. A function specified only to return
an even number may always return zero. Sealed interfaces make the specification small and
stable, examples make it demonstrably non-empty, and attestation makes its review explicit;
the judgment of adequacy stays with the requirement's owner.

## 11. Specification extensions [0.2]

These extend §1 to §10 for the services profile (ch. 09). Their obligations are in ch. 04
§9.

### 11.1 Views of the new executable types

Lifting (§2.1) extends as follows. A specification sees:

| Executable type | Specification value |
| --- | --- |
| `u128`, `i128` | lifted to `int` like the other machine integers |
| `BigInt`, `BigUint` | lifted to `int` under §2.1, with `0 <= x` for each `BigUint` value `x` |
| tuple, payload enum, `Result` | the same structure; `match` with binding patterns; `t.0` |
| `Box<T>` | the value of `T` (`*b` and `b` denote the same value) |
| `Vec<T>` | `Seq<T>`, written `v@` or implicitly where a `Seq` is expected; `v.len()`; `capacity(v)`, an `int` with `len ≤ capacity` |
| `String`, `str` | `Seq<u8>` with `utf8(s@)` |
| `Shared<T>` | the value of `T` |
| `Mutex<T>`, `Atomic<T>` | **no value.** They may not be mentioned in a specification except as a field that is not read |
| `Task<T>` | no value |
| function values | no value. A specification cannot call a function value |
| `std` collections | the `@` view the collection declares (`VecDeque<T>@: Seq<T>`, `HashMap<K, V>@: Map<K, V>`, `BTreeMap<K, V>@: Map<K, V>`, `HashSet<T>@: Set<T>`) |

`BigInt` and `BigUint` retain their types in function signatures, literals
and closed examples. Arithmetic in a contract such as
`ensures result == x - y` computes the difference in `int`. This includes
negative differences between unsigned values. Specification `/` and `%`
remain Euclidean. Use `x as int` for an explicit lift, including at a call
to a specification function expecting `int`. Casts with a big integer
destination are available in executable code only.

The bitwise operators and shifts on `BigInt` and `BigUint` have the values of
ch. 01 §8.3 in specifications too, and they are total. Their operands have the
same big type, or a big type and a `u32` shift count, and so does the result.
They do not apply to `int`, whose operands have no executable type.

A type declares its view with a `spec fn view(&self) -> V` in an inherent `impl`, and `x@`
is sugar for it. The `std` collections are verified against their views (D-172).

In a specification function or closed example, a literal `[e₁, …, eₙ]` expected at
`Vec<T>` describes a vector with those elements in order and capacity `n`. Each
element must check at `T`. In a closed example, a position expecting `Box<T>` can
also take the exact payload `T`, including all its refinements. The interpreter
supplies fresh storage when it runs the example. Neither rule grants an executable
conversion. A mathematical map alone does not specify the storage of a hash table.
The specification functions `std::collections::empty_table` and
`std::collections::singleton_table` construct witnesses for the string-keyed table.

`Map<K, V>` and `Set<T>` join the mathematical types (they were [future] in §2):

| Operation | Meaning |
| --- | --- |
| `Map::empty()`, `m.insert(k, v)`, `m.remove(k)` | as in mathematics; `insert` replaces |
| `m.get(k)` | `Option<V>` |
| `m.contains_key(k)`, `m.dom()` | membership; the domain as a `Set<K>` |
| `Set::empty()`, `s.insert(x)`, `s.remove(x)`, `s.contains(x)`, `s.len()` | finite sets; `len` is an `int` |

`==` on maps and sets is extensional. Both are finite. `Multiset<T>` stays future.

### 11.2 Patterns, `Result` and `?` in specifications

`match` in a specification accepts every exec pattern of ch. 01 §8.2. It binds values, not
places. `e?` is not a specification expression. Contracts state `Result` outcomes with
`match result { Ok(x) => …, Err(e) => … }`, or with the `std` spec functions
`is_ok(r)`, `is_err(r)`, `unwrap_spec(r)` and `err_spec(r)`, which are total and return
an arbitrary default value outside their domain (§5 applies).

### 11.3 Traits and their laws

A trait's `spec fn` and `lemma` items are the vocabulary and the laws of the trait. In an
impl, each spec function gets a body and each lemma a proof. A lemma without a proof in an
impl is a static error, not an assumption. A generic function may call a law as
`T::law(args)` in proof code. In each instance this is a call of the impl's lemma. Trait
method contracts are written over the trait's spec functions. The `Ord` laws in `std`:

```
trait Ord: Eq {
    spec fn le(a: Self, b: Self) -> bool;
    fn cmp(&self, other: &Self) -> Ordering
        ensures (result == Ordering::Less) == (Self::le(*self, *other) && *self != *other),
                (result == Ordering::Equal) == (*self == *other);
    lemma le_refl(a: Self) ensures Self::le(a, a);
    lemma le_antisym(a: Self, b: Self) requires Self::le(a, b) && Self::le(b, a) ensures a == b;
    lemma le_trans(a: Self, b: Self, c: Self) requires Self::le(a, b) && Self::le(b, c) ensures Self::le(a, c);
    lemma le_total(a: Self, b: Self) ensures Self::le(a, b) || Self::le(b, a);
}
```

`==` in a law is structural equality. `Eq` therefore has no law beyond structural equality
in 0.2: a type whose intended equality is not structural defines a separate trait.

### 11.4 Struct invariants and aggregate refinements

§6 is replaced. `struct S { … } invariant |s| φ(s)` and `type A = T where φ(self)` with any
executable `T` both define refinements of an aggregate (D-177). `φ` may call spec
functions and use bounded quantifiers. It is not required to be decidable by evaluation,
except in a `const` initializer, which is evaluated: a constant of a refined aggregate
type whose predicate the evaluator cannot decide is an error (`E0472`). `wf_A(v)` is
`wf_T(v) ∧ φ(v)`, and the table of §7 applies with these additions:

| Where | Meaning |
| --- | --- |
| struct literal of an invariant struct; `S { …, ..base }` | `refinement` obligation for the whole new value |
| assignment to a field, element or payload inside a value of refined type, at any depth below the refined root | `refinement` obligation for the **whole updated refined value**, from the facts before the statement. There is no window in which `φ` is false |
| a `&mut` loan of a component inside a refined value | allowed only when the callee's postcondition gives the component's new value. The `refinement` obligation for the whole refined value is raised at the write-back (ch. 04 §9.4) |
| shared loans and reads | the fact `φ`, from `wf` |

A struct invariant may mention only the struct's own fields. Fields of an invariant struct
are private to its module, so only that module can write them.

### 11.5 Lock and atomic invariants

The invariant of `Mutex<T>` is the refinement of `T`, and that of `Atomic<T>` the
refinement of its integer type (D-188, D-189). Inside a lock body the content is `wf` at
`T`, so its invariant holds on entry. Every write in the body owes it by §7 and §11.4, and
the body therefore leaves it established. No contract of the enclosing code can mention
the content (§11.1). Facts learned inside one lock body do not survive it.

### 11.6 Contracts of function types and closures

A contracted function type (ch. 01 §8.8) has `requires`, `ensures` and `uses` over its
named parameters and `result`, like a function signature, and is declared in a spec file
when it is `pub` (§10.1 applies: the clauses are part of the sealed interface). A closure's
written contract follows its parameter list. The coercion obligations are in ch. 04 §9.5.

### 11.7 Partial functions and examples

A `partial fn` has `requires` and `ensures` like a total one, and no `decreases`.
Examples (§10.2) of a partial function are permitted. An example's outcome is a claim about
the executions that return. The interpreter evaluates it with the step bound of ch. 05
§8, and a bound exhausted before return makes the example `inconclusive`, never passed.

### 11.8 The trusted boundary in 0.2

§9 is unchanged: no `unsafe`, no `trusted fn`, no `extern fn`. The intrinsic contracts in
`std::intrinsics` are part of the toolchain, not of any package. They are not ledger
entries, because no package can write or change one. They are listed in the Ofuda
(ch. 05 §11.5) and count toward the trusted base of the stage (ch. 00 §4).
