# makoto-validate — notes

## Public API

```rust
pub fn validate(p: &Program) -> Result<(), Vec<Diagnostic>>          // complete 0.1 program
pub fn validate_partial(p: &Program) -> Result<(), Vec<Diagnostic>>  // `entry` may be None
pub fn pretty(p: &Program) -> String                                  // makotoc emit-core --pretty
pub mod pretty { pretty_stmt, spec, rvalue, operand, place, ty, local, fn_name }  // renderings
pub mod validate { canonical_decimal, E_* code constants }
pub mod build   // ProgramBuilder, FnBuilder, SpecFnBuilder, LemmaBuilder, Locals, helpers
pub mod samples // binary_search, transfer, faults, factorial, aggregates, binary_op, unary_op, cast_op, all
```

Diagnostic codes `E0900`–`E0918` are documented at the top of `src/validate.rs`. Every
message starts with `internal compiler error: ill-formed Core:` and names the item, the
statement (`sN: …` as rendered by `pretty`) and the offending construct.

`build` creates every node with `Span::DUMMY`; `FnBuilder::finish` and
`LemmaBuilder::finish` renumber sites densely in pre-order, so statements can be built with
placeholder sites. `ProgramBuilder::new` inserts the five intrinsic records as `fns[0..5]`
(`build::intrinsic_id`, `build::intrinsic_func`), so package functions start at `FnId(5)`.

## Round-4 amendments (lead's message of 2026-12-01) — what changed in this crate

- Intrinsic records: `build` now inserts all five records first, in `Intrinsic` order, with
  module `@builtin` (was: added on demand with module `builtin`). The validator requires
  `fns[0..5]` to be exactly these records (whole-record equality, `E0914`) and no other
  intrinsic. `Span::DUMMY` is never checked against `files`.
- Comparison-chain binders are all named `chain` (`Locals::chain`).
- `Binder.range` is accepted on `Forall`, `Exists` and `AssertForall` only.
- `Lift` only of a machine integer, a refinement of one, or `nat` (never of `int`); `Coerce`
  requires equal erased scalar bases, `nat` being a refinement of `int`.
- `ConstDef.value` must be closed and have exactly the declared type (was: the type or its
  base).
- `BoundsCheck.dst` must be an immutable temporary initialized by that statement only.

## Final-review amendments (lead's follow-up)

- A `While` whose head has no structural normal successor must have an empty body and
  `cond = Const(Bool(false))` (`E0918`); the loop then has no continuation, so nothing may
  follow it in its block (`E0907`). `build::while_exiting_head(head, invariants, decreases)`
  builds that shape.
- `ConstDef.value` must be a closed literal tree of type `ty` (new code `E0919`): integer and
  Boolean literals, `Struct`, `Array` (never `Repeat`), `Some`, `None`, `Variant` (and `()`
  for the unit type — not listed in the doc comment, accepted as the only literal of `()`),
  with `Coerce` of a base-typed literal at each scalar leaf of refined type. This replaces
  the earlier "typed initializer with explicit coercions" rule.
- A recursive spec function may not call itself inside the arguments of another self-call
  (`E0910`), in addition to the existing ban on self-calls in its `requires` and measure.
- Comparison chains (`Locals::chain`) and `s_all` build right-nested conjunctions in textual
  order, `c1 ∧ (c2 ∧ (… ∧ cn))` (was: left-nested). No sample's Core changed: the only chain
  in the samples (`binary_search`'s first invariant) has two comparisons, where both
  nestings coincide; all sample digests were compared before and after.
- `Lift` is rejected on an `int` operand; for a mixed `==`/`!=` it is accepted exactly on the
  non-`int` side (tested).

## Spec questions (and the reading implemented)

1. **Exact typing everywhere.** Operand types match exactly (refinements included) for
   operators, call arguments, constructor components, stores, spec function and lemma
   arguments and ghost `let` values; a refined operand of an arithmetic operator is weakened
   by `Coerce` first. Exceptions as in ch. 03 §3 (loans): a `Shared` loan may weaken a refined
   scalar to any type along its refinement chain; an array place may be lent at a slice
   formal with the same element type. An example argument for a slice parameter is an array
   value of any length (the length is the business of the `example` obligation).
2. **`Let` is "the first initialization on this path".** Implemented as: the destination is
   not *definitely* initialized at the `Let` (a local bound inside a loop body is re-bound on
   every iteration; an `if`-expression result may be `Let` in each arm). The same holds for
   `BoundsCheck` and `Call` destinations and `Switch` payload binders. Joins intersect over
   the structurally normal edges; nothing is pruned by constant folding.
3. **Temporaries.** `LocalOrigin::Temp` locals must be immutable, executable and not
   parameters; a `Call.dst` must be such a temporary initialized by no other statement.
4. **Wildcard arms.** A wildcard after arms that are already exhaustive is rejected
   (ch. 01 §2.3: unreachable arms are errors). A `Switch` listing every value of an 8- or
   16-bit type is exhaustive without a wildcard.
5. **Loans and ghost arguments.** For the aliasing rule of a call, locals mentioned by a
   ghost argument outside `old(·)` count as reads of their root (conservative reading of
   ch. 01 §4.3 rule 4, "every nested sub-expression of every argument").
6. **Contexts of `old`.** Allowed in `ensures` of a function and in specifications inside its
   body (ghost statements, loop invariants and measures, ghost arguments). Rejected in
   `requires`, function measures, spec functions, lemmas, refinement predicates, constants
   and examples. Inside `old` only parameters may occur and `result` may not.
7. **Spec function recursion.** A spec function may call itself only in its body (not in its
   `requires` or measure); `recursive` must equal "the body calls itself".
8. **Measures** may have type `int` or `nat`.
9. **Lapsed checks.** `Init` keeps one fact per checked index and range end of a `Vec` and
   one per checked variant. A fact ends when a write, exclusive loan or drop may reach its
   place, whatever the indices on the way are called, and when an index local in it is
   written. No obligation repeats these checks, so a fact kept too long is a soundness
   defect of the native certificate. `tests/stale_index.rs` in `kamotsu` and
   `formal/search` cover them from source.

## Requests

None.
