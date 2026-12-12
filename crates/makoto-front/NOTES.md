# makoto-front — notes

Front end of Makotoc: package loading, resolution, type and mode checking, constant
evaluation, Shimenawa, lowering to Core, validation, and the facts the driver needs. Diagnostic
codes `E0300`–`E0899` are catalogued and documented in `src/codes.rs`.

## Public API

```rust
pub fn check_package(files: &[(&str, &[u8])], options: &Options) -> Result<FrontOutput, Diagnostics>;
pub fn source_map(files: &[(&str, &[u8])]) -> SourceMap;      // same file numbering, for rendering
pub fn check_capabilities(output: &FrontOutput, granted: &BTreeSet<Effect>) -> Diagnostics;

pub struct Options { pub package: String, pub granted: Option<BTreeSet<Effect>> }
pub struct FrontOutput {
    pub program: Program,                       // makoto_validate::validate accepts it
    pub source_map: SourceMap,
    pub interfaces: Vec<ModuleInterface>,       // { module, spec_file: Option<String>, uses: Vec<String> }
    pub public_without_contract: Vec<QName>,
    pub effects: EffectFacts,                   // { per_fn: Vec<FnEffects{func, name, declared, charged}>, used, reachable }
    pub examples: Vec<ExampleFact>,             // { example, callee, callee_name, positive }
    pub references: refs::References,           // { items, references, declarations }; observation only
}
pub mod codes;
pub mod refs;
```

`refs::References` lists every item, every source-written reference that resolution allowed
(the occurrence's module, file role, span, enclosing top-level item and site: `use`, example,
declaration or body of an item), and the `mod` items of the root file. `Env::check_access`
records each allowed occurrence once, keyed by its span and target, whether or not the
resolution ran quietly, and nothing the checker decides reads the record. Kamotsu's R14
(`kotowari/05-toolchain.md` §3.2) is its only consumer.

Pipeline (`src/lib.rs`): `load` → `env` (collection, namespaces, imports) → definitions
(`types`, refinement predicates, `consts`, signatures; lazily, with cycle detection) →
bodies (`spec`, `exec`, `proof`, `items`) → Shimenawa over the lowered Core (`shimenawa`:
initialization and moves; call graphs) → module graph → assembly → `makoto_validate::validate`
(a failure is `E0890`, an internal compiler error carrying the validator's code and message)
→ facts → optional capability check.

### Payload enum ownership in 0.2

Source code needs `#[derive(Copy)]` to reuse a payload enum after passing it by
value. Shimenawa checks the source moves first. Compatibility also records the
source Copy status, so removing the derive is a breaking change.

Core records payload types and derives Copy structurally. During drop elaboration,
the front end uses the validator's existing Copy test for resource-free payload
enums. Where the source requires a move and Core requires a copy, it emits
`Operand::Copy`, including through arrays and `Option`. A copied `Option` uses
`Pattern::Some` for the payload arm. Fieldless enums, derived Copy enums and
values that own resources keep their previous lowering.

Ukehi generates the usual obligations from this validated Core. The conversion
adds no assumptions, proof rules or exemptions. Even when two source declarations
lower to the same Core, their spec-file bytes still determine their review digests.

## Spec questions (and the reading implemented)

Where a rule seemed to leave a choice, the stricter reading (reject) was taken.

1. **Package inputs.** Only paths ending in `.mkt` are sources; other paths (manifest, proof
   scripts) are ignored. A `.mkt` path outside `src/` or in a subdirectory of it is an error
   (`E0300`, nested modules). A module file that no `mod` declares (including a companion
   without its module) is an error (`E0306`), as the source inventory of ch. 05 §6.3 would
   reject it. A file with parse errors stops the check before resolution.
2. **Built-in names.** An item named like a console intrinsic (`print_int`, …) is an error
   (`E0331`) rather than a shadowing definition.
3. **Constants are order-independent.** "Previously defined constants" (ch. 01 §3.2) is read as
   "defined somewhere, without a cycle": constants are evaluated on demand and a cycle through
   constants, aliases, array lengths or refinement predicates is `E0402`. Constant expressions
   admit literals, constructors, constants, enum variants, operators, casts, projections,
   indexing, `len()`, `T::MIN/MAX`, `if`/`match` with constant conditions, and blocks with a
   tail only; no calls, statements, or bindings (a `Some(x)` pattern). An untaken branch and an
   unevaluated short-circuit operand are type-checked but not evaluated (no domain or
   refinement check). Evaluating `unreachable` is a domain error.
4. **Constant uses.** A use takes the expected type when it is an aggregate of the same erased
   shape (its leaf refinements are then decided at compile time for the value, and `Coerce`
   leaves appear in Core); otherwise the erased natural type (`const PS: [Pct; 2]` used with no
   expected type is a `[u8; 2]`). A scalar use is the base literal with an ordinary `Coerce`
   where a refinement is expected.
5. **Literal inference is local to an expression**: `let x = 1;` is `i32` whatever later
   statements do with `x`. In specifications, an untyped literal in `==`/`!=` takes the other
   operand's type (so `x == 300` with `x: u8` is a literal-range error), and `int` in
   arithmetic and ordered comparisons; a negative literal where `nat` is expected is an `int`
   literal under a `Coerce` (an obligation, not a compile error).
6. **No implicit lifting outside operators.** A machine integer is lifted to `int` only as an
   operand of arithmetic, ordered comparison, mixed `==`/`!=`, an index or range endpoint,
   a measure, or by `as int`. At an argument, `let` or field position the types must agree up
   to refinement (`nat` → `int` and refinement weakening are implicit `Coerce`s; `int` → `nat`
   and base → refinement are `Coerce`s with obligations); `u8` → `int` needs `as int`.
7. **`==` on arrays and slices in specifications** views both operands as sequences (`View`),
   also when the two types are identical; element types must be identical.
8. **Equality between a refinement and its base** (exec and spec, non-integer scalars in spec)
   weakens both operands to the base with `Coerce`.
9. **Refinement predicates** are closed over the base value and constants. In 0.1 they
   are quantifier-free and call-free. In 0.2 they may call spec functions and quantify
   over ranges. Each binder needs a range (`E0405`). A constant initializer must still
   allow the evaluator to decide each reached predicate (`E0472`).
10. **Refinement expansion into clauses** (ch. 02 §7, ch. 03 §1 rule 7). For every parameter of
    an exec function — all modes, ghost included — and for a result whose declared type is a
    named refinement (`Ty::Refined`; `nat` is not expanded): one clause per named refinement of
    its chain, from the base outward, the predicate instantiated with `self` := the value
    weakened (`Coerce`) to that refinement's base, binders renamed fresh. `requires`: parameters
    in order; `ensures`: the result first, then the `&mut` parameters in order. All expanded
    clauses precede the written ones; origin `Refinement`; span: the parameter (or the result
    type). Lemma, axiom and spec-function parameters are not expanded (they range over
    well-formed values).
11. **Clause origin** is `SpecFile` for clauses written in a `.spec.mkt` file (contract
    declarations, spec functions there) and `Inline` otherwise.
12. **Contract declaration matching** compares visibility, parameter names, order and modes,
    and the *resolved* types (transparent aliases expanded) and result type. `#[test]` may be
    on either. The implementation may state no clause, `uses` included.
13. **Sealed-interface references.** The rule is applied to the definition site of every name a
    spec file resolves (by `use` or by a qualified path `m::x`). The interface dependencies of a
    module (`ModuleInterface::uses`) are every other module that its spec file refers to,
    `use` items included even if unused (more dependencies only void attestations more often).
    Module-graph edges come from every reference from any file of a module to another module.
14. **`&mut`-call position** (ch. 01 §6.3): accepted as an expression statement and as the
    entire right-hand side of a `let`, a plain assignment or a compound assignment (the
    grammar's `AssignOp` includes them; ch. 01 §6.2 fixes the order: the old component is
    loaded first). The position propagates through parentheses, block tails and `if`/`match`
    branches of an expression that is itself in such a position; anything else is `E0655`.
15. **Unreachable code** (`E0735`): a statement or block tail after a statement that never
    completes normally; an operand after an operand that never completes; the branches of an
    `if`/`match` whose condition or scrutinee never completes; a non-empty body of a `while`
    whose head never completes (lowered with an empty body and `cond = false`).
16. **`decreases` without self-recursion** on a function, lemma or spec function is an error
    (`E0733`): Core requires it to be absent exactly then.
17. **Mutual recursion** through functions, lemmas or spec functions (requires, measures and
    bodies included) is `not supported in 0.1: mutual recursion` (`E0801`).
18. **Recursive spec functions**: a self-call inside another self-call's arguments, in the
    measure or in a `requires` clause, and a quantifier in the `requires` of a recursive spec
    function, are `E0734`.
19. **Effects and capabilities.** Komainu checks the *declared* effects of every package-defined
    function (tests and private functions included) against the grant. `EffectFacts::used` is
    the union of declared effects of all package functions; `reachable` the union over the
    functions reachable from `main` through calls; `charged` per function is what its calls
    charge (intrinsics and callees' declarations).
20. **`assert forall … by { … }`** is recognised only for an unparenthesised `forall` operand with
    a block hint; the guard is the left operand of a top-level `==>` of the body (else none).
    A parenthesised `(forall …)` with a block hint is an `AssertBy` of the quantified
    proposition.
21. **`ghost` on spec-function, lemma and axiom parameters** is rejected (`E0401`): it has no
    meaning there.
22. **Examples.** `example f(…) == ();` for a unit function is rejected: the admitted form omits
    the comparison (ch. 02 §10.2). An argument for a slice parameter is an array of any length.
    Arguments and outcomes are closed (no locals) and may call spec functions and use constants.
23. **`if`/`match` expression typing** unifies branches to the expected type, or to the first
    branch whose type is fixed; there is no widening between branches. A block that ends in
    `return` contributes no type.
24. **Specification `if` without `else`** is rejected (`E0605`).
25. **Ghost arguments and the loan rules** (ch. 01 §4.3 rule 4). A local mentioned by a ghost
    argument outside `old(·)` is treated like a **shared borrow** of its root (`Acc::Ghost` in
    the argument-list log): it is incompatible with a write, a move or an exclusive borrow of
    that root anywhere else in the same argument list, nested sub-expressions included, and
    the conflict is `E0652`, naming the ghost argument's parameter. Ghost arguments are
    evaluated at call entry, after every value argument, so without this rule
    `f(y, { y = 5; 0 })` with `fn f(ghost g: u32, x: u32)` would bind `g` to 5 although the
    source shows `y` before the write (accepted until 2026-12-02; not unsound, since Core,
    Ukehi and the back end agree on the order, but not the contract instance the source
    shows). A ghost mention next to a plain read or a shared borrow of the same root is
    accepted; a mention under `old(·)` (a parameter's entry value) is not an access.
26. **Casts** target plain machine integer types (`as Pct` is an error); a refined operand is
    weakened first. Specifications also allow `as int` and lift machine cast operands to `int`.
    Checked narrowing adds a domain obligation. Wrapping accepts arbitrary magnitudes.
27. **Ghost and proof `let` of a slice value** without annotation binds a `Seq<T>` (`View`):
    Core has no slice-typed locals except reference parameters.
28. **Field reads of rvalues** (`f().x`, `[1, 2][i]`) bind the value to a temporary first.
29. **Discarded values** are still evaluated: a pending operation is bound to a temporary (it may
    fault) and a discarded move still moves.
30. **Evaluation order and lazy reads.** A whole-local operand is read where it is consumed; when
    a later sibling operand may write a local (an assignment or a `&mut` borrow anywhere inside
    it), the earlier operand is first copied to a temporary, so evaluation stays strictly left
    to right (`x + { x = 10; 1 }` is `1 + 1`). Ghost arguments are the exception to source
    order — they are evaluated at call entry, after every value argument — and the loan rules
    make that unobservable: a root a ghost argument mentions cannot be written, moved or lent
    exclusively elsewhere in the same argument list (#25).
31. **Diagnostics** are sorted by file, position and code. A rejection always carries an error;
    a failure without one is reported as `E0890`.

## Requests

None: nothing in `makoto-base`, `makoto-core`, `makoto-validate` or the spec needs to change for
this crate. (The validator, the interpreter and `build::visit_spec` / `build::intrinsic_func`
are used as they are.)

<!-- BEGIN milestone 8 A -->
## Typed compatibility surface

`FrontOutput::surface` records the resolved declarations in the linked module namespace.
The extractor runs after Core validation while file roles, field access, transparent alias
targets and declaration references are still available. The two owner maps passed to
`surface::compare` qualify nominal identities and exports. Each must cover the entry module
and every linked module. The result preserves the OLD and NEW Core table indices separately.

`Comparison::breaks` contains the definite structural losses, `unknown` includes a reason
for each unestablished correspondence, and the two addition lists identify new exports
and modules. Callers use OLD test classification for policy coverage and apply the package
policy, example-count and exposure-route checks in the driver.

Each semantic entry carries a closure digest for OLD and, when available, one for NEW.
An aggregate exposed at a particular position has a `slot` within its public key, for
example `parameter/0` or `field/items`. Its digest follows the type at that position.
The normalized declarations use positional locals and logical binders, named fields and
variants, and typed constant trees. Edges follow the specification definitions, type
definitions, aliases and constants needed by the entry, including private and foreign
declarations. A deleted OLD sealed observation can still supply a request for its NEW target.
The technical contract and its declarations survive an edit confined to a source comment.

An executable function's result type is invariant (D-113). For example, a client
can assign to `let mut v = get();` in a loop and use the inferred refinement to prove
`v < 5` after the loop cut. Checking only that OLD members remain assignable accepts
a widening to `v < 10` and loses the client's proof. A changed result type closure
therefore requires two-way membership, including hidden fields of a returned struct.
Ghost bindings of specification results are immutable.

When a parameter, result, public field, alias target or refinement base changes source
type, compare the types again with refinements recursively replaced by their bases.
Structs and enums keep their nominal identities. A difference confined to refinements
of one base is `unknown` because the language can insert a coercion with a proof
obligation (D-114). A shared fixed-array reference becoming a slice reference also
stays open.

Compare a constant using the type of a constant use (D-115). A refined type erases
to its base, and arrays and options apply the same rule to their elements. A private
refinement reached only through an erased leaf introduces no invariant obligation.
Struct and enum types remain invariant. Changes confined to hidden constant values
or an unaligned private layout still need a value correspondence.

An OLD negative sealed example is reported as invalidated if its stated outcome
falls outside NEW's narrowed result type. The language requires a well-formed
outcome even for a negative example.
<!-- END milestone 8 A -->
