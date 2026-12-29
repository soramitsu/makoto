# 03 — Makoto Core

Makoto Core is the small, typed, first-order intermediate language to which every checked
program is lowered. **One Core program is the single input to the reference interpreter, to
Ukehi and to the back end.** A missing fault edge, a wrong evaluation order or a stale callee
binding in a private IR of one consumer is how a certificate goes green over a wrong program.
The three consumers share one representation and can still interpret it differently, which
is what differential testing between interpreter and back end is for.

Core is not a surface language. It has a canonical serialization, and its digest (the *Core
digest*) is recorded in the Ofuda. The data model below is the one implemented by the
`makoto-core` crate; names of types, variants and fields are the same there.

## 1. Design rules

1. **Evaluation order is explicit.** Every intermediate value is bound to a local. Operands
   are locals or constants. Short-circuit operators, `if`/`match` expressions and nested calls
   are lowered to statements, and a statement performs at most one operation. No consumer
   decides an order.
2. **Every statement is a site.** Each statement of an item — executable or ghost, nested
   ghost steps included — carries a *site*: a dense index within its item, plus the source
   span. Sites are the unit of obligation identity, fault identity, runtime-check identity
   and diagnostics (§3.1).
3. **Every fault has its own statement.** A bounds check is the statement `BoundsCheck` and
   nothing else: `Load` and `Assign` cannot fault. So the position of every fault relative to
   every effect is explicit in the statement order.
4. **Types are explicit and complete.** Every local and every specification expression
   carries its type. There is no inference left to do, and no implicit coercion: a change of
   scalar refinement is a `Coerce` node.
5. **Executable and erasable parts are syntactically separate.** Ghost statements and
   specification expressions can be deleted without touching executable statements.
6. **Names are resolved.** Functions, types, fields, variants, spec functions and lemmas are
   referred to by index, each with its fully qualified name for diagnostics. A local records
   its *origin* — a source binding with a shadow discriminator, or a numbered temporary —
   never a free-form name.
7. **Contracts are attached, already expanded.** Refinement sugar on scalar parameters and
   results is expanded into `requires`/`ensures` clauses; contract declarations from spec
   files are merged onto their implementations; the origin of each clause is kept. Lifting to
   `int` and array-to-sequence views are explicit nodes; a comparison chain is lowered to
   strict `Let` bindings of **all** its operands in textual order followed by the
   right-nested conjunction of the comparisons in textual order (`c₁ ∧ (c₂ ∧ (… ∧ cₙ))`). A bounded quantifier is *not* expanded: its endpoints stay on the
   binder, because the interpreter enumerates a bounded range and must report an unbounded
   quantifier as uncheckable.
8. **No implicit exit.** Every path through a function body ends in an explicit `Return`, in
   `Unreachable`, or in a fault. The front end lowers tail expressions and unit fall-through
   to `Return`.
9. **Constants are the front end's.** The front end evaluates and checks every constant at
   compile time; a use of a constant is replaced by its evaluated value. The declaration
   stays in `Program.consts`, used or not, as an informational record of that value: no
   consumer derives behaviour or obligations from it.

## 2. Structure

```
Program   := package, files: [path], types: [TypeDef], consts: [ConstDef],
             spec_fns: [SpecFn], lemmas: [Lemma], fns: [Func], examples: [Example],
             entry: FnId?

QName     := module, name                      -- "module::name"; the root module is `main`

TypeDef   := Struct { name, fields: [FieldDef], copy, span }
           | Enum   { name, variants: [name], span }
           | Refine { name, base: Ty, pred: Spec, span }   -- pred over SelfValue and constants
FieldDef  := name, ty
ConstDef  := name, ty, value: Spec, public, span           -- value: the evaluated constant

Ty        := Unit | Bool | Int(IntTy) | Array(Ty, n) | Slice(Ty) | Option(Ty)
           | Struct(TypeId) | Enum(TypeId) | Refined(TypeId)
           | MathInt | MathNat | Seq(Ty)                   -- specification only
IntTy     := U8 | U16 | U32 | U64 | Usize | I8 | I16 | I32 | I64

LocalDecl := origin: LocalOrigin, ty, ghost, mutable, span
                                               -- for a reference parameter, ty is the referent's
LocalOrigin := Source { name, shadow } | Temp(n)
Clause    := prop: Spec, origin: SpecFile | Inline | Refinement, span

Func      := name, public, test, inline_always?, clear_registers?, params: [Param], ret: Ty, locals: [LocalDecl],
             requires: [Clause], ensures: [Clause], decreases: [Spec],
             effects: [Effect], body: Block?, intrinsic: Intrinsic?, span
Param     := local: LocalId, mode: Value | Ref | RefMut | Ghost
Effect    := Io
Intrinsic := PrintInt | PrintUint | PrintBool | PrintStr | Println | ReadByte

SpecFn    := name, params: [LocalId], locals: [LocalDecl], ret: Ty, requires: [Clause],
             decreases: [Spec], body: Spec, recursive, sealed, public, span
Lemma     := name, params: [LocalId], locals: [LocalDecl], requires: [Clause],
             ensures: [Clause], decreases: [Spec], body: [GhostStmt]?, public, span
                                               -- body absent: an axiom
Example   := name, callee: FnId, args: [ExampleArg], outcome: Spec?, positive, span
ExampleArg:= before: Spec, after: Spec?        -- after: only for a RefMut parameter

Block     := [Stmt]
Stmt      := kind: StmtKind, site, span
StmtKind  := Let    { dst: LocalId, rv: Rvalue }
           | BoundsCheck { dst: LocalId, index: Operand, place: Place }
           | Assign { place: Place, src: Operand }
           | Call   { dst: LocalId?, callee: Callee, args: [Arg], ghost_args: [Spec] }
           | If     { cond: Operand, then_block: Block, else_block: Block }
           | Switch { scrutinee: Operand, arms: [SwitchArm] }
           | While  { head: Block, cond: Operand,
                      invariants: [Clause], decreases: [Spec], body: Block, unroll: bool }
           | Return { value: Operand? }
           | Unreachable
           | Ghost  (GhostKind)
SwitchArm := pattern: Pattern, body: Block
Pattern   := Some(LocalId?) | None | Variant(index) | Int(decimal) | Bool(b) | Wildcard
Callee    := Fn(FnId)

Rvalue    := Use(Operand) | Coerce(Operand)
           | Unary  { op: UnOp, arg: Operand }
           | Binary { op: BinOp, lhs: Operand, rhs: Operand }
           | Cast   { arg: Operand, to: IntTy, wrapping }
           | Load(Place) | Len(Place)
           | Struct { ty: TypeId, fields: [Operand] } | Array([Operand])
           | Repeat { elem: Operand, len } | Some(Operand) | None
           | Variant { ty: TypeId, index }
UnOp      := Neg | Not | BitNot
BinOp     := Add | Sub | Mul | AddWrap | SubWrap | MulWrap | Div | Rem
           | Shl | ShlWrap | Shr | BitAnd | BitOr | BitXor
           | Eq | Ne | Lt | Le | Gt | Ge

Operand   := Copy(LocalId) | Move(LocalId) | Const(ConstVal)
ConstVal  := Unit | Bool(b) | Int { value: decimal, ty: IntTy } | Bytes([u8])
Place     := local: LocalId, proj: [Proj]
Proj      := Field(index) | Index(LocalId)     -- Index takes a checked index
Arg       := Value(Operand) | Shared(Place) | Mut(Place) | Scratch(u32)

GhostStmt := kind: GhostKind, site, span       -- a nested ghost step, or a step of a lemma body
GhostKind := Assert { prop: Spec, hint: Hint }
           | AssertBy { prop: Spec, steps: [GhostStmt] }
           | AssertForall { binders: [Binder], guard: Spec?, prop: Spec, steps: [GhostStmt] }
           | Assume { prop: Spec }
           | Let { dst: LocalId, value: Spec }
           | LemmaCall { lemma: LemmaId, args: [Spec] }
           | If { cond: Spec, then_steps: [GhostStmt], else_steps: [GhostStmt] }
           | Match { scrutinee: Spec, arms: [GhostArm] }
GhostArm  := pattern: SpecPattern, steps: [GhostStmt]
Hint      := Auto | Arith | Bits | Compute | Unfold([SpecFnId])

Spec      := kind: SpecKind, ty: Ty, span
SpecKind  := Local(LocalId) | Bound(BoundId) | SelfValue | Result | Old(Spec)
           | Int(decimal) | Bool(b) | Unit | IntMin(IntTy) | IntMax(IntTy)
           | Lift(Spec) | Coerce(Spec) | Not(Spec) | Neg(Spec)
           | Binary(SpecBinOp, Spec, Spec)
           | Machine(MachineOp, IntTy, [Spec])
           | Field(Spec, index) | View(Spec)
           | SeqLen(Spec) | SeqIndex(Spec, Spec) | SeqUpdate(Spec, Spec, Spec)
           | SeqSubrange(Spec, Spec, Spec) | SeqPush(Spec, Spec) | SeqConcat(Spec, Spec)
           | SeqEmpty | SeqLit([Spec])
           | Call(SpecFnId, [Spec])
           | If(Spec, Spec, Spec) | Match(Spec, [SpecArm]) | Let(Binder, Spec, Spec)
           | Forall([Binder], Spec) | Exists([Binder], Spec)
           | Struct(TypeId, [Spec]) | Array([Spec]) | Repeat(Spec, len) | Some(Spec) | None
           | Variant(TypeId, index)
SpecBinOp := Add | Sub | Mul | Div | Mod | Eq | Ne | Lt | Le | Gt | Ge
           | And | Or | Implies | Iff
MachineOp := BitAnd | BitOr | BitXor | BitNot | Shl | ShlWrap | Shr | Cast | CastWrap
           | AddWrap | SubWrap | MulWrap
Binder    := id: BoundId, name, ty: Ty, range: (Spec, Spec)?
SpecArm   := pattern: SpecPattern, body: Spec
SpecPattern := Some(Binder?) | None | Variant(index) | Int(decimal) | Bool(b) | Wildcard
```

Notes on the model:

- **Parameters and locals.** `Func.params` are in declaration order, each naming an entry of
  `locals` and its mode. For `Ref` and `RefMut` the local's type is the referent's and,
  inside the body, the local denotes the referent. A `Value` parameter is an immutable
  binding. `Ghost` parameters are erased and supplied through `Call.ghost_args`, in
  parameter order. Locals list parameters first, then source locals and temporaries. A
  `Source` origin carries the identifier and a `shadow` discriminator — 0 for the first
  binding of that identifier in the item, then 1, 2, … in lowering order; `Temp(n)` is the
  item's `n`-th temporary, from 0 in lowering order. Generated names derive from the origin
  (appendix A1 §2), so a source identifier can never collide with a temporary.
- **Statements.** `Let` is the first initialization of `dst` on its path; every `Rvalue`
  occurs in a `Let` and nowhere else. `Assign` stores into a place of an initialized root,
  or re-initializes a whole local when the projection is empty; it cannot fault.
  `While.head` is the block that computes the loop condition; it runs before every test of
  `cond`, so the condition may contain calls and faultable operations; `invariants` and
  `decreases` are stated of the state before `head` runs. `While.unroll` records the
  optional release hint. It defaults to false and is omitted from canonical Core when false.
  A ghost statement in an executable
  block is **one** statement: `StmtKind::Ghost` holds the `GhostKind` directly and uses the
  enclosing `Stmt`'s site and span. `GhostStmt` — with its own site and span — is a step
  nested inside another ghost statement, or a step of a lemma body.
- **Bounds checks.** `BoundsCheck { dst, index, place }` evaluates `index` (type `usize`),
  faults with class `bounds` unless it is below the length of the array or slice `place`,
  and then initializes `dst` (type `usize`) with it. `dst` is a **checked index** for
  exactly that place, and `Proj::Index` accepts only a checked index for the place it
  projects. Lengths never change, so the check stays valid wherever `dst` is definitely
  initialized. For an indexed assignment the front end emits the `BoundsCheck` **before**
  the statements of the right-hand side — which fixes the order of the fault relative to the
  right-hand side's effects — and, for a compound assignment, a `Load` of the old component
  after the check and before the right-hand side. In 0.1 elements are scalars, so an `Index`
  is always the last projection of a place.
- **Calls.** Value arguments are already-evaluated operands. `dst` is present exactly when
  the callee's return type is not `()`, and is then a fresh, owned, executable temporary of
  exactly that type, initialized nowhere else — also when the source discards the result.
  Storing the result into a source place is a separate, later `Assign`, performed on the
  root as it is after the call's write-back.
- **Coercions.** `Rvalue::Use` copies or moves an operand whose type is exactly the type of
  `dst`. `Rvalue::Coerce` and `SpecKind::Coerce` are the value-preserving changes of scalar
  refinement, including `int` to `nat`: the two types have the same **erased scalar base**
  and their refinements differ. The erased scalar base (`Ty::base`) recursively removes
  named refinements and maps `nat` to `int`. `Coerce` compares erased bases and uses the
  original types to enumerate the missing predicates: every predicate the destination type
  has and the operand's type lacks is a `refinement` obligation at that node, base to
  outermost, `nat` contributing `0 ≤ value`; dropping refinements raises nothing. These are
  the only coercions of the surface language. Aggregates that differ in an element
  refinement are distinct types and are never coerced.
- **Operators.** Both operands of a binary operator have the same integer type, except that
  the right operand of a shift is `u32`. `Add Sub Mul Neg Shl` are checked; `Div` and `Rem`
  truncate; `Eq`/`Ne` are structural, on any Copy type; `Lt Le Gt Ge` are numeric. Logical
  `&&` and `||` do not exist in executable Core. Executable operators (`BinOp`) and
  specification operators (`SpecBinOp`, `MachineOp`) are distinct: `BinOp::Div` truncates,
  `SpecBinOp::Div` is Euclidean.
- **Reads.** `Load` reads a Copy component of a place, or a whole Copy local. A non-Copy
  value is read only by `Operand::Move` of a whole owned local.
- **Constants.** Integer constants and integer patterns are decimal strings, so that every
  `u64` value survives canonical JSON. `Bytes` is a string literal's bytes and occurs only
  as the argument of `PrintStr`. Constants are entirely the front end's responsibility. It
  evaluates each initializer at compile time with the executable semantics of its operators;
  a reached domain failure is a compile-time error, and so is any refinement predicate met
  during evaluation — in strict evaluation order, including the element of a zero-length
  repeat and a constructor field that a projection later discards — that evaluates to false
  (refinement predicates are quantifier-free, so on closed values they are decided by
  evaluation). **A constant declaration raises no proof obligation**, and `ConstDef` is
  informational: no consumer of Core derives behaviour or obligations from it.
  `ConstDef.value` is the evaluated constant as a closed literal tree of type `ty`: integer
  and Boolean literals, `Struct`, `Array` — always `Array`, never `Repeat`, also for an
  empty or repeated array — `Some`, `None`, `Variant`, with a `Coerce` at each scalar leaf
  whose type is refined. A *use* of a constant is lowered to that same literal tree at the
  use site: scalar leaves at their erased base types, with an ordinary `Coerce` wherever the
  expected type is refined, which raises its obligation at that use like any other
  coercion; in executable Core the needed temporaries are allocated in left-to-right
  postorder with the use-site span. There is no constant-reference operand and no generated
  definition in the logic.
- **Inlining.** The `inline_always` code generation flag is true on a nonrecursive executable
  definition marked `#[inline(always)]`. Its default is false and canonical Core omits the
  field at that value.
- **[0.2] Register clearing.** The `clear_registers` code generation flag is true on an
  executable definition marked `#[clear_registers]` (D-212). Its default is false and
  canonical Core omits the field at that value, so the Core of every other function, and its
  digest, is unchanged. A function with it has no `inline_always` and is not an intrinsic
  record. It has no logical meaning: no obligation, contract or proof rule refers to it. It
  binds the native code generator (ch. 05 §11): the function is never inlined and each of its
  returns clears the caller-saved registers that do not hold the result.
- **Intrinsics** are `Func` entries with `intrinsic` set, no body, effect `Io`, no clauses
  and a fixed result. The five output records return `()` and come first in `fns`,
  in `Intrinsic` order. Checked input uses one additional `ReadByte` record with
  zero parameters and result `Option<u8>`. Each intrinsic has the
  reserved Core module `@builtin`, its source name of ch. 01 §6.4 (`print_int`, …),
  `public = true`, `test = false` and `Span::DUMMY`; its sole typed parameter, when it has
  one, is local 0 with origin `Source { name: "x", shadow: 0 }`, `ghost = false`,
  `mutable = false` and `Span::DUMMY`. `PrintInt`, `PrintUint` and `PrintBool` have one `Value` parameter of
  type `i64`, `u64` and `bool`; `Println` has none. `PrintStr` has **no ordinary typed
  parameter** (`params` is empty): its sole accepted argument list is
  `[Value(Const(Bytes(bytes)))]`, with no ghost arguments, and it is validated and executed
  by the intrinsic rule.
- **Specification expressions.** In `Local`, a reference parameter denotes its referent; in
  an `ensures` clause a `RefMut` parameter denotes its final value and every other parameter
  its entry value. `Old(e)` is all of `e` in the entry snapshot; the locals inside it are
  parameters and `Result` does not occur inside. `Lift` views a machine integer (or a
  refinement of one, or `nat`) as `int`; it is never applied to an operand that already has
  type `int`. For a mixed `==`/`!=` between integer-like scalars, exactly one `Lift` is
  inserted on each operand whose type differs from `int`, and an operand that is already
  `int` is kept unchanged. `View` views an array or slice as `Seq`.
  Arithmetic and order comparisons of `SpecBinOp` take `int` operands; `Eq`/`Ne` take two
  operands of one type. `Machine` operations keep their machine meaning at the given
  `IntTy`. The unary `Cast` and `CastWrap` take a lifted `MathInt` operand. The former
  requires representability. The latter keeps the low bits at the destination width.
  Typed binders range over the well-formed values of their types (ch. 04 §2.2). A
  binder written `i in lo..hi` — in a `forall`, an `exists` or an `assert forall` — has type
  `MathInt` and carries `range = (lo, hi)`: both of type `int`, evaluated once in the scope
  of the preceding binders of the same quantifier; `range` is absent for typed binders,
  `let` and patterns. `Binder.name` is the source name and need not be unique (`id` is); the
  synthetic binders that hold the operands of a lowered comparison chain are all named
  `chain`.
  `Repeat(elem, len)` is `[elem; len]`: `elem` is evaluated, and owes its well-definedness,
  exactly once, also when `len` is 0.
- **Examples.** `Example.name` is `module::@example<k>`, `k` counting the module's examples
  from 1 in textual order; `@` cannot occur in a source identifier, so the name cannot
  collide with an item. `args` has one entry per parameter of the callee, in order, ghost
  parameters included; `outcome` is the returned value, absent when the callee returns `()`.
- **Entry.** `entry` is the root module's `main`. It is always present in a valid 0.1
  program; it is optional in the type so that partial programs can be built in tests.

## 3. Well-formedness

A Core program handed to any consumer MUST satisfy, and each consumer MAY assume:

- **Typing.** It is type-correct, with operand types matching operator and parameter types
  exactly, and every change of scalar refinement written as `Coerce`. `Operand::Copy` reads
  a local of Copy type and `Operand::Move` one of non-Copy type. `Load` reads a Copy
  component or a whole Copy local. The destination of `Rvalue::None` and the scrutinee of
  each `Switch` determine the types their patterns and payloads need.
- **Initialization.** Every local is definitely initialized before use and never used after
  a `Move` until re-initialized as a whole; reference parameters are never moved;
  initialization at a join is the intersection over incoming normal edges, which are
  structural and never pruned by constant folding. A temporary is immutable, executable,
  not a parameter, and assigned exactly once. The destination of a `Let` — likewise of a
  `BoundsCheck`, of a call, and a `Switch` payload binder — is not *definitely* initialized
  where it is bound: a local bound in a loop body is bound again on every iteration, and the
  result local of a lowered `if` expression is bound in each arm.
- **Exits.** Every path through a function body ends in `Return`, `Unreachable` or a fault.
  `Return.value` is absent exactly when the function returns `()`. No statement follows, in
  the same block, a statement that never completes normally (`Return`, `Unreachable`, an
  `If`/`Switch` all of whose arms never complete normally, or a `While` whose `head` has no
  normal successor).
- **Checked indices.** The `dst` of a `BoundsCheck` is a temporary of type `usize`, assigned
  by that statement only, and `place` has array or slice type. Every `Proj::Index(l)` names
  the `dst` of a `BoundsCheck` whose `place` is exactly the place projected — the same root
  and the same projections — and is the last projection of its place.
- **Loans.** A place in `Arg::Shared` or `Arg::Mut` consists of a root and field projections
  only. Writability and definite initialization are checked on the **root**: the root of a
  `Mut` place is a `mutable` local or a `RefMut` parameter. The type is checked on the
  **entire projected place**, after expanding transparent aliases, against the formal's
  referent type: `Mut` requires equality, refinements included; `Shared` also permits the
  scalar refinement weakening of ch. 01 §4.3; either mode permits a whole `[T; N]` place at
  a `[T]` formal with identical `T`. For each borrow occurrence, all *other* accesses to its
  root in the complete argument list are inspected: a shared loan is incompatible with a
  move or an exclusive loan of that root; an exclusive loan with every other occurrence of
  it; a move with every other occurrence of it. (Writes during argument evaluation cannot
  occur: value arguments are operands.) A `Scratch(capacity)` argument creates disjoint
  zeroed storage for one ordinary call's `RefMut [u8]` parameter in a checked native
  `io` body. Its constant capacity is in `1..=67108864` bytes. The call releases this
  storage on return; allocation failure terminates the checked native execution.
- **Calls.** `Call.dst` is present exactly when the callee returns a non-unit type; it is a
  non-ghost temporary of exactly that type, assigned by that statement only. `ghost_args`
  has one entry per `Ghost` parameter, in order. A call of `PrintStr` has exactly the
  argument list `[Value(Const(Bytes(_)))]`, and `Bytes` occurs nowhere else.
- **Writes.** `Assign` targets a `mutable` local or a `RefMut` parameter. A local of slice
  type is never the target of a whole (empty-projection) `Assign`. A `Value` or `Ref`
  parameter is never assigned.
- **Branches.** `Switch` arms are exhaustive and non-overlapping except for a final
  `Wildcard`, which matches the complement of the arms before it. A `Wildcard` after arms
  that are already exhaustive is ill-formed; a `Switch` that lists every value of an 8- or
  16-bit type is exhaustive without one.
- **Effects and calls.** Every function's effect set contains its callees'; `effects` is
  sorted without duplicates. The call graph is acyclic apart from direct self-recursion;
  `Func.decreases` and `Lemma.decreases` are non-empty exactly when the item calls itself,
  `SpecFn.decreases` exactly when `recursive`; every `While` has a non-empty `decreases`.
  In a recursive `SpecFn` no self-call occurs inside the arguments of another self-call, in
  `decreases` or in a `requires` clause.
- **Ghost.** Ghost locals are assigned only by ghost `Let` and read only inside `Spec`. No
  executable operand, place or condition mentions a ghost local.
- **Loops.** `invariants` and `decreases` of a `While` mention only locals definitely
  initialized before `head` on every edge. If `head` has no structural normal successor
  (every path through it ends in `Return` or `Unreachable`), the `While` has an empty `body`
  and `cond = Const(Bool(false))`: a non-empty source body in that position is structurally
  unreachable, and the loop has no condition read, body edge, back edge or continuation.
- **Binders.** `BoundId`s are unique within their item. A binder has a `range` only in a
  `SpecKind::Forall`, a `SpecKind::Exists` or a `GhostKind::AssertForall`, and then has type
  `MathInt`; its endpoints mention only the preceding binders of the same quantifier and
  what is in scope outside it.
- **Specifications.** A measure has type `int` or `nat`. `old` occurs only in a function's
  `ensures` and in the specifications inside its body; inside it only parameters occur, and
  never `result`. A local mentioned by a ghost argument outside `old` counts as a read of
  its root for the loan rule. An `Example` argument for a slice parameter is an array value
  of any length. A `ConstDef.value` of type `()` is the unit literal.
- **Entry.** `entry` is `Some` of the root module's `main`, which has no parameters, no
  `requires`, and result `()` or `u8`.
- **Sites** are numbered as in §3.1.

`makotoc` validates these after lowering; a failure is an internal compiler error, never a
user diagnostic.

### 3.1 Sites and obligation identity

Within an item, sites number **every statement** — executable and ghost alike, nested ghost
steps included — densely from 0 in pre-order: a compound statement before the statements
nested in it; for `If`, the statement, then `then_block`, then `else_block`; for `Switch`,
the statement, then the arms' bodies in order; for `While`, the loop, then `head`, then
`body`; for `AssertBy` and `AssertForall`, the statement, then its steps; for ghost `If` and
`Match`, the statement, then its branches in order. A ghost statement in an executable block
is counted once.

An obligation — and equally a fault and a runtime check — has the identity

```
<module>::<item>#s<site>.<class>.<n>      raised by the statement at <site>
<module>::<item>#d.<class>.<n>            raised by the item's declaration
```

where `<n>` counts from 1 among the obligations of that class raised by that statement
(resp. by that declaration), in the order in which the rule for it lists them (ch. 04 §2).
A statement raises all its obligations at its own site — a loop's back-edge obligations
included — wherever in an execution they arise. Declaration obligations are the
well-definedness of clauses and measures, a spec function's body, result and the descent of
its self-calls, a refinement predicate, a lemma's conclusions, and an example's goals. (A
constant's declaration raises none.) For an
example the item component is `@example<k>`. These spellings are used unchanged in faults,
proof scripts, the lock, evidence and Ofudas.

## 4. Semantics

### 4.1 Values and state

Values: unit; Booleans; integers tagged with their machine type; arrays (fixed-length
sequences of values); struct values (field tuples); enum variants; `Some(v)`/`None`. There are
no addresses: Core has value semantics throughout.

A *frame* maps each local to a value or to ⊥ (uninitialized or moved), and holds an immutable
**entry snapshot** of its parameters. A reference parameter is a frame entry that **aliases a
place in the caller's frame**: reading it reads that place, assigning it writes that place.
A frame is *well-formed* when every parameter value is well-formed at its type and every
`RefMut` referent is disjoint from the storage of every other argument. Under that condition
aliasing is observationally the same as copy-in/copy-out, which is the reading Ukehi uses
(ch. 04 §2.4); the interpreter may implement either.

A *slice* argument refers to a whole array or a call-scoped byte allocation together with
its length. The length never changes during its lifetime.

### 4.2 Execution

Statements execute in order. The outcome of executing a block in a frame is one of: *normal*
(updated frame), *return(v)*, or *fault(id)*. These outcomes propagate through every
enclosing block, loop heads included. A fault's identity is that of the obligation it
violates — originating item, site, class and ordinal (§3.1) — and it is carried unchanged
through every caller; the source span is obtained from it.

- `Let` evaluates its `Rvalue` and stores the result. `Move(l)` reads `l` then sets it to ⊥.
  `Coerce` yields its operand's value.
- `Unary`, `Binary` and `Cast` compute per ch. 01 §6.1; outside the domain the outcome is a
  fault at the enclosing statement's site, with the class and ordinal of the violated domain
  condition (a checked `Shl` has two: its `shift` count, then its `overflow` fit).
- `BoundsCheck` evaluates `index`; if it is not below the length of `place` the outcome is a
  `bounds` fault; otherwise `dst` is initialized with it.
- `Load` reads the component at its place; `Assign` replaces the component at its place in
  the root **as it is when the statement executes**, preserving every sibling. Neither can
  fault: an `Index` projection holds a checked index.
- `Call` binds arguments in order — value arguments were evaluated by earlier statements —
  takes its loans, creates the callee frame (value parameters bound to values, reference
  parameters aliased to places, the entry snapshot taken), and executes the callee body;
  `return(v)` stores `v` in `dst`; a fault propagates. A console output operation appends bytes (ch. 01 §6.4)
  and completes with unit. `ReadByte` consumes the next response in the Core input
  stream. Its result is `Some(b)` when that response supplies the byte `b`, or `None`
  for clean EOF. A finite response stream is treated as continuing with EOF once
  exhausted. The host may block before supplying a response or abort on an input
  error. `E-INPUT` records the condition for each native read to complete in one
  of the two modeled ways (ch. 00 §4.2).
  A scratch actual allocates a fresh zero-filled byte slice of the declared length. Its
  loan ends and its storage is discarded at return. `os_wipe` sets every byte of its
  sole mutable argument to zero and returns zero.
- `If` and `Switch` choose a branch; arms are tried in order. `While` executes `head`; if
  `cond` is false it completes normally; otherwise it executes `body` and repeats.
- `Return` yields *return(v)*, with unit for an absent value. `Unreachable` yields an
  `unreachable` fault.
- `Ghost` statements have no effect on execution. (The interpreter may *check* them; a
  failed check is a reported contract violation, distinct from a fault.)

An execution of a program is the execution of a call to its entry function. Its *observable
behaviour* is the bytes of the output stream and the outcome: the exit status — 0 for a unit
result, the returned byte for a `u8` result — or the fault's identity.

### 4.3 Contracts in the semantics

`requires`, `ensures`, invariants and ghost statements do not influence execution. The
correctness statement of G-Core (ch. 00 §3) is, for every **package-defined function**: for
every well-formed entry frame satisfying `requires`, every admissible value of its ghost
parameters and every stream of byte or EOF responses, execution terminates normally without a fault, by a
`Return` yielding *return(v)*; every assertion and invariant is true where it is observed;
storage of the caller changes only within the `RefMut` referents, input is consumed and output
is appended only by declared effects, and `v` and the final referents are well-formed at their
types and satisfy `ensures` read against the entry snapshot. The five output records exist in
every program. `PrintStr` gets its literal bytes from the call instruction. `ReadByte` takes
its response from the current input stream and returns a well-formed `Option<u8>`. Each
intrinsic's `Io` effect is charged to the invoking function and must lie within the package's
capability grant. Ukehi's obligations (ch. 04 §2) are a set of
propositions whose joint truth implies that statement for every function, by induction over
the call graph and over each recursive function's measure; in the bootstrap this implication
is argued on paper and trusted, and at stage S1 it is a kernel-checked theorem over a
formalization of exactly this section.

## 5. Canonical form and digest

The canonical serialization of a Core program is the serialization of the data model of §2 —
with exactly the record and variant shapes of the `makoto-core` crate's serde
representation, named fields included — encoded as Makoto canonical JSON (ch. 05 §6.1). It
includes every field: types and modes, ordered parameters, clauses with their origins, the
origins of locals, the numbering of locals, bound variables and sites, and spans, each a
file index and two byte offsets. Values that can exceed the signed 64-bit range are decimal
strings.

The numbering that feeds it is fixed:

- **Files** are numbered by the byte order of their package-relative UTF-8 paths; `files`
  lists the paths in that order.
- **Item tables** (`types`, `consts`, `spec_fns`, `lemmas`, `fns`, `examples`) are each
  populated in module order — the root module, then the declared modules in the order of
  their `mod` declarations — and within a module in the fixed role order of its files
  (`.spec.mkt`, then `.mkt`, then `.proof.mkt`), by byte offset of the declaration. A
  contract declared in a spec file and merged onto its implementation is ordered by the
  declaration in the spec file. The five output intrinsic records precede all user
  functions in `fns`, in the order of `Intrinsic`, with the field values fixed in §2. When a package
  uses checked input, lowering appends its `ReadByte` record after the user functions.
- **Locals, temporaries, shadow discriminators and bound variables** are allocated in
  left-to-right lowering order, generated exits included. A lowered comparison chain
  allocates one synthetic binder per operand in textual order, each named `chain`, and its
  synthetic `Let` carries that operand's span; the `BoundId` distinguishes the occurrences.
- **Synthetic spans.** `Span::DUMMY` is the reserved span of records that have no source
  text; it is never an index into `Program.files`.

The Core digest is the digest of kind `core` over those bytes. `makotoc emit-core` prints the
canonical serialization. Two toolchain builds of the same version MUST produce byte-identical
Core for the same sources.

## 6. Core extensions [0.2]

The services profile (ch. 09) adds the constructs below to the data model of §2. Everything
else in 0.2 desugars to Core that §2 and this section define: generics (monomorphised),
traits, tuples, `Result`, methods, closures and function values (defunctionalised), `for`,
`?`, `String` and the collections (ch. 01 §8). Core stays **monomorphic**. It has no type
variables, trait dictionaries, function pointers or coroutines (D-165).

Ground truth: the 0.1 crate already has `Intrinsic::Host(HostOp)` and `Arg::Scratch`.
§2 lists neither, and both are described by ch. 01 §6.4 and the notes above. This section
treats them as part of the 0.1 model.

### 6.1 Additions to the data model

```
IntTy     += U128 | I128

Ty        += BigInt | BigUint
           | Box(Ty) | Vec(Ty) | Shared(Ty) | Mutex(Ty) | Atomic(Ty) | Task(Ty)
           | MathMap(Ty, Ty) | MathSet(Ty)                  -- specification only

TypeDef   :  Struct { name, fields, copy, linear?, origin?, span }
                                               -- linear: default false; origin: Tuple | Closure | FnType | Instance, default absent
           | Enum   { name, variants: [name], payloads?: [[Ty]], origin?, span }
                                               -- payloads: one list per variant, absent when all are empty
           | Refine { name, base: Ty, pred: Spec, span }    -- base may now be an aggregate (§6.3)

Func      += partial?                          -- default false
           , trait_contract?: { requires: [Clause], ensures: [Clause] }
Effect    := Io | Alloc | Fs | Net | Time | Rand | Env | Thread     -- declaration order is the sort order
Intrinsic += Host(HostOp) | Heap(HeapOp) | Sync(SyncOp) | PrintBigInt | PrintBigUint
ConstVal  += BigInt { value: String, unsigned: bool }

StmtKind  += Break    { depth: u32 }
           | Continue { depth: u32 }
           | VariantCheck { place: Place, variant: u32 }
           | RangeCheck   { place: Place, lo: Operand, hi: Operand, lo_dst: LocalId, hi_dst: LocalId }
           | Drop     { place: Place }
           | Spawn    { dst: LocalId, callee: FnId, args: [Operand] }
           | WithLock { dst: LocalId?, mutex: Place, callee: FnId, args: [Arg] }

Rvalue    += Tag(Place)                        -- result type u32
           | Unbox(Operand)                    -- operand: Move of a Box<T> local; result T
           | Unpack(Operand)                   -- Move of a single-field linear struct
           | Variant { ty, index, fields?: [Operand] }   -- fields absent when empty

Pattern   += Bind { variant: u32, binds: [LocalId?] }    -- on an owned or Copy enum or Option scrutinee

Proj      += Deref                             -- Box<T> or Shared<T> to T
           | Variant(u32)                      -- enum or Option place to its payload record
           | Range(LocalId, LocalId)           -- checked lo and hi: [T] / [T; N] / Vec<T> to [T]

Arg       += Const(u32)                        -- shared loan of package constant number n

SpecKind  += MapEmpty | MapInsert(Spec, Spec, Spec) | MapRemove(Spec, Spec) | MapGet(Spec, Spec)
           | MapDom(Spec) | SetEmpty | SetInsert(Spec, Spec) | SetRemove(Spec, Spec)
           | SetContains(Spec, Spec) | SetLen(Spec) | Tag(Spec) | Capacity(Spec)
           | Variant(TypeId, index, [Spec])    -- payload operands, absent when empty
           | BigBits(MachineOp, [Spec])        -- BitAnd | BitOr | BitXor | BitNot | Shl | Shr
SpecPattern += Bind { variant: u32, binders: [Binder?] }
```

**Canonical-form rule.** Every new field above that has a default (`linear`, `origin`,
`payloads`, `partial`, `fields`) is omitted from canonical Core at its default. New
enumeration variants serialize as new tags. A program that uses no 0.2 construct therefore
has exactly its 0.1 bytes and digest. A 0.2 toolchain MUST pass the golden-Core test of
ch. 06 §5 item 6 unchanged, and the Core digests of the seven acceptance packages and
`libraries/norito` MUST be byte-identical under the 0.1 and 0.2 front ends (fixture
S2-22, ch. 09 §4).

**Instance and synthetic names.** Item names stay `QName { module, name }`. A monomorphised
item's `name` is its source name followed by the canonical type arguments in angle
brackets, separated by `,` with no spaces: `swap<u64>`, `Pair<u8,main::Key>`. A canonical
type argument is written with scalars by keyword, nominal types as
`module::Name` with their own arguments, `[T;N]`, `[T]`, tuples as `(A,B)`, and
`Box<T>`, `Vec<T>`, `Shared<T>`, `Mutex<T>`, `Atomic<T>`, `Task<T>`. An impl method is
named `<Type as module::Trait>::method`, and an inherent method `Type::method`. A
closure's environment struct and body function are named
`<enclosing item>::{closure#k}`, with `k` counting closures from 0 in pre-order within the
item. A function type's defunctionalised enum is named `{fn#d}` and its dispatch function
`{fn#d}::call`, where `d` is the first 16 lower-case hex digits of the digest of the
function type's canonical text. These names are injective (`<`, `{`, `#` and spaces cannot
occur in identifiers). Appendix A1 §2 encodes them like any other name. Instances are
created in the order of first demand during lowering, which is deterministic. The item
tables of §5 place each instance at the position of its generic declaration, ordered by
canonical name among instances of one declaration.

### 6.2 Notes on the additions

- **Integers.** `U128` and `I128` follow §2 and ch. 01 §6.1 unchanged, with
  `2^128` and `2^127` bounds. Integer constants remain decimal strings.
- **Arbitrary precision.** `BigInt` and `BigUint` are distinct executable
  Copy scalars. `ConstVal::BigInt` holds canonical decimal text, with
  `unsigned = true` for `BigUint` and `false` for `BigInt`. A negative
  unsigned literal is invalid. `SpecKind::Int` uses the same spelling at
  the declared type, and `Lift` preserves its value as a mathematical integer.
  `Binary` admits same-type comparisons and the arithmetic, bitwise and shift
  operations of ch. 01 §8.3 with no wrapping form. A shift count is a `u32`
  and raises no `shift` obligation. `Unary` admits negation and `BitNot` of
  `BigInt`. `SpecKind::BigBits` is the same bitwise operation or shift in a
  specification. It has the type of its first operand and no machine width.
  A `Switch` or `Match` on either type takes canonical decimal patterns and
  needs a wildcard arm. A conversion to a different
  big integer type from an executable integer uses `Coerce` after weakening
  any refinements. A conversion to a machine type uses `Cast` with
  `wrapping = false`. Subtraction in `BigUint` and conversion to `BigUint`
  require nonnegative results (`overflow`). Division and remainder require
  nonzero divisors (`div_zero`).
- **Big integer output.** Each call to `print_bigint` or `print_biguint`
  uses the matching optional `@builtin` record with one value parameter
  `x: BigInt` or `x: BigUint`, a unit result, effect `io` and no contract.
  Each used record appears once in name order after the user functions.
  The five fixed output records keep their original ids.
- **Heap types.** `Box(T)`, `Vec(T)` and `Shared(T)` are owned, non-Copy types with value
  semantics (§6.4). `Mutex(T)` and `Atomic(T)` are non-Copy and may be locals, fields,
  payloads and elements. Their content is reached only by `WithLock` and the atomic
  intrinsics, and never by a projection. `Atomic(T)` requires `T` to be a machine integer type or
  a refinement of one. `Task(T)` is the handle of a spawned task. It is
  linear (§6.3). `MathMap` and `MathSet` are specification types, like `Seq`.
- **Enums.** `payloads[k]` lists the field types of variant `k`. `Rvalue::Variant`
  supplies exactly those fields as operands. A variant's payload is addressed as a record
  by `Proj::Variant(k)`, followed by `Proj::Field(i)`. `Option(T)` is the built-in enum
  with variants `None` (0) and `Some` (1), payload `[T]`. `T` may now be any executable
  type.
- **Tags and variant checks.** `Tag(p)` reads the variant index of the enum or `Option`
  at place `p` without moving it. `VariantCheck { place, variant }` faults with class
  `variant` unless the place holds that variant. A `Proj::Variant(k)` on place `p` is
  valid only where a `VariantCheck { place: p, variant: k }` dominates it and has not
  lapsed (§6.3). The front end lowers `match` on a non-moved place to `Tag`, a
  `Switch` on the tag, and a `VariantCheck` at the head of each arm that projects. Ukehi
  discharges the check from the arm's fact. Checked native builds keep the guard, with
  exit status 106, and release builds erase it.
- **Binding patterns.** `Pattern::Bind { variant, binds }` matches a scrutinee operand
  that is moved, or copied when Copy. It initialises each present bind local with the
  corresponding payload field. Fields without a bind local are dropped (§6.4, `Drop`).
  `Pattern::Some(l)` is retained as the 0.1 spelling of `Bind { variant: 1, binds: [l] }`
  for Copy payloads, and the front end emits `Some` in exactly the 0.1 cases.
- **Ranges.** `RangeCheck` evaluates `lo` and `hi` (`usize`), faults with class `bounds`
  unless `lo ≤ hi ≤ len(place)`, and initialises `lo_dst` and `hi_dst` as checked range
  ends for that place. `Proj::Range(lo_dst, hi_dst)` names them and is the last
  projection of its place. It yields a place of slice type of length `hi − lo`.
- **Element, range and payload places in loans.** `Arg::Shared` and `Arg::Mut` places may
  now contain `Field`, `Index`, `Range`, `Variant` and `Deref` projections. The loan rule
  of §3 becomes **path-disjointness**. Two occurrences on one root conflict only if
  neither path is a strict field-, variant- or deref-prefix-disjoint extension of the
  other. Different `Field` indices at the same depth are disjoint. `Index` and `Range`
  at the same depth are disjoint only by the `disjoint` obligation of ch. 04 §9.3, which
  Ukehi raises at the call. A `Deref` through `Shared` is a shared path, and an
  exclusive loan through it is ill-formed.
- **Vec places.** A `Vec(T)` place is indexable by `BoundsCheck` and `Index` and
  rangeable by `RangeCheck` and `Range` like a slice. A `Vec(T)` place lent to a `[T]`
  formal lends its elements (unsizing). Its length cannot change during that loan. An
  `Arg::Mut` of a `Vec(T)` place at a `Vec(T)` formal lends the vector itself, and the
  callee may change its length. A checked index or range end of a `Vec(T)` place is
  valid only where, on every path from its own check, no statement may have changed the
  vector's length (§6.3, *Lapsed checks*).
- **Constant loans.** `Arg::Const(n)` lends package constant `n` (`Program.consts[n]`)
  for reading. Its formal is `&T` at the constant's type, or `&[T]`, or `&str`
  (ch. 01 §8.6). The constant is stored once in read-only data. `ConstDef` stops being
  merely informational for constants that are lent: their `value` is the stored value.
  `ConstVal::Bytes` may now also occur as the value of a `[u8; N]` constant.
- **Break and continue.** `Break { depth }` exits the `depth`-th enclosing `While` of the
  same function body, counted from 0 for the innermost. `Continue { depth }` goes to the
  head of that loop. Both never complete normally. Neither may occur in a `While.head`
  that belongs to the loop they name.
- **Drop.** `Drop { place }` releases the heap storage owned by the value at an
  initialised place of affine type and leaves the place uninitialised. On a value with no
  heap storage it does nothing. It never runs code of the program. The front end inserts
  `Drop` at every scope exit, before every overwrite of an initialised affine place, and
  on each branch that leaves a value initialised where another branch moved it (static
  drop elaboration, D-174). Every path therefore leaves each affine local uninitialised
  at `Return`, except the returned value.
- **Linear types.** A struct with `linear = true`, a struct or enum containing a linear
  component, and `Task(T)` are linear. A linear local may not reach `Return` initialised
  unless it is returned, and may not be the place of a `Drop`. It must be moved: into a
  call, a constructor, `Spawn`, a returned value, or a consuming intrinsic.
- **Spawn.** `Spawn { dst, callee, args }` starts a task that runs `callee(args…)`. The
  args are moved or copied operands: no loan, scratch or constant borrow. Every parameter
  of `callee` is a `Value` parameter. `dst` has type `Option(Task(R))`, where `R` is the
  callee's return type. It is `None` when the runtime cannot allocate the task (the
  allocation oracle), and the moved arguments are then dropped. `callee` may be partial. The spawning function's effects contain
  `thread`, `alloc` and the callee's effects.
- **WithLock.** `WithLock { dst, mutex, callee, args }` acquires the mutex at place `mutex`
  (a `Mutex(T)` component reached through a shared or exclusive loan, or through
  `Shared`), then calls `callee` with an exclusive loan of the content as its first
  argument followed by `args`, then releases the mutex. `callee` is total, its first
  parameter is `RefMut` of type `T`, and its effects ⊆ {`alloc`}. The statement's
  effects are the callee's plus `thread`.
- **Trait methods.** When an implementation states its own contract, its ordinary
  clauses describe the body and `trait_contract` records the specialised declaration
  in the same parameter order. Both contracts use the same local ids. Ukehi checks
  definedness separately and generates the refinement goals of ch. 04 §9.6.
  The body may assume only its own preconditions. An implementation that inherits
  the declaration stores it as the ordinary contract. The optional field is absent
  in that case, on intrinsics and in rules version 1.
- **Partial.** `Func.partial` marks a `partial fn`. A function that is not partial calls
  no partial function. A partial function needs no `decreases` on its loops or
  self-calls, and §3's rule that every `While` has a non-empty `decreases` is relaxed for
  it accordingly.
- **Polymorphic intrinsic records.** A `Heap` or `Sync` intrinsic is a family. Each use
  creates one `Func` record per instantiation, in module `@builtin`, named
  `<op><T,…>` (for example `vec_try_reserve<u8>`), with the parameter and result types of
  its schema in ch. 01 §8.9 at that instantiation. The record carries the intrinsic's
  trusted contract as its `requires` and `ensures` clauses with origin `Intrinsic`
  (D-181). Host records likewise carry their contracts in 0.2, under the discipline H1–H6
  of ch. 04 §9.12. No new clause node is needed. The window clause `writes out[a .. b]` is
  stored as the ordinary `ensures`
  `out@.len() == old(out)@.len() && out@.subrange(0, a) == old(out)@.subrange(0, a) &&
  out@.subrange(b, out@.len()) == old(out)@.subrange(b, old(out)@.len())` under the guard
  `0 <= a && a <= b && b <= old(out)@.len()`, with `out@ == old(out)@ && result < 0`
  otherwise. `written(out)` is stored as `out@.subrange(a, b)`. Ukehi recognises exactly these shapes in a host
  record. It encodes them as the equivalent write-back `list_splice(old, a, b, w)` with a
  fresh `w`, and refuses any other host clause shape (`U0008`). A record exists only if
  used, and records are ordered after the user functions by canonical name.

### 6.3 Well-formedness additions

These extend §3. The validator code range is `E0920`–`E0939` (ch. 05 §11.7).

- **Type formation.** `Box`, `Vec`, `Shared`, `Mutex`, `Atomic` and `Task` payloads are
  executable types. A type may be recursive only through `Box` or `Vec` (no infinite
  size). Struct fields, array elements, enum payloads and `Option` payloads may have any
  executable type except a slice. Slices stay behind loans. A `Refine` base may be any
  executable type, including `Slice(T)` (used only behind loans, as for `str`).
  `MathMap` and `MathSet` occur only in specifications.
- **Variant provenance.** As stated in §6.2. A violation is `E0920`.
- **Range provenance.** The checked ends of `Range` name the `lo_dst` and `hi_dst` of a
  dominating `RangeCheck` for exactly the place projected (`E0921`).
- **Lapsed checks.** A variant check, and the length of a `Vec` seen by a bounds or range
  check, hold until a statement may change them. An assignment to a place `q`, an
  exclusive loan of `q` and a drop of `q` end every fact about a place that `q` may
  contain. Different fields and different variants never overlap. Two index or range
  steps below one container may name the same element, whichever locals they use. An
  exclusive loan of a vector's elements keeps the vector's length, and ends the facts
  about those elements. A write to an index local ends the facts whose place mentions
  it. A bounds or range check of a vector establishes a fact for its own operands. It
  does not renew an index that an earlier check established. A projection without its
  fact is `E0916`, `E0920` or `E0921`. When every violation of a program is a check that
  the program itself let lapse, the front end reports `E0668` (ch. 01 §8.4).
- **Loop exits.** `Break` and `Continue` depths name an enclosing `While` of the same body
  and do not occur in that loop's `head` (`E0922`). `Exits` in §3 treats both as never
  completing normally.
- **Drops and linearity.** `Drop` places are initialised, affine and not behind a shared
  loan. At every `Return`, every affine or linear local other than the returned operand
  is uninitialised. A linear value is never the place of a `Drop` (`E0923`).
- **Spawn and WithLock.** The signatures are as in §6.2. No `Arg::Shared`, `Arg::Mut`,
  `Scratch` or `Const` reaches a `Spawn`. The `WithLock` callee is total, and its effect
  set is ⊆ {`alloc`} (`E0924`).
- **Intrinsic schemas.** Every `Heap`, `Sync` and `Host` record matches its schema at its
  instantiation, and every call matches the record (`E0925`). The type
  argument of `VecTruncate`, `BoxTryNew` or `SharedTryNew` must be non-linear.
  This check applies to the record even when no caller uses it.
- **Partial.** Total functions call no partial function. Self-recursion and loops in a
  partial function may omit `decreases` (`E0926`).
- **Shared is read-only.** No `Arg::Mut`, `Assign` or `Drop` place passes through a
  `Deref` of `Shared` (`E0927`).
- **Effects.** `effects` is sorted in `Effect` declaration order. §3's containment rule
  applies to the new effects, and to `Spawn` and `WithLock` as in §6.2 (`E0909`).
  A `Scratch` argument of an ordinary `Call` charges `alloc` to its caller in 0.2
  (ch. 01 §8.11). When validating Core without a source profile, the `io` charge
  of §3 applies only if the entire program fits the 0.1 profile.
- **Call graph.** The graph includes `Spawn` and `WithLock` callees. Defunctionalised
  dispatch functions make calls through function values ordinary edges, so a cycle
  through function values is a cycle (`E0910`).

### 6.4 Semantics of the additions

Values gain: 128-bit integers; enum variants with payload tuples; `Vec` values, which are a
finite sequence of element values together with a capacity `c ≥ len`; and `Box` and
`Shared` values, which are their payload value. A `Mutex` value is an opaque cell
identifier, and an `Atomic` value is an opaque cell identifier. The cell's content lives
in a global store of cells, shared by all tasks. A `Task` value is an opaque task
identifier. There are still no addresses visible to the program.

- `Tag(p)` yields the variant index. `VariantCheck` faults (`variant`) on a different
  variant. `Proj::Variant(k)` addresses the payload record of variant `k`.
- `RangeCheck` faults (`bounds`) unless `lo ≤ hi ≤ len`. `Range(lo, hi)` addresses the
  elements `[lo, hi)` as a slice place. Write-back through it replaces exactly those
  elements.
- `Drop` sets the place to ⊥. Releasing storage is not observable.
- `Unbox(Move b)` yields the payload of `b` and sets `b` to ⊥.
- `Unpack(Move s)` yields field 0 and sets `s` to ⊥. The validator requires a
  whole owned local of a struct declared linear, exactly one field and a destination
  with that field's type. The symbolic value is the same projection as reading
  field 0 before the move. Any ownership of the field transfers to the destination.
- `Break` and `Continue` produce the outcomes *break(d)* and *continue(d)*, which propagate
  outwards through blocks until the `While` at depth `d`. That `While` completes normally
  on *break*. On *continue* it runs its head again.
- **Heap intrinsics** act on the value view: `vec_try_reserve(v, n)` either returns
  `false` and changes nothing, or returns `true` and sets the capacity to some `c ≥
  len + n`. `vec_push(v, x)` requires `len < cap` and appends. The others are listed in
  ch. 01 §8.9. `box_try_new(x)`, `shared_try_new(x)` and `Spawn` may fail at any call.
  The outcome is part of the input of an execution, like a `ReadByte` response (an
  *allocation oracle*).
- **Tasks.** An execution is a set of tasks, each with its own frame stack, over the one
  store of cells. A step of the program is a step of one runnable task, chosen by the
  scheduler. `Spawn` adds a task. `task_join` blocks until the target has returned, then
  yields its value. Blocking intrinsics (`fs`, `net`, `time` sleeps, `task_park`,
  `task_join`) may switch tasks. `WithLock` runs its callee as one atomic step with
  respect to other `WithLock`s on the same cell. Atomic intrinsics are atomic steps. A
  fault in any task ends the execution with that fault's identity. Returning from the
  entry function ends the execution, and tasks still running are discarded.
- **Partial.** A partial function may diverge. Its outcome set adds *divergence*, which
  produces no exit status.

The correctness statement of §4.3 extends as follows. For a task-free program, it is
unchanged, except that the allocation oracle joins the input. For a program that spawns
tasks, it holds **for every scheduler choice**: in every execution, every invocation of a
package-defined function, in any task, satisfies the §4.3 statement, with *terminates*
replaced by *terminates or diverges* when the function is partial. The returned value and
final referents of a call that returns are well-formed and satisfy `ensures`. Facts about
cells are not part of any frame, so the statement never depends on a cell's content
beyond the `wf` of its type, which includes the lock or atomic refinement. Ch. 04 §9 gives
the obligations whose joint truth implies this statement. At S0 the implication is argued
on paper, as in §4.3.
