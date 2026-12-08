//! Executable Core: functions, statements, places, and the erasable ghost statements that
//! are interleaved with them.

use crate::{Binder, Clause, FnId, IntTy, LemmaId, LocalDecl, LocalId, QName, Site, Spec, SpecFnId,
    SpecPattern, Ty, TypeId};
use makoto_base::Span;
use serde::{Deserialize, Serialize};

/// An executable function, or (when `intrinsic` is set) a built-in with no body.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Func {
    pub name: QName,
    pub public: bool,
    /// Marked `#[test]`.
    pub test: bool,
    /// Request inlining for this executable definition in release code.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub inline_always: bool,
    /// In declaration order; each refers to an entry of `locals`.
    pub params: Vec<Param>,
    pub ret: Ty,
    /// All locals of the function: parameters first, then source locals and temporaries.
    pub locals: Vec<LocalDecl>,
    pub requires: Vec<Clause>,
    pub ensures: Vec<Clause>,
    /// Lexicographic measure; non-empty iff the function calls itself.
    pub decreases: Vec<Spec>,
    /// Sorted, without duplicates.
    pub effects: Vec<Effect>,
    /// `None` exactly for intrinsics.
    pub body: Option<Block>,
    pub intrinsic: Option<Intrinsic>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Param {
    pub local: LocalId,
    pub mode: ParamMode,
}

/// How an argument is passed. For `Ref` and `RefMut` the local's type is the referent type,
/// and inside the body the local denotes the referent (`kotowari/01-language.md` §4.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ParamMode {
    /// By value; an immutable binding in the callee.
    Value,
    /// `&T` / `&[T]`.
    Ref,
    /// `&mut T` / `&mut [T]`.
    RefMut,
    /// `ghost x: T` — erased; supplied through `Call::ghost_args`.
    Ghost,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Effect {
    /// Console output.
    Io,
}

impl Effect {
    pub fn name(self) -> &'static str {
        match self {
            Effect::Io => "io",
        }
    }
}

/// Built-in console operations. All have effect `io` and no contract
/// (`kotowari/01-language.md` §6.4). Output is byte-exact: integers in minimal base-10 ASCII,
/// Booleans as `true`/`false`, strings as their literal bytes, `Println` as the byte `0x0a`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Intrinsic {
    /// `print_int(i64)`
    PrintInt,
    /// `print_uint(u64)`
    PrintUint,
    /// `print_bool(bool)`
    PrintBool,
    /// `print_str("literal")` — its sole argument is an [`Operand::Const`] holding
    /// [`ConstVal::Bytes`]; it has no ordinary typed parameter (`params` is empty).
    PrintStr,
    /// `println()`
    Println,
    /// `read_byte() -> Option<u8>`. A clean end of input returns `None`.
    ReadByte,
    /// Checked native host operation, returning a count/status or negative errno.
    Host(crate::HostOp),
}

impl Intrinsic {
    /// The executable value returned by one completed console operation.
    pub fn return_type(self) -> Ty {
        match self {
            Self::Host(_) => Ty::Int(IntTy::I64),
            Self::ReadByte => Ty::Option(Box::new(Ty::Int(IntTy::U8))),
            _ => Ty::Unit,
        }
    }
}

pub type Block = Vec<Stmt>;

/// One statement. `site` numbers every statement of an item — executable and ghost alike,
/// including nested ghost steps — densely from 0 in pre-order (a compound statement before
/// the statements nested in it; for `While`: the loop, then its head, then its body). A ghost
/// statement in an executable block is one statement: [`StmtKind::Ghost`] holds the
/// [`GhostKind`] directly and uses this `site` and `span`.
///
/// An obligation, fault or runtime check is identified by `<module>::<item>#s<site>.<class>.<n>`
/// where `n` counts from 1 among the obligations of that class raised by that statement, in
/// the published order of `kotowari/04-verification.md` §2. Obligations of a declaration
/// rather than a statement (contract well-definedness, refinements of a spec-function result,
/// examples) use `#d.<class>.<n>`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Stmt {
    pub kind: StmtKind,
    pub site: Site,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum StmtKind {
    /// First initialization of `dst` on this path with the value of `rv`. Every [`Rvalue`]
    /// appears here and nowhere else, so each statement performs at most one operation.
    Let { dst: LocalId, rv: Rvalue },
    /// Evaluate `index` (type `usize`); fault with class `bounds` unless it is below the
    /// length of the array or slice `place`; then initialize `dst` (type `usize`) with it.
    /// This is the **only** construct that performs a bounds check. `dst` is a *checked
    /// index* for exactly this `place`, and only a checked index may appear in
    /// [`Proj::Index`]. Lengths never change, so the check stays valid wherever `dst` is
    /// definitely initialized. For an indexed assignment the front end emits the check before
    /// the statements of the right-hand side, which fixes the order of the fault relative to
    /// the right-hand side's effects.
    BoundsCheck { dst: LocalId, index: Operand, place: Place },
    /// Store into a place of an already initialized root (or re-initialize a whole local
    /// when `place.proj` is empty). Cannot fault.
    Assign { place: Place, src: Operand },
    /// Call. Value arguments are already-evaluated operands; loans are taken at call entry.
    /// `dst` is present exactly when the callee's return type is not `()`, and is then a
    /// fresh, owned, executable temporary of exactly that type, initialized nowhere else —
    /// also when the source discards the result. Storing the result into a source place is a
    /// separate, later `Assign`.
    ///
    /// For [`Intrinsic::PrintStr`] the argument list is exactly
    /// `[Arg::Value(Operand::Const(ConstVal::Bytes(_)))]`; that intrinsic has no ordinary
    /// typed parameter.
    Call { dst: Option<LocalId>, callee: Callee, args: Vec<Arg>, ghost_args: Vec<Spec> },
    If { cond: Operand, then_block: Block, else_block: Block },
    /// Exhaustive multi-way branch. Arms are tried in order; a `Wildcard` arm is last.
    Switch { scrutinee: Operand, arms: Vec<SwitchArm> },
    /// `head` runs before every test of `cond`; `invariants` and `decreases` are stated of
    /// the state *before* `head` runs. If `head` has no structural normal successor (every
    /// path through it ends in `Return` or `Unreachable`), then `body` is empty and `cond`
    /// is `Const(Bool(false))`: the loop has no condition read, body edge, back edge or
    /// continuation.
    While {
        head: Block,
        cond: Operand,
        invariants: Vec<Clause>,
        decreases: Vec<Spec>,
        body: Block,
        /// Optional release code-generation hint. An ordinary loop keeps its canonical encoding.
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        unroll: bool,
    },
    /// Every path through a function body ends in `Return`, `Unreachable` or a fault: there
    /// is no implicit exit. `value` is absent exactly when the function returns `()`.
    Return { value: Option<Operand> },
    /// Evaluating this is a fault.
    Unreachable,
    /// An erasable statement: no effect on execution. Its site and span are this statement's.
    Ghost(GhostKind),
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SwitchArm {
    pub pattern: Pattern,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Pattern {
    /// `Some(x)` binds the payload to a fresh local; `Some(_)` binds nothing.
    Some(Option<LocalId>),
    None,
    /// Enum variant by index.
    Variant(u32),
    /// An integer literal of the scrutinee's type, as a decimal string.
    Int(String),
    Bool(bool),
    /// Everything not matched by an earlier arm.
    Wildcard,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Callee {
    Fn(FnId),
}

/// The right-hand side of a [`StmtKind::Let`].
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Rvalue {
    /// Copy or move of an operand whose type is exactly the type of `dst`.
    Use(Operand),
    /// Value-preserving change of refinement on a scalar: the base types of `arg` and `dst`
    /// are equal and their refinements differ. Every refinement predicate that `dst`'s type
    /// has and `arg`'s type does not is a `refinement` obligation here, base to outermost.
    /// Weakening (dropping refinements) is also written this way and raises nothing. These
    /// are the only implicit coercions of the surface language, made explicit.
    Coerce(Operand),
    Unary { op: UnOp, arg: Operand },
    Binary { op: BinOp, lhs: Operand, rhs: Operand },
    /// `arg as to` (`wrapping == false`, value-preserving, may fault) or `arg as% to`.
    Cast { arg: Operand, to: IntTy, wrapping: bool },
    /// Read a Copy component of a place, or a whole Copy local. Cannot fault. (A non-Copy
    /// value is read only by `Operand::Move` of a whole owned local.)
    Load(Place),
    /// `len()` of an array or slice place; type `usize`.
    Len(Place),
    /// Fields in declaration order.
    Struct { ty: TypeId, fields: Vec<Operand> },
    Array(Vec<Operand>),
    /// `[elem; len]`.
    Repeat { elem: Operand, len: u32 },
    Some(Operand),
    /// `None`; the payload type is that of `dst`.
    None,
    Variant { ty: TypeId, index: u32 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnOp {
    /// Checked negation of a signed integer.
    Neg,
    /// Logical negation of a `bool`.
    Not,
    /// Bitwise complement of an integer.
    BitNot,
}

/// Executable binary operators (`kotowari/01-language.md` §6.1). Both operands have the same
/// integer type, except that the right operand of a shift is `u32`. `&&` and `||` do not
/// exist in Core: they are lowered to control flow.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinOp {
    /// Checked: the exact result must be representable.
    Add,
    Sub,
    Mul,
    /// Modulo `2^N`.
    AddWrap,
    SubWrap,
    MulWrap,
    /// Truncating division; divisor non-zero and not `MIN / -1`.
    Div,
    /// Remainder with the sign of the dividend; same domain as `Div`.
    Rem,
    /// Checked left shift: amount `< N` and no bits lost (`lhs * 2^rhs` representable).
    Shl,
    /// Left shift discarding high bits; amount `< N`.
    ShlWrap,
    /// Right shift (zero-fill for unsigned, sign-extending for signed); amount `< N`.
    Shr,
    BitAnd,
    BitOr,
    BitXor,
    /// Structural equality on any Copy type; result `bool`.
    Eq,
    Ne,
    /// Numeric order on integers; result `bool`.
    Lt,
    Le,
    Gt,
    Ge,
}

impl BinOp {
    pub fn is_comparison(self) -> bool {
        matches!(self, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
    }

    pub fn is_shift(self) -> bool {
        matches!(self, BinOp::Shl | BinOp::ShlWrap | BinOp::Shr)
    }

    /// Whether the operation can fault for some operands of its type.
    pub fn can_fault(self) -> bool {
        matches!(
            self,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Shl
                | BinOp::ShlWrap | BinOp::Shr
        )
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Operand {
    /// Read a local of Copy type.
    Copy(LocalId),
    /// Read a local of non-Copy type and leave it uninitialized.
    Move(LocalId),
    Const(ConstVal),
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum ConstVal {
    Unit,
    Bool(bool),
    /// A machine integer: decimal string (so that `u64` values survive canonical JSON) and
    /// its type.
    Int { value: String, ty: IntTy },
    /// A string literal's bytes; only as the argument of [`Intrinsic::PrintStr`].
    Bytes(Vec<u8>),
}

impl ConstVal {
    pub fn int(value: i128, ty: IntTy) -> ConstVal {
        debug_assert!(ty.contains(value));
        ConstVal::Int { value: value.to_string(), ty }
    }

    /// The integer value, if this is an integer constant.
    pub fn as_int(&self) -> Option<(i128, IntTy)> {
        match self {
            ConstVal::Int { value, ty } => value.parse().ok().map(|v| (v, *ty)),
            _ => None,
        }
    }
}

/// A root local followed by projections.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Place {
    pub local: LocalId,
    pub proj: Vec<Proj>,
}

impl Place {
    pub fn local(local: LocalId) -> Place {
        Place { local, proj: Vec::new() }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Proj {
    /// Struct field by index.
    Field(u32),
    /// Array or slice element at a *checked index*: a local initialized by a
    /// [`StmtKind::BoundsCheck`] whose `place` is exactly the place projected here. In 0.1
    /// elements are scalars, so this is always the last projection.
    Index(LocalId),
}

/// A call argument. A loaned place consists of a root and field projections only.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Arg {
    Value(Operand),
    /// `&p`, or forwarding of a `Ref`/`RefMut` parameter as shared.
    Shared(Place),
    /// `&mut p`, or forwarding of a `RefMut` parameter.
    Mut(Place),
    /// A fresh checked-native byte workspace, exclusively loaned for this call.
    /// The frontend accepts a constant capacity in 1..=MAX_SCRATCH_BYTES.
    Scratch(u32),
}

/// Largest checked-native call-scoped byte workspace. This also bounds byte-slice loans.
pub const MAX_SCRATCH_BYTES: u32 = 64 * 1024 * 1024;

/// A ghost step nested inside another ghost statement, or a step of a lemma body
/// (`kotowari/02-specification.md` §8). It carries its own site, in the same pre-order
/// numbering as executable statements.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct GhostStmt {
    pub kind: GhostKind,
    pub site: Site,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum GhostKind {
    /// `assert φ;` or `assert φ by <hint>;`
    Assert { prop: Spec, hint: Hint },
    /// `assert φ by { steps };` — only `φ` is exported.
    AssertBy { prop: Spec, steps: Vec<GhostStmt> },
    /// `assert forall |x̄| G ==> P by { steps };` — exports `∀ x̄. G → P`. Binders may carry
    /// ranges (`Binder::range`), which are assumed inside and exported as guards.
    AssertForall { binders: Vec<Binder>, guard: Option<Spec>, prop: Spec, steps: Vec<GhostStmt> },
    /// `assume φ;` — an assumption-ledger entry.
    Assume { prop: Spec },
    /// `ghost let x = e;` (in exec code) or `let x = e;` (in proof code).
    Let { dst: LocalId, value: Spec },
    /// Call of a lemma or an axiom.
    LemmaCall { lemma: LemmaId, args: Vec<Spec> },
    If { cond: Spec, then_steps: Vec<GhostStmt>, else_steps: Vec<GhostStmt> },
    Match { scrutinee: Spec, arms: Vec<GhostArm> },
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct GhostArm {
    pub pattern: SpecPattern,
    pub steps: Vec<GhostStmt>,
}

/// A hint narrows proof search for one assertion; it is never trusted.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Hint {
    Auto,
    Arith,
    Bits,
    Compute,
    Unfold(Vec<SpecFnId>),
}
