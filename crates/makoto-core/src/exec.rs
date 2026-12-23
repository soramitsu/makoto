//! Executable Core: functions, statements, places, and the erasable ghost statements that
//! are interleaved with them.

use crate::{Binder, Clause, FnId, IntTy, LemmaId, LocalDecl, LocalId, QName, Site, Spec, SpecFnId,
    SpecPattern, Ty, TypeId};
use makoto_base::Span;
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

/// The declaration against which an explicit implementation contract is checked.
/// Parameters refer to the same local indices as in the implementing function.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct TraitContract {
    pub requires: Vec<Clause>,
    pub ensures: Vec<Clause>,
}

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
    /// [0.2] `#[clear_registers]`: the native code of this function is never inlined, and
    /// every return clears the caller-saved registers that do not carry the result (D-212).
    /// It changes no value the function computes. Omitted from canonical Core when `false`.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub clear_registers: bool,
    /// Exact input-guarded result and mutable post-state equations, or one
    /// `model:sha256:…` commitment covering the entire pure definition.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub contract_cases: Vec<String>,
    /// In declaration order; each refers to an entry of `locals`.
    pub params: Vec<Param>,
    pub ret: Ty,
    /// All locals of the function: parameters first, then source locals and temporaries.
    pub locals: Vec<LocalDecl>,
    pub requires: Vec<Clause>,
    pub ensures: Vec<Clause>,
    /// [0.2] A trait contract specialized at this method's concrete signature.
    /// Present only when the implementation supplies its own contract. These
    /// clauses are checked for refinement, never assumed by the method body.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trait_contract: Option<TraitContract>,
    /// Lexicographic measure; non-empty iff the function calls itself.
    pub decreases: Vec<Spec>,
    /// Sorted, without duplicates.
    pub effects: Vec<Effect>,
    /// `None` exactly for intrinsics.
    pub body: Option<Block>,
    pub intrinsic: Option<Intrinsic>,
    /// [0.2] A `partial fn`: its loops and self-calls need no `decreases`, it may call
    /// partial functions, and what is proved of it is partial correctness (ch. 03 §6.2).
    /// Omitted from canonical Core when `false`.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub partial: bool,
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

/// An effect a function may have (`kotowari/01-language.md` §5.1, §8.11).
///
/// The declaration order is the sort order (ch. 03 §6.1): `Func.effects` is sorted by the
/// derived `Ord` and holds no duplicates. 0.1 has `Io` only; the other seven are the 0.2
/// additions, appended so that `Io` keeps its tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Effect {
    /// In 0.1, all host operations and scratch workspaces. In 0.2, console input
    /// and output only (`print_*`, `println`, `print_bytes`, `eprint_bytes`, `read_byte`).
    Io,
    /// [0.2] Heap allocation by allocating intrinsics, `Scratch` and `Spawn`.
    Alloc,
    /// [0.2] Files and directories.
    Fs,
    /// [0.2] TCP and TLS.
    Net,
    /// [0.2] Clocks, sleeps and deadlines.
    Time,
    /// [0.2] The OS entropy source.
    Rand,
    /// [0.2] Process arguments and environment variables.
    Env,
    /// [0.2] Tasks, locks and atomics.
    Thread,
}

impl Effect {
    /// Every effect, in declaration (= sort) order.
    pub const ALL: [Effect; 8] = [
        Effect::Io,
        Effect::Alloc,
        Effect::Fs,
        Effect::Net,
        Effect::Time,
        Effect::Rand,
        Effect::Env,
        Effect::Thread,
    ];

    /// The effect's name in `uses` clauses, manifests and policies (plan §1.3, ch. 05 §11.1).
    pub fn name(self) -> &'static str {
        match self {
            Effect::Io => "io",
            Effect::Alloc => "alloc",
            Effect::Fs => "fs",
            Effect::Net => "net",
            Effect::Time => "time",
            Effect::Rand => "rand",
            Effect::Env => "env",
            Effect::Thread => "thread",
        }
    }

    /// The effect with this name, if it is one of the eight.
    pub fn from_name(name: &str) -> Option<Effect> {
        Effect::ALL.into_iter().find(|e| e.name() == name)
    }

    /// Whether this is one of the effects added by the 0.2 profile (every effect but `io`).
    pub fn is_02(self) -> bool {
        self != Effect::Io
    }

    /// Sort `effects` into declaration order and remove duplicates: the canonical form of
    /// `Func.effects`.
    pub fn normalize(effects: &mut Vec<Effect>) {
        effects.sort();
        effects.dedup();
    }

    /// Whether `effects` is in canonical form: strictly increasing in declaration order.
    pub fn is_canonical(effects: &[Effect]) -> bool {
        effects.windows(2).all(|w| w[0] < w[1])
    }

    /// The canonical union of two effect sets.
    pub fn union(a: &[Effect], b: &[Effect]) -> Vec<Effect> {
        let mut out: Vec<Effect> = a.iter().chain(b).copied().collect();
        Effect::normalize(&mut out);
        out
    }

    /// Whether every effect of `inner` is in `outer` (the containment rule of ch. 03 §3).
    pub fn subset(inner: &[Effect], outer: &[Effect]) -> bool {
        inner.iter().all(|e| outer.contains(e))
    }
}

/// Built-in operations. The console operations have effect `io` and no contract
/// (`kotowari/01-language.md` §6.4). Output is byte-exact: integers in minimal base-10 ASCII,
/// Booleans as `true`/`false`, strings as their literal bytes, `Println` as the byte `0x0a`.
///
/// [0.2] `Heap` and `Sync` are families of polymorphic records: each instantiation is its own
/// `Func` record in module `@builtin`, named `<op><T,…>` ([`crate::names::instance_name`]),
/// with the signature of [`HeapOp::signature`] or [`SyncOp::signature`] at that
/// instantiation and its trusted contract as `Intrinsic`-origin clauses (ch. 03 §6.2).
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
    /// [0.2] `print_bytes(b: &[u8])`: append `b` to standard output (`io`, D-196). One `Ref`
    /// parameter `b` of referent type `[u8]`; result `()`. A console intrinsic like
    /// `print_str`, not a host operation: the host table of ch. 04 §9.12 has 43 entries.
    PrintBytes,
    /// [0.2] `eprint_bytes(b: &[u8])`: append `b` to standard error (`io`, D-196). Same
    /// record shape as [`Intrinsic::PrintBytes`].
    EprintBytes,
    /// Checked native host operation, returning a count/status or negative errno.
    Host(crate::HostOp),
    /// [0.2] A heap operation (ch. 01 §8.9), one record per instantiation.
    Heap(crate::HeapOp),
    /// [0.2] A task, lock or atomic operation (ch. 01 §8.12), one record per instantiation.
    Sync(crate::SyncOp),
    /// [0.2] Optional `print_bigint(BigInt)` and `print_biguint(BigUint)` console records.
    PrintBigInt,
    PrintBigUint,
}

impl Intrinsic {
    /// The executable value returned by one completed operation of a monomorphic intrinsic.
    /// `None` for the polymorphic `Heap` and `Sync` families, whose result type depends on
    /// the instantiation (see [`HeapOp::signature`] and [`SyncOp::signature`]).
    pub fn return_type(self) -> Option<Ty> {
        match self {
            Self::Host(op) => Some(op.return_type()),
            Self::ReadByte => Some(Ty::Option(Box::new(Ty::Int(IntTy::U8)))),
            Self::PrintInt | Self::PrintUint | Self::PrintBool | Self::PrintStr | Self::Println => Some(Ty::Unit),
            Self::PrintBytes | Self::EprintBytes | Self::PrintBigInt | Self::PrintBigUint => Some(Ty::Unit),
            Self::Heap(_) | Self::Sync(_) => None,
        }
    }

    /// The effect charged at each call in the 0.2 profile (ch. 01 §8.11): `io` for the
    /// console operations, the table's effect for host operations, and the family's effect
    /// for `Heap` and `Sync`; `None` for the pure ones. The 0.1 toolchain charges every
    /// intrinsic to `io` and does not consult this.
    pub fn effect(self) -> Option<Effect> {
        match self {
            Self::PrintInt
            | Self::PrintUint
            | Self::PrintBigInt
            | Self::PrintBigUint
            | Self::PrintBool
            | Self::PrintStr
            | Self::Println
            | Self::ReadByte
            | Self::PrintBytes
            | Self::EprintBytes => Some(Effect::Io),
            Self::Host(op) => op.effect(),
            Self::Heap(op) => op.effect(),
            Self::Sync(op) => op.effect(),
        }
    }

    /// Whether the intrinsic is one of the 0.2 additions: a `Heap` or `Sync` family, a
    /// console byte or big integer operation, or a host operation added in 0.2.
    pub fn is_02(self) -> bool {
        match self {
            Self::Heap(_) | Self::Sync(_) | Self::PrintBytes | Self::EprintBytes | Self::PrintBigInt | Self::PrintBigUint => true,
            Self::Host(op) => op.is_02(),
            Self::PrintInt | Self::PrintUint | Self::PrintBool | Self::PrintStr | Self::Println | Self::ReadByte => false,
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
    /// [0.2] Exit the `depth`-th enclosing `While` of the same body, counted from 0 for the
    /// innermost. Never completes normally, and does not occur in the `head` of the loop it
    /// names (ch. 03 §6.2).
    Break { depth: u32 },
    /// [0.2] Go to the head of the `depth`-th enclosing `While` of the same body. Never
    /// completes normally, and does not occur in the `head` of the loop it names.
    Continue { depth: u32 },
    /// [0.2] Fault with class `variant` unless the enum or `Option` at `place` holds variant
    /// `variant`. A [`Proj::Variant`]`(variant)` on `place` is valid only where this statement
    /// dominates it with no intervening assignment to the root (ch. 03 §6.2).
    VariantCheck { place: Place, variant: u32 },
    /// [0.2] Evaluate `lo` and `hi` (`usize`); fault with class `bounds` unless
    /// `lo ≤ hi ≤ len(place)`; then initialise `lo_dst` and `hi_dst` as the checked range
    /// ends for exactly `place`, the only operands of a [`Proj::Range`].
    RangeCheck { place: Place, lo: Operand, hi: Operand, lo_dst: LocalId, hi_dst: LocalId },
    /// [0.2] Release the heap storage owned by the value at an initialised place of affine
    /// type and leave the place uninitialised. Runs no program code (ch. 03 §6.2).
    Drop { place: Place },
    /// [0.2] Start a task running `callee(args…)`, with moved or copied operands only.
    /// `dst` has type `Option(Task(R))`, `R` the callee's return type, and is `None` when the
    /// task cannot be allocated (ch. 03 §6.2).
    Spawn { dst: LocalId, callee: FnId, args: Vec<Operand> },
    /// [0.2] Acquire the `Mutex(T)` at `mutex`, call `callee` with an exclusive loan of the
    /// content followed by `args`, then release the mutex. `dst` is present exactly when the
    /// callee's return type is not `()`. The callee is total with effects ⊆ {`alloc`}.
    WithLock { dst: Option<LocalId>, mutex: Place, callee: FnId, args: Vec<Arg> },
}

impl StmtKind {
    /// Whether this is one of the statements added by the 0.2 profile.
    pub fn is_02(&self) -> bool {
        match self {
            StmtKind::Break { .. }
            | StmtKind::Continue { .. }
            | StmtKind::VariantCheck { .. }
            | StmtKind::RangeCheck { .. }
            | StmtKind::Drop { .. }
            | StmtKind::Spawn { .. }
            | StmtKind::WithLock { .. } => true,
            StmtKind::Let { .. }
            | StmtKind::BoundsCheck { .. }
            | StmtKind::Assign { .. }
            | StmtKind::Call { .. }
            | StmtKind::If { .. }
            | StmtKind::Switch { .. }
            | StmtKind::While { .. }
            | StmtKind::Return { .. }
            | StmtKind::Unreachable
            | StmtKind::Ghost(_) => false,
        }
    }

    /// The Rust variant name, for diagnostics that refuse a statement kind.
    pub fn kind_name(&self) -> &'static str {
        match self {
            StmtKind::Let { .. } => "Let",
            StmtKind::BoundsCheck { .. } => "BoundsCheck",
            StmtKind::Assign { .. } => "Assign",
            StmtKind::Call { .. } => "Call",
            StmtKind::If { .. } => "If",
            StmtKind::Switch { .. } => "Switch",
            StmtKind::While { .. } => "While",
            StmtKind::Return { .. } => "Return",
            StmtKind::Unreachable => "Unreachable",
            StmtKind::Ghost(_) => "Ghost",
            StmtKind::Break { .. } => "Break",
            StmtKind::Continue { .. } => "Continue",
            StmtKind::VariantCheck { .. } => "VariantCheck",
            StmtKind::RangeCheck { .. } => "RangeCheck",
            StmtKind::Drop { .. } => "Drop",
            StmtKind::Spawn { .. } => "Spawn",
            StmtKind::WithLock { .. } => "WithLock",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SwitchArm {
    pub pattern: Pattern,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Pattern {
    /// `Some(x)` binds the payload to a fresh local; `Some(_)` binds nothing. [0.2] Kept as
    /// the 0.1 spelling of `Bind { variant: 1, binds: [x] }` for Copy payloads, and emitted
    /// in exactly the 0.1 cases.
    Some(Option<LocalId>),
    None,
    /// Enum variant by index.
    Variant(u32),
    /// An integer literal of the scrutinee's type, as a decimal string.
    Int(String),
    Bool(bool),
    /// Everything not matched by an earlier arm.
    Wildcard,
    /// [0.2] Variant `variant` of a moved, or copied when Copy, enum or `Option` scrutinee:
    /// each present bind local is initialised with the corresponding payload field, and
    /// fields without a bind local are dropped (ch. 03 §6.2).
    Bind { variant: u32, binds: Vec<Option<LocalId>> },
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
    /// [0.2] Also an explicit integer conversion to BigInt or BigUint. Conversion
    /// to BigUint requires a nonnegative operand, checked like a refinement.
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
    /// Variant `index` of enum `ty`. [0.2] `fields` supplies the variant's payload fields in
    /// order (`EnumDef::payload(index)`); it is omitted from canonical Core when empty, so a
    /// 0.1 fieldless variant keeps its bytes.
    Variant {
        ty: TypeId,
        index: u32,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        fields: Vec<Operand>,
    },
    /// [0.2] The variant index of the enum or `Option` at the place, without moving it;
    /// type `u32`.
    Tag(Place),
    /// [0.2] The payload of a `Box<T>`: the operand is a `Move` of a `Box<T>` local, the
    /// result has type `T`, and the local is left uninitialised.
    Unbox(Operand),
    /// [0.2] Open an owned, linear one-field struct. The operand must be a Move
    /// of the whole struct. The destination takes ownership of its sole field.
    Unpack(Operand),
}

impl Rvalue {
    /// Whether this rvalue uses a 0.2 construct: `Tag`, `Unbox`, `Unpack`, or a `Variant` with payload
    /// fields.
    pub fn is_02(&self) -> bool {
        match self {
            Rvalue::Tag(_) | Rvalue::Unbox(_) | Rvalue::Unpack(_) => true,
            Rvalue::Variant { fields, .. } => !fields.is_empty(),
            Rvalue::Use(_)
            | Rvalue::Coerce(_)
            | Rvalue::Unary { .. }
            | Rvalue::Binary { .. }
            | Rvalue::Cast { .. }
            | Rvalue::Load(_)
            | Rvalue::Len(_)
            | Rvalue::Struct { .. }
            | Rvalue::Array(_)
            | Rvalue::Repeat { .. }
            | Rvalue::Some(_)
            | Rvalue::None => false,
        }
    }
}

macro_rules! operator_family {
    ($(#[$doc:meta])* $ty:ident { $( $(#[$m:meta])* $id:ident, )+ }) => {
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
        pub enum $ty { $( $(#[$m])* $id, )+ }

        impl $ty {
            /// Every operator, in declaration order.
            pub const ALL: &'static [Self] = &[ $( Self::$id, )+ ];
        }
    };
}

operator_family! {
    UnOp {
        /// Checked negation of a signed integer.
        Neg,
        /// Logical negation of a `bool`.
        Not,
        /// Bitwise complement of an integer.
        BitNot,
    }
}

operator_family! {
    /// Executable binary operators (`kotowari/01-language.md` §6.1). Both operands have the same
    /// integer type, except that the right operand of a shift is `u32`. `&&` and `||` do not
    /// exist in Core: they are lowered to control flow.
    BinOp {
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
    /// A string literal's bytes; only as the argument of [`Intrinsic::PrintStr`]. [0.2] Also
    /// the value of a `[u8; N]` constant in `ConstDef.value` (ch. 03 §6.2, constant loans).
    Bytes(Vec<u8>),
    /// [0.2] Canonical signed decimal text. BigUint excludes negative values.
    BigInt { value: String, unsigned: bool },
}

impl ConstVal {
    pub fn big_int(value: &BigInt, unsigned: bool) -> ConstVal {
        debug_assert!(!unsigned || value.sign() != num_bigint::Sign::Minus);
        ConstVal::BigInt { value: value.to_string(), unsigned }
    }

    pub fn int(value: i128, ty: IntTy) -> ConstVal {
        debug_assert!(ty.contains(value));
        ConstVal::Int { value: value.to_string(), ty }
    }

    /// The integer value, if this is an integer constant that fits `i128`. A `u128`
    /// constant of `2^127` or more does not, and yields `None`: code that handles the
    /// 128-bit types uses [`ConstVal::as_int_big`].
    pub fn as_int(&self) -> Option<(i128, IntTy)> {
        match self {
            ConstVal::Int { value, ty } => value.parse().ok().map(|v| (v, *ty)),
            _ => None,
        }
    }

    /// [0.2] An integer constant of any integer type, the 128-bit types included.
    pub fn int_big(value: &BigInt, ty: IntTy) -> ConstVal {
        debug_assert!(ty.contains_big(value));
        ConstVal::Int { value: value.to_string(), ty }
    }

    /// [0.2] The integer value, exactly, if this is an integer constant.
    pub fn as_int_big(&self) -> Option<(BigInt, IntTy)> {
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
    /// elements are scalars, so this is always the last projection. [0.2] A `Vec(T)` place
    /// is indexable like a slice, and elements may be aggregates.
    Index(LocalId),
    /// [0.2] The payload of a `Box<T>` or `Shared<T>` place. A `Deref` through `Shared` is a
    /// shared path: it is never written or lent exclusively.
    Deref,
    /// [0.2] The payload record of variant `k` of an enum or `Option` place, valid only
    /// under a dominating [`StmtKind::VariantCheck`] of exactly that place and variant.
    Variant(u32),
    /// [0.2] The elements `[lo, hi)` of an array, slice or `Vec` place as a slice place, at
    /// the checked ends `lo_dst`, `hi_dst` of a dominating [`StmtKind::RangeCheck`] of exactly
    /// that place. Always the last projection.
    Range(LocalId, LocalId),
}

impl Proj {
    /// Whether this is one of the projections added by the 0.2 profile.
    pub fn is_02(&self) -> bool {
        match self {
            Proj::Deref | Proj::Variant(_) | Proj::Range(..) => true,
            Proj::Field(_) | Proj::Index(_) => false,
        }
    }
}

/// A call argument. A loaned place consists of a root and field projections only. [0.2]
/// Loaned places may also contain `Index`, `Range`, `Variant` and `Deref` projections, and
/// two loans of one root conflict only if their paths are not disjoint (ch. 03 §6.2).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Arg {
    Value(Operand),
    /// `&p`, or forwarding of a `Ref`/`RefMut` parameter as shared.
    Shared(Place),
    /// `&mut p`, or forwarding of a `RefMut` parameter.
    Mut(Place),
    /// A fresh checked-native byte workspace, exclusively loaned for this call.
    /// The frontend accepts a constant capacity in 1..=MAX_SCRATCH_BYTES.
    /// Charged to the caller as `Io` in 0.1 and `Alloc` in 0.2.
    Scratch(u32),
    /// [0.2] A shared loan of package constant number `n` (`Program.consts[n]`), stored once
    /// in read-only data. Its formal is `&T` at the constant's type, `&[T]` or `&str`.
    Const(u32),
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
