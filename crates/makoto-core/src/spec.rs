//! Specification expressions: typed, pure, total (`kotowari/02-specification.md`).
//!
//! The front end makes everything explicit: lifting of machine integers to `int` is a
//! [`SpecKind::Lift`] node (for a mixed integer-like `==` or `!=`, exactly on the operands
//! whose type differs from `MathInt`), viewing an array or slice as a sequence is a
//! [`SpecKind::View`] node,
//! a comparison chain is lowered to strict [`SpecKind::Let`] bindings of **all** its operands
//! in textual order followed by the conjunction of the comparisons, and every node carries
//! its type.
//!
//! One thing is deliberately *not* expanded: a bounded quantifier keeps its endpoints on its
//! [`Binder`], because the reference interpreter enumerates a bounded range but must report
//! an unbounded quantifier as uncheckable.

use crate::{BoundId, IntTy, LocalId, SpecFnId, Ty, TypeId};
use makoto_base::Span;
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Spec {
    pub kind: SpecKind,
    pub ty: Ty,
    pub span: Span,
}

impl Spec {
    pub fn new(kind: SpecKind, ty: Ty, span: Span) -> Spec {
        Spec { kind, ty, span }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum SpecKind {
    /// The value of a local (parameter, local or ghost local) at the point where the
    /// expression is evaluated. For a reference parameter: the referent. In an `ensures`
    /// clause a `RefMut` parameter denotes its final value and every other parameter its
    /// entry value.
    Local(LocalId),
    /// A variable bound by an enclosing quantifier, `let` or pattern.
    Bound(BoundId),
    /// `self` inside a refinement predicate.
    SelfValue,
    /// `result` inside an `ensures` clause.
    Result,
    /// `old(e)`: all of `e` evaluated in the entry state of the enclosing function. Free
    /// locals inside are parameters; `Result` does not occur inside.
    Old(Box<Spec>),

    /// A mathematical or machine integer literal, in decimal. Its `ty` says which.
    Int(String),
    Bool(bool),
    Unit,
    /// `T::MIN` / `T::MAX`, of type `Int(T)`.
    IntMin(IntTy),
    IntMax(IntTy),

    /// A machine integer (or refinement of one, or `nat`) viewed as `int`. Never applied to
    /// an operand that already has type `int`: for a mixed `==`/`!=` exactly the operands
    /// whose type differs from `int` are lifted.
    Lift(Box<Spec>),
    /// Value-preserving change of refinement on a scalar, to the type in `ty` (the scalar
    /// analogue of `Rvalue::Coerce`, including `int` to `nat`). The two types have the same
    /// erased scalar base ([`Ty::base`]). Every predicate the destination type has and the
    /// operand's type lacks is a `refinement` obligation at this node, base to outermost
    /// (`nat` contributes `0 <= value`). Aggregates that differ in an element refinement are
    /// distinct types and are never coerced.
    Coerce(Box<Spec>),
    /// Logical negation.
    Not(Box<Spec>),
    /// Mathematical negation on `int`.
    Neg(Box<Spec>),
    Binary(SpecBinOp, Box<Spec>, Box<Spec>),
    /// An operation that keeps its machine meaning in specifications, at the given type.
    /// Casts take a mathematical integer. Other operands have the result type except for u32 shift amounts.
    Machine(MachineOp, IntTy, Vec<Spec>),

    /// Struct field by index.
    Field(Box<Spec>, u32),
    /// An array or slice value viewed as `Seq<T>`.
    View(Box<Spec>),
    /// `s.len()`, of type `int`.
    SeqLen(Box<Spec>),
    /// `s[i]` with `i: int`. Partial: `0 <= i < len`.
    SeqIndex(Box<Spec>, Box<Spec>),
    /// `s.update(i, v)` preserves the input sequence or fixed array type. Partial: `0 <= i < len`.
    SeqUpdate(Box<Spec>, Box<Spec>, Box<Spec>),
    /// `s.subrange(a, b)`. Partial: `0 <= a <= b <= len`.
    SeqSubrange(Box<Spec>, Box<Spec>, Box<Spec>),
    /// `s.push(v)`.
    SeqPush(Box<Spec>, Box<Spec>),
    /// `s.concat(t)`.
    SeqConcat(Box<Spec>, Box<Spec>),
    /// `Seq::empty()`; the element type is in `ty`.
    SeqEmpty,
    /// A sequence literal (from an array literal in a `Seq` position).
    SeqLit(Vec<Spec>),

    /// Call of a specification function. Partial if the callee has `requires`.
    Call(SpecFnId, Vec<Spec>),
    If(Box<Spec>, Box<Spec>, Box<Spec>),
    Match(Box<Spec>, Vec<SpecArm>),
    /// `let x = value; body`
    Let(Binder, Box<Spec>, Box<Spec>),
    /// Typed binders range over the well-formed values of their types
    /// (`kotowari/04-verification.md` §2).
    Forall(Vec<Binder>, Box<Spec>),
    Exists(Vec<Binder>, Box<Spec>),

    /// Fields in declaration order.
    Struct(TypeId, Vec<Spec>),
    /// An array value.
    Array(Vec<Spec>),
    /// `[elem; len]`: `elem` is evaluated (and owes its well-definedness) exactly once, also
    /// when `len` is 0.
    Repeat(Box<Spec>, u32),
    Some(Box<Spec>),
    /// `None`; the payload type is in `ty`.
    None,
    Variant(TypeId, u32),
}

/// Mathematical and logical binary operators. Arithmetic and order comparisons take `int`
/// operands (machine operands are lifted explicitly). `Eq`/`Ne` take two operands of the
/// same type, any type, and are structural. `Div`/`Mod` are Euclidean and partial (divisor
/// non-zero).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SpecBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
    Iff,
}

/// Machine-word operations usable in specifications. `Shl`, `ShlWrap` and `Shr` are partial
/// (amount `< N`; `Shl` additionally requires no bits lost).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum MachineOp {
    /// Exact conversion from mathematical Int. Requires a representable operand.
    Cast,
    /// Reduction of mathematical Int modulo the destination width.
    CastWrap,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    Shl,
    ShlWrap,
    Shr,
    AddWrap,
    SubWrap,
    MulWrap,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Binder {
    pub id: BoundId,
    /// Source name. Not necessarily unique; `id` is. The synthetic binders that hold the
    /// operands of a lowered comparison chain are all named `chain`.
    pub name: String,
    pub ty: Ty,
    /// For a binder written `i in lo..hi` in a `forall`, `exists` or `assert forall`: the
    /// half-open range, both of type `int`, evaluated once in the scope of the preceding
    /// binders of the same quantifier. `ty` is then `MathInt`. Absent for typed binders,
    /// `let` and patterns.
    pub range: Option<Box<(Spec, Spec)>>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SpecArm {
    pub pattern: SpecPattern,
    pub body: Spec,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum SpecPattern {
    /// `Some(x)` binds the payload; `Some(_)` binds nothing.
    Some(Option<Binder>),
    None,
    Variant(u32),
    /// An integer literal, in decimal.
    Int(String),
    Bool(bool),
    Wildcard,
}

/// Parse the decimal string of a [`SpecKind::Int`] or an integer pattern.
pub fn parse_int(text: &str) -> Option<BigInt> {
    text.parse().ok()
}
