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
    /// In a closed 0.2 example this also represents an exact `T` as
    /// `Box<T>` (02 §11.1). Both have the same specification value.
    /// The interpreter materializes the owner only when running the example.
    Coerce(Box<Spec>),
    /// Logical negation.
    Not(Box<Spec>),
    /// Mathematical negation on `int`.
    Neg(Box<Spec>),
    Binary(SpecBinOp, Box<Spec>, Box<Spec>),
    /// An operation that keeps its machine meaning in specifications, at the given type.
    /// Casts take a mathematical integer. Other operands have the result type except for u32 shift amounts.
    Machine(MachineOp, IntTy, Vec<Spec>),
    /// [0.2] A bitwise operation or shift on `BigInt` or `BigUint`, the type in `ty`.
    /// Operands denote their infinite two's-complement expansions, so there is no width.
    /// The operator is one of `BitAnd`, `BitOr`, `BitXor`, `BitNot` (`BigInt` only), `Shl`
    /// and `Shr`. A shift count is a u32. Every such operation is total.
    BigBits(MachineOp, Vec<Spec>),

    /// Struct field by index. In 0.2 the receiver may be behind transparent
    /// owners (see [`Ty::spec_field_base`]); the field keeps its declared type.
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
    /// In a 0.2 example or spec function, a Vec-typed literal initializes
    /// its elements in order and has capacity equal to the literal's length.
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
    /// Variant `index` of enum `ty`. [0.2] The third component lists the payload operands
    /// in order; it is omitted from canonical Core when empty, so a 0.1 fieldless variant
    /// serializes to exactly its 0.1 bytes `{"Variant":[ty,index]}`.
    #[serde(serialize_with = "variant_ser::serialize", deserialize_with = "variant_ser::deserialize")]
    Variant(TypeId, u32, Vec<Spec>),

    /// [0.2] `Map::empty()`; key and value types are in `ty` (`MathMap`).
    MapEmpty,
    /// [0.2] `m.insert(k, v)`: map, key, value. `insert` replaces.
    MapInsert(Box<Spec>, Box<Spec>, Box<Spec>),
    /// [0.2] `m.remove(k)`: map, key.
    MapRemove(Box<Spec>, Box<Spec>),
    /// [0.2] `m.get(k)`: map, key; of type `Option<V>`.
    MapGet(Box<Spec>, Box<Spec>),
    /// [0.2] `m.dom()`: the domain as a `Set<K>`.
    MapDom(Box<Spec>),
    /// [0.2] `Set::empty()`; the element type is in `ty` (`MathSet`).
    SetEmpty,
    /// [0.2] `s.insert(x)`: set, element.
    SetInsert(Box<Spec>, Box<Spec>),
    /// [0.2] `s.remove(x)`: set, element.
    SetRemove(Box<Spec>, Box<Spec>),
    /// [0.2] `s.contains(x)`: set, element; of type `bool`.
    SetContains(Box<Spec>, Box<Spec>),
    /// [0.2] `s.len()` of a set, of type `int`.
    SetLen(Box<Spec>),
    /// [0.2] The variant index of an enum or `Option` value, of type `int`.
    Tag(Box<Spec>),
    /// [0.2] `capacity(v)` of a `Vec` value, of type `int`, with `len ≤ capacity`.
    Capacity(Box<Spec>),
}

impl SpecKind {
    /// Whether this node is one of the 0.2 additions: a map, set, tag or capacity operation,
    /// or a `Variant` with payload operands.
    pub fn is_02(&self) -> bool {
        match self {
            SpecKind::Variant(_, _, payload) => !payload.is_empty(),
            SpecKind::BigBits(..)
            | SpecKind::MapEmpty
            | SpecKind::MapInsert(..)
            | SpecKind::MapRemove(..)
            | SpecKind::MapGet(..)
            | SpecKind::MapDom(_)
            | SpecKind::SetEmpty
            | SpecKind::SetInsert(..)
            | SpecKind::SetRemove(..)
            | SpecKind::SetContains(..)
            | SpecKind::SetLen(_)
            | SpecKind::Tag(_)
            | SpecKind::Capacity(_) => true,
            SpecKind::Local(_)
            | SpecKind::Bound(_)
            | SpecKind::SelfValue
            | SpecKind::Result
            | SpecKind::Old(_)
            | SpecKind::Int(_)
            | SpecKind::Bool(_)
            | SpecKind::Unit
            | SpecKind::IntMin(_)
            | SpecKind::IntMax(_)
            | SpecKind::Lift(_)
            | SpecKind::Coerce(_)
            | SpecKind::Not(_)
            | SpecKind::Neg(_)
            | SpecKind::Binary(..)
            | SpecKind::Machine(..)
            | SpecKind::Field(..)
            | SpecKind::View(_)
            | SpecKind::SeqLen(_)
            | SpecKind::SeqIndex(..)
            | SpecKind::SeqUpdate(..)
            | SpecKind::SeqSubrange(..)
            | SpecKind::SeqPush(..)
            | SpecKind::SeqConcat(..)
            | SpecKind::SeqEmpty
            | SpecKind::SeqLit(_)
            | SpecKind::Call(..)
            | SpecKind::If(..)
            | SpecKind::Match(..)
            | SpecKind::Let(..)
            | SpecKind::Forall(..)
            | SpecKind::Exists(..)
            | SpecKind::Struct(..)
            | SpecKind::Array(_)
            | SpecKind::Repeat(..)
            | SpecKind::Some(_)
            | SpecKind::None => false,
        }
    }
}

/// The canonical encoding of [`SpecKind::Variant`]: the sequence `[ty, index]` when the
/// payload list is empty (exactly the 0.1 encoding), and `[ty, index, [payload…]]` otherwise.
/// Decoding accepts both (and, like every skip-if-default field of Core, also the
/// non-canonical explicit empty list, which re-encodes canonically).
mod variant_ser {
    use super::Spec;
    use crate::TypeId;
    use serde::de::{self, SeqAccess, Visitor};
    use serde::ser::SerializeSeq;
    use serde::{Deserializer, Serializer};
    use std::fmt;

    pub fn serialize<S: Serializer>(ty: &TypeId, index: &u32, payload: &[Spec], s: S) -> Result<S::Ok, S::Error> {
        let len = if payload.is_empty() { 2 } else { 3 };
        let mut seq = s.serialize_seq(Some(len))?;
        seq.serialize_element(ty)?;
        seq.serialize_element(index)?;
        if !payload.is_empty() {
            seq.serialize_element(payload)?;
        }
        seq.end()
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<(TypeId, u32, Vec<Spec>), D::Error> {
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = (TypeId, u32, Vec<Spec>);
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("[type, index] or [type, index, [payload, ...]]")
            }
            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let ty = seq.next_element()?.ok_or_else(|| de::Error::invalid_length(0, &self))?;
                let index = seq.next_element()?.ok_or_else(|| de::Error::invalid_length(1, &self))?;
                let payload: Vec<Spec> = seq.next_element()?.unwrap_or_default();
                if seq.next_element::<de::IgnoredAny>()?.is_some() {
                    return Err(de::Error::invalid_length(4, &self));
                }
                Ok((ty, index, payload))
            }
        }
        d.deserialize_seq(V)
    }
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
    /// [0.2] Variant `variant` of an enum or `Option` value, binding each present binder to
    /// the corresponding payload field.
    Bind { variant: u32, binders: Vec<Option<Binder>> },
}

/// Parse the decimal string of a [`SpecKind::Int`] or an integer pattern.
/// The exact value of a bitwise operation or shift on arbitrary-precision integers
/// ([`SpecKind::BigBits`] and the matching executable operators). Negative operands denote
/// their infinite two's-complement expansions, so `!a = -a - 1`, `a << k = a * 2^k` and
/// `a >> k` is the floor of `a / 2^k`. `None` for an operator with a machine width.
pub fn big_bits(op: MachineOp, a: &BigInt, b: Option<&BigInt>) -> Option<BigInt> {
    let count = || b.and_then(|k| u32::try_from(k).ok());
    Some(match op {
        MachineOp::BitNot => -a - 1,
        MachineOp::BitAnd => a & b?,
        MachineOp::BitOr => a | b?,
        MachineOp::BitXor => a ^ b?,
        MachineOp::Shl => a << count()?,
        MachineOp::Shr => a >> count()?,
        MachineOp::Cast | MachineOp::CastWrap | MachineOp::ShlWrap | MachineOp::AddWrap | MachineOp::SubWrap | MachineOp::MulWrap => return None,
    })
}

pub fn parse_int(text: &str) -> Option<BigInt> {
    text.parse().ok()
}
