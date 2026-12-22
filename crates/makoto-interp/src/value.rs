//! Executable values, specification values, and the integer operations of
//! `kotowari/01-language.md` §6.1 and §8.3.

use makoto_core::*;
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// The identity of a mutex or atomic cell in the store of cells shared by all tasks
/// (ch. 03 §6.4).
pub type CellId = u64;

/// The identity of a task (ch. 03 §6.4). The task running the entry function is task 1 and
/// spawned tasks are numbered from 2, as in the native runtime.
pub type TaskId = u64;

/// An executable value (ch. 03 §4.1, §6.4). Refinements are erased: a value of a refined
/// type is a value of its base type. Integers carry their machine type.
///
/// Representation invariants, which make the derived equality exact:
/// - a machine integer that fits `i128` is always [`Value::Int`]; [`Value::Big`] holds only the
///   values outside that range (the `u128` values from `2^127`). Build integers of a
///   128-bit type with [`Value::int_big`];
/// - a variant without payload fields is [`Value::Enum`]; [`Value::Variant`] always has a
///   non-empty payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Unit,
    Bool(bool),
    Int(i128, IntTy),
    /// [0.2] An integer outside the `i128` range.
    Big(Box<BigInt>, IntTy),
    /// [0.2] An arbitrary-precision integer. The flag distinguishes BigUint from BigInt.
    BigInt(Box<BigInt>, bool),
    Enum(TypeId, u32),
    /// [0.2] Variant `k` of a payload enum with its (non-empty) payload fields.
    Variant(TypeId, u32, Vec<Value>),
    Array(Vec<Value>),
    Struct(TypeId, Vec<Value>),
    Option(Option<Box<Value>>),
    /// [0.2] A `Vec` value: its elements and its capacity `c ≥ len`.
    Vec(Vec<Value>, u64),
    /// [0.2] A `Box` value: its payload.
    Box(Box<Value>),
    /// [0.2] A `Shared` value: its immutable payload. Clones share the payload.
    Shared(Arc<Value>),
    /// [0.2] A `Mutex` value: an opaque cell identifier.
    Mutex(CellId),
    /// [0.2] An `Atomic` value: an opaque cell identifier.
    Atomic(CellId),
    /// [0.2] A `Task` value: an opaque task identifier.
    Task(TaskId),
}

/// Own a deeply nested argument without recursive destruction.
///
/// Pass `std::slice::from_ref(tree.value())` to [`crate::Interpreter::run_function`].
/// Ordinary Rust `Value` drop glue and cloning are recursive. Move the
/// assembled value into this owner and borrow it for each inference.
pub struct TreeInput(Value);

impl TreeInput {
    pub fn new(value: Value) -> Self {
        Self(value)
    }

    pub fn value(&self) -> &Value {
        &self.0
    }
}

impl Drop for TreeInput {
    fn drop(&mut self) {
        let mut pending = vec![std::mem::replace(&mut self.0, Value::Unit)];
        while let Some(value) = pending.pop() {
            match value {
                Value::Struct(_, fields) | Value::Variant(_, _, fields)
                | Value::Array(fields) | Value::Vec(fields, _) => pending.extend(fields),
                Value::Box(x) | Value::Option(Some(x)) => pending.push(*x),
                Value::Shared(x) => pending.extend(Arc::into_inner(x)),
                _ => {}
            }
        }
    }
}

impl Value {
    pub fn int(v: i128, t: IntTy) -> Value {
        Value::Int(v, t)
    }

    /// An integer of any size, in the normal representation.
    pub fn int_big(v: BigInt, t: IntTy) -> Value {
        match v.to_i128() {
            Some(x) => Value::Int(x, t),
            None => Value::Big(Box::new(v), t),
        }
    }

    /// The exact value and type of an integer.
    pub fn as_big(&self) -> Option<(BigInt, IntTy)> {
        match self {
            Value::Int(v, t) => Some((BigInt::from(*v), *t)),
            Value::Big(v, t) => Some(((**v).clone(), *t)),
            _ => None,
        }
    }

    /// A variant in the normal representation (no payload: [`Value::Enum`]).
    pub fn variant(ty: TypeId, index: u32, fields: Vec<Value>) -> Value {
        if fields.is_empty() {
            Value::Enum(ty, index)
        } else {
            Value::Variant(ty, index, fields)
        }
    }

    /// The variant index of an enum or `Option` value (`Tag`, ch. 03 §6.2).
    pub fn tag(&self) -> Option<u32> {
        match self {
            Value::Enum(_, k) | Value::Variant(_, k, _) => Some(*k),
            Value::Option(None) => Some(0),
            Value::Option(Some(_)) => Some(1),
            _ => None,
        }
    }

    /// Whether the value owns heap storage that a `Drop` would release: a `Box`, `Vec` or
    /// `Shared` anywhere inside it.
    pub fn owns_heap(&self) -> bool {
        match self {
            Value::Vec(..) | Value::Box(_) | Value::Shared(_) => true,
            Value::Variant(_, _, xs) | Value::Array(xs) | Value::Struct(_, xs) => xs.iter().any(Value::owns_heap),
            Value::Option(Some(x)) => x.owns_heap(),
            Value::Unit
            | Value::Bool(_)
            | Value::Int(..)
            | Value::Big(..)
            | Value::BigInt(..)
            | Value::Enum(..)
            | Value::Option(None)
            | Value::Mutex(_)
            | Value::Atomic(_)
            | Value::Task(_) => false,
        }
    }

    /// The value as a specification value (ch. 02 §11.1): an array or `Vec` becomes a
    /// sequence, a `Box` or `Shared` its payload, and a cell or task an opaque handle.
    pub fn to_spec(&self) -> SpecValue {
        match self {
            Value::Unit => SpecValue::Unit,
            Value::Bool(b) => SpecValue::Bool(*b),
            Value::Int(v, _) => SpecValue::Int(BigInt::from(*v)),
            Value::Big(v, _) | Value::BigInt(v, _) => SpecValue::Int((**v).clone()),
            Value::Enum(t, i) => SpecValue::Enum(*t, *i),
            Value::Variant(t, i, xs) => SpecValue::Variant(*t, *i, Arc::new(xs.iter().map(Value::to_spec).collect())),
            Value::Array(xs) | Value::Vec(xs, _) => SpecValue::Seq(Arc::new(xs.iter().map(Value::to_spec).collect())),
            Value::Struct(t, xs) => SpecValue::Struct(*t, Arc::new(xs.iter().map(Value::to_spec).collect())),
            Value::Option(o) => SpecValue::Option(o.as_ref().map(|v| Arc::new(v.to_spec()))),
            Value::Box(x) => x.to_spec(),
            Value::Shared(x) => x.to_spec(),
            Value::Mutex(c) => SpecValue::Opaque(OpaqueKind::Mutex, *c),
            Value::Atomic(c) => SpecValue::Opaque(OpaqueKind::Atomic, *c),
            Value::Task(t) => SpecValue::Opaque(OpaqueKind::Task, *t),
        }
    }
}

/// What an opaque specification value stands for (ch. 02 §11.1: cells and tasks have no
/// specification value; the handle only keeps conversions total).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OpaqueKind {
    Mutex,
    Atomic,
    Task,
}

/// A specification value. Machine and mathematical integers are both integers; arrays,
/// slices, `Vec`s and sequences are all sequences. The order is only used to keep maps and
/// sets canonical, so that the derived equality is extensional.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SpecValue {
    Unit,
    Bool(bool),
    Int(BigInt),
    Seq(Arc<Vec<SpecValue>>),
    Struct(TypeId, Arc<Vec<SpecValue>>),
    Enum(TypeId, u32),
    Option(Option<Arc<SpecValue>>),
    /// [0.2] A variant with a non-empty payload (a fieldless variant is [`SpecValue::Enum`]).
    Variant(TypeId, u32, Arc<Vec<SpecValue>>),
    /// [0.2] `Map<K, V>`: finite, extensional.
    Map(Arc<BTreeMap<SpecValue, SpecValue>>),
    /// [0.2] `Set<T>`: finite, extensional.
    Set(Arc<BTreeSet<SpecValue>>),
    /// [0.2] The handle of a cell or task, which has no specification value.
    Opaque(OpaqueKind, u64),
}

impl SpecValue {
    pub fn int(v: i128) -> SpecValue {
        SpecValue::Int(BigInt::from(v))
    }

    pub fn seq(xs: Vec<SpecValue>) -> SpecValue {
        SpecValue::Seq(Arc::new(xs))
    }

    /// A variant in the normal representation (no payload: [`SpecValue::Enum`]).
    pub fn variant(ty: TypeId, index: u32, fields: Vec<SpecValue>) -> SpecValue {
        if fields.is_empty() {
            SpecValue::Enum(ty, index)
        } else {
            SpecValue::Variant(ty, index, Arc::new(fields))
        }
    }

    /// The variant index of an enum or `Option` value.
    pub fn tag(&self) -> Option<u32> {
        match self {
            SpecValue::Enum(_, k) | SpecValue::Variant(_, k, _) => Some(*k),
            SpecValue::Option(None) => Some(0),
            SpecValue::Option(Some(_)) => Some(1),
            _ => None,
        }
    }

    /// The payload fields of an enum or `Option` value.
    pub fn payload(&self) -> Vec<SpecValue> {
        match self {
            SpecValue::Variant(_, _, xs) => xs.to_vec(),
            SpecValue::Option(Some(x)) => vec![(**x).clone()],
            _ => Vec::new(),
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            SpecValue::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_int(&self) -> Option<&BigInt> {
        match self {
            SpecValue::Int(v) => Some(v),
            _ => None,
        }
    }
}

/// A frame slot: ⊥, an executable value, or the value of a ghost local (which may be unknown
/// when contracts are not checked or its definition could not be evaluated).
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Slot<'p> {
    Uninit,
    Val(Value),
    /// A whole aggregate shared with another local, a loan, or a contract snapshot.
    Shared(Arc<Value>),
    /// An immutable argument or a projection borrowed for the entire run.
    Borrowed(&'p Value),
    Ghost(SpecValue),
    GhostUnknown(String),
}

impl Slot<'_> {
    pub fn value(&self) -> Option<&Value> {
        match self {
            Self::Val(v) => Some(v),
            Self::Shared(v) => Some(v),
            Self::Borrowed(v) => Some(v),
            _ => None,
        }
    }

    /// Move the executable value out, leaving any snapshots of the old slot intact.
    pub fn take_value(&mut self) -> Option<Value> {
        self.value()?;
        match std::mem::replace(self, Self::Uninit) {
            Self::Val(v) => Some(v),
            Self::Shared(v) => Some(Arc::unwrap_or_clone(v)),
            Self::Borrowed(v) => Some(v.clone()),
            _ => unreachable!("checked executable slot"),
        }
    }

    pub fn value_mut(&mut self) -> Option<&mut Value> {
        // A Copy local can inherit a borrowed snapshot. Materialize it on write.
        if let Self::Borrowed(v) = self {
            *self = Self::Val((*v).clone());
        }
        match self {
            Self::Val(v) => Some(v),
            Self::Shared(v) => Some(Arc::make_mut(v)),
            _ => None,
        }
    }

    /// Keep an independent slot, sharing aggregate storage until a write.
    pub fn snapshot(&mut self) -> Self {
        if let Self::Val(v @ (Value::Array(_) | Value::Struct(..) | Value::Variant(..) | Value::Vec(..) | Value::Box(_))) = self {
            let value = std::mem::replace(v, Value::Unit);
            *self = Self::Shared(Arc::new(value));
        }
        self.clone()
    }

    pub fn shared_loan(&mut self) -> Option<Self> {
        self.value()?;
        Some(self.snapshot())
    }
}

/// Strip refinements (never loops: the program was validated).
pub(crate) fn strip<'t>(p: &'t Program, t: &'t Ty) -> &'t Ty {
    let mut cur = t;
    for _ in 0..=p.types.len() {
        match cur {
            Ty::Refined(id) => match p.types.get(id.index()) {
                Some(TypeDef::Refine(r)) => cur = &r.base,
                _ => return cur,
            },
            _ => return cur,
        }
    }
    cur
}

/// The refinement chain of a type, from the base outwards.
pub(crate) fn refinement_chain(p: &Program, t: &Ty) -> Vec<TypeId> {
    let mut out = Vec::new();
    let mut cur = t;
    for _ in 0..=p.types.len() {
        match cur {
            Ty::Refined(id) => match p.types.get(id.index()) {
                Some(TypeDef::Refine(r)) => {
                    out.push(*id);
                    cur = &r.base;
                }
                _ => break,
            },
            _ => break,
        }
    }
    out.reverse();
    out
}

/// The refinement predicates `to` has and `from` lacks, base to outermost (the obligations
/// of a value-preserving coercion).
pub(crate) fn missing_refinements(p: &Program, from: &Ty, to: &Ty) -> Vec<TypeId> {
    let have = refinement_chain(p, from);
    refinement_chain(p, to).into_iter().filter(|id| !have.contains(id)).collect()
}

/// Whether a type contains a refinement anywhere (and so has a non-trivial `wf` beyond
/// machine ranges). Cell contents are not part of `wf` of the cell (ch. 03 §6.4).
pub(crate) fn has_refinement(p: &Program, t: &Ty) -> bool {
    fn go(p: &Program, t: &Ty, seen: &mut Vec<TypeId>) -> bool {
        match t {
            Ty::Refined(_) | Ty::MathNat => true,
            Ty::Array(e, _) | Ty::Slice(e) | Ty::Option(e) | Ty::Seq(e) | Ty::Box(e) | Ty::Vec(e) | Ty::Shared(e) => {
                go(p, e, seen)
            }
            Ty::Struct(id) | Ty::Enum(id) => {
                if seen.contains(id) {
                    return false;
                }
                seen.push(*id);
                match p.types.get(id.index()) {
                    Some(TypeDef::Struct(s)) => s.fields.iter().any(|f| go(p, &f.ty, seen)),
                    Some(TypeDef::Enum(e)) => e.payloads.iter().flatten().any(|f| go(p, f, seen)),
                    _ => false,
                }
            }
            Ty::MathMap(k, v) => go(p, k, seen) || go(p, v, seen),
            Ty::MathSet(e) => go(p, e, seen),
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathInt | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => false,
        }
    }
    go(p, t, &mut Vec::new())
}

/// Whether a type is linear (ch. 03 §6.2): a `#[linear]` struct, `Task(T)`, or a type with a
/// linear component. Cells do not make their holder linear.
pub(crate) fn is_linear(p: &Program, t: &Ty) -> bool {
    fn go(p: &Program, t: &Ty, seen: &mut Vec<TypeId>) -> bool {
        match t {
            Ty::Task(_) => true,
            Ty::Refined(id) => match p.types.get(id.index()) {
                Some(TypeDef::Refine(r)) => go(p, &r.base, seen),
                _ => false,
            },
            Ty::Array(e, _) | Ty::Option(e) | Ty::Box(e) | Ty::Vec(e) | Ty::Shared(e) => go(p, e, seen),
            Ty::Struct(id) | Ty::Enum(id) => {
                if seen.contains(id) {
                    return false;
                }
                seen.push(*id);
                match p.types.get(id.index()) {
                    Some(TypeDef::Struct(s)) => s.linear || s.fields.iter().any(|f| go(p, &f.ty, seen)),
                    Some(TypeDef::Enum(e)) => e.payloads.iter().flatten().any(|f| go(p, f, seen)),
                    _ => false,
                }
            }
            Ty::Unit
            | Ty::Bool
            | Ty::Int(_)
            | Ty::BigInt
            | Ty::BigUint
            | Ty::Slice(_)
            | Ty::Mutex(_)
            | Ty::Atomic(_)
            | Ty::MathInt
            | Ty::MathNat
            | Ty::Seq(_)
            | Ty::MathMap(..)
            | Ty::MathSet(_) => false,
        }
    }
    go(p, t, &mut Vec::new())
}

/// Convert a specification value to an executable value of type `t`, checking shape and
/// machine ranges (not refinement predicates). `None` when it does not fit, and for cells
/// and tasks, which have no specification value. A `Vec` gets capacity equal to its length.
pub fn to_exec(p: &Program, v: &SpecValue, t: &Ty) -> Option<Value> {
    let all = |xs: &[SpecValue], tys: &mut dyn Iterator<Item = &Ty>| -> Option<Vec<Value>> {
        xs.iter().map(|x| tys.next().and_then(|t| to_exec(p, x, t))).collect()
    };
    match (strip(p, t), v) {
        (Ty::Unit, SpecValue::Unit) => Some(Value::Unit),
        (Ty::Bool, SpecValue::Bool(b)) => Some(Value::Bool(*b)),
        (Ty::BigInt, SpecValue::Int(x)) => Some(Value::BigInt(Box::new(x.clone()), false)),
        (Ty::BigUint, SpecValue::Int(x)) if !x.is_negative() => Some(Value::BigInt(Box::new(x.clone()), true)),
        (Ty::Int(it), SpecValue::Int(x)) => it.contains_big(x).then(|| Value::int_big(x.clone(), *it)),
        (Ty::Enum(id), SpecValue::Enum(id2, i)) if id == id2 => match p.types.get(id.index()) {
            Some(TypeDef::Enum(e)) if (*i as usize) < e.variants.len() && e.payload(*i).is_empty() => {
                Some(Value::Enum(*id, *i))
            }
            _ => None,
        },
        (Ty::Enum(id), SpecValue::Variant(id2, i, xs)) if id == id2 => match p.types.get(id.index()) {
            Some(TypeDef::Enum(e)) if (*i as usize) < e.variants.len() && e.payload(*i).len() == xs.len() => {
                all(xs, &mut e.payload(*i).iter()).map(|vs| Value::variant(*id, *i, vs))
            }
            _ => None,
        },
        (Ty::Array(e, n), SpecValue::Seq(xs)) if xs.len() == *n as usize => {
            xs.iter().map(|x| to_exec(p, x, e)).collect::<Option<Vec<_>>>().map(Value::Array)
        }
        (Ty::Slice(e), SpecValue::Seq(xs)) => {
            xs.iter().map(|x| to_exec(p, x, e)).collect::<Option<Vec<_>>>().map(Value::Array)
        }
        (Ty::Vec(e), SpecValue::Seq(xs)) => xs
            .iter()
            .map(|x| to_exec(p, x, e))
            .collect::<Option<Vec<_>>>()
            .map(|vs| {
                let cap = vs.len() as u64;
                Value::Vec(vs, cap)
            }),
        (Ty::Box(e), _) => to_exec(p, v, e).map(|x| Value::Box(Box::new(x))),
        (Ty::Shared(e), _) => to_exec(p, v, e).map(|x| Value::Shared(Arc::new(x))),
        (Ty::Option(e), SpecValue::Option(o)) => match o {
            None => Some(Value::Option(None)),
            Some(x) => to_exec(p, x, e).map(|v| Value::Option(Some(Box::new(v)))),
        },
        (Ty::Struct(id), SpecValue::Struct(id2, xs)) if id == id2 => match p.types.get(id.index()) {
            Some(TypeDef::Struct(s)) if s.fields.len() == xs.len() => {
                all(xs, &mut s.fields.iter().map(|f| &f.ty)).map(|vs| Value::Struct(*id, vs))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Whether an executable value has the shape of type `t` (machine ranges included,
/// refinement predicates not). A slice type accepts an array of any length. The content of a
/// cell is not inspected.
pub fn fits(p: &Program, v: &Value, t: &Ty) -> bool {
    // Inline fields have statically bounded depth. Visit indirect children
    // on a work list instead of recursing down the input tree.
    let mut pending = Vec::new();
    if !shape(p, v, t, &mut pending) {
        return false;
    }
    while let Some((values, ty)) = pending.pop() {
        if !values.iter().all(|x| shape(p, x, ty, &mut pending)) {
            return false;
        }
    }
    true
}

fn shape<'a>(p: &'a Program, v: &'a Value, t: &'a Ty, pending: &mut Vec<(&'a [Value], &'a Ty)>) -> bool {
    match (strip(p, t), v) {
        (Ty::Unit, Value::Unit) | (Ty::Bool, Value::Bool(_)) => true,
        (Ty::BigInt, Value::BigInt(_, false)) => true,
        (Ty::BigUint, Value::BigInt(x, true)) => !x.is_negative(),
        (Ty::Int(it), Value::Int(x, vt)) => it == vt && it.contains(*x),
        (Ty::Int(it), Value::Big(x, vt)) => it == vt && it.contains_big(x) && x.to_i128().is_none(),
        (Ty::Enum(id), Value::Enum(id2, i)) => {
            id == id2
                && matches!(p.types.get(id.index()), Some(TypeDef::Enum(e))
                    if (*i as usize) < e.variants.len() && e.payload(*i).is_empty())
        }
        (Ty::Enum(id), Value::Variant(id2, i, xs)) => {
            id == id2
                && !xs.is_empty()
                && matches!(p.types.get(id.index()), Some(TypeDef::Enum(e))
                    if (*i as usize) < e.variants.len() && e.payload(*i).len() == xs.len()
                        && e.payload(*i).iter().zip(xs).all(|(t, x)| shape(p, x, t, pending)))
        }
        (Ty::Array(e, n), Value::Array(xs)) => xs.len() == *n as usize && xs.iter().all(|x| shape(p, x, e, pending)),
        (Ty::Slice(e), Value::Array(xs)) => xs.iter().all(|x| shape(p, x, e, pending)),
        (Ty::Vec(e), Value::Vec(xs, cap)) => {
            // A vector can contain its parent type. Queue the slice as
            // one entry so wide primitive vectors need no per-item slots.
            pending.push((xs, e));
            xs.len() as u64 <= *cap
        }
        (Ty::Box(e), Value::Box(x)) => {
            pending.push((std::slice::from_ref(x.as_ref()), e));
            true
        }
        (Ty::Shared(e), Value::Shared(x)) => {
            pending.push((std::slice::from_ref(x.as_ref()), e));
            true
        }
        (Ty::Mutex(_), Value::Mutex(_)) | (Ty::Atomic(_), Value::Atomic(_)) | (Ty::Task(_), Value::Task(_)) => true,
        (Ty::Option(e), Value::Option(o)) => o.as_ref().is_none_or(|x| shape(p, x, e, pending)),
        (Ty::Struct(id), Value::Struct(id2, xs)) => {
            id == id2
                && matches!(p.types.get(id.index()), Some(TypeDef::Struct(s))
                    if s.fields.len() == xs.len() && s.fields.iter().zip(xs).all(|(f, x)| shape(p, x, &f.ty, pending)))
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------
// Integer operations (ch. 01 §6.1). `Err` carries the class of the domain violation.

/// The class of an executable fault (ch. 04 §1.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FaultClass {
    Bounds,
    Overflow,
    DivZero,
    Shift,
    Unreachable,
    /// [0.2] A `VariantCheck` found another variant (checked native exit status 106).
    Variant,
}

impl FaultClass {
    /// The class name used in obligation and fault identities.
    pub fn name(self) -> &'static str {
        match self {
            FaultClass::Bounds => "bounds",
            FaultClass::Overflow => "overflow",
            FaultClass::DivZero => "div_zero",
            FaultClass::Shift => "shift",
            FaultClass::Unreachable => "unreachable",
            FaultClass::Variant => "variant",
        }
    }

    /// The exit status of a checked native build that stops on this fault (ch. 05 §7,
    /// plan §1.6).
    pub fn exit_status(self) -> u8 {
        match self {
            FaultClass::Bounds => 101,
            FaultClass::Overflow => 102,
            FaultClass::DivZero => 103,
            FaultClass::Shift => 104,
            FaultClass::Unreachable => 105,
            FaultClass::Variant => 106,
        }
    }
}

fn bits_of(t: IntTy, v: i128) -> u128 {
    let mask = if t.bits() == 128 { u128::MAX } else { (1u128 << t.bits()) - 1 };
    (v as u128) & mask
}

fn from_bits(t: IntTy, b: u128) -> i128 {
    let mask = (1u128 << t.bits()) - 1;
    t.wrap((b & mask) as i128)
}

/// A non-comparison binary operator at type `t` on in-range operands (`b` is the `u32`
/// amount for shifts).
pub fn arith(op: BinOp, t: IntTy, a: i128, b: i128) -> Result<i128, FaultClass> {
    let fit = |v: i128| if t.contains(v) { Ok(v) } else { Err(FaultClass::Overflow) };
    match op {
        BinOp::Add => fit(a + b),
        BinOp::Sub => fit(a - b),
        BinOp::Mul => t.checked_mul(a, b).ok_or(FaultClass::Overflow),
        BinOp::AddWrap => Ok(t.wrap(a + b)),
        BinOp::SubWrap => Ok(t.wrap(a - b)),
        BinOp::MulWrap => Ok(t.wrapping_mul(a, b)),
        BinOp::Div | BinOp::Rem => {
            if b == 0 || (t.signed() && a == t.min() && b == -1) {
                return Err(FaultClass::DivZero);
            }
            // Rust's `/` truncates toward zero and `%` has the sign of the dividend.
            Ok(if op == BinOp::Div { a / b } else { a % b })
        }
        BinOp::Shl => {
            if b < 0 || b >= t.bits() as i128 {
                return Err(FaultClass::Shift);
            }
            t.checked_mul(a, 1i128 << b).ok_or(FaultClass::Overflow)
        }
        BinOp::ShlWrap => {
            if b < 0 || b >= t.bits() as i128 {
                return Err(FaultClass::Shift);
            }
            Ok(t.wrapping_mul(a, 1i128 << b))
        }
        BinOp::Shr => {
            if b < 0 || b >= t.bits() as i128 {
                return Err(FaultClass::Shift);
            }
            // Arithmetic shift of the exact value: floor(a / 2^b), sign-extending for signed
            // types and zero-filling for unsigned ones (whose values are non-negative).
            Ok(a >> b)
        }
        BinOp::BitAnd => Ok(from_bits(t, bits_of(t, a) & bits_of(t, b))),
        BinOp::BitOr => Ok(from_bits(t, bits_of(t, a) | bits_of(t, b))),
        BinOp::BitXor => Ok(from_bits(t, bits_of(t, a) ^ bits_of(t, b))),
        // Comparisons yield 0 or 1 here; `exec` evaluates them with `compare` instead.
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => Ok(compare(op, a, b) as i128),
    }
}

/// An ordered or equality comparison of two integers.
pub fn compare(op: BinOp, a: i128, b: i128) -> bool {
    match op {
        BinOp::Eq => a == b,
        BinOp::Ne => a != b,
        BinOp::Lt => a < b,
        BinOp::Le => a <= b,
        BinOp::Gt => a > b,
        _ => a >= b,
    }
}

/// Checked negation.
pub fn neg(t: IntTy, a: i128) -> Result<i128, FaultClass> {
    if t.contains(-a) && t.signed() {
        Ok(-a)
    } else {
        Err(FaultClass::Overflow)
    }
}

/// Bitwise complement.
pub fn bitnot(t: IntTy, a: i128) -> i128 {
    from_bits(t, !bits_of(t, a))
}

/// `a as to` (`wrapping == false`) or `a as% to`.
pub fn cast(a: i128, to: IntTy, wrapping: bool) -> Result<i128, FaultClass> {
    if wrapping {
        Ok(to.wrap(a))
    } else if to.contains(a) {
        Ok(a)
    } else {
        Err(FaultClass::Overflow)
    }
}

// ---------------------------------------------------------------------------------------------
// [0.2] The 128-bit integer types (ch. 01 §8.3): the same operations on exact operands. The
// functions above take `i128` operands and are only used for the narrower types.

/// The two's-complement bit pattern of a value of a 128-bit type.
fn wide_bits(a: &BigInt) -> u128 {
    match a.to_i128() {
        Some(x) => x as u128,
        None => a.to_u128().unwrap_or(0),
    }
}

/// The value of a 128-bit type with bit pattern `b`.
fn wide_from_bits(t: IntTy, b: u128) -> BigInt {
    if t.signed() {
        BigInt::from(b as i128)
    } else {
        BigInt::from(b)
    }
}

fn wide_shift_amount(t: IntTy, b: &BigInt) -> Result<usize, FaultClass> {
    match b.to_u32() {
        Some(k) if k < t.bits() => Ok(k as usize),
        _ => Err(FaultClass::Shift),
    }
}

/// [`arith`] for any integer type, on exact operands; used for `u128` and `i128`.
pub fn arith_wide(op: BinOp, t: IntTy, a: &BigInt, b: &BigInt) -> Result<BigInt, FaultClass> {
    let fit = |v: BigInt| if t.contains_big(&v) { Ok(v) } else { Err(FaultClass::Overflow) };
    match op {
        BinOp::Add => fit(a + b),
        BinOp::Sub => fit(a - b),
        BinOp::Mul => fit(a * b),
        BinOp::AddWrap => Ok(t.wrap_big(&(a + b))),
        BinOp::SubWrap => Ok(t.wrap_big(&(a - b))),
        BinOp::MulWrap => Ok(t.wrap_big(&(a * b))),
        BinOp::Div | BinOp::Rem => {
            if b.is_zero() || (t.signed() && *a == t.min_big() && *b == -BigInt::one()) {
                return Err(FaultClass::DivZero);
            }
            // `num-bigint` division truncates toward zero and the remainder has the sign of
            // the dividend, as in Rust.
            Ok(if op == BinOp::Div { a / b } else { a % b })
        }
        BinOp::Shl => {
            let k = wide_shift_amount(t, b)?;
            fit(a * (BigInt::one() << k))
        }
        BinOp::ShlWrap => {
            let k = wide_shift_amount(t, b)?;
            Ok(t.wrap_big(&(a * (BigInt::one() << k))))
        }
        BinOp::Shr => {
            let k = wide_shift_amount(t, b)?;
            // floor(a / 2^k), also for negative `a`.
            Ok(if a.is_negative() { -(((-a) + ((BigInt::one() << k) - 1u8)) >> k) } else { a >> k })
        }
        BinOp::BitAnd => Ok(wide_from_bits(t, wide_bits(a) & wide_bits(b))),
        BinOp::BitOr => Ok(wide_from_bits(t, wide_bits(a) | wide_bits(b))),
        BinOp::BitXor => Ok(wide_from_bits(t, wide_bits(a) ^ wide_bits(b))),
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            Ok(BigInt::from(compare_big(op, a, b) as u8))
        }
    }
}

/// [`compare`] on exact operands.
pub fn compare_big(op: BinOp, a: &BigInt, b: &BigInt) -> bool {
    match op {
        BinOp::Eq => a == b,
        BinOp::Ne => a != b,
        BinOp::Lt => a < b,
        BinOp::Le => a <= b,
        BinOp::Gt => a > b,
        _ => a >= b,
    }
}

/// [`neg`] on an exact operand.
pub fn neg_wide(t: IntTy, a: &BigInt) -> Result<BigInt, FaultClass> {
    let r = -a;
    if t.signed() && t.contains_big(&r) {
        Ok(r)
    } else {
        Err(FaultClass::Overflow)
    }
}

/// [`bitnot`] for a 128-bit type.
pub fn bitnot_wide(t: IntTy, a: &BigInt) -> BigInt {
    wide_from_bits(t, !wide_bits(a))
}

/// [`cast`] on an exact operand, to or from any integer type.
pub fn cast_big(a: &BigInt, to: IntTy, wrapping: bool) -> Result<BigInt, FaultClass> {
    if wrapping {
        Ok(to.wrap_big(a))
    } else if to.contains_big(a) {
        Ok(a.clone())
    } else {
        Err(FaultClass::Overflow)
    }
}

/// [`machine`] on exact operands; used when `t` is a 128-bit type.
pub fn machine_wide(op: MachineOp, t: IntTy, args: &[BigInt]) -> Option<BigInt> {
    let a = args.first()?;
    let zero = BigInt::zero();
    let b = args.get(1).unwrap_or(&zero);
    let r = match op {
        MachineOp::Cast => return t.contains_big(a).then(|| a.clone()),
        MachineOp::CastWrap => return Some(t.wrap_big(a)),
        MachineOp::BitNot => Ok(bitnot_wide(t, a)),
        MachineOp::BitAnd => arith_wide(BinOp::BitAnd, t, a, b),
        MachineOp::BitOr => arith_wide(BinOp::BitOr, t, a, b),
        MachineOp::BitXor => arith_wide(BinOp::BitXor, t, a, b),
        MachineOp::Shl => arith_wide(BinOp::Shl, t, a, b),
        MachineOp::ShlWrap => arith_wide(BinOp::ShlWrap, t, a, b),
        MachineOp::Shr => arith_wide(BinOp::Shr, t, a, b),
        MachineOp::AddWrap => arith_wide(BinOp::AddWrap, t, a, b),
        MachineOp::SubWrap => arith_wide(BinOp::SubWrap, t, a, b),
        MachineOp::MulWrap => arith_wide(BinOp::MulWrap, t, a, b),
    };
    r.ok()
}

/// A machine operation in a specification (`SpecKind::Machine`), with the domain of
/// ch. 02 §5: `None` for a value outside it.
pub fn machine(op: MachineOp, t: IntTy, args: &[i128]) -> Option<i128> {
    let a = *args.first()?;
    let b = args.get(1).copied().unwrap_or(0);
    let r = match op {
        MachineOp::Cast => return t.contains(a).then_some(a),
        MachineOp::CastWrap => return Some(t.wrap(a)),
        MachineOp::BitAnd => arith(BinOp::BitAnd, t, a, b),
        MachineOp::BitOr => arith(BinOp::BitOr, t, a, b),
        MachineOp::BitXor => arith(BinOp::BitXor, t, a, b),
        MachineOp::BitNot => Ok(bitnot(t, a)),
        MachineOp::Shl => arith(BinOp::Shl, t, a, b),
        MachineOp::ShlWrap => arith(BinOp::ShlWrap, t, a, b),
        MachineOp::Shr => arith(BinOp::Shr, t, a, b),
        MachineOp::AddWrap => arith(BinOp::AddWrap, t, a, b),
        MachineOp::SubWrap => arith(BinOp::SubWrap, t, a, b),
        MachineOp::MulWrap => arith(BinOp::MulWrap, t, a, b),
    };
    r.ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn moved_arrays_reuse_owned_storage_and_preserve_live_snapshots() {
        let make = || Slot::Val(Value::Array(vec![Value::Int(7, IntTy::U8); 4]));
        let data = |slot: &Slot| match slot.value().unwrap() {
            Value::Array(xs) => xs.as_ptr(),
            _ => unreachable!(),
        };
        for share_then_drop in [false, true] {
            let mut slot = make();
            let pointer = data(&slot);
            if share_then_drop {
                drop(slot.snapshot());
            }
            let Some(Value::Array(xs)) = slot.take_value() else { panic!("expected array") };
            assert_eq!(xs.as_ptr(), pointer);
            assert_eq!(slot, Slot::Uninit);
        }
        let mut slot = make();
        let snapshot = slot.snapshot();
        let Some(Value::Array(mut xs)) = slot.take_value() else { panic!("expected array") };
        xs[0] = Value::Int(9, IntTy::U8);
        assert_eq!(snapshot.value(), make().value());
        assert_eq!(slot, Slot::Uninit);
        let mut ghost = Slot::Ghost(SpecValue::Bool(true));
        assert_eq!(ghost.take_value(), None);
        assert_eq!(ghost, Slot::Ghost(SpecValue::Bool(true)));
    }

    #[test]
    fn division_truncates_and_remainder_follows_the_dividend() {
        assert_eq!(arith(BinOp::Div, IntTy::I32, -7, 3), Ok(-2));
        assert_eq!(arith(BinOp::Rem, IntTy::I32, -7, 3), Ok(-1));
        assert_eq!(arith(BinOp::Div, IntTy::I8, -128, -1), Err(FaultClass::DivZero));
        assert_eq!(arith(BinOp::Rem, IntTy::I8, -128, -1), Err(FaultClass::DivZero));
        assert_eq!(arith(BinOp::Div, IntTy::U8, 1, 0), Err(FaultClass::DivZero));
    }

    #[test]
    fn shifts() {
        assert_eq!(arith(BinOp::Shl, IntTy::U8, 1, 8), Err(FaultClass::Shift));
        assert_eq!(arith(BinOp::Shl, IntTy::U8, 2, 7), Err(FaultClass::Overflow));
        assert_eq!(arith(BinOp::Shl, IntTy::I8, -1, 7), Ok(-128));
        assert_eq!(arith(BinOp::ShlWrap, IntTy::U8, 3, 7), Ok(128));
        assert_eq!(arith(BinOp::Shr, IntTy::I8, -7, 1), Ok(-4));
        assert_eq!(arith(BinOp::Shr, IntTy::U64, u64::MAX as i128, 63), Ok(1));
        assert_eq!(arith(BinOp::Shl, IntTy::U64, u64::MAX as i128, 63), Err(FaultClass::Overflow));
    }

    #[test]
    fn bitwise_on_twos_complement() {
        assert_eq!(arith(BinOp::BitAnd, IntTy::I8, -1, 5), Ok(5));
        assert_eq!(arith(BinOp::BitOr, IntTy::I8, -128, 1), Ok(-127));
        assert_eq!(arith(BinOp::BitXor, IntTy::U8, 0xff, 0x0f), Ok(0xf0));
        assert_eq!(bitnot(IntTy::I8, 0), -1);
        assert_eq!(bitnot(IntTy::U64, 0), u64::MAX as i128);
    }
}
