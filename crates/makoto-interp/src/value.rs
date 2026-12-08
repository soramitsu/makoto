//! Executable values, specification values, and the integer operations of
//! `kotowari/01-language.md` §6.1.

use makoto_core::*;
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use std::sync::Arc;

/// An executable value (ch. 03 §4.1). Refinements are erased: a value of a refined type is a
/// value of its base type. Integers carry their machine type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Unit,
    Bool(bool),
    Int(i128, IntTy),
    Enum(TypeId, u32),
    Array(Vec<Value>),
    Struct(TypeId, Vec<Value>),
    Option(Option<Box<Value>>),
}

impl Value {
    pub fn int(v: i128, t: IntTy) -> Value {
        Value::Int(v, t)
    }

    /// The value as a specification value (an array becomes a sequence).
    pub fn to_spec(&self) -> SpecValue {
        match self {
            Value::Unit => SpecValue::Unit,
            Value::Bool(b) => SpecValue::Bool(*b),
            Value::Int(v, _) => SpecValue::Int(BigInt::from(*v)),
            Value::Enum(t, i) => SpecValue::Enum(*t, *i),
            Value::Array(xs) => SpecValue::Seq(Arc::new(xs.iter().map(Value::to_spec).collect())),
            Value::Struct(t, xs) => SpecValue::Struct(*t, Arc::new(xs.iter().map(Value::to_spec).collect())),
            Value::Option(o) => SpecValue::Option(o.as_ref().map(|v| Arc::new(v.to_spec()))),
        }
    }
}

/// A specification value. Machine and mathematical integers are both integers; arrays,
/// slices and sequences are all sequences.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpecValue {
    Unit,
    Bool(bool),
    Int(BigInt),
    Seq(Arc<Vec<SpecValue>>),
    Struct(TypeId, Arc<Vec<SpecValue>>),
    Enum(TypeId, u32),
    Option(Option<Arc<SpecValue>>),
}

impl SpecValue {
    pub fn int(v: i128) -> SpecValue {
        SpecValue::Int(BigInt::from(v))
    }

    pub fn seq(xs: Vec<SpecValue>) -> SpecValue {
        SpecValue::Seq(Arc::new(xs))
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
pub(crate) enum Slot {
    Uninit,
    Val(Value),
    /// A whole aggregate shared with another local, a loan, or a contract snapshot.
    Shared(Arc<Value>),
    Ghost(SpecValue),
    GhostUnknown(String),
}

impl Slot {
    pub fn value(&self) -> Option<&Value> {
        match self {
            Self::Val(v) => Some(v),
            Self::Shared(v) => Some(v),
            _ => None,
        }
    }

    /// Move the executable value out, leaving any snapshots of the old slot intact.
    pub fn take_value(&mut self) -> Option<Value> {
        self.value()?;
        match std::mem::replace(self, Self::Uninit) {
            Self::Val(v) => Some(v),
            Self::Shared(v) => Some(Arc::unwrap_or_clone(v)),
            _ => unreachable!("checked executable slot"),
        }
    }

    pub fn value_mut(&mut self) -> Option<&mut Value> {
        match self {
            Self::Val(v) => Some(v),
            Self::Shared(v) => Some(Arc::make_mut(v)),
            _ => None,
        }
    }

    /// Keep an independent slot, sharing aggregate storage until a write.
    pub fn snapshot(&mut self) -> Self {
        if let Self::Val(v @ (Value::Array(_) | Value::Struct(..))) = self {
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
/// machine ranges).
pub(crate) fn has_refinement(p: &Program, t: &Ty) -> bool {
    match t {
        Ty::Refined(_) | Ty::MathNat => true,
        Ty::Array(e, _) | Ty::Slice(e) | Ty::Option(e) | Ty::Seq(e) => has_refinement(p, e),
        Ty::Struct(id) => match p.types.get(id.index()) {
            Some(TypeDef::Struct(s)) => s.fields.iter().any(|f| has_refinement(p, &f.ty)),
            _ => false,
        },
        _ => false,
    }
}

/// Convert a specification value to an executable value of type `t`, checking shape and
/// machine ranges (not refinement predicates). `None` when it does not fit.
pub fn to_exec(p: &Program, v: &SpecValue, t: &Ty) -> Option<Value> {
    match (strip(p, t), v) {
        (Ty::Unit, SpecValue::Unit) => Some(Value::Unit),
        (Ty::Bool, SpecValue::Bool(b)) => Some(Value::Bool(*b)),
        (Ty::Int(it), SpecValue::Int(x)) => {
            let x = x.to_i128()?;
            it.contains(x).then_some(Value::Int(x, *it))
        }
        (Ty::Enum(id), SpecValue::Enum(id2, i)) if id == id2 => match p.types.get(id.index()) {
            Some(TypeDef::Enum(e)) if (*i as usize) < e.variants.len() => Some(Value::Enum(*id, *i)),
            _ => None,
        },
        (Ty::Array(e, n), SpecValue::Seq(xs)) if xs.len() == *n as usize => {
            xs.iter().map(|x| to_exec(p, x, e)).collect::<Option<Vec<_>>>().map(Value::Array)
        }
        (Ty::Slice(e), SpecValue::Seq(xs)) => {
            xs.iter().map(|x| to_exec(p, x, e)).collect::<Option<Vec<_>>>().map(Value::Array)
        }
        (Ty::Option(e), SpecValue::Option(o)) => match o {
            None => Some(Value::Option(None)),
            Some(x) => to_exec(p, x, e).map(|v| Value::Option(Some(Box::new(v)))),
        },
        (Ty::Struct(id), SpecValue::Struct(id2, xs)) if id == id2 => match p.types.get(id.index()) {
            Some(TypeDef::Struct(s)) if s.fields.len() == xs.len() => s
                .fields
                .iter()
                .zip(xs.iter())
                .map(|(f, x)| to_exec(p, x, &f.ty))
                .collect::<Option<Vec<_>>>()
                .map(|vs| Value::Struct(*id, vs)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether an executable value has the shape of type `t` (machine ranges included,
/// refinement predicates not). A slice type accepts an array of any length.
pub fn fits(p: &Program, v: &Value, t: &Ty) -> bool {
    match (strip(p, t), v) {
        (Ty::Unit, Value::Unit) | (Ty::Bool, Value::Bool(_)) => true,
        (Ty::Int(it), Value::Int(x, vt)) => it == vt && it.contains(*x),
        (Ty::Enum(id), Value::Enum(id2, i)) => {
            id == id2 && matches!(p.types.get(id.index()), Some(TypeDef::Enum(e)) if (*i as usize) < e.variants.len())
        }
        (Ty::Array(e, n), Value::Array(xs)) => xs.len() == *n as usize && xs.iter().all(|x| fits(p, x, e)),
        (Ty::Slice(e), Value::Array(xs)) => xs.iter().all(|x| fits(p, x, e)),
        (Ty::Option(e), Value::Option(o)) => o.as_ref().is_none_or(|x| fits(p, x, e)),
        (Ty::Struct(id), Value::Struct(id2, xs)) => {
            id == id2
                && matches!(p.types.get(id.index()), Some(TypeDef::Struct(s))
                    if s.fields.len() == xs.len() && s.fields.iter().zip(xs).all(|(f, x)| fits(p, x, &f.ty)))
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
