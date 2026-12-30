//! Core types.

use crate::{Program, TypeDef, TypeId};
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};
use std::fmt;

/// The machine integer types. `usize` is 64 bits on every target. `U128` and `I128` are
/// the 0.2 additions (ch. 03 §6.1); they are appended so that the 0.1 variants keep their
/// tags and their order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum IntTy {
    U8,
    U16,
    U32,
    U64,
    Usize,
    I8,
    I16,
    I32,
    I64,
    /// `u128` [0.2]: `[0, 2^128)`.
    U128,
    /// `i128` [0.2]: `[-2^127, 2^127)`.
    I128,
}

impl IntTy {
    /// The integer types of the 0.1 profile, in declaration order. Tests and tables that
    /// enumerate every 0.1 integer type iterate this; the 128-bit types are in [`IntTy::WIDE`].
    pub const ALL: [IntTy; 9] = [
        IntTy::U8,
        IntTy::U16,
        IntTy::U32,
        IntTy::U64,
        IntTy::Usize,
        IntTy::I8,
        IntTy::I16,
        IntTy::I32,
        IntTy::I64,
    ];

    /// The 128-bit integer types of the 0.2 profile (ch. 01 §8.3).
    pub const WIDE: [IntTy; 2] = [IntTy::U128, IntTy::I128];

    /// Every integer type of the 0.2 profile, in declaration order: [`IntTy::ALL`] followed
    /// by [`IntTy::WIDE`].
    pub const ALL_02: [IntTy; 11] = [
        IntTy::U8,
        IntTy::U16,
        IntTy::U32,
        IntTy::U64,
        IntTy::Usize,
        IntTy::I8,
        IntTy::I16,
        IntTy::I32,
        IntTy::I64,
        IntTy::U128,
        IntTy::I128,
    ];

    pub fn bits(self) -> u32 {
        match self {
            IntTy::U8 | IntTy::I8 => 8,
            IntTy::U16 | IntTy::I16 => 16,
            IntTy::U32 | IntTy::I32 => 32,
            IntTy::U64 | IntTy::I64 | IntTy::Usize => 64,
            IntTy::U128 | IntTy::I128 => 128,
        }
    }

    pub fn signed(self) -> bool {
        matches!(self, IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128)
    }

    /// Whether this is one of the 128-bit types of the 0.2 profile.
    pub fn is_wide(self) -> bool {
        matches!(self, IntTy::U128 | IntTy::I128)
    }

    /// Smallest value of the type.
    pub fn min(self) -> i128 {
        if self.signed() {
            // `-(2^(bits-1))`, written so that `bits == 128` does not overflow.
            i128::MIN >> (128 - self.bits())
        } else {
            0
        }
    }

    /// Largest value of the type.
    ///
    /// # Panics
    ///
    /// For [`IntTy::U128`], whose maximum `2^128 − 1` is not an `i128`. Code that handles
    /// 128-bit types uses [`IntTy::max_big`].
    pub fn max(self) -> i128 {
        match self {
            IntTy::U128 => panic!("u128::MAX is not representable as i128; use IntTy::max_big"),
            _ if self.signed() => i128::MAX >> (128 - self.bits()),
            _ => (1i128 << self.bits()) - 1,
        }
    }

    /// Smallest value of the type, exactly, for every integer type.
    pub fn min_big(self) -> BigInt {
        BigInt::from(self.min())
    }

    /// Largest value of the type, exactly, for every integer type.
    pub fn max_big(self) -> BigInt {
        match self {
            IntTy::U128 => BigInt::from(u128::MAX),
            _ => BigInt::from(self.max()),
        }
    }

    /// Whether `v` is a value of the type. Exact for every type: an `i128` is a `u128`
    /// value exactly when it is non-negative.
    pub fn contains(self, v: i128) -> bool {
        match self {
            IntTy::U128 => v >= 0,
            _ => self.min() <= v && v <= self.max(),
        }
    }

    /// Whether `v` is a value of the type, for values of any size.
    pub fn contains_big(self, v: &BigInt) -> bool {
        self.min_big() <= *v && *v <= self.max_big()
    }

    /// The exact product, if it is representable in this type. (A product of two 64-bit
    /// values can exceed `i128`, so consumers must not multiply in `i128` and then test.)
    pub fn checked_mul(self, a: i128, b: i128) -> Option<i128> {
        a.checked_mul(b).filter(|v| self.contains(*v))
    }

    /// `a *% b`: the product modulo `2^bits`, reinterpreted in this type. Correct for all
    /// operands of the type, including where the exact product does not fit `i128`.
    ///
    /// # Panics
    ///
    /// For [`IntTy::U128`] when the wrapped product is at least `2^127` (not an `i128`).
    pub fn wrapping_mul(self, a: i128, b: i128) -> i128 {
        let product = (a as u128).wrapping_mul(b as u128);
        let low = if self.bits() == 128 { product } else { product & ((1u128 << self.bits()) - 1) };
        match self {
            IntTy::I128 => low as i128,
            IntTy::U128 => i128::try_from(low).expect("wrapped u128 product exceeds i128"),
            _ => self.wrap(low as i128),
        }
    }

    /// Reduce `v` modulo `2^bits` and reinterpret in this type (`+%`, `as%`, …). `v` must be
    /// an exact value; for products use [`IntTy::wrapping_mul`].
    ///
    /// # Panics
    ///
    /// For [`IntTy::U128`] and a negative `v`, whose reduction exceeds `i128`.
    pub fn wrap(self, v: i128) -> i128 {
        match self {
            // Every `i128` is already an `i128` value.
            IntTy::I128 => v,
            IntTy::U128 => {
                assert!(v >= 0, "u128 reduction of a negative value is not representable as i128");
                v
            }
            _ => {
                let m = 1i128 << self.bits();
                let r = v.rem_euclid(m);
                if self.signed() && r > self.max() {
                    r - m
                } else {
                    r
                }
            }
        }
    }

    /// Reduce `v` modulo `2^bits` and reinterpret in this type, exactly, for every integer
    /// type and every `v`. This is [`IntTy::wrap`] without its `i128` limits: code that
    /// handles the 128-bit types computes wrapping results (`+%`, `*%`, `as%`, …) in
    /// `BigInt` and reduces here.
    pub fn wrap_big(self, v: &BigInt) -> BigInt {
        let modulus = BigInt::from(1u8) << self.bits();
        let mut r = v % &modulus;
        if r.sign() == num_bigint::Sign::Minus {
            r += &modulus;
        }
        if self.signed() && r > self.max_big() {
            r -= &modulus;
        }
        r
    }

    pub fn name(self) -> &'static str {
        match self {
            IntTy::U8 => "u8",
            IntTy::U16 => "u16",
            IntTy::U32 => "u32",
            IntTy::U64 => "u64",
            IntTy::Usize => "usize",
            IntTy::I8 => "i8",
            IntTy::I16 => "i16",
            IntTy::I32 => "i32",
            IntTy::I64 => "i64",
            IntTy::U128 => "u128",
            IntTy::I128 => "i128",
        }
    }

    /// The type named by a 0.1 integer keyword. The 128-bit keywords are not accepted here;
    /// see [`IntTy::from_name_02`].
    pub fn from_name(s: &str) -> Option<IntTy> {
        IntTy::ALL.into_iter().find(|t| t.name() == s)
    }

    /// The type named by any integer keyword of the 0.2 profile, `u128` and `i128` included.
    pub fn from_name_02(s: &str) -> Option<IntTy> {
        IntTy::ALL_02.into_iter().find(|t| t.name() == s)
    }
}

impl fmt::Display for IntTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A Core type. Reference-ness is not part of a type: it is the [`crate::ParamMode`] of a
/// parameter, and the parameter's `Ty` is the type of the referent.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Ty {
    Unit,
    Bool,
    Int(IntTy),
    /// `[T; N]`, `T` a scalar, `0 <= N <= 65535`.
    Array(Box<Ty>, u32),
    /// `[T]` — only as the referent type of a reference parameter.
    Slice(Box<Ty>),
    /// `Option<T>`, where `T` is an executable Copy type.
    Option(Box<Ty>),
    Struct(TypeId),
    Enum(TypeId),
    /// A refinement alias; its base and predicate are in the [`crate::RefineDef`].
    Refined(TypeId),
    /// `int` — specification only.
    MathInt,
    /// `nat` — specification only; the refinement `int where self >= 0`.
    MathNat,
    /// `Seq<T>` — specification only.
    Seq(Box<Ty>),
    /// `Box<T>` [0.2]: an owned `T` on the heap, with value semantics; not Copy.
    Box(Box<Ty>),
    /// `Vec<T>` [0.2]: an owned growable sequence with a capacity; not Copy.
    Vec(Box<Ty>),
    /// `Shared<T>` [0.2]: a shared, immutable, reference-counted `T`; not Copy.
    Shared(Box<Ty>),
    /// `Mutex<T>` [0.2]: an interior-mutable cell reached only by `WithLock`; not Copy.
    Mutex(Box<Ty>),
    /// `Atomic<T>` [0.2]: a sequentially consistent integer cell, `T` an integer type or a
    /// refinement of one; not Copy.
    Atomic(Box<Ty>),
    /// `Task<T>` [0.2]: the handle of a spawned task producing `T`; linear.
    Task(Box<Ty>),
    /// `Map<K, V>` [0.2] — specification only.
    MathMap(Box<Ty>, Box<Ty>),
    /// `Set<T>` [0.2] — specification only.
    MathSet(Box<Ty>),
    /// [0.2] Executable arbitrary-precision integers with immutable value semantics.
    BigInt,
    BigUint,
}

impl Ty {
    /// The fixed array type of a byte string literal.
    pub fn byte_array(len: u32) -> Ty {
        Ty::Array(Box::new(Ty::Int(IntTy::U8)), len)
    }

    pub fn int(t: IntTy) -> Ty {
        Ty::Int(t)
    }

    pub fn is_big(&self) -> bool {
        matches!(self, Ty::BigInt | Ty::BigUint)
    }

    pub fn big(unsigned: bool) -> Self {
        if unsigned { Ty::BigUint } else { Ty::BigInt }
    }

    /// Whether the type exists only in specifications.
    pub fn is_spec_only(&self) -> bool {
        match self {
            Ty::MathInt | Ty::MathNat | Ty::Seq(_) | Ty::MathMap(..) | Ty::MathSet(_) => true,
            Ty::Array(t, _)
            | Ty::Slice(t)
            | Ty::Option(t)
            | Ty::Box(t)
            | Ty::Vec(t)
            | Ty::Shared(t)
            | Ty::Mutex(t)
            | Ty::Atomic(t)
            | Ty::Task(t) => t.is_spec_only(),
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::Struct(_) | Ty::Enum(_) | Ty::Refined(_) => false,
        }
    }

    /// Whether the type is one of the 0.2 additions at its head (ch. 03 §6.1): a 128-bit
    /// or arbitrary-precision integer, `Box`, `Vec`, `Shared`, `Mutex`, `Atomic`, `Task`, `Map` or `Set`. Nested
    /// occurrences are found by [`Ty::mentions_02`].
    pub fn is_02_head(&self) -> bool {
        match self {
            Ty::Int(t) => t.is_wide(),
            Ty::BigInt | Ty::BigUint => true,
            Ty::Box(_)
            | Ty::Vec(_)
            | Ty::Shared(_)
            | Ty::Mutex(_)
            | Ty::Atomic(_)
            | Ty::Task(_)
            | Ty::MathMap(..)
            | Ty::MathSet(_) => true,
            Ty::Unit
            | Ty::Bool
            | Ty::Array(..)
            | Ty::Slice(_)
            | Ty::Option(_)
            | Ty::Struct(_)
            | Ty::Enum(_)
            | Ty::Refined(_)
            | Ty::MathInt
            | Ty::MathNat
            | Ty::Seq(_) => false,
        }
    }

    /// Whether a 0.2 type constructor occurs anywhere in the type expression (not through
    /// named types, whose definitions are checked where they are declared).
    pub fn mentions_02(&self) -> bool {
        self.is_02_head()
            || match self {
                Ty::Array(t, _) | Ty::Slice(t) | Ty::Option(t) | Ty::Seq(t) => t.mentions_02(),
                _ => false,
            }
    }

    /// Receiver of a specification field projection (ch. 02 §11.1). The
    /// owner remains on the operand in Core. Executable places still need
    /// each explicit `Proj::Deref` and its loan and move checks.
    pub fn spec_field_base(&self) -> &Ty {
        let mut ty = self;
        while let Ty::Box(inner) | Ty::Shared(inner) = ty {
            ty = inner;
        }
        ty
    }

    /// The erased scalar base: named refinements removed recursively, and `nat` mapped to
    /// `int` (it is the refinement `int where self >= 0`). Non-scalar types are returned
    /// unchanged.
    pub fn base<'a>(&'a self, program: &'a Program) -> &'a Ty {
        match self {
            Ty::Refined(id) => match program.ty(*id) {
                TypeDef::Refine(r) => r.base.base(program),
                _ => self,
            },
            Ty::MathNat => &Ty::MathInt,
            _ => self,
        }
    }

    /// The machine integer type underneath, looking through refinements.
    pub fn as_int(&self, program: &Program) -> Option<IntTy> {
        match self.base(program) {
            Ty::Int(t) => Some(*t),
            _ => None,
        }
    }

    /// Scalars: `bool`, executable integers, fieldless enums, and refinements of those.
    pub fn is_scalar(&self, program: &Program) -> bool {
        matches!(self.base(program), Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::Enum(_))
    }

    /// `kotowari/01-language.md` §3.1 and, for the 0.2 types, §8.3. The heap, cell and task
    /// types are never Copy.
    pub fn is_copy(&self, program: &Program) -> bool {
        match self {
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::Refined(_) => true,
            Ty::Enum(id) => match program.ty(*id) {
                // A function value owns its environment, even when all targets
                // happen to be captureless. Other enums follow their payloads.
                TypeDef::Enum(e) => e.origin != Some(crate::TypeOrigin::FnType) && e.payloads.iter().flatten().all(|t| t.is_copy(program)),
                _ => true,
            },
            Ty::Array(t, _) | Ty::Option(t) => t.is_copy(program),
            Ty::Struct(id) => match program.ty(*id) {
                TypeDef::Struct(s) => s.copy,
                _ => false,
            },
            Ty::Slice(_) => false,
            Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => false,
            Ty::MathInt | Ty::MathNat | Ty::Seq(_) | Ty::MathMap(..) | Ty::MathSet(_) => true,
        }
    }

    /// Render for diagnostics.
    pub fn display<'a>(&'a self, program: &'a Program) -> TyDisplay<'a> {
        TyDisplay { ty: self, program }
    }
}

pub struct TyDisplay<'a> {
    ty: &'a Ty,
    program: &'a Program,
}

impl fmt::Display for TyDisplay<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let p = self.program;
        match self.ty {
            Ty::Unit => write!(f, "()"),
            Ty::Bool => write!(f, "bool"),
            Ty::Int(t) => write!(f, "{t}"),
            Ty::Array(t, n) => write!(f, "[{}; {n}]", t.display(p)),
            Ty::Slice(t) => write!(f, "[{}]", t.display(p)),
            Ty::Option(t) => write!(f, "Option<{}>", t.display(p)),
            Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => write!(f, "{}", p.ty(*id).name().name),
            Ty::BigInt => write!(f, "BigInt"),
            Ty::BigUint => write!(f, "BigUint"),
            Ty::MathInt => write!(f, "int"),
            Ty::MathNat => write!(f, "nat"),
            Ty::Seq(t) => write!(f, "Seq<{}>", t.display(p)),
            Ty::Box(t) => write!(f, "Box<{}>", t.display(p)),
            Ty::Vec(t) => write!(f, "Vec<{}>", t.display(p)),
            Ty::Shared(t) => write!(f, "Shared<{}>", t.display(p)),
            Ty::Mutex(t) => write!(f, "Mutex<{}>", t.display(p)),
            Ty::Atomic(t) => write!(f, "Atomic<{}>", t.display(p)),
            Ty::Task(t) => write!(f, "Task<{}>", t.display(p)),
            Ty::MathMap(k, v) => write!(f, "Map<{}, {}>", k.display(p), v.display(p)),
            Ty::MathSet(t) => write!(f, "Set<{}>", t.display(p)),
        }
    }
}

/// Singleton outcome checks for one immutable program (ch. 02 §10.2).
/// Reuse across functions so shared aggregate types are inspected only once.
pub struct SingletonOutcomes<'a> {
    program: &'a Program,
    known: Vec<Option<bool>>,
}

impl<'a> SingletonOutcomes<'a> {
    pub fn new(program: &'a Program) -> Self {
        Self { program, known: Vec::new() }
    }

    /// The result and each mutable referent must have just one possible value.
    pub fn check(&mut self, f: &crate::Func) -> bool {
        self.singleton(&f.ret) && f.params.iter().filter(|p| p.mode == crate::ParamMode::RefMut)
            .all(|p| f.locals.get(p.local.index()).is_some_and(|l| self.singleton(&l.ty)))
    }

    fn singleton(&mut self, ty: &Ty) -> bool {
        let mut next = Some(ty);
        let mut pending = Vec::new();
        loop {
            if let Some(ty) = next.take() {
                match ty {
                    Ty::Unit | Ty::Array(_, 0) => {}
                    Ty::Struct(id) | Ty::Enum(id) => {
                        match (ty, self.program.types.get(id.index())) {
                            (Ty::Struct(_), Some(TypeDef::Struct(_))) => {}
                            (Ty::Enum(_), Some(TypeDef::Enum(e))) if e.variants.len() == 1 => {}
                            _ => return false,
                        }
                        if self.known.is_empty() {
                            self.known.resize(self.program.types.len(), None);
                        }
                        match self.known[id.index()] {
                            Some(false) => return false,
                            Some(true) => {}
                            None => {
                                // A failed child makes every pending ancestor non-singleton.
                                // A cycle in malformed Core also fails closed on this marker.
                                self.known[id.index()] = Some(false);
                                pending.push((*id, 0));
                            }
                        }
                    }
                    _ => return false,
                }
            }
            let Some((id, index)) = pending.last_mut() else { return true };
            next = match self.program.ty(*id) {
                TypeDef::Struct(s) => s.fields.get(*index).map(|f| &f.ty),
                TypeDef::Enum(e) => e.payload(0).get(*index),
                TypeDef::Refine(_) => return false,
            };
            if next.is_some() {
                *index += 1;
            } else {
                self.known[id.index()] = Some(true);
                pending.pop();
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn singleton_outcomes_reuse_deep_shared_fields_and_reject_cycles() {
        use crate::{EnumDef, FieldDef, QName, StructDef};
        use makoto_base::Span;

        let mut p = Program {
            package: "outcomes".into(), files: vec![], types: vec![], consts: vec![],
            spec_fns: vec![], lemmas: vec![], fns: vec![], examples: vec![], entry: None,
        };
        let mut ty = Ty::Array(Box::new(Ty::Bool), 0);
        for i in 0..8192 {
            let fields = ["a", "b"].map(|name| FieldDef { name: name.into(), ty: ty.clone() });
            p.types.push(TypeDef::Struct(StructDef {
                name: QName::new("m", format!("T{i}")), fields: fields.into(),
                copy: false, linear: false, origin: None, span: Span::DUMMY,
            }));
            ty = Ty::Struct(TypeId(i));
        }
        let wrapper = Ty::Enum(TypeId(p.types.len() as u32));
        p.types.push(TypeDef::Enum(EnumDef {
            name: QName::new("m", "Wrapper"), variants: vec!["One".into()],
            payloads: vec![vec![ty.clone(), Ty::Unit]], origin: None, span: Span::DUMMY,
        }));
        let mut outcomes = SingletonOutcomes::new(&p);
        assert!(outcomes.singleton(&wrapper));
        assert!(outcomes.singleton(&ty));
        assert!(!outcomes.singleton(&Ty::Enum(TypeId(0))));
        assert!(!outcomes.singleton(&Ty::Struct(TypeId(u32::MAX))));

        let TypeDef::Struct(first) = &mut p.types[0] else { unreachable!() };
        first.fields[1].ty = ty.clone();
        let mut outcomes = SingletonOutcomes::new(&p);
        assert!(!outcomes.singleton(&wrapper));
        assert!(!outcomes.singleton(&ty));
    }

    #[test]
    fn ranges() {
        assert_eq!(IntTy::U8.max(), 255);
        assert_eq!(IntTy::I8.min(), -128);
        assert_eq!(IntTy::U64.max(), u64::MAX as i128);
        assert_eq!(IntTy::I64.min(), i64::MIN as i128);
        assert_eq!(IntTy::Usize.bits(), 64);
    }

    #[test]
    fn wrapping() {
        assert_eq!(IntTy::U8.wrap(256), 0);
        assert_eq!(IntTy::U8.wrap(-1), 255);
        assert_eq!(IntTy::I8.wrap(128), -128);
        assert_eq!(IntTy::I8.wrap(-129), 127);
        assert_eq!(IntTy::I32.wrap(i32::MAX as i128 + 1), i32::MIN as i128);
        assert_eq!(IntTy::U64.wrap(-1), u64::MAX as i128);
    }

    #[test]
    fn full_width_multiplication() {
        let m = u64::MAX as i128;
        assert_eq!(IntTy::U64.checked_mul(m, m), None);
        assert_eq!(IntTy::U64.checked_mul(m, 1), Some(m));
        // (2^64 - 1)^2 mod 2^64 == 1
        assert_eq!(IntTy::U64.wrapping_mul(m, m), 1);
        assert_eq!(IntTy::I64.wrapping_mul(i64::MIN as i128, -1), i64::MIN as i128);
        assert_eq!(IntTy::I8.wrapping_mul(-128, -1), -128);
        assert_eq!(IntTy::U8.wrapping_mul(16, 16), 0);
        assert_eq!(IntTy::I32.checked_mul(-65536, 32768), Some(i32::MIN as i128));
        assert_eq!(IntTy::I32.checked_mul(65536, 32768), None);
    }

    #[test]
    fn the_0_1_types_keep_their_tables() {
        // `ALL` is what 0.1 tables and tests enumerate; the 128-bit types are appended.
        assert_eq!(IntTy::ALL.len(), 9);
        assert!(IntTy::ALL.iter().all(|t| !t.is_wide()));
        assert_eq!(&IntTy::ALL_02[..9], &IntTy::ALL[..]);
        assert_eq!(&IntTy::ALL_02[9..], &IntTy::WIDE[..]);
        let mut sorted = IntTy::ALL_02;
        sorted.sort();
        assert_eq!(sorted, IntTy::ALL_02, "declaration order is the derived order");
        for t in IntTy::ALL_02 {
            assert_eq!(IntTy::from_name_02(t.name()), Some(t));
            assert_eq!(IntTy::from_name(t.name()), (!t.is_wide()).then_some(t));
        }
    }

    #[test]
    fn wide_ranges_are_exact() {
        assert_eq!(IntTy::U128.bits(), 128);
        assert!(!IntTy::U128.signed() && IntTy::I128.signed());
        assert_eq!(IntTy::I128.min(), i128::MIN);
        assert_eq!(IntTy::I128.max(), i128::MAX);
        assert_eq!(IntTy::U128.min(), 0);
        assert_eq!(IntTy::U128.max_big(), BigInt::from(u128::MAX));
        assert_eq!(IntTy::I128.min_big(), BigInt::from(i128::MIN));
        assert!(IntTy::U128.contains(i128::MAX) && !IntTy::U128.contains(-1));
        assert!(IntTy::U128.contains_big(&BigInt::from(u128::MAX)));
        assert!(!IntTy::U128.contains_big(&(BigInt::from(u128::MAX) + 1)));
        assert!(!IntTy::I128.contains_big(&(BigInt::from(i128::MAX) + 1)));
        // The 0.1 types agree with their `i128` forms.
        for t in IntTy::ALL {
            assert_eq!(t.min_big(), BigInt::from(t.min()));
            assert_eq!(t.max_big(), BigInt::from(t.max()));
        }
    }

    #[test]
    fn wrap_big_agrees_with_wrap_and_covers_the_wide_types() {
        let samples: [i128; 9] = [0, 1, -1, 127, 128, -129, 65_536, i64::MAX as i128 + 1, i64::MIN as i128 - 1];
        for t in IntTy::ALL {
            for v in samples {
                assert_eq!(t.wrap_big(&BigInt::from(v)), BigInt::from(t.wrap(v)), "{t} {v}");
            }
        }
        let two128 = BigInt::from(1u8) << 128;
        assert_eq!(IntTy::U128.wrap_big(&BigInt::from(-1)), BigInt::from(u128::MAX));
        assert_eq!(IntTy::U128.wrap_big(&two128), BigInt::from(0));
        assert_eq!(IntTy::U128.wrap_big(&(BigInt::from(u128::MAX) * BigInt::from(u128::MAX))), BigInt::from(1));
        assert_eq!(IntTy::I128.wrap_big(&(BigInt::from(i128::MAX) + 1)), BigInt::from(i128::MIN));
        assert_eq!(IntTy::I128.wrap_big(&(BigInt::from(i128::MIN) - 1)), BigInt::from(i128::MAX));
        for t in IntTy::ALL_02 {
            assert!(t.contains_big(&t.wrap_big(&(two128.clone() * 3 + 5))), "{t}");
        }
    }
}
