//! Core types.

use crate::{Program, TypeDef, TypeId};
use serde::{Deserialize, Serialize};
use std::fmt;

/// The machine integer types of the 0.1 profile. `usize` is 64 bits on every 0.1 target.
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
}

impl IntTy {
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

    pub fn bits(self) -> u32 {
        match self {
            IntTy::U8 | IntTy::I8 => 8,
            IntTy::U16 | IntTy::I16 => 16,
            IntTy::U32 | IntTy::I32 => 32,
            IntTy::U64 | IntTy::I64 | IntTy::Usize => 64,
        }
    }

    pub fn signed(self) -> bool {
        matches!(self, IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64)
    }

    /// Smallest value of the type.
    pub fn min(self) -> i128 {
        if self.signed() {
            -(1i128 << (self.bits() - 1))
        } else {
            0
        }
    }

    /// Largest value of the type.
    pub fn max(self) -> i128 {
        if self.signed() {
            (1i128 << (self.bits() - 1)) - 1
        } else {
            (1i128 << self.bits()) - 1
        }
    }

    pub fn contains(self, v: i128) -> bool {
        self.min() <= v && v <= self.max()
    }

    /// The exact product, if it is representable in this type. (A product of two 64-bit
    /// values can exceed `i128`, so consumers must not multiply in `i128` and then test.)
    pub fn checked_mul(self, a: i128, b: i128) -> Option<i128> {
        a.checked_mul(b).filter(|v| self.contains(*v))
    }

    /// `a *% b`: the product modulo `2^bits`, reinterpreted in this type. Correct for all
    /// operands of the type, including where the exact product does not fit `i128`.
    pub fn wrapping_mul(self, a: i128, b: i128) -> i128 {
        let low = (a as u128).wrapping_mul(b as u128) & ((1u128 << self.bits()) - 1);
        self.wrap(low as i128)
    }

    /// Reduce `v` modulo `2^bits` and reinterpret in this type (`+%`, `as%`, …). `v` must be
    /// an exact value; for products use [`IntTy::wrapping_mul`].
    pub fn wrap(self, v: i128) -> i128 {
        let m = 1i128 << self.bits();
        let r = v.rem_euclid(m);
        if self.signed() && r > self.max() {
            r - m
        } else {
            r
        }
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
        }
    }

    pub fn from_name(s: &str) -> Option<IntTy> {
        IntTy::ALL.into_iter().find(|t| t.name() == s)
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
}

impl Ty {
    /// The fixed array type of a byte string literal.
    pub fn byte_array(len: u32) -> Ty {
        Ty::Array(Box::new(Ty::Int(IntTy::U8)), len)
    }

    pub fn int(t: IntTy) -> Ty {
        Ty::Int(t)
    }

    /// Whether the type exists only in specifications.
    pub fn is_spec_only(&self) -> bool {
        match self {
            Ty::MathInt | Ty::MathNat | Ty::Seq(_) => true,
            Ty::Array(t, _) | Ty::Slice(t) | Ty::Option(t) => t.is_spec_only(),
            _ => false,
        }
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

    /// Scalars: `bool`, machine integers, fieldless enums, and refinements of those.
    pub fn is_scalar(&self, program: &Program) -> bool {
        matches!(self.base(program), Ty::Bool | Ty::Int(_) | Ty::Enum(_))
    }

    /// `kotowari/01-language.md` §3.1.
    pub fn is_copy(&self, program: &Program) -> bool {
        match self {
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::Enum(_) | Ty::Refined(_) => true,
            Ty::Array(t, _) | Ty::Option(t) => t.is_copy(program),
            Ty::Struct(id) => match program.ty(*id) {
                TypeDef::Struct(s) => s.copy,
                _ => false,
            },
            Ty::Slice(_) => false,
            Ty::MathInt | Ty::MathNat | Ty::Seq(_) => true,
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
            Ty::MathInt => write!(f, "int"),
            Ty::MathNat => write!(f, "nat"),
            Ty::Seq(t) => write!(f, "Seq<{}>", t.display(p)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
