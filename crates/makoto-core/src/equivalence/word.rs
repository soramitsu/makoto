//! Bit-exact scalar semantics for checked Core. Bits are least significant
//! first. Faults within a supported region can only be integer overflow.
//! Invalid shift counts are refused, never reduced modulo the word size.

use super::bdd::{Bdd, Bit, ONE, ZERO};
use crate::{BinOp, ConstVal, LocalId, Ty, UnOp};

#[derive(Clone, Debug, PartialEq)]
pub(super) struct Word {
    pub bits: Vec<Bit>,
    signed: bool,
}

fn width(ty: &Ty) -> Option<(usize, bool)> {
    match ty {
        Ty::Bool => Some((1, false)),
        Ty::Int(t) => Some((t.bits() as usize, t.signed())),
        _ => None,
    }
}

impl Word {
    pub fn input(b: &mut Bdd, id: LocalId, ty: &Ty) -> Option<Self> {
        let (n, signed) = width(ty)?;
        let bits = (0..n).map(|i| b.variable(id, i)).collect::<Option<_>>()?;
        Some(Self { bits, signed })
    }

    fn boolean(bit: Bit) -> Self {
        Self {
            bits: vec![bit],
            signed: false,
        }
    }

    pub fn constant(c: &ConstVal) -> Option<Self> {
        match c {
            ConstVal::Bool(x) => Some(Self::boolean(usize::from(*x))),
            ConstVal::Int { value, ty } => {
                let x: u128 = if ty.signed() {
                    value.parse::<i128>().ok()? as u128
                } else {
                    value.parse().ok()?
                };
                let bits = (0..ty.bits()).map(|i| ((x >> i) & 1) as Bit).collect();
                Some(Self {
                    bits,
                    signed: ty.signed(),
                })
            }
            _ => None,
        }
    }

    fn bit(&self, i: usize) -> Bit {
        self.bits.get(i).copied().unwrap_or_else(|| {
            if self.signed {
                self.bits[self.bits.len() - 1]
            } else {
                ZERO
            }
        })
    }

    fn resize(&self, n: usize, signed: bool) -> Self {
        Self {
            bits: (0..n).map(|i| self.bit(i)).collect(),
            signed,
        }
    }

    // Compare the two mathematical values. The extra bit distinguishes
    // negative and non-negative values across a signedness change.
    fn differs(&self, b: &mut Bdd, other: &Self) -> Option<Bit> {
        let mut diff = ZERO;
        for i in 0..=self.bits.len().max(other.bits.len()) {
            let changed = b.xor(self.bit(i), other.bit(i))?;
            diff = b.or(diff, changed)?;
        }
        Some(diff)
    }

    pub fn cast(&self, b: &mut Bdd, to: &Ty, wrapping: bool) -> Option<(Self, Bit)> {
        let (n, signed) = width(to)?;
        let result = self.resize(n, signed);
        let overflow = if wrapping {
            ZERO
        } else {
            self.differs(b, &result)?
        };
        Some((result, overflow))
    }

    pub fn unary(mut self, b: &mut Bdd, op: UnOp) -> Option<(Self, Bit)> {
        if op == UnOp::Neg {
            let zero = Self {
                bits: vec![ZERO; self.bits.len()],
                signed: self.signed,
            };
            return zero.add(b, &self, true);
        }
        for bit in &mut self.bits {
            *bit = b.not(*bit)?;
        }
        Some((self, ZERO))
    }

    fn add(&self, b: &mut Bdd, rhs: &Self, subtract: bool) -> Option<(Self, Bit)> {
        let mut bits = vec![];
        let mut carry = usize::from(subtract);
        let mut carry_in = carry;
        for (&x, &y) in self.bits.iter().zip(&rhs.bits) {
            carry_in = carry;
            let y = if subtract { b.not(y)? } else { y };
            let propagate = b.xor(x, y)?;
            bits.push(b.xor(propagate, carry)?);
            let a = b.and(x, y)?;
            let c = b.and(propagate, carry)?;
            carry = b.or(a, c)?;
        }
        let overflow = if self.signed {
            b.xor(carry_in, carry)?
        } else {
            b.xor(carry, usize::from(subtract))?
        };
        Some((
            Self {
                bits,
                signed: self.signed,
            },
            overflow,
        ))
    }

    fn mul(&self, b: &mut Bdd, rhs: &Self, wrapping: bool) -> Option<(Self, Bit)> {
        // The exact product fits twice the original width. Truncate only
        // after checking that re-extension recovers the full product.
        let n = self.bits.len();
        let w = if wrapping { n } else { 2 * n };
        let mut product = Self {
            bits: vec![ZERO; w],
            signed: self.signed,
        };
        for i in 0..w {
            let factor = rhs.bit(i);
            if factor == ZERO {
                continue;
            }
            let mut row = Self {
                bits: vec![ZERO; w],
                signed: self.signed,
            };
            for j in i..w {
                row.bits[j] = b.and(factor, self.bit(j - i))?;
            }
            product = product.add(b, &row, false)?.0;
        }
        let result = product.resize(n, self.signed);
        let overflow = if wrapping {
            ZERO
        } else {
            product.differs(b, &result)?
        };
        Some((result, overflow))
    }

    fn shift(&self, b: &mut Bdd, op: BinOp, rhs: &Self) -> Option<(Self, Bit)> {
        let n = self.bits.len();
        let mut amount = 0;
        for &bit in rhs.bits.iter().rev() {
            if bit > ONE {
                return None;
            }
            amount = amount * 2 + bit;
            if amount >= n {
                return None;
            }
        }
        if op == BinOp::Shr {
            let bits = (0..n).map(|i| self.bit(i + amount)).collect();
            return Some((
                Self {
                    bits,
                    signed: self.signed,
                },
                ZERO,
            ));
        }
        let mut bits = vec![ZERO; amount];
        bits.extend_from_slice(&self.bits);
        let wide = Self {
            bits,
            signed: self.signed,
        };
        let result = wide.resize(n, self.signed);
        let overflow = if op == BinOp::Shl {
            wide.differs(b, &result)?
        } else {
            ZERO
        };
        Some((result, overflow))
    }

    pub fn binary(mut self, b: &mut Bdd, op: BinOp, rhs: Self) -> Option<(Self, Bit)> {
        use BinOp::*;
        if op.is_shift() {
            return self.shift(b, op, &rhs);
        }
        if self.bits.len() != rhs.bits.len() || self.signed != rhs.signed {
            return None;
        }
        match op {
            Add | Sub | AddWrap | SubWrap => {
                let (r, flag) = self.add(b, &rhs, matches!(op, Sub | SubWrap))?;
                Some((r, if matches!(op, Add | Sub) { flag } else { ZERO }))
            }
            Mul | MulWrap => self.mul(b, &rhs, op == MulWrap),
            Eq | Ne => {
                let ne = self.differs(b, &rhs)?;
                Some((Self::boolean(if op == Eq { b.not(ne)? } else { ne }), ZERO))
            }
            Lt | Le | Gt | Ge => {
                let (a, c) = if matches!(op, Gt | Le) {
                    (rhs, self)
                } else {
                    (self, rhs)
                };
                let (delta, overflow) = a.add(b, &c, true)?;
                // Unsigned subtraction underflows exactly for a < c.
                // Signed comparison corrects the sign bit for overflow.
                let less = if a.signed {
                    b.xor(*delta.bits.last()?, overflow)?
                } else {
                    overflow
                };
                let test = if matches!(op, Le | Ge) {
                    b.not(less)?
                } else {
                    less
                };
                Some((Self::boolean(test), ZERO))
            }
            BitAnd | BitOr | BitXor => {
                for (x, y) in self.bits.iter_mut().zip(rhs.bits) {
                    *x = match op {
                        BitAnd => b.and(*x, y)?,
                        BitOr => b.or(*x, y)?,
                        _ => b.xor(*x, y)?,
                    };
                }
                Some((self, ZERO))
            }
            _ => None,
        }
    }
}
