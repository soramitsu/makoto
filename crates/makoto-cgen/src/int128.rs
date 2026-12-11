//! [0.2] `u128` and `i128` arithmetic (`kotowari/05-toolchain.md` §11.6).
//!
//! Both types live in the unsigned carrier `mk_u128`, as every narrower integer lives in its
//! unsigned word, so wrapping arithmetic is plain unsigned C arithmetic modulo 2^128. Signed
//! meaning is given by explicit helpers. Every expression is total, also when its checked
//! predicate reports a fault. The only identifiers outside the restricted C subset
//! (`__int128`, `__builtin_mul_overflow` on 128-bit operands) occur in [`PRELUDE`], a fixed
//! compiler-owned text that the recipe's translation-unit screen strips before it checks
//! the remaining code (request to L10b: `recipe.rs::check_translation_unit`).
use crate::integer::Operation;
use makoto_core::{BinOp, IntTy};

/// Emitted once, before the type definitions, by every unit that stores a 128-bit integer.
pub(crate) const PRELUDE: &str = r#"typedef unsigned __int128 mk_u128;
typedef __int128 mk_s128;
_Static_assert(sizeof(mk_u128) == 16 && sizeof(mk_s128) == 16, "128-bit integer widths");
/* Two's complement reading of a carrier without an implementation-defined conversion. */
static inline mk_s128 mk_w_signed(mk_u128 x) {
    if (x >> 127) return -(mk_s128)(~x) - 1;
    return (mk_s128)x;
}
static inline int mk_w_add_fails(mk_u128 a, mk_u128 b, int is_signed) {
    mk_u128 r = a + b;
    if (is_signed) return (((a ^ r) & (b ^ r)) >> 127) != 0;
    return r < a;
}
static inline int mk_w_sub_fails(mk_u128 a, mk_u128 b, int is_signed) {
    mk_u128 r = a - b;
    if (is_signed) return (((a ^ b) & (a ^ r)) >> 127) != 0;
    return a < b;
}
static inline int mk_w_mul_fails(mk_u128 a, mk_u128 b, int is_signed) {
    if (is_signed) {
        mk_s128 r;
        return __builtin_mul_overflow(mk_w_signed(a), mk_w_signed(b), &r);
    }
    mk_u128 r;
    return __builtin_mul_overflow(a, b, &r);
}
static inline int mk_w_lt(mk_u128 a, mk_u128 b, int is_signed) {
    mk_u128 bias = is_signed ? (mk_u128)1 << 127 : 0;
    return (a ^ bias) < (b ^ bias);
}
static inline mk_u128 mk_w_shr(mk_u128 x, uint64_t k, int is_signed) {
    k &= 127U;
    if (!is_signed) return x >> k;
    mk_u128 sign = (mk_u128)1 << 127;
    /* x ^ sign biases the value by 2^127, a multiple of 2^k (see mk_i_shr). */
    return ((x ^ sign) >> k) - (sign >> k);
}
static inline mk_u128 mk_w_divrem(mk_u128 a, mk_u128 b, int is_signed, int remainder) {
    if (b == 0) return 0;
    if (!is_signed) return remainder ? a % b : a / b;
    /* MIN / -1 and MIN % -1 are undefined in C. Negation of the carrier wraps. */
    if (b == ~(mk_u128)0) return remainder ? 0 : (mk_u128)0 - a;
    mk_s128 n = mk_w_signed(a), d = mk_w_signed(b);
    return (mk_u128)(remainder ? n % d : n / d);
}
"#;

const SIGN: &str = "((mk_u128)1 << 127)";

/// A 128-bit constant from its decimal text, as an integer constant expression.
pub(crate) fn literal(ty: IntTy, text: &str) -> Option<String> {
    let bits: u128 = match ty {
        IntTy::U128 => text.parse().ok()?,
        IntTy::I128 => text.parse::<i128>().ok()? as u128,
        _ => return None,
    };
    let (hi, lo) = ((bits >> 64) as u64, bits as u64);
    Some(if hi == 0 {
        format!("((mk_u128)UINT64_C({lo}))")
    } else {
        format!("(((mk_u128)UINT64_C({hi}) << 64) | (mk_u128)UINT64_C({lo}))")
    })
}

fn word(arg: &str) -> String {
    format!("((mk_u128)({arg}))")
}

pub(crate) fn neg(arg: &str) -> Operation {
    Operation {
        value: format!("((mk_u128)0 - {})", word(arg)),
        faults: vec![("overflow", format!("({} == {SIGN})", word(arg)))],
    }
}

pub(crate) fn bit_not(arg: &str) -> Operation {
    Operation { value: format!("(~{})", word(arg)), faults: Vec::new() }
}

pub(crate) fn binary(op: BinOp, ty: IntTy, lhs: &str, rhs: &str) -> Operation {
    use BinOp::*;
    let signed = u8::from(ty.signed());
    let (a, b) = (word(lhs), word(rhs));
    let mut faults = Vec::new();
    if op.is_shift() {
        // The amount is a u32 word.
        faults.push(("shift", format!("((uint64_t)({rhs}) >= 128U)")));
    }
    let value = match op {
        Add | AddWrap | Sub | SubWrap | Mul | MulWrap | BitAnd | BitOr | BitXor => {
            let symbol = match op {
                Add | AddWrap => "+",
                Sub | SubWrap => "-",
                Mul | MulWrap => "*",
                BitAnd => "&",
                BitOr => "|",
                _ => "^",
            };
            let predicate = match op {
                Add => Some("mk_w_add_fails"),
                Sub => Some("mk_w_sub_fails"),
                Mul => Some("mk_w_mul_fails"),
                _ => None,
            };
            if let Some(pred) = predicate {
                faults.push(("overflow", format!("{pred}({a}, {b}, {signed})")));
            }
            format!("({a} {symbol} {b})")
        }
        Shl | ShlWrap => {
            let shifted = format!("({a} << ((uint64_t)({rhs}) & 127U))");
            if op == Shl {
                faults.push(("overflow", format!("(mk_w_shr({shifted}, (uint64_t)({rhs}), {signed}) != {a})")));
            }
            shifted
        }
        Shr => format!("mk_w_shr({a}, (uint64_t)({rhs}), {signed})"),
        Div | Rem => {
            let invalid = if ty.signed() {
                format!("({b} == 0 || ({a} == {SIGN} && {b} == ~(mk_u128)0))")
            } else {
                format!("({b} == 0)")
            };
            faults.push(("div_zero", invalid));
            format!("mk_w_divrem({a}, {b}, {signed}, {})", u8::from(op == Rem))
        }
        Eq => format!("({a} == {b})"),
        Ne => format!("({a} != {b})"),
        Lt if ty.signed() => format!("mk_w_lt({a}, {b}, 1)"),
        Gt if ty.signed() => format!("mk_w_lt({b}, {a}, 1)"),
        Le if ty.signed() => format!("(!mk_w_lt({b}, {a}, 1))"),
        Ge if ty.signed() => format!("(!mk_w_lt({a}, {b}, 1))"),
        Lt => format!("({a} < {b})"),
        Gt => format!("({a} > {b})"),
        Le => format!("({a} <= {b})"),
        Ge => format!("({a} >= {b})"),
    };
    Operation { value, faults }
}

/// A cast with at least one 128-bit side.
pub(crate) fn cast(from: IntTy, to: IntTy, wrapping: bool, arg: &str) -> Operation {
    let mut faults = Vec::new();
    let value = match (from.is_wide(), to.is_wide()) {
        (true, true) => {
            if !wrapping && from != to {
                // u128 -> i128 and i128 -> u128 both lose exactly the values with bit 127 set.
                faults.push(("overflow", format!("(({} >> 127) != 0)", word(arg))));
            }
            word(arg)
        }
        (true, false) => {
            let dst = to.bits();
            if !wrapping {
                let predicate = if from.signed() && to.signed() {
                    // Biasing by 2^(dst-1) maps the valid signed interval to [0, 2^dst - 1].
                    format!(
                        "(({} + ((mk_u128)1 << {})) > (((mk_u128)1 << {dst}) - 1))",
                        word(arg),
                        dst - 1
                    )
                } else {
                    // Negative carriers are at least 2^127 and so above every narrow maximum.
                    let max = to.max();
                    format!("({} > (mk_u128)UINT64_C({max}))", word(arg))
                };
                faults.push(("overflow", predicate));
            }
            format!("mk_i_narrow((uint64_t){}, {dst})", word(arg))
        }
        (false, true) => {
            let src = from.bits();
            if from.signed() {
                if !wrapping && !to.signed() {
                    faults.push(("overflow", format!("mk_i_negative((uint64_t)({arg}), {src}, 1)")));
                }
                // The conversion of a negative int64_t is reduced modulo 2^128: sign extension.
                format!("((mk_u128)mk_i_signed((uint64_t)({arg}), {src}))")
            } else {
                format!("((mk_u128)(uint64_t)({arg}))")
            }
        }
        (false, false) => unreachable!("int128::cast needs a 128-bit side"),
    };
    Operation { value, faults }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literals_cover_both_limits_and_both_halves() {
        assert_eq!(literal(IntTy::U128, "0").unwrap(), "((mk_u128)UINT64_C(0))");
        assert_eq!(
            literal(IntTy::U128, &u128::MAX.to_string()).unwrap(),
            "(((mk_u128)UINT64_C(18446744073709551615) << 64) | (mk_u128)UINT64_C(18446744073709551615))"
        );
        assert_eq!(
            literal(IntTy::I128, &i128::MIN.to_string()).unwrap(),
            "(((mk_u128)UINT64_C(9223372036854775808) << 64) | (mk_u128)UINT64_C(0))"
        );
        assert_eq!(
            literal(IntTy::I128, "-1").unwrap(),
            "(((mk_u128)UINT64_C(18446744073709551615) << 64) | (mk_u128)UINT64_C(18446744073709551615))"
        );
        assert!(literal(IntTy::U128, "-1").is_none());
        assert!(literal(IntTy::I128, &u128::MAX.to_string()).is_none());
        assert!(literal(IntTy::U64, "1").is_none());
    }

    #[test]
    fn checked_operations_name_their_fault_classes() {
        let add = binary(BinOp::Add, IntTy::I128, "a", "b");
        assert_eq!(add.faults[0].0, "overflow");
        assert!(add.faults[0].1.starts_with("mk_w_add_fails("));
        let div = binary(BinOp::Div, IntTy::I128, "a", "b");
        assert_eq!(div.faults[0].0, "div_zero");
        let shl = binary(BinOp::Shl, IntTy::U128, "a", "k");
        assert_eq!(shl.faults.iter().map(|f| f.0).collect::<Vec<_>>(), ["shift", "overflow"]);
        assert!(binary(BinOp::AddWrap, IntTy::U128, "a", "b").faults.is_empty());
        assert!(cast(IntTy::U8, IntTy::U128, false, "x").faults.is_empty());
        assert_eq!(cast(IntTy::I8, IntTy::U128, false, "x").faults.len(), 1);
        assert!(cast(IntTy::I128, IntTy::U8, true, "x").faults.is_empty());
    }
}
