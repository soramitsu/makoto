//! Machine values are N-bit words in exact-width unsigned carriers. Arithmetic
//! uses unsigned operands, widening where needed to avoid signed C promotions. The
//! result expressions are total even when their checked-mode predicates report a fault.
use makoto_core::{BinOp, IntTy};

pub(crate) const SUM_PRELUDE: &str = include_str!("checked_sum.h");
pub(crate) const PRODUCT_PRELUDE: &str = include_str!("checked_product.h");

pub(crate) struct Operation {
    pub value: String,
    /// In execution order. A true predicate faults at this statement.
    pub faults: Vec<(&'static str, String)>,
}

pub(crate) fn literal(ty: IntTy, text: &str) -> Option<String> {
    if ty.is_wide() {
        return crate::int128::literal(ty, text);
    }
    let value: i128 = text.parse().ok()?;
    if !ty.contains(value) {
        return None;
    }
    let bits = value.rem_euclid(1i128 << ty.bits());
    Some(format!("UINT64_C({bits})"))
}

pub(crate) fn neg(ty: IntTy, arg: &str) -> Operation {
    if ty.is_wide() {
        return crate::int128::neg(arg);
    }
    let width = ty.bits();
    let sign_bit = 1u64 << (width - 1);
    Operation {
        value: format!("mk_i_neg({arg}, {width})"),
        faults: vec![(
            "overflow",
            format!("((uint64_t)({arg}) == UINT64_C({sign_bit}))"),
        )],
    }
}

pub(crate) fn bit_not(ty: IntTy, arg: &str) -> Operation {
    if ty.is_wide() {
        return crate::int128::bit_not(arg);
    }
    let width = ty.bits();
    Operation {
        value: format!("mk_i_narrow(~(uint64_t)({arg}), {width})"),
        faults: Vec::new(),
    }
}

pub(crate) fn cast(from: IntTy, to: IntTy, wrapping: bool, arg: &str) -> Operation {
    if from.is_wide() || to.is_wide() {
        return crate::int128::cast(from, to, wrapping, arg);
    }
    let src = from.bits();
    let dst = to.bits();
    // Widen the mathematical value modulo 2^64 before masking to the new width.
    let extended = if from.signed() {
        format!("(uint64_t)mk_i_signed({arg}, {src})")
    } else {
        format!("(uint64_t)({arg})")
    };
    let mut faults = Vec::new();
    // A cast can fault only if its destination excludes values of the source type.
    if !wrapping && (from.min() < to.min() || from.max() > to.max()) {
        let predicate = if from.signed() && to.signed() {
            // The source can exceed the destination only for a narrowing cast.
            format!("mk_i_signed_narrow_fails({arg}, {src}, {dst})")
        } else {
            // In the source carrier, negative values are above the largest
            // positive source value. One upper bound therefore excludes them too.
            let max = from.max().min(to.max());
            format!("((uint64_t)({arg}) > UINT64_C({max}))")
        };
        faults.push(("overflow", predicate));
    }
    Operation {
        value: format!("mk_i_narrow({extended}, {dst})"),
        faults,
    }
}

pub(crate) fn binary(op: BinOp, ty: IntTy, lhs: &str, rhs: &str) -> Operation {
    use BinOp::*;
    if ty.is_wide() {
        return crate::int128::binary(op, ty, lhs, rhs);
    }
    let width = ty.bits();
    let signed = u8::from(ty.signed());
    let a = format!("(uint64_t)({lhs})");
    let b = format!("(uint64_t)({rhs})");
    let mut faults = Vec::new();
    if op.is_shift() {
        faults.push(("shift", format!("({b} >= {width}U)")));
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
                Add | Sub if ty.signed() && width >= 32 => {
                    Some(("mk_i_signed_sum_fails", u8::from(op == Sub)))
                }
                Add => Some(("mk_i_add_fails", signed)),
                Sub => Some(("mk_i_sub_fails", signed)),
                Mul => Some(("mk_i_mul_fails", signed)),
                _ => None,
            };
            if let Some((pred, flag)) = predicate {
                faults.push((
                    "overflow",
                    format!("{pred}({lhs}, {rhs}, {width}, {flag})"),
                ));
            }
            if ty == IntTy::U32 && matches!(op, AddWrap | SubWrap | MulWrap) {
                // 0U keeps the operation unsigned even if uint32_t promotes to a
                // wider signed int. The final cast reduces its result modulo 2^32.
                format!("(uint32_t)((0U + (uint32_t)({lhs})) {symbol} (uint32_t)({rhs}))")
            } else {
                format!("mk_i_narrow({a} {symbol} {b}, {width})")
            }
        }
        Shl | ShlWrap => {
            let shifted = format!("mk_i_narrow({a} << ({b} & {}U), {width})", width - 1);
            if op == Shl {
                // An exact left shift is precisely one whose inverse recovers the
                // original word under the type's mathematical right shift.
                faults.push((
                    "overflow",
                    format!("(mk_i_shr({shifted}, {rhs}, {width}, {signed}) != {a})"),
                ));
            }
            shifted
        }
        Shr => format!("mk_i_shr({lhs}, {rhs}, {width}, {signed})"),
        Div | Rem => {
            let sign_bit = 1u64 << (width - 1);
            let minus_one = u64::MAX >> (64 - width);
            let invalid = if ty.signed() {
                format!(
                    "({b} == 0 || ({a} == UINT64_C({sign_bit}) && {b} == UINT64_C({minus_one})))"
                )
            } else {
                format!("({b} == 0)")
            };
            faults.push(("div_zero", invalid));
            let remainder = u8::from(op == Rem);
            if ty.signed() {
                format!("mk_i_sdivrem({lhs}, {rhs}, {width}, {remainder})")
            } else {
                format!("mk_i_udivrem({lhs}, {rhs}, {remainder})")
            }
        }
        Eq | Ne | Lt | Le | Gt | Ge => {
            let symbol = match op {
                Eq => "==",
                Ne => "!=",
                Lt => "<",
                Le => "<=",
                Gt => ">",
                _ => ">=",
            };
            if ty.signed() {
                format!("(mk_i_signed({lhs}, {width}) {symbol} mk_i_signed({rhs}, {width}))")
            } else {
                format!("({a} {symbol} {b})")
            }
        }
    };
    Operation { value, faults }
}

// Ordered with dependencies first. Widths are compile-time literals in {8,16,32,64}.
// The masks also leave every internal C shift count in 0..63.
const HELPERS: [(&str, &str); 14] = [
    (
        "mk_i_mask(",
        r#"static inline uint64_t mk_i_mask(unsigned width) {
    return UINT64_MAX >> ((64U - width) & 63U);
}
"#,
    ),
    (
        "mk_i_narrow(",
        r#"static inline uint64_t mk_i_narrow(uint64_t x, unsigned width) {
    return x & mk_i_mask(width);
}
"#,
    ),
    (
        "mk_i_neg(",
        r#"static inline uint64_t mk_i_neg(uint64_t x, unsigned width) {
    return mk_i_narrow(UINT64_C(0) - x, width);
}
"#,
    ),
    (
        "mk_i_signed(",
        r#"static inline int64_t mk_i_signed(uint64_t x, unsigned width) {
    uint64_t mask = mk_i_mask(width);
    x &= mask;
    if (width < 64) {
        // Bias the unsigned word around zero. Both cast operands fit in int64_t.
        uint64_t sign = (mask >> 1) + 1;
        return (int64_t)(x ^ sign) - (int64_t)sign;
    }
    if (x > (mask >> 1)) return -1 - (int64_t)(mask - x);
    return (int64_t)x;
}
"#,
    ),
    (
        "mk_i_negative(",
        r#"static inline int mk_i_negative(uint64_t x, unsigned width, int is_signed) {
    return is_signed && x > (mk_i_mask(width) >> 1);
}
"#,
    ),
    (
        "mk_i_magnitude(",
        r#"static inline uint64_t mk_i_magnitude(uint64_t x, unsigned width, int negative) {
    return negative ? mk_i_neg(x, width) : x;
}
"#,
    ),
    (
        "mk_i_signed_sum_fails(",
        r#"static inline int mk_i_signed_sum_fails(uint64_t a, uint64_t b, unsigned width, int subtract) {
    return mk_signed_sum_overflows(mk_i_signed(a, width), mk_i_signed(b, width), width, subtract);
}
"#,
    ),
    (
        "mk_i_add_fails(",
        r#"static inline int mk_i_add_fails(uint64_t a, uint64_t b, unsigned width, int is_signed) {
    uint64_t result = mk_i_narrow(a + b, width);
    uint64_t sign = UINT64_C(1) << ((width - 1U) & 63U);
    if (is_signed) return ((a ^ result) & (b ^ result) & sign) != 0;
    return result < a;
}
"#,
    ),
    (
        "mk_i_sub_fails(",
        r#"static inline int mk_i_sub_fails(uint64_t a, uint64_t b, unsigned width, int is_signed) {
    uint64_t result = mk_i_narrow(a - b, width);
    uint64_t sign = UINT64_C(1) << ((width - 1U) & 63U);
    if (is_signed) return ((a ^ b) & (a ^ result) & sign) != 0;
    return a < b;
}
"#,
    ),
    (
        "mk_i_mul_fails(",
        r#"static inline int mk_i_mul_fails(uint64_t a, uint64_t b, unsigned width, int is_signed) {
    if (!is_signed) return mk_u64_product_exceeds(a, b, mk_i_mask(width));
    int64_t x = mk_i_signed(a, width), y = mk_i_signed(b, width);
    if (width == 64) return mk_i64_product_overflows(x, y);
    // Every product of two signed words of at most 32 bits fits in int64_t.
    int64_t product = x * y;
    int64_t max = (int64_t)(mk_i_mask(width) >> 1);
    return product < -max - 1 || product > max;
}
"#,
    ),
    (
        "mk_i_signed_narrow_fails(",
        r#"static inline int mk_i_signed_narrow_fails(uint64_t x, unsigned src, unsigned dst) {
    uint64_t mask = mk_i_mask(dst);
    uint64_t bias = (mask >> 1) + 1;
    // Adding the bias modulo the source width maps the valid signed interval to [0, mask].
    return mk_i_narrow(x + bias, src) > mask;
}
"#,
    ),
    (
        "mk_i_shr(",
        r#"static inline uint64_t mk_i_shr(uint64_t x, uint64_t k, unsigned width, int is_signed) {
    k &= (width - 1U) & 63U;
    if (!is_signed) return x >> k;
    uint64_t mask = mk_i_mask(width);
    uint64_t sign = (mask >> 1) + 1;
    // x ^ sign biases the signed value by 2^(width-1), a multiple of 2^k.
    // Subtracting the shifted bias recovers the floor quotient, modulo the word width.
    return (((x ^ sign) >> k) - (sign >> k)) & mask;
}
"#,
    ),
    (
        "mk_i_udivrem(",
        r#"static inline uint64_t mk_i_udivrem(uint64_t a, uint64_t b, int remainder) {
    if (b == 0) return 0;
    return remainder ? a % b : a / b;
}
"#,
    ),
    (
        "mk_i_sdivrem(",
        r#"static inline uint64_t mk_i_sdivrem(uint64_t a, uint64_t b, unsigned width, int remainder) {
    if (b == 0) return 0;
    // Signed MIN / -1 and MIN % -1 are undefined in C. Word negation wraps.
    if (width >= 32 && b == mk_i_mask(width)) return remainder ? 0 : mk_i_neg(a, width);
    int64_t numerator = mk_i_signed(a, width), denominator = mk_i_signed(b, width);
    if (width <= 32) {
        int32_t n = (int32_t)numerator, d = (int32_t)denominator;
        return mk_i_narrow((uint64_t)(remainder ? n % d : n / d), width);
    }
    return (uint64_t)(remainder ? numerator % denominator : numerator / denominator);
}
"#,
    ),
];

/// From the generated functions, take the transitive closure of called helpers. A release
/// unit therefore also omits the bodies of unused checked-mode predicates.
pub(crate) fn prelude(body: &str) -> String {
    helper_prelude(body, "mk_i_", &HELPERS, "\n")
}

/// Scan the potentially large translation unit once per family. Each spelling
/// includes the opening parenthesis, so only a complete call prefix matches.
/// The small, fixed definitions are still visited in reverse dependency order.
pub(crate) fn helper_prelude<const N: usize>(
    body: &str,
    prefix: &str,
    helpers: &[(&str, &str); N],
    separator: &str,
) -> String {
    let mut called = [false; N];
    for (offset, _) in body.match_indices(prefix) {
        let tail = &body[offset..];
        if let Some(i) = helpers.iter().position(|&(name, _)| tail.starts_with(name)) {
            called[i] = true;
        }
    }
    let mut needed: Vec<&str> = Vec::new();
    for (i, &(name, code)) in helpers.iter().enumerate().rev() {
        if called[i] || needed.iter().any(|other| other.contains(name)) {
            needed.push(code);
        }
    }
    needed.reverse();
    needed.join(separator)
}

#[cfg(test)]
#[path = "integer_tests.rs"]
mod tests;
