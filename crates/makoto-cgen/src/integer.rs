//! Machine values are N-bit words in exact-width unsigned carriers. Operations widen
//! before applying C operators, including for 8- and 16-bit multiplication. The
//! result expressions are total even when their checked-mode predicates report a fault.
use makoto_core::{BinOp, IntTy};

pub(crate) struct Operation {
    pub value: String,
    /// In execution order. A true predicate faults at this statement.
    pub faults: Vec<(&'static str, String)>,
}

pub(crate) fn literal(ty: IntTy, text: &str) -> Option<String> {
    let value: i128 = text.parse().ok()?;
    if !ty.contains(value) {
        return None;
    }
    let bits = value.rem_euclid(1i128 << ty.bits());
    Some(format!("UINT64_C({bits})"))
}

pub(crate) fn neg(ty: IntTy, arg: &str) -> Operation {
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
    let width = ty.bits();
    Operation {
        value: format!("mk_i_narrow(~(uint64_t)({arg}), {width})"),
        faults: Vec::new(),
    }
}

pub(crate) fn cast(from: IntTy, to: IntTy, wrapping: bool, arg: &str) -> Operation {
    let src = from.bits();
    let dst = to.bits();
    let signed_src = u8::from(from.signed());
    let signed_dst = u8::from(to.signed());
    // Widen the mathematical value modulo 2^64 before masking to the new width.
    let extended = if from.signed() {
        format!("(uint64_t)mk_i_signed({arg}, {src})")
    } else {
        format!("(uint64_t)({arg})")
    };
    let mut faults = Vec::new();
    if !wrapping {
        faults.push((
            "overflow",
            format!("mk_i_cast_fails({arg}, {src}, {signed_src}, {dst}, {signed_dst})"),
        ));
    }
    Operation {
        value: format!("mk_i_narrow({extended}, {dst})"),
        faults,
    }
}

pub(crate) fn binary(op: BinOp, ty: IntTy, lhs: &str, rhs: &str) -> Operation {
    use BinOp::*;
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
                Add => Some("mk_i_add_fails"),
                Sub => Some("mk_i_sub_fails"),
                Mul => Some("mk_i_mul_fails"),
                _ => None,
            };
            if let Some(pred) = predicate {
                faults.push((
                    "overflow",
                    format!("{pred}({lhs}, {rhs}, {width}, {signed})"),
                ));
            }
            format!("mk_i_narrow({a} {symbol} {b}, {width})")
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
            format!("mk_i_divrem({lhs}, {rhs}, {width}, {signed}, {remainder})")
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
const HELPERS: &[(&str, &str)] = &[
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
    if (x > (mask >> 1)) return -INT64_C(1) - (int64_t)(mask - x);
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
        "mk_i_limit(",
        r#"static inline uint64_t mk_i_limit(unsigned width, int is_signed, int negative) {
    uint64_t mask = mk_i_mask(width);
    return is_signed ? (mask >> 1) + (uint64_t)negative : mask;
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
    int a_neg = mk_i_negative(a, width, is_signed);
    int b_neg = mk_i_negative(b, width, is_signed);
    uint64_t magnitude;
    if (__builtin_mul_overflow(mk_i_magnitude(a, width, a_neg),
                               mk_i_magnitude(b, width, b_neg), &magnitude)) return 1;
    return magnitude > mk_i_limit(width, is_signed, a_neg != b_neg);
}
"#,
    ),
    (
        "mk_i_cast_fails(",
        r#"static inline int mk_i_cast_fails(uint64_t x, unsigned src, int signed_src, unsigned dst, int signed_dst) {
    int negative = mk_i_negative(x, src, signed_src);
    if (negative && !signed_dst) return 1;
    return mk_i_magnitude(x, src, negative) > mk_i_limit(dst, signed_dst, negative);
}
"#,
    ),
    (
        "mk_i_shr(",
        r#"static inline uint64_t mk_i_shr(uint64_t x, uint64_t k, unsigned width, int is_signed) {
    uint64_t mask = mk_i_mask(width);
    k &= (width - 1U) & 63U;
    if (mk_i_negative(x, width, is_signed)) return mask ^ ((mask ^ x) >> k);
    return x >> k;
}
"#,
    ),
    (
        "mk_i_divrem(",
        r#"static inline uint64_t mk_i_divrem(uint64_t a, uint64_t b, unsigned width, int is_signed, int remainder) {
    int a_neg = mk_i_negative(a, width, is_signed);
    int b_neg = mk_i_negative(b, width, is_signed);
    uint64_t numerator = mk_i_magnitude(a, width, a_neg);
    uint64_t denominator = mk_i_magnitude(b, width, b_neg);
    if (denominator == 0) return 0;
    uint64_t result = remainder ? numerator % denominator : numerator / denominator;
    int negative = remainder ? a_neg : (a_neg != b_neg);
    return negative ? mk_i_neg(result, width) : result;
}
"#,
    ),
];

/// From the generated functions, take the transitive closure of called helpers. A release
/// unit therefore also omits the bodies of unused checked-mode predicates.
pub(crate) fn prelude(body: &str) -> String {
    let mut needed: Vec<&str> = Vec::new();
    for &(name, code) in HELPERS.iter().rev() {
        if body.contains(name) || needed.iter().any(|other| other.contains(name)) {
            needed.push(code);
        }
    }
    needed.reverse();
    needed.join("\n")
}

#[cfg(test)]
#[path = "integer_tests.rs"]
mod tests;
