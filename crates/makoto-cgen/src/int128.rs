//! [0.2] `u128` and `i128` arithmetic (`kotowari/05-toolchain.md` §11.6).
//!
//! Both types live in the unsigned carrier `mk_u128`, as every narrower integer lives in its
//! unsigned word, so wrapping arithmetic is plain unsigned C arithmetic modulo 2^128. Signed
//! meaning is given by explicit helpers. Every expression is total, also when its checked
//! predicate reports a fault. The only identifier outside the restricted C subset, `__int128`,
//! occurs in [`PRELUDE`], a fixed compiler-owned text that the recipe's translation-unit
//! screen must strip before it checks the remaining code (request to L10b:
//! `recipe.rs::check_translation_unit`).
use crate::integer::Operation;
use makoto_core::{BinOp, IntTy};

/// Emitted once, after the fixed 0.1 preludes, by every unit that stores a 128-bit integer.
/// It declares one name, `mk_u128`. It once also declared `typedef __int128 mk_s128`, which
/// no generated code used and which is the C name of the struct with Core type id 128
/// (`layout.rs` names struct `N` `mk_s{N}`), so clang refused every unit with that struct
/// and a 128-bit integer. A prelude name must stay outside the generated families
/// (`mk_s{N}`, `mk_e{N}`, `mk_fn{N}`, …); the test below checks it.
pub(crate) const PRELUDE: &str = r#"typedef unsigned __int128 mk_u128;
_Static_assert(sizeof(mk_u128) == 16 && sizeof(__int128) == 16, "128-bit integer widths");
"#;

/// Helpers in dependency order, each emitted only when the generated code names it (an
/// unused `static` function is a warning under the test toolchain's `-Werror`). They use no
/// identifier outside the restricted subset, and no operation that a C compiler lowers to a
/// support-library call (128-bit division, overflow-checked 128-bit multiplication), so a
/// recipe's import allowlist needs no new entry.
const HELPERS: [(&str, &str); 9] = [
    (
        "mk_w_add_fails(",
        r#"static inline int mk_w_add_fails(mk_u128 a, mk_u128 b, int is_signed) {
    mk_u128 r = a + b;
    if (is_signed) return (((a ^ r) & (b ^ r)) >> 127) != 0;
    return r < a;
}
"#,
    ),
    (
        "mk_w_sub_fails(",
        r#"static inline int mk_w_sub_fails(mk_u128 a, mk_u128 b, int is_signed) {
    mk_u128 r = a - b;
    if (is_signed) return (((a ^ b) & (a ^ r)) >> 127) != 0;
    return a < b;
}
"#,
    ),
    (
        "mk_w_mul_fails(",
        r#"/* Magnitudes multiplied in 64-bit halves: no compiler support routine is called. */
static inline int mk_w_mul_fails(mk_u128 a, mk_u128 b, int is_signed) {
    int negative = 0;
    if (is_signed && (a >> 127)) { a = (mk_u128)0 - a; negative = !negative; }
    if (is_signed && (b >> 127)) { b = (mk_u128)0 - b; negative = !negative; }
    uint64_t ah = (uint64_t)(a >> 64), al = (uint64_t)a, bh = (uint64_t)(b >> 64), bl = (uint64_t)b;
    if (ah && bh) return 1;
    mk_u128 cross = (mk_u128)ah * bl + (mk_u128)al * bh;
    if (cross >> 64) return 1;
    mk_u128 low = (mk_u128)al * bl;
    mk_u128 product = (cross << 64) + low;
    if (product < low) return 1;
    if (!is_signed) return 0;
    return product > ((mk_u128)1 << 127) - (mk_u128)(negative ? 0 : 1);
}
"#,
    ),
    (
        "mk_w_lt(",
        r#"static inline int mk_w_lt(mk_u128 a, mk_u128 b, int is_signed) {
    mk_u128 bias = is_signed ? (mk_u128)1 << 127 : 0;
    return (a ^ bias) < (b ^ bias);
}
"#,
    ),
    (
        "mk_w_shr(",
        r#"static inline mk_u128 mk_w_shr(mk_u128 x, uint64_t k, int is_signed) {
    k &= 127U;
    if (!is_signed) return x >> k;
    mk_u128 sign = (mk_u128)1 << 127;
    /* x ^ sign biases the value by 2^127, a multiple of 2^k (see mk_i_shr). */
    return ((x ^ sign) >> k) - (sign >> k);
}
"#,
    ),
    (
        "mk_w_udiv(",
        r#"/* Variable-time division of magnitudes, d != 0. All divides fit in 64 bits. */
static inline mk_u128 mk_w_udiv(mk_u128 n, mk_u128 d) {
    if (d > (n >> 1)) return n >= d;
    if (d <= UINT32_MAX) {
        /* Divide the high half, then bring down two 32-bit digits. Each
         * remainder is less than d, so appending a digit fits in 64 bits. */
        uint64_t high = (uint64_t)(n >> 64), divisor = (uint64_t)d;
        uint64_t mid = ((high % divisor) << 32) | (uint32_t)(n >> 32);
        uint64_t low = ((mid % divisor) << 32) | (uint32_t)n;
        return ((mk_u128)(high / divisor) << 64) | ((mk_u128)(mid / divisor) << 32) | (low / divisor);
    }
    if (d >> 96) {
        /* q < 2^32, so the discarded fraction changes the quotient by
         * at most one. Here d <= n/2, making underflow unambiguous. */
        uint64_t q = (uint64_t)(n >> 64) / (uint64_t)(d >> 64);
        mk_u128 r = n - d * q;
        if (r >= d) --q;
        return q;
    }
    /* 2^32 <= d < 2^96. Consume the longest word-sized prefix that
     * leaves whole base-2^32 digits. Below 2^96 only one digit remains.
     * If d exceeds a word, the prefix quotient is zero. */
    int first = n >> 96 ? 32 : 0;
    uint64_t high = (uint64_t)(n >> (first + 32));
    mk_u128 q = 0, r = high;
    unsigned shift = 64;
    if (!(d >> 64)) {
        q = high / (uint64_t)d;
        r = high % (uint64_t)d;
        shift = 32;
    }
    /* Normalize the upper word, ignoring low bits outside the final
     * 32-bit window. At entry this word has between 33 and 64 bits. */
    uint64_t top = (uint64_t)(d >> (shift - 32));
    for (unsigned step = 16; step; step >>= 1) {
        if (!(top >> (64 - step))) { top <<= step; shift -= step; }
    }
    uint64_t den = top >> 32; /* d >> shift, in [2^31, 2^32). */
    for (int i = 32; i >= 0; i -= 32) {
        if (i > first) continue;
        r = (r << 32) | (uint32_t)(n >> i);
        /* r < d * 2^32 so the numerator fits a word and the estimated
         * digit exceeds the true digit by at most 2^32 / den <= 2.
         * The exact difference lies in [-2*d,d), so its sign bit is
         * reliable even when the trial product wraps modulo 2^128. */
        uint64_t digit = (uint64_t)(r >> shift) / den;
        r -= digit * d;
        /* Two fixed corrections. A loop can lower to a 128-bit divide. */
        if (r >> 127) { --digit; r += d; }
        if (r >> 127) { --digit; r += d; }
        q = (q << 32) | digit;
    }
    return q;
}
"#,
    ),
    (
        "mk_w_quotient(",
        r#"static inline mk_u128 mk_w_quotient(mk_u128 a, mk_u128 b, int is_signed) {
    int negative_a = is_signed && (a >> 127), negative_b = is_signed && (b >> 127);
    mk_u128 q = mk_w_udiv(negative_a ? (mk_u128)0 - a : a, negative_b ? (mk_u128)0 - b : b);
    return negative_a != negative_b ? (mk_u128)0 - q : q;
}
"#,
    ),
    (
        "mk_w_div(",
        r#"static inline mk_u128 mk_w_div(mk_u128 a, mk_u128 b, int is_signed) {
    if (b == 0) return 0;
    /* Zero high halves also rule out negative signed operands. */
    if (!((a | b) >> 64)) return (uint64_t)a / (uint64_t)b;
    return mk_w_quotient(a, b, is_signed);
}
"#,
    ),
    (
        "mk_w_rem(",
        r#"static inline mk_u128 mk_w_rem(mk_u128 a, mk_u128 b, int is_signed) {
    if (b == 0) return 0;
    if (!((a | b) >> 64)) return (uint64_t)a % (uint64_t)b;
    /* Compute a - q*b in the unsigned carrier. This recovers the signed
     * remainder too, including zero for MIN / -1. A nearby quotient with
     * the same operands can reuse the single pure division call. */
    return a - b * mk_w_quotient(a, b, is_signed);
}
"#,
    ),
];

/// The helpers that `body` calls, with their dependencies, in definition order.
pub(crate) fn helpers(body: &str) -> String {
    crate::integer::helper_prelude(body, "mk_w_", &HELPERS, "")
}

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
            let helper = if op == Div { "mk_w_div" } else { "mk_w_rem" };
            format!("{helper}({a}, {b}, {signed})")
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
#[path = "int128_division_tests.rs"]
mod division_tests;

#[cfg(test)]
mod tests {
    /// No identifier the prelude declares has the shape of a generated numbered name.
    #[test]
    fn prelude_names_stay_outside_the_generated_families() {
        let families = ["mk_s", "mk_e", "mk_fn", "mk_const", "mk_task", "mk_table", "mk_a"];
        for word in super::PRELUDE.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
            for family in families {
                if let Some(rest) = word.strip_prefix(family) {
                    assert!(!rest.starts_with(|c: char| c.is_ascii_digit()), "{word} is a {family}N name");
                }
            }
        }
        assert!(!super::PRELUDE.contains("mk_s128"));
    }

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
    fn helpers_are_emitted_with_their_dependencies_only() {
        assert_eq!(helpers("x = 1;"), "");
        assert_eq!(helpers("mk_w_ mk_w_div mk_w_divide("), "");
        for &(name, code) in &HELPERS {
            assert!(helpers(name).contains(code), "{name}");
        }
        let all = HELPERS.iter().map(|(name, _)| *name).rev().collect::<String>();
        let definitions = HELPERS.iter().map(|(_, code)| *code).collect::<String>();
        assert_eq!(helpers(&all), definitions);
        let div = helpers("x = mk_w_div(a, b, 1);");
        let rem = helpers("x = mk_w_rem(a, b, 1);");
        let common = helpers("x = mk_w_quotient(a, b, 1);");
        assert!(common.find("mk_w_udiv(mk_u128 n").unwrap() < common.find("mk_w_quotient(mk_u128 a").unwrap());
        assert!(div.starts_with(&common) && !div.contains("mk_w_rem("));
        assert!(rem.starts_with(&common) && !rem.contains("mk_w_div("));
        assert!(!div.contains("mk_w_add_fails"));
        assert!(!HELPERS.iter().any(|(_, code)| code.contains("__")));
        // No 128-bit `/` or `%` that would need `__udivti3` and its relatives.
        assert!(!HELPERS.iter().any(|(_, code)| code.contains("a / b") || code.contains("a % b")));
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
