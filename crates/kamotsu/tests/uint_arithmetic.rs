//! Check the public Makoto operations against whole integers, independently of
//! the digit and carry equations in the contracts.
mod common;

use common::{copy_package, edit, kamotsu_without_lean, repo, Dir};
use makoto_core::{FnId, IntTy, QName, TypeId};
use makoto_interp::{Interpreter, Outcome, Value};
use num_bigint::BigUint;
use std::path::Path;

fn word(n: u128) -> Value {
    Value::int_big(n.into(), IntTy::U128)
}

fn optional(value: Option<Value>) -> Value {
    Value::Option(value.map(Box::new))
}

/// The members of a record or pair.
fn fields(value: Value) -> Vec<Value> {
    let Value::Struct(_, fields) = value else {
        panic!("{value:?}")
    };
    fields
}

#[test]
fn uint_matches_unbounded_arithmetic() {
    let pkg = kamotsu::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/uint")).unwrap();
    let p = pkg.program();
    let interp = Interpreter::new(p).unwrap();
    let ty = TypeId(
        p.types
            .iter()
            .position(|t| t.name() == &QName::new("uint", "U256"))
            .unwrap() as u32,
    );
    let call = |name: &str, args: &[Value]| {
        let id = FnId(
            p.fns
                .iter()
                .position(|f| f.name == QName::new("uint", name))
                .unwrap() as u32,
        );
        let run = interp
            .run_function(id, args, &[], &mut std::io::sink())
            .unwrap();
        assert!(
            run.contracts_ok() && run.unknown.is_empty(),
            "{name}{args:?}: {run:?}"
        );
        let Outcome::Returned(result) = run.outcome else {
            panic!("{name}{args:?}: {:?}", run.outcome)
        };
        result
    };

    let radix = BigUint::from(1u8) << 128usize;
    let modulus = &radix * &radix;
    let uint = |n: &BigUint| {
        let hi = u128::try_from(n / &radix).unwrap();
        let lo = u128::try_from(n % &radix).unwrap();
        Value::Struct(ty, vec![word(hi), word(lo)])
    };
    let max = &modulus - 1u8;
    let max_word = &radix - 1u8;
    let mixed =
        &radix * 0xfedcba98765432100123456789abcdefu128 + 0x0123456789abcdeffedcba9876543210u128;

    for (a, b) in [
        (0u8.into(), 1u8.into()),
        (max_word.clone(), 1u8.into()),
        (radix.clone(), 1u8.into()),
        (max_word.clone(), max_word.clone()),
        (radix.clone(), radix.clone()),
        (max.clone(), 1u8.into()),
        (max.clone(), 2u8.into()),
        (2u8.into(), max.clone()),
        (&radix + 2u8, max_word.clone()),
        (max_word.clone(), &radix + 2u8),
        (max.clone(), max.clone()),
        (mixed.clone(), 97u8.into()),
        (mixed.clone(), &max - &mixed),
        (&max - 1u8, &radix + 1u8),
    ] {
        let args = [uint(&a), uint(&b)];
        let check = |op: &str, exact: BigUint, overflow: bool| {
            let low = uint(&(exact % &modulus));
            let pair = call(&format!("overflowing_{op}"), &args);
            assert_eq!(
                fields(pair),
                [low.clone(), Value::Bool(overflow)],
                "{a} {op} {b}"
            );
            assert_eq!(call(&format!("wrapping_{op}"), &args), low);
            assert_eq!(
                call(&format!("checked_{op}"), &args),
                optional((!overflow).then_some(low))
            );
        };
        let sum = &a + &b;
        let product = &a * &b;
        check("add", sum.clone(), sum >= modulus);
        check("sub", &modulus + &a - &b, a < b);
        check("mul", product.clone(), product >= modulus);
        assert_eq!(call("lt", &args), Value::Bool(a < b));
        assert_eq!(call("bitand", &args), uint(&(&a & &b)));
        assert_eq!(call("bitor", &args), uint(&(&a | &b)));
        assert_eq!(call("bitxor", &args), uint(&(&a ^ &b)));
    }

    let x = uint(&mixed);
    assert_eq!(call("from_u128", &[word(u128::MAX)]), uint(&max_word));
    assert_eq!(
        call("to_u128", &[uint(&max_word)]),
        optional(Some(word(u128::MAX)))
    );
    assert_eq!(call("to_u128", &[uint(&radix)]), optional(None));
    assert_eq!(
        call("bitnot", std::slice::from_ref(&x)),
        uint(&(&max - &mixed))
    );
    for n in [0, 1, 63, 64, 127, 128, 129, 255, 256, 257] {
        let args = [x.clone(), Value::int(n.into(), IntTy::U32)];
        assert_eq!(call("shl", &args), uint(&((&mixed << n) % &modulus)));
        assert_eq!(call("shr", &args), uint(&(&mixed >> n)));
    }
    for (endian, bytes) in [("le", mixed.to_bytes_le()), ("be", mixed.to_bytes_be())] {
        let expected = Value::Array(
            bytes
                .into_iter()
                .map(|b| Value::int(b.into(), IntTy::U8))
                .collect(),
        );
        let encoded = call(&format!("to_{endian}_bytes"), std::slice::from_ref(&x));
        assert_eq!(encoded, expected);
        assert_eq!(call(&format!("from_{endian}_bytes"), &[encoded]), x);
    }

    let m = u128::MAX;
    for (a, b, d) in [
        (m, m, m),
        (m, m, m - 1),
        (m, 2, 3),
        (17, 3, 5),
        (0, m, 1),
        (1, 7, 0),
    ] {
        let product = BigUint::from(a) * b;
        let quotient = (d != 0).then(|| &product / d);
        let expected = optional(quotient.and_then(|q| u128::try_from(q).ok()).map(word));
        let rest = (d != 0).then(|| u128::try_from(&product % d).unwrap());
        assert_eq!(call("widening_mul", &[word(a), word(b)]), uint(&product));
        assert_eq!(
            call("checked_div_u128", &[uint(&product), word(d)]),
            expected
        );
        assert_eq!(
            call("checked_rem_u128", &[uint(&product), word(d)]),
            optional(rest.map(word))
        );
        assert_eq!(call("mul_div", &[word(a), word(b), word(d)]), expected);
    }

    for [a, b, d] in division_cases() {
        let pair = |q: BigUint, r: BigUint| [uint(&q), uint(&r)].to_vec();
        let zero = d == BigUint::from(0u8);
        let args = [uint(&a), uint(&d)];
        let divided = |f: &dyn Fn() -> Value| optional((!zero).then(f));
        assert_eq!(call("checked_div", &args), divided(&|| uint(&(&a / &d))));
        assert_eq!(call("checked_rem", &args), divided(&|| uint(&(&a % &d))));
        let Value::Option(both) = call("checked_div_rem", &args) else {
            panic!("checked_div_rem{args:?}")
        };
        assert_eq!(
            both.map(|v| fields(*v)),
            (!zero).then(|| pair(&a / &d, &a % &d))
        );
        let product = &a * &b;
        assert_eq!(
            fields(call("widening_mul_u256", &[uint(&a), uint(&b)])),
            pair(&product / &modulus, &product % &modulus)
        );
        let quotient = (!zero).then(|| &product / &d).filter(|q| *q < modulus);
        assert_eq!(
            call("mul_div_u256", &[uint(&a), uint(&b), uint(&d)]),
            optional(quotient.map(|q| uint(&q)))
        );
    }
}

/// Dividends, factors and divisors on both sides of the 64, 128 and 256-bit
/// boundaries, and divisors above 2^255 whose doubled remainder needs a carry.
fn division_cases() -> Vec<[BigUint; 3]> {
    let bit = |n: usize| BigUint::from(1u8) << n;
    let max = bit(256) - 1u8;
    let mixed = (BigUint::from(0xfedcba98765432100123456789abcdefu128) << 128usize)
        + 0x0123456789abcdeffedcba9876543210u128;
    let mut cases = vec![
        [max.clone(), max.clone(), max.clone()],
        [max.clone(), max.clone(), max.clone() - 1u8],
        [max.clone(), 1u8.into(), 0u8.into()],
        [0u8.into(), max.clone(), 1u8.into()],
        [bit(128), bit(128), bit(128)],
        [bit(255), 2u8.into(), 1u8.into()],
        [bit(255), 2u8.into(), 2u8.into()],
    ];
    for n in [1, 63, 64, 65, 127, 128, 129, 191, 192, 254, 255] {
        for d in [bit(n) - 1u8, bit(n), bit(n) + 1u8] {
            cases.push([max.clone(), mixed.clone(), d.clone()]);
            cases.push([mixed.clone(), d.clone(), d]);
        }
    }
    cases
}

/// Compile the same division cases against the carried module. The proofs stop
/// at checked Core, so this also exercises the trusted C back end.
#[test]
fn uint_native_division_matches_unbounded_arithmetic() {
    let modulus = BigUint::from(1u8) << 256usize;
    let radix = BigUint::from(1u8) << 128usize;
    let uint = |n: &BigUint| {
        format!(
            "uint::U256 {{ hi: {}u128, lo: {}u128 }}",
            n / &radix,
            n % &radix
        )
    };
    let some = |x: Option<String>| x.map_or("None".into(), |x| format!("Some({x})"));
    let mut source = String::from("use std::uint;\n");
    let mut main = String::new();
    for (i, [a, b, d]) in division_cases().iter().enumerate() {
        let divided = (*d != BigUint::from(0u8)).then(|| (a / d, a % d));
        let product = a * b;
        let scaled = divided
            .as_ref()
            .map(|_| &product / d)
            .filter(|q| *q < modulus);
        source += &format!(
            "fn case{i}() -> bool {{\n    let a = {};\n    let b = {};\n    let d = {};\n    \
             uint::checked_div_rem(a, d) == ({})\n        \
             && uint::widening_mul_u256(a, b) == ({}, {})\n        \
             && uint::mul_div_u256(a, b, d) == ({})\n}}\n",
            uint(a),
            uint(b),
            uint(d),
            some(divided.map(|(q, r)| format!("({}, {})", uint(&q), uint(&r)))),
            uint(&(&product / &modulus)),
            uint(&(&product % &modulus)),
            some(scaled.map(|q| uint(&q))),
        );
        main += &format!("    if !case{i}() {{\n        return {};\n    }}\n", i + 1);
    }
    source += &format!("fn main() -> u8 {{\n{main}    0\n}}\n");

    let d = Dir::new("uint-native");
    copy_package(&repo().join("examples/0.2/settlement"), d.path());
    std::fs::write(d.path().join("src/main.mkt"), source).unwrap();
    let run = kamotsu_without_lean(d.path(), &["build"]);
    assert_eq!(run.code, 0, "{}", run.summary());
    let program = d
        .path()
        .join("target/debug")
        .join(format!("settlement{}", std::env::consts::EXE_SUFFIX));
    let status = std::process::Command::new(&program).status().unwrap();
    assert_eq!(
        status.code(),
        Some(0),
        "the exit status numbers the first wrong case"
    );
}

/// Remove one step from each division path and from the full product. Exactly
/// the affected obligation opens.
#[test]
fn uint_division_proofs_reject_wrong_carries_and_guards() {
    for (item, from, to, open) in [
        // The bit carried out of a doubled remainder above 2^255.
        (
            "next_digit",
            "if !high.1 && lt(twice, d)",
            "if lt(twice, d)",
            "uint::next_digit#s23.precondition.2",
        ),
        // The 128th bit of the dividend word.
        (
            "divide_bits",
            "while k < 128",
            "while k < 127",
            "uint::divide_bits#s34.precondition.3",
        ),
        // Two machine divisions need a one-digit divisor.
        (
            "divide_word",
            "d.lo <= 18446744073709551615",
            "d.lo <= 36893488147419103231",
            "uint::divide_word#s28.precondition.1",
        ),
        // An equal high word would give the quotient 2^128.
        (
            "checked_div_u128",
            "if a.hi >= d {",
            "if a.hi > d {",
            "uint::checked_div_u128#s11.precondition.1",
        ),
        // The carry from the second cross product.
        (
            "widening_mul_u256",
            "p01.hi, p10.hi)",
            "p01.hi, 0)",
            "uint::widening_mul_u256#s22.precondition.4",
        ),
        (
            "checked_rem",
            "Some(v) => Some(v.1)",
            "Some(v) => Some(v.0)",
            "uint::checked_rem#s5.postcondition.1",
        ),
    ] {
        let d = Dir::new("uint-mutation");
        copy_package(&repo().join("std/uint"), d.path());
        edit(&d.path().join("src/uint.mkt"), from, to);
        let item = format!("uint::{item}");
        let run = kamotsu_without_lean(d.path(), &["prove", "--native-proofs", "--item", &item]);
        assert_eq!(run.code, 1, "{from}: {}", run.summary());
        let unproved: Vec<_> = run
            .messages
            .iter()
            .filter(|m| m["kind"] == "obligation" && m["status"] != "proved")
            .map(|m| (m["id"].as_str().unwrap(), m["status"].as_str().unwrap()))
            .collect();
        assert_eq!(unproved, [(open, "open")], "{from}");
    }
}

const CALLER: &str = r#"use std::uint;
use std::uint::U256;

fn share(total: U256, people: U256) -> (U256, U256)
    requires uint::value(people) > 0
    ensures uint::value(result.0) * uint::value(people) + uint::value(result.1) == uint::value(total)
    ensures uint::value(result.1) < uint::value(people)
{
    match uint::checked_div_rem(total, people) {
        Some(v) => {
            proof {
                uint::euclid(uint::value(total), uint::value(people));
            }
            v
        }
        None => (uint::ZERO, uint::ZERO),
    }
}

fn add(a: U256, b: U256) -> Option<U256>
    ensures match result {
        Some(v) => uint::value(v) == uint::value(a) + uint::value(b),
        None => uint::value(a) + uint::value(b) >= uint::pow2(256),
    }
{
    proof {
        uint::sum_overflow(a, b);
    }
    match uint::checked_add(a, b) {
        Some(v) => {
            proof {
                uint::sum_value(a, b, v);
            }
            Some(v)
        }
        None => None,
    }
}

fn main() -> u8 {
    let shares = share(uint::MAX, uint::from_u128(1000));
    let overflow = add(uint::MAX, uint::ONE);
    if shares.1.lo == 935 && overflow == None { 0 } else { 1 }
}
"#;

/// A caller can reason about the represented integers through the public
/// lemmas. Exchanging the quotient and remainder breaks that reasoning.
#[test]
fn uint_callers_can_use_the_integer_meaning() {
    let d = Dir::new("uint-caller");
    copy_package(&repo().join("examples/0.2/settlement"), d.path());
    let path = d.path().join("src/main.mkt");
    std::fs::write(&path, CALLER).unwrap();
    let run = kamotsu_without_lean(d.path(), &["run"]);
    assert_eq!(run.code, 0, "{}", run.summary());

    edit(&path, "            v\n", "            (v.1, v.0)\n");
    let run = kamotsu_without_lean(d.path(), &["prove", "--item", "main::share"]);
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(
        run.messages
            .iter()
            .any(|m| m["class"] == "postcondition" && m["status"] == "open"),
        "{}",
        run.summary()
    );
}
