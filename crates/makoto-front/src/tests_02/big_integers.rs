use super::*;

#[test]
fn literals_constants_and_checked_conversions_use_arbitrary_precision() {
    let source = r#"
        const fn twice(x: BigInt) -> BigInt {
            let mut total = x;
            total += x;
            total
        }
        const A: BigUint = 0x100000000000000000000000000000000BigUint;
        const B: BigInt = twice(-(A as BigInt)) - 3;
        const C: BigInt = B / 2;
        const D: BigInt = B % 2;
        fn main() {
            let large: BigUint = 340282366920938463463374607431768211456;
            let mut n = large * 3;
            n -= 2BigUint;
            assert n > large;
            assert n < large * 3;
            let negative = -(large as BigInt);
            assert negative < 0;
            // Runtime division truncates toward zero. Specification division is Euclidean.
            let q = B / 2;
            let r = B % 2;
            assert q == C;
            assert r == D;
            let small = (n % 3) as u8;
            assert small == 1;
            let up = small as BigUint;
            assert up == 1;
        }
    "#;
    let (program, _) = ok02(source);
    let expected = [
        "340282366920938463463374607431768211456",
        "-680564733841876926926749214863536422915",
        "-340282366920938463463374607431768211457",
        "-1",
    ];
    assert_eq!(program.consts.len(), expected.len());
    for (constant, n) in program.consts.iter().zip(expected) {
        assert!(matches!(&constant.value.kind, SpecKind::Int(s) if s == n));
    }
    let interp = makoto_interp::Interpreter::new(&program).unwrap();
    let entry = interp.run_entry(&mut Vec::new()).unwrap();
    assert!(
        entry.run.contracts_ok() && entry.run.unknown.is_empty(),
        "{entry:?}"
    );
}

#[test]
fn big_integer_signatures_and_examples_in_sealed_interfaces() {
    let src = r#"
        pub fn cost(x: BigInt, offset: BigUint) -> BigInt {
            x - (offset as BigInt)
        }
        fn main() {}
    "#;
    let spec = r#"
        pub const TARGET: BigUint = 340282366920938463463374607431768211460;
        pub fn cost(x: BigInt, offset: BigUint) -> BigInt
            ensures result == x - offset;
        example cost(1, TARGET) admits -340282366920938463463374607431768211459;
        example cost(-7BigInt, 5BigUint) forbids 12;
    "#;
    let program = lower_02(&[("src/main.mkt", src), ("src/main.spec.mkt", spec)]).unwrap();
    makoto_validate::validate(&program).unwrap();
    assert_eq!(program.examples.len(), 2);
    assert!(program.fns.iter().any(|f| f.ret == Ty::BigInt));
}

#[test]
fn unsigned_negatives_and_operations_that_need_a_width_are_rejected() {
    for (src, code) in [
        ("const N: BigUint = -1;", codes::LITERAL_RANGE),
        ("const N: BigUint = 1 - 2;", codes::CONST_DOMAIN),
        (
            "const N: BigUint = (-1BigInt) as BigUint;",
            codes::CONST_DOMAIN,
        ),
        ("const N: BigInt = 1 / 0;", codes::CONST_DOMAIN),
        ("fn f() -> BigUint { -2 }", codes::LITERAL_RANGE),
        ("fn f(n: BigUint) -> BigUint { -n }", codes::BAD_OPERANDS),
        ("fn f(n: BigInt) -> BigInt { n +% 1 }", codes::BAD_OPERANDS),
        ("fn f(n: BigInt) -> BigInt { n <<% 1 }", codes::BAD_OPERANDS),
        ("fn f(n: BigUint) -> BigUint { !n }", codes::BAD_OPERANDS),
        ("const N: BigUint = !1BigUint;", codes::BAD_OPERANDS),
        ("const N: BigInt = 1 << 4_000_000_000;", codes::CONST_DOMAIN),
        (
            "fn f(n: BigInt, k: u64) -> BigInt { n << k }",
            codes::BAD_OPERANDS,
        ),
        (
            "fn f(n: BigInt) -> BigInt { n & 1BigUint }",
            codes::BAD_OPERANDS,
        ),
        (
            "fn f(n: BigInt) -> BigInt { n + 1BigUint }",
            codes::BAD_OPERANDS,
        ),
        ("fn f(n: BigInt) -> u64 { n as% u64 }", codes::BAD_CAST),
        ("fn f(n: u64) -> BigInt { n as% BigInt }", codes::BAD_CAST),
    ] {
        err02(&format!("{src}\nfn main() {{}}"), code);
    }
}

/// The contracts state each result with the same operator, and the constants fix its value.
#[test]
fn bitwise_operators_and_shifts_use_infinite_twos_complement() {
    let source = r#"
        const HIGH: BigInt = 1 << 200;
        const LOW: BigInt = -HIGH - 1;
        const AND: BigInt = LOW & 0xffff;
        const OR: BigInt = LOW | 1;
        const XOR: BigInt = LOW ^ -1;
        const NOT: BigInt = !HIGH;
        const FLOOR: BigInt = LOW >> 200;
        const GONE: BigInt = LOW >> 4_000_000_000;
        const WORD: BigUint = (1BigUint << 130) ^ 5 & 4 | 1;
        fn and(x: BigInt, y: BigInt) -> BigInt ensures result == x & y { x & y }
        fn or(x: BigInt, y: BigInt) -> BigInt ensures result == x | y { x | y }
        fn xor(x: BigInt, y: BigInt) -> BigInt ensures result == x ^ y { x ^ y }
        fn not(x: BigInt) -> BigInt ensures result == !x && result == -x - 1 { !x }
        fn shl(x: BigInt, k: u32) -> BigInt ensures result == x << k { x << k }
        fn shr(x: BigInt, k: u32) -> BigInt ensures result == x >> k { x >> k }
        fn main() uses io {
            print_bool(and(LOW, 0xffff) == AND);
            print_bool(or(LOW, 1) == OR);
            print_bool(xor(LOW, -1) == XOR);
            print_bool(not(HIGH) == NOT);
            print_bool(shl(-3, 199) == HIGH / 2 - (HIGH << 1));
            print_bool(shr(LOW, 200) == FLOOR);
            print_bool(shr(LOW, 4_000_000_000) == GONE);
            let mut n: BigUint = WORD;
            n &= 0xffff;
            n <<= 200;
            n |= 3;
            n >>= 1;
            n ^= 1;
            print_bool(n == 5 << 199);
        }
    "#;
    let (program, _) = ok02(source);
    let one = num_bigint::BigInt::from(1);
    let high = &one << 200u32;
    let expected = [
        high.clone(),
        -&high - 1,
        0xffff.into(),
        -&high - 1,
        high.clone(),
        -&high - 1,
        (-2).into(),
        (-1).into(),
        (&one << 130u32) + 5,
    ];
    for (constant, n) in program.consts.iter().zip(&expected) {
        assert!(matches!(&constant.value.kind, SpecKind::Int(s) if *s == n.to_string()), "{:?}", constant.name);
    }
    assert_eq!(program.consts.len(), expected.len());
    let entry = makoto_interp::Interpreter::new(&program).unwrap().run_entry(&mut Vec::new()).unwrap();
    assert!(entry.run.contracts_ok() && entry.run.unknown.is_empty(), "{entry:?}");
    assert_eq!(entry.run.output, "true".repeat(8).as_bytes());
}

/// Patterns are exact, and no finite range covers an unbounded type.
#[test]
fn patterns_and_ranges_accept_big_integers() {
    let limit = num_bigint::BigInt::from(1) << 600u32;
    let source = format!(
        r#"
        const EDGE: BigInt = {limit};
        type Positive = BigInt where self > 0;
        fn exact(n: BigInt) -> u8
            ensures result == match n {{ 0 => 1, {limit} => 2, -{limit}..=-1 => 3, _ => 4 }}
        {{ match n {{ 0 => 1, {limit} => 2, -{limit}..=-1 => 3, _ => 4 }} }}
        fn plain(n: BigUint) -> u8 {{ match n {{ 0 => 1, 7BigUint => 2, _ => 3 }} }}
        fn refined(n: Positive) -> u8 {{ match n {{ 1 => 1, _ => 2 }} }}
        const fn folded(n: BigInt) -> u8 {{ match n {{ {limit} => 2, _ => 4 }} }}
        const FOLDED: u8 = folded(EDGE);
        fn main() uses io {{
            print_bool(exact(0) == 1);
            print_bool(exact(EDGE) == 2);
            print_bool(exact(-EDGE) == 3);
            print_bool(exact(-EDGE - 1) == 4);
            print_bool(exact(EDGE - 1) == 4);
            print_bool(plain(7) == 2);
            print_bool(refined(1) == 1);
            print_bool(FOLDED == 2);
            let mut sum: BigInt = 0;
            for i in EDGE..EDGE + 3 {{ sum += i - EDGE; }}
            for i in -EDGE..=-EDGE + 3 {{ sum += i + EDGE; }}
            for i in EDGE..EDGE {{ sum += i; }}
            print_bool(sum == 9);
        }}
    "#
    );
    let (program, _) = ok02(&source);
    let entry = makoto_interp::Interpreter::new(&program).unwrap().run_entry(&mut Vec::new()).unwrap();
    assert!(entry.run.contracts_ok() && entry.run.unknown.is_empty(), "{entry:?}");
    assert_eq!(entry.run.output, "true".repeat(9).as_bytes());
    for (src, code) in [
        (format!("fn f(n: BigInt) -> u8 {{ match n {{ -{limit}..={limit} => 1 }} }}"), codes::NON_EXHAUSTIVE_PATTERNS),
        (format!("fn f(n: BigUint) -> u8 {{ match n {{ 0..={limit} => 1 }} }}"), codes::NON_EXHAUSTIVE_PATTERNS),
        (format!("spec fn f(n: int) -> int {{ match n {{ -{limit}..={limit} => 1 }} }}"), codes::NON_EXHAUSTIVE_PATTERNS),
        ("fn f(n: BigUint) -> u8 { match n { -1 => 1, _ => 2 } }".into(), codes::LITERAL_RANGE),
        ("fn f(n: BigInt) -> u8 { match n { 1u8 => 1, _ => 2 } }".into(), codes::PATTERN_TYPE_MISMATCH),
    ] {
        err02(&format!("{src}\nfn main() {{}}"), code);
    }
}

#[test]
fn prelude_and_suffixes_require_the_services_profile() {
    for src in [
        "fn main() { let x: BigUint = 0; }",
        "fn main() { let x = 1BigInt; }",
    ] {
        assert!(check_package(&[("src/main.mkt", src.as_bytes())], &Options::default()).is_err());
    }
    let old = "struct BigInt { n: u8 } fn main() { let x: BigInt = BigInt { n: 1 }; }";
    check_package(&[("src/main.mkt", old.as_bytes())], &Options::default()).unwrap();
    ok02(old);
}

#[test]
fn decimal_console_records_are_optional_typed_and_charged_to_io() {
    let source = r#"
        fn main() uses io {
            print_biguint(340282366920938463463374607431768211456);
            println();
            print_bigint(-340282366920938463463374607431768211457);
            println();
            print_bigint(0);
        }
    "#;
    let (program, _) = ok02(source);
    let names: Vec<_> = program
        .fns
        .iter()
        .skip(6)
        .map(|f| f.name.name.as_str())
        .collect();
    assert_eq!(names, ["print_bigint", "print_biguint"]);
    let interp = makoto_interp::Interpreter::new(&program).unwrap();
    let entry = interp.run_entry(&mut Vec::new()).unwrap();
    assert_eq!(
        entry.run.output,
        b"340282366920938463463374607431768211456\n-340282366920938463463374607431768211457\n0"
    );
    err02("fn main() { print_bigint(0); }", codes::EFFECT_NOT_DECLARED);
    err02(
        "fn main() uses io { print_biguint(-1); }",
        codes::LITERAL_RANGE,
    );
    err02(
        "fn main() uses io { print_bigint(1BigUint); }",
        codes::TYPE_MISMATCH,
    );
}

#[test]
fn a_big_refinement_can_compare_against_the_full_u128_maximum() {
    ok02(
        "type Above = BigUint where self > u128::MAX;
         const LARGE: Above = (u128::MAX as BigUint) + 1;
         fn main() { let x: BigUint = LARGE; assert x > u128::MAX; }",
    );
    err02(
        "type Above = BigUint where self > u128::MAX;
         const SMALL: Above = u128::MAX as BigUint;
         fn main() {}",
        codes::CONST_REFINEMENT,
    );
}

#[test]
fn validator_rejects_malformed_big_literals_and_print_signatures() {
    let (p, _) = ok02("const C: BigUint = 1; fn main() uses io { print_biguint(C); }");
    for invalid in ["-1", "-0", "01", "+123", ""] {
        let mut mutated = p.clone();
        mutated.consts[0].value.kind = SpecKind::Int(invalid.into());
        assert!(makoto_validate::validate(&mutated).is_err());
        let mut mutated = p.clone();
        let body = mutated
            .fns
            .iter_mut()
            .find_map(|f| f.body.as_mut())
            .unwrap();
        let StmtKind::Call { args, .. } = &mut body[0].kind else {
            panic!()
        };
        args[0] = Arg::Value(Operand::Const(ConstVal::BigInt {
            value: invalid.into(),
            unsigned: true,
        }));
        assert!(makoto_validate::validate(&mutated).is_err());
    }
    let mut mutated = p;
    mutated.fns.last_mut().unwrap().locals[0].ty = Ty::BigInt;
    assert!(makoto_validate::validate(&mutated).is_err());
}
