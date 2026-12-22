use super::*;

#[test]
fn across_modules_constant_functions_reduce_to_plain_values() {
    let lib = r#"
        pub const fn paw(letters: &[u8]) -> u8 {
            let mut n = 0u8;
            for i in 0..letters.len() {
                n = n * 4 + (letters[i] - 48);
            }
            n
        }
        pub const fn slots() -> usize { 3 }
    "#;
    let source = r#"
        mod digits;
        use digits::{paw, slots};
        const ANSWER: [u8; slots()] = table();
        const fn table() -> [u8; 3] {
            let mut out = [0u8; 3];
            for i in 0..out.len() {
                if i == 0 { out[i] = paw(b"0123"); }
                else { out[i] = out[i - 1]; out[i] += 1; }
            }
            out
        }
        fn main() -> u8 { ANSWER[2] }
    "#;
    let p = lower_02(&[("src/main.mkt", source), ("src/digits.mkt", lib)]).unwrap();
    makoto_validate::validate(&p).unwrap();
    assert!(p
        .fns
        .iter()
        .all(|f| !matches!(f.name.name.as_str(), "paw" | "slots" | "table")));
    let makoto_core::SpecKind::Array(items) = &p.consts[0].value.kind else {
        panic!()
    };
    for (x, expected) in items.iter().zip(["27", "28", "29"]) {
        assert!(
            matches!(&x.kind,makoto_core::SpecKind::Int(n) if n==expected),
            "{x:?}"
        );
    }
    assert_eq!(items.len(), 3);
}

#[test]
fn const_fn_scope_effects_and_strict_checks() {
    ok02(
        r#"
        const fn next(n: u8) -> u8 { n + 1 }
        const fn pick(n: u8) -> u8 {
            let mut x = next(next(n));
            if false { x = next(255); }
            for i in 0..0 { x = 255u8 + 1; }
            x
        }
        const X: u8 = pick(2);
        fn main() -> u8 { X }
    "#,
    );
    for (src, code) in [
        (
            "const fn f(x: u8) -> u8 { x + 1 } const A: u8 = f(255);",
            codes::CONST_DOMAIN,
        ),
        ("const fn f() -> u8 { f() }", codes::TYPE_CYCLE),
        ("const fn f() -> u8 { true }", codes::TYPE_MISMATCH),
        ("const fn f() { let a = 1; a = 2; }", codes::NOT_CONSTANT),
        (
            "const fn f() { let mut a = [1; 2]; a[2] = 3; } const X: () = f();",
            codes::CONST_DOMAIN,
        ),
        (
            "fn g() -> u8 { 9 } const fn f() -> u8 { g() }",
            codes::NOT_CONSTANT,
        ),
        ("const fn f() {} const A: () = f(1);", codes::BAD_ARGUMENTS),
        ("const fn f() { while true {} }", codes::NOT_CONSTANT),
        ("const fn f(n: &mut u8) {}", codes::NOT_CONSTANT),
    ] {
        err02(&format!("{src}\nfn main() {{}}"), code);
    }
    err02(
        "const fn f() -> u8 { 1 } fn main() -> u8 { f() }",
        codes::WRONG_KIND,
    );
}

#[test]
fn constant_function_slices_in_specs_and_declaration_scope() {
    let main = r#"
        mod pantry;
        use pantry::{sum, FIRST};
        const PAWS: u8 = sum([1, 2, 3]) + sum([]) + FIRST;
        fn main() -> u8 { PAWS }
    "#;
    let spec = r#"
        pub const fn sum(xs: &[u8]) -> u8 {
            let mut total = 0u8;
            for i in 0..xs.len() { total += xs[i]; }
            total
        }
        pub const FIRST: u8 = sum([1; 2]);
    "#;
    let p = lower_02(&[
        ("src/main.mkt", main),
        ("src/pantry.mkt", ""),
        ("src/pantry.spec.mkt", spec),
    ])
    .unwrap();
    makoto_validate::validate(&p).unwrap();
    assert!(p
        .consts
        .iter()
        .any(|c| matches!(&c.value.kind, makoto_core::SpecKind::Int(n) if n=="8")));
    // A nested global initializer cannot inherit a calling function's scope.
    err02(
        "const A: u8 = f(); const fn f() -> u8 { B } const B: u8 = { let a = 1u8; a }; fn main() {}",
        codes::NOT_CONSTANT,
    );
    err02(
        "const fn f() -> u8 { g() } const fn g() -> u8 { f() } fn main() {}",
        codes::TYPE_CYCLE,
    );
    err02(
        "const fn f(xs: &[u8]) {} const A: () = f([false]); fn main() {}",
        codes::TYPE_MISMATCH,
    );
}
