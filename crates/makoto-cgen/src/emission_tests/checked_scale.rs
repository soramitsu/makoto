use super::{core02::native, function, implementation, rust_inline::run};
use crate::{emit_library_bundle, target::Target, Mode};
use makoto_core::{IntTy, Program};

fn source(ty: IntTy, radix: i128, cap: u32) -> String {
    let (low, high) = (ty.min() / radix, ty.max() / radix);
    let ty = ty.name();
    format!(
        r#"
pub fn times(a: {ty}, exp: u64, result_word: &mut {ty}) -> u32 {{
    if exp > {cap} {{ return 0; }}
    let mut x = a;
    let mut i: u64 = 0;
    while i < exp invariant i <= exp decreases exp - i {{
        if x < {low} || x > {high} {{ return 0; }}
        x = x * {radix};
        i += 1;
    }}
    result_word = x;
    1
}}
fn main() {{}}
"#
    )
}

fn program(text: &str) -> Program {
    makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[("src/main.mkt", text.as_bytes())],
        &makoto_front::Options {
            package: "scale".into(),
            granted: None,
        },
        &[],
    )
    .unwrap_or_else(|e| panic!("{e:?}\n{text}"))
    .program
}

#[test]
fn only_exact_loops_with_representable_factors_are_lowered() {
    let input = source(IntTy::I8, 10, 2);
    let modules = ["main".into()].into();
    let p = program(&input);
    let checked = emit_library_bundle(&p, Mode::Checked, &modules, Target::Portable).unwrap();
    assert!(!checked.source.contains("powers[]"));
    assert!(checked.rust_inline.is_empty());
    for (from, to) in [
        ("exp > 2", "exp >= 2"),
        ("exp > 2", "exp > 3"), // factor 1,000 does not fit
        ("return 0;", "result_word = a; return 0;"),
        ("x = a", "x = 1i8"),
        ("u64 = 0", "u64 = 1"),
        ("i < exp", "i <= exp"),
        ("x < -12", "x <= -12"),
        ("x > 12", "x > 11"),
        ("||", "&&"),
        ("* 10", "* 9"),
        ("* 10", "*% 10"),
        ("i += 1", "i += 2"),
        ("result_word = x", "result_word = a"),
        ("    1\n", "    2\n"),
    ] {
        let changed = input.replace(from, to);
        assert_ne!(changed, input);
        let p = program(&changed);
        let bundle = emit_library_bundle(&p, Mode::Release, &modules, Target::Portable).unwrap();
        assert!(!bundle.source.contains("powers[]"), "{changed}");
        assert!(
            !bundle
                .rust_inline
                .values()
                .next()
                .unwrap()
                .contains("POWERS"),
            "{changed}"
        );
    }
}

#[test]
fn powers_match_repeated_checked_multiplication_and_preserve_output_on_failure() {
    let mut rust = String::from("fn main() {\n");
    for (ty, radix, cap) in [
        (IntTy::I8, 10, 2),
        (IntTy::I8, 2, 6), // the negative limit has one more unit of magnitude
        (IntTy::I16, 3, 9),
        (IntTy::I32, 10, 9),
        (IntTy::I64, 10, 18),
        (IntTy::I128, 10, 38),
    ] {
        let p = program(&source(ty, radix, cap));
        let bundle =
            emit_library_bundle(&p, Mode::Release, &["main".into()].into(), Target::Portable)
                .unwrap();
        assert!(implementation(&bundle.source, &p, "times").contains("powers[]"));
        let (name, definition) = bundle.rust_inline.iter().next().unwrap();
        assert!(definition.contains("POWERS.get"));
        let t = ty.name();
        rust.push_str(&format!(
            r#"{{
            {definition}
            let check = |x: {t}, e: u64| {{
                let expected = (e <= {cap}).then_some(x).and_then(|x|
                    (0..e).try_fold(x, |v, _| v.checked_mul({radix})));
                let mut out = 42;
                assert_eq!({name}(x, e, &mut out), u32::from(expected.is_some()));
                assert_eq!(out, expected.unwrap_or(42));
            }};
            for e in 0..={cap} {{
                let factor = {radix}{t}.pow(e);
                for edge in [{t}::MIN / factor, {t}::MAX / factor] {{
                    for x in [edge.saturating_sub(1), edge, edge.saturating_add(1), -1, 0, 1] {{
                        check(x, e as u64);
                    }}
                }}
            }}
            check(0, {cap}+1);
            check(1, u64::MAX);
        "#
        ));
        if ty == IntTy::I8 {
            rust.push_str("for x in i8::MIN..=i8::MAX { for e in 0..=255 { check(x, e); } }");
        }
        rust.push('}');
        // The C ABI uses unsigned carriers. Check the full byte domain
        // against a wider signed loop, including untouched output words.
        if ty == IntTy::I8 {
            let mut c = bundle.source;
            c.push_str(&format!(
                r#"
int main(void) {{
    for (int x = -128; x <= 127; ++x) for (unsigned e = 0; e <= 255; ++e) {{
        int v = x;
        if (e <= {cap}) for (unsigned j = 0; j < e; ++j) v *= {radix};
        unsigned ok = e <= {cap} && v >= -128 && v <= 127;
        uint8_t out = 42;
        if (mk_fn{}((uint8_t)x, e, &out) != ok || out != (ok ? (uint8_t)v : 42)) abort();
    }}
    return 0;
}}
"#,
                function(&p, "times").0
            ));
            let result = native(&c, &[], cfg!(unix));
            assert!(
                result.status.success(),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
        }
    }
    rust.push('}');
    run("checked-scale", &rust);
}
