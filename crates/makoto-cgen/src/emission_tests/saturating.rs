use super::{program, rust_inline::run};
use crate::{emit_library_bundle, target::Target, Mode};

const ADD: &str = r#"
pub fn add(a: u8, b: u8) -> u8 {
    if a > u8::MAX - b { return u8::MAX; }
    a + b
}
"#;
const SUB: &str = r#"
pub fn sub(a: u8, b: u8) -> u8 {
    if a > b { a - b } else { 0 }
}
"#;
const MUL: &str = r#"
pub fn mul(a: u8, b: u8) -> u8 {
    let p = (a as u16) *% (b as u16);
    if p > 255 { return u8::MAX; }
    p as u8
}
"#;

fn emit(source: &str) -> (String, String) {
    let p = program(&format!("{source} fn main() {{}}"));
    let bundle =
        |mode| emit_library_bundle(&p, mode, &["main".into()].into(), Target::Portable).unwrap();
    assert!(bundle(Mode::Checked).rust_inline.is_empty());
    bundle(Mode::Release).rust_inline.pop_first().unwrap()
}

#[test]
fn only_exact_unsigned_clamps_become_saturating_arithmetic() {
    for (source, patterns) in [
        (
            ADD,
            &[
                (" - b", " - a"),
                ("a >", "a >="),
                ("a + b", "b + b"),
                ("return u8::MAX", "return 0"),
                ("u8", "i8"),
            ][..],
        ),
        (
            SUB,
            &[
                ("a > b", "b > a"),
                ("a - b", "a - a"),
                ("a - b", "b - a"),
                ("else { 0 }", "else { 1 }"),
                ("u8", "i8"),
            ][..],
        ),
        (
            MUL,
            &[
                ("u16", "i16"),
                ("255", "254"),
                ("p >", "p <"),
                ("*%", "+%"),
                ("b as u16", "a as u16"),
                ("return u8::MAX", "return 0"),
                ("p as u8", "b"),
            ][..],
        ),
    ] {
        for &(from, to) in patterns {
            let changed = source.replace(from, to);
            assert_ne!(source, changed);
            let code = emit(&changed).1;
            assert!(!code.contains(".saturating_"), "{changed}");
            assert!(!code.contains("fn overflowing_"), "{changed}");
            assert!(!code.contains("fn checked_"), "{changed}");
        }
    }
    // Identical types and narrowing syntax, but an intermediate product
    // with insufficient bits can wrap before the comparison.
    let short = MUL.replace("u8", "u16").replace("255", "65535");
    assert!(!emit(&short).1.contains(".saturating_"));
}

#[test]
fn compiled_saturation_matches_wide_arithmetic_for_every_byte_pair() {
    let (add, sum) = emit(ADD);
    let (sub, diff) = emit(SUB);
    let (mul, product) = emit(MUL);
    assert!(sum.contains(".saturating_add("), "{sum}");
    assert!(diff.contains(".saturating_sub("), "{diff}");
    assert!(product.contains(".saturating_mul("), "{product}");
    let rust = format!(
        r#"
        {sum}
        {diff}
        {product}
        fn main() {{
            for x in 0..=255u16 {{
                for y in 0..=255u16 {{
                    assert_eq!({add}(x as u8, y as u8), (x+y).min(255) as u8);
                    let (low, carry) = overflowing_{add}(x as u8, y as u8);
                    assert_eq!((low, carry), ((x+y) as u8, x+y > 255));
                    assert_eq!(checked_{add}(x as u8, y as u8), u8::try_from(x+y).ok());
                    assert_eq!({sub}(x as u8, y as u8), (x as i16-y as i16).max(0) as u8);
                    assert_eq!({mul}(x as u8, y as u8), (x*y).min(255) as u8);
                }}
            }}
        }}
    "#
    );
    run("saturating", &rust);
}

#[test]
fn literal_addend_preserves_carry_and_total_result() {
    let mut checks = String::new();
    for (word, n) in [
        ("u8", 0u64),
        ("u8", 1),
        ("u16", 17),
        ("u32", 250),
        ("u64", u64::MAX),
    ] {
        let source = ADD.replace("pub fn", "fn").replace("u8", word);
        let (name, code) = emit(&format!(
            "{source} pub fn bump(x: {word}) -> {word} {{ add(x, {n}) }}"
        ));
        assert!(code.contains(&format!("fn overflowing_{name}(")), "{code}");
        checks.push_str(&format!(
            r#"{{
            {code}
            for x in (0..=255{word}).chain([{word}::MAX - {n}, {word}::MAX]) {{
                let wide = u128::from(x) + {n}u128;
                let (low, carry) = overflowing_{name}(x);
                assert_eq!(low, wide as {word});
                assert_eq!(carry, wide > u128::from({word}::MAX));
                assert_eq!(checked_{name}(x), {word}::try_from(wide).ok());
                assert_eq!(if carry {{ {word}::MAX }} else {{ low }}, {name}(x));
            }}
        }}"#
        ));
    }
    run("literal-addend", &format!("fn main() {{ {checks} }}"));
}

#[test]
fn wide_literal_call_keeps_the_general_entry() {
    // A small literal can fit in i128 even though its type's maximum cannot.
    let source = b"fn plus(x: u128, y: u128) -> u128 { x +% y }
                   pub fn bump(x: u128) -> u128 { plus(x, 1) }
                   fn main() {}";
    let p = makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[("src/main.mkt", source)],
        &makoto_front::Options {
            package: "wide".into(),
            granted: None,
        },
        &[],
    )
    .unwrap()
    .program;
    let entries = crate::emit::rust_inline::definitions(&p, Mode::Release, &["main".into()].into());
    let code = entries.values().next().unwrap();
    assert!(code.contains("v0: u128"));
    assert!(!code.contains("fn overflowing_"));
}

#[test]
fn carry_requires_the_actual_addition_and_unmodified_result() {
    let source = ADD.replace("pub fn", "fn") + "pub fn bump(x: u8) -> u8 { add(x, 1) }";
    for (from, to) in [
        ("add(x, 1)", "add(x, x)"),
        ("add(x, 1)", "add(1, x)"),
        ("add(x, 1)", "add(x, 1) -% 1"),
        ("x: u8", "x: u8, y: u8"),
        ("a + b", "a +% b"),
        ("return u8::MAX", "return 0"),
    ] {
        let changed = source.replace(from, to);
        assert_ne!(changed, source);
        assert!(!emit(&changed).1.contains("fn overflowing_"), "{changed}");
    }
}
