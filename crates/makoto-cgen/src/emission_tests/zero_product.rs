use super::{program, rust_inline::run};
use crate::{emit_library_bundle, target::Target, Mode};

const SOURCE: &str = r#"
fn size(x: u8) -> u8 {
    let mut n = x;
    let mut count: u8 = 0;
    while n > 0 invariant count <= 8 decreases n {
        if count == 8 { return 8; }
        n = n / 2;
        count += 1;
    }
    count
}
fn bounded(x: u8, y: u8) -> u8 {
    let p = (x as u16) *% (y as u16);
    if p > 255 { return u8::MAX; }
    p as u8
}
pub fn weight(n: u8, x: u8) -> u8 {
    if n == 0 { return 0; }
    bounded(n, size(x) + 247)
}
fn main() {}
"#;

fn emit(source: &str) -> (String, String) {
    let p = program(source);
    let bundle =
        |mode| emit_library_bundle(&p, mode, &["main".into()].into(), Target::Portable).unwrap();
    assert!(bundle(Mode::Checked).rust_inline.is_empty());
    bundle(Mode::Release).rust_inline.pop_first().unwrap()
}

#[test]
fn zero_product_runs_without_a_guard_even_at_the_safe_offset_limit() {
    let (name, definition) = emit(SOURCE);
    assert!(!definition.contains("if "), "{definition}");
    run(
        "zero-product",
        &format!(
            r#"
        {definition}
        fn main() {{
            for x in 0..=255u8 {{
                for n in 0..=255u16 {{
                    let factor = 247 + (8 - x.leading_zeros()) as u16;
                    assert_eq!({name}(n as u8, x), (n * factor).min(255) as u8);
                }}
            }}
        }}
        "#
        ),
    );
}

#[test]
fn zero_product_preserves_guards_on_changed_results_or_unproved_work() {
    for (from, to) in [
        ("n == 0", "n == 1"),
        ("n == 0", "x == 0"),
        ("return 0;", "return 1;"),
        ("bounded(n,", "bounded(x,"),
        ("n / 2", "n / 3"),
        ("p > 255", "p > 254"),
        ("247", "248"),
        ("size(x) + 247", "x / n"),
        ("size(x) + 247", "x * x"),
        ("bounded(n,", "let a = x / n; bounded(n,"),
        (
            "fn size(x: u8) -> u8",
            "fn size(x: u8) -> u8 requires x > 0",
        ),
    ] {
        let changed = SOURCE.replace(from, to);
        assert_ne!(changed, SOURCE);
        let (_, definition) = emit(&changed);
        assert!(definition.contains("if v2 {"), "{changed}\n{definition}");
    }

    let side_effect = SOURCE
        .replace("weight(n: u8, x: u8)", "weight(n: u8, x: u8, out: &mut u8)")
        .replace("bounded(n,", "out = n; bounded(n,");
    let (name, definition) = emit(&side_effect);
    assert!(definition.contains("if v3 {"), "{definition}");
    run(
        "guarded-store",
        &format!(
            r#"
        {definition}
        fn main() {{
            let mut out = 42;
            assert_eq!({name}(0, 255, &mut out), 0);
            assert_eq!(out, 42);
            assert_eq!({name}(1, 255, &mut out), 255);
            assert_eq!(out, 1);
        }}
        "#
        ),
    );
}

const WIDEN: &str = r#"
pub fn scaled(n: u8) -> u16 {
    if n == 0 { return 0; }
    ((n as u16) *% ((n - 1) as u16)) >> 1
}
fn main() {}
"#;

#[test]
fn widened_product_uses_the_zero_factor_before_shifting() {
    let mut test = String::new();
    for shift in ["", " >> 1", " >> 15"] {
        let (name, def) = emit(&WIDEN.replace(" >> 1", shift));
        assert!(!def.contains("if "), "{def}");
        assert!(def.contains(".wrapping_sub(1u8)"), "{def}");
        test.push_str(&format!(
            r#"{{
            {def}
            for x in 0..=255u16 {{
                assert_eq!({name}(x as u8), (x * x.saturating_sub(1)){shift});
            }}
        }}"#
        ));
    }
    let source = WIDEN
        .replace("pub fn scaled", "fn scaled")
        .replace("u8", "u64")
        .replace("u16", "u128")
        .replace(
            "fn main()",
            r#"
pub fn split(n: u64, high: &mut u64) -> u64 {
    let count = scaled(n);
    high = (count >> 64) as% u64;
    count as% u64
}
fn main()"#,
        );
    let program = makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[("src/main.mkt", source.as_bytes())],
        &makoto_front::Options {
            package: "wide".into(),
            granted: None,
        },
        &[],
    )
    .unwrap()
    .program;
    let (name, def) = emit_library_bundle(
        &program,
        Mode::Release,
        &["main".into()].into(),
        Target::Portable,
    )
    .unwrap()
    .rust_inline
    .pop_first()
    .unwrap();
    assert!(!def.contains("if "), "{def}");
    run(
        "wide-product",
        &format!(
            r#"
        {def}
        fn main() {{
            {test}
            for n in [0u64, 1, 2, 3, 1<<32, 1<<63, u64::MAX-1, u64::MAX] {{
                let mut hi = u64::MAX;
                let lo = {name}(n, &mut hi);
                let count = (u128::from(hi)<<64) | u128::from(lo);
                assert_eq!(count, u128::from(n) * u128::from(n.saturating_sub(1)) / 2);
            }}
        }}
    "#
        ),
    );
}

#[test]
fn widened_product_requires_the_original_guard_operands_and_result() {
    for (before, after) in [
        ("n == 0", "n == 1"),
        ("return 0;", "return 1;"),
        ("n - 1", "n - 2"),
        ("*%", "+%"),
        ("*%", "*"),
        ("n as u16", "1 as u16"),
        ("n as u16", "n as% u16"),
        (">> 1", ">> (n as u32)"),
        (">> 1", ">> 1 | 1"),
        ("u16", "i16"),
        ("u8", "u16"),
    ] {
        let source = WIDEN.replace(before, after);
        assert_ne!(source, WIDEN);
        let (_, def) = emit(&source);
        assert!(def.contains("if v1 {"), "{source}\n{def}");
    }
}
