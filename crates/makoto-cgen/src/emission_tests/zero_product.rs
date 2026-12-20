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
