use super::{program, rust_inline::run};
use crate::{emit_library_bundle, target::Target, Mode};

const CEIL: &str = r#"
pub fn chunks(x: u8, y: u8) -> u8 {
    if y == 0 || x == 0 { return 0; }
    let index = (x - 1) / y;
    if index >= 13 { return 0; }
    5 * (1 + index)
}
"#;

fn emit(source: &str) -> (String, String) {
    let p = program(&format!("{source} fn main() {{}}"));
    let bundle =
        |mode| emit_library_bundle(&p, mode, &["main".into()].into(), Target::Portable).unwrap();
    assert!(bundle(Mode::Checked).rust_inline.is_empty());
    bundle(Mode::Release).rust_inline.pop_first().unwrap()
}

const STRICT: &str = r#"
fn chunks(n: u64) -> u64 {
    let whole = n / 8;
    if n % 8 == 0 { whole } else { whole + 1 }
}
fn before(x: u64, y: u64) -> u8 {
    if x < y { 1 } else { 0 }
}
pub fn accept(a: u64, b: u64) -> u8 {
    before(a, chunks(b))
}
"#;

#[test]
fn strict_ceiling_bound_preserves_products_and_overflow() {
    let mut checks = String::new();
    for (ty, divisor) in [
        ("u8", 2),
        ("u8", 8),
        ("u8", 128),
        ("u16", 4),
        ("u32", 16),
        ("u64", 8),
    ] {
        let source = STRICT
            .replace("u64", ty)
            .replace(" 8", &format!(" {divisor}"));
        let (name, code) = emit(&source);
        assert!(
            code.contains(&format!("v0.saturating_mul({divisor}) < v1")),
            "{code}"
        );
        assert!(!code.contains("fn helper"));
        checks.push_str(&format!(r#"{{
            {code}
            let edge = {ty}::MAX / {divisor};
            let inputs = || (0..=255{ty}).chain([edge - 1, edge, edge + 1, {ty}::MAX - 1, {ty}::MAX]);
            for a in inputs() {{
                for b in inputs() {{
                    assert_eq!({name}(a,b), u8::from((a as u128) * {divisor} < b as u128));
                }}
            }}
        }}"#));
    }
    run("strict-ceil", &format!("fn main() {{ {checks} }}"));
}

#[test]
fn strict_ceiling_bound_requires_both_exact_helpers() {
    for (old, new) in [
        ("u64", "i64"),
        (" 8", " 7"),
        ("/ 8", "/ 4"),
        ("% 8", "% 4"),
        ("== 0", "!= 0"),
        ("{ whole }", "{ n }"),
        ("whole + 1", "whole + 2"),
        ("x < y", "x <= y"),
        ("x < y", "y < x"),
        ("{ 1 }", "{ 2 }"),
        ("before(a,", "before(b,"),
        ("chunks(b)", "chunks(a)"),
        ("before(a, chunks(b))", "before(chunks(b), a)"),
        (
            "chunks(n: u64) -> u64",
            "chunks(n: u64) -> u64 requires n > 0",
        ),
    ] {
        let source = STRICT.replace(old, new);
        assert_ne!(source, STRICT);
        assert!(!emit(&source).1.contains("saturating_mul"), "{source}");
    }
}

#[test]
fn table_preserves_zero_inputs_bound_and_ceiling() {
    let (name, def) = emit(CEIL);
    assert!(def.contains("SCALED.get"), "{def}");
    let wide = CEIL.replace("u8", "u64").replace("chunks", "wide");
    let (second, other) = emit(&wide);
    assert!(other.contains("SCALED.get"), "{other}");
    run(
        "bounded-ceil",
        &format!(
            r#"
        {def}
        {other}
        fn expected(x: u64, y: u64) -> u64 {{
            if y == 0 {{ return 0; }}
            let count = x.div_ceil(y);
            if count <= 13 {{ 5 * count }} else {{ 0 }}
        }}
        fn main() {{
            for x in 0..=255u64 {{
                for y in 0..=255u64 {{
                    assert_eq!({name}(x as u8, y as u8) as u64, expected(x,y));
                }}
            }}
            for y in [0, 1, 2, u64::MAX/13, u64::MAX/13+1, u64::MAX] {{
                for x in [0, 1, 13, 14, u64::MAX-1, u64::MAX] {{
                    assert_eq!({second}(x,y), expected(x,y));
                }}
            }}
        }}
    "#
        ),
    );
}

#[test]
fn table_requires_exact_guards_arithmetic_and_representable_entries() {
    for (old, new) in [
        ("u8", "i8"),
        ("y == 0", "y == 1"),
        ("x == 0", "x == 1"),
        ("||", "&&"),
        ("return 0", "return 1"),
        ("x - 1", "x - 2"),
        ("/ y", "/ x"),
        (">= 13", "> 13"),
        (">= 13", ">= 33"),
        ("5 *", "20 *"),
        ("5 *", "5 +"),
        ("1 + index", "2 + index"),
        ("1 + index", "1 + x"),
    ] {
        let source = CEIL.replace(old, new);
        assert_ne!(source, CEIL);
        assert!(!emit(&source).1.contains("SCALED"), "{source}");
    }
}
