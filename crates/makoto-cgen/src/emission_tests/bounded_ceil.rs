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
