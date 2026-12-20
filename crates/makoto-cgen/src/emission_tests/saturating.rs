use super::{program, rust_inline::run};
use crate::{emit_library_bundle, target::Target, Mode};

const ADD: &str = r#"
pub fn add(a: u8, b: u8) -> u8 {
    if a > u8::MAX - b { return u8::MAX; }
    a + b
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
            assert!(!emit(&changed).1.contains(".saturating_"), "{changed}");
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
    let (mul, product) = emit(MUL);
    assert!(sum.contains(".saturating_add("), "{sum}");
    assert!(product.contains(".saturating_mul("), "{product}");
    let rust = format!(
        r#"
        {sum}
        {product}
        fn main() {{
            for x in 0..=255u16 {{
                for y in 0..=255u16 {{
                    assert_eq!({add}(x as u8, y as u8), (x+y).min(255) as u8);
                    assert_eq!({mul}(x as u8, y as u8), (x*y).min(255) as u8);
                }}
            }}
        }}
    "#
    );
    run("saturating", &rust);
}
