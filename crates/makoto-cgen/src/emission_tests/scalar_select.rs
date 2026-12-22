use super::{program, rust_inline::run};
use crate::{emit_library_bundle, target::Target, Mode};

fn emit(src: &str) -> (String, String) {
    let p = program(&format!("{src} fn main() {{}}"));
    let bundle =
        |mode| emit_library_bundle(&p, mode, &["main".into()].into(), Target::Portable).unwrap();
    assert!(bundle(Mode::Checked).rust_inline.is_empty());
    bundle(Mode::Release).rust_inline.pop_first().unwrap()
}

const MIN: &str = "pub fn lower(a: u64, b: u64) -> u64 { if a < b { a } else { b } }";
const TAG: &str = r#"
pub fn pick(a: u8, b: u8) -> u8 {
    if a != 0 { return 0; }
    if b != 0 { 1 } else { 2 }
}
"#;

#[test]
fn native_minimum_keeps_signedness_and_limits() {
    let mut checks = String::new();
    for ty in ["u8", "i8", "u16", "i32", "u64", "i64"] {
        let (name, code) = emit(&MIN.replace("u64", ty));
        assert!(code.contains("v0.min(v1)"), "{code}");
        checks.push_str(&format!(
            r#"{{
            {code}
            let xs = [{ty}::MIN, {ty}::MIN + 1, 0, 1, {ty}::MAX - 1, {ty}::MAX];
            for a in xs {{ for b in xs {{
                assert_eq!({name}(a,b), if a < b {{a}} else {{b}});
            }} }}
        }}"#
        ));
    }
    run("native-min", &format!("fn main() {{ {checks} }}"));
}

#[test]
fn adjacent_tags_preserve_every_byte() {
    let mut checks = String::new();
    for base in [1, 2, 255] {
        let tag = format!("{{ {} }} else {{ {base} }}", base - 1);
        let (name, code) = emit(&TAG.replace("{ 1 } else { 2 }", &tag));
        assert!(code.contains(&format!("pub fn flags_{name}(")));
        assert!(
            code.contains(&format!("{base} - u8::from(v1 != 0)")),
            "{code}"
        );
        checks.push_str(&format!(
            r#"{{
            {code}
            for a in 0..=255u8 {{ for b in 0..=255u8 {{
                assert_eq!({name}(a,b), if a != 0 {{0}} else if b != 0 {tag});
                assert_eq!(flags_{name}(a != 0,b != 0), {name}(a,b));
            }} }}
        }}"#
        ));
    }
    run("adjacent-tags", &format!("fn main() {{ {checks} }}"));
}

#[test]
fn selection_requires_exact_inputs_guards_and_results() {
    for (from, to) in [
        ("a < b", "b < a"),
        ("a < b", "a < 8"),
        ("{ a }", "{ b }"),
        ("else { b }", "else { a }"),
        ("a < b", "a > b"),
    ] {
        let (_, code) = emit(&MIN.replace(from, to));
        assert!(!code.contains("v0.min(v1)"), "{code}");
    }
    for (from, to) in [
        ("a != 0", "a == 0"),
        ("a != 0", "b != 0"),
        ("return 0", "return 1"),
        ("b != 0", "b == 0"),
        ("b != 0", "b != 1"),
        ("b != 0", "a != 0"),
        ("{ 1 }", "{ 3 }"),
        ("{ 2 }", "{ 0 }"),
        ("{ 2 }", "{ 5 }"),
        ("{ 1 }", "{ a }"),
        ("{ 2 }", "{ b }"),
        ("u8", "u16"),
    ] {
        let (_, code) = emit(&TAG.replace(from, to));
        assert!(!code.contains("- u8::from("), "{code}");
        assert!(!code.contains("pub fn flags_"), "{code}");
    }
}
