use super::{program, rust_inline::run};
use crate::{emit_library_bundle, target::Target, Mode};

const SOURCE: &str = "pub fn choose(a: u8, b: u8) -> u8 {
    if a == 243 { return 17; }
    if a == 13 && b == 255 { 42 } else { 16 }
}";

fn emit(source: &str) -> (String, String) {
    let p = program(&format!("{source}\nfn main() {{}}"));
    let modules = ["main".into()].into();
    let bundle = |mode| emit_library_bundle(&p, mode, &modules, Target::Portable).unwrap();
    let checked = bundle(Mode::Checked);
    let release = bundle(Mode::Release);
    assert!(checked.rust_inline.is_empty());
    assert_eq!(checked.header, release.header);
    release.rust_inline.into_iter().next().unwrap()
}

#[test]
fn matches_all_byte_pairs_with_early_return() {
    let (name, code) = emit(SOURCE);
    assert!(code.contains("match (v0, v1)"));
    run(
        "byte-match",
        &format!(
            r#"
        {code}
        {SOURCE}
        fn main() {{
            for a in 0..=u8::MAX {{
                for b in 0..=u8::MAX {{
                    assert_eq!({name}(a, b), choose(a, b));
                }}
            }}
        }}
    "#
        ),
    );
}

#[test]
fn byte_match_requires_distinct_tags_and_exact_data_flow() {
    for (from, to) in [
        ("&&", "||"),
        ("a == 243", "b == 243"),
        ("a == 13", "a == 243"),
        ("a == 13", "a != 13"),
        ("b == 255", "a == 255"),
        ("return 17", "return b"),
        ("42", "a"),
        ("16", "b"),
        ("u8", "u16"),
    ] {
        let source = SOURCE.replace(from, to);
        let (_, code) = emit(&source);
        assert!(!code.contains("match (v0, v1)"), "{source}");
    }
}
