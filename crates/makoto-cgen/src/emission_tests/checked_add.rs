use super::{core02::native, function, implementation, program};
use crate::{emit_library_bundle, target::Target, Mode};

const SOURCE: &str = r#"
pub fn attempt(a: i8, b: i8, value: &mut i8) -> u32 {
    if b > 0 && a > i8::MAX - b { return 0; }
    if b < 0 && a < i8::MIN - b { return 0; }
    value = a + b;
    1
}
fn main() {}
"#;

#[test]
fn signed_limits_and_both_output_paths_must_match() {
    let modules = ["main".into()].into();
    let p = program(SOURCE);
    let checked = emit_library_bundle(&p, Mode::Checked, &modules, Target::Portable).unwrap();
    assert!(!implementation(&checked.source, &p, "attempt").contains("sum ^ v0"));
    assert!(checked.rust_inline.is_empty());
    for (from, to) in [
        ("b > 0", "b >= 0"),
        ("a > i8::MAX", "a >= i8::MAX"),
        ("a < i8::MIN", "a <= i8::MIN"),
        ("i8::MIN - b", "i8::MIN - a"),
        ("&&", "||"),
        ("return 0;", "return 1;"),
        ("return 0;", "value = 0; return 0;"),
        ("value = a + b;", "value = b + b;"),
        ("value = a + b;", "value = a - b;"),
        ("    1\n", "    2\n"),
    ] {
        let p = program(&SOURCE.replace(from, to));
        let bundle = emit_library_bundle(&p, Mode::Release, &modules, Target::Portable).unwrap();
        assert!(
            !implementation(&bundle.source, &p, "attempt").contains("sum ^ v0"),
            "{to}"
        );
        assert!(
            !bundle
                .rust_inline
                .values()
                .next()
                .unwrap()
                .contains(".checked_add("),
            "{to}"
        );
    }
}

#[test]
fn signed_addition_is_exact_and_overflow_leaves_the_output_alone() {
    let modules = ["main".into()].into();
    let mut rust = String::from("fn main() {\n");
    for ty in ["i8", "i16", "i32", "i64", "i128"] {
        let source = SOURCE.replace("i8", ty);
        let p = makoto_front::check_linked_package_as(
            makoto_front::LanguageProfile::V0_2,
            &[("src/main.mkt", source.as_bytes())],
            &makoto_front::Options {
                package: "add".into(),
                granted: None,
            },
            &[],
        )
        .unwrap()
        .program;
        let bundle = emit_library_bundle(&p, Mode::Release, &modules, Target::Portable).unwrap();
        assert!(
            implementation(&bundle.source, &p, "attempt").contains("sum ^ v0"),
            "{ty}"
        );
        let (name, definition) = bundle.rust_inline.iter().next().unwrap();
        assert!(definition.contains(".checked_add("), "{ty}");
        rust.push_str(&format!(
            r#"{{
            {definition}
            let inputs = [{ty}::MIN, {ty}::MIN + 1, -1, 0, 1, {ty}::MAX - 1, {ty}::MAX];
            for a in inputs {{
                for b in inputs {{
                    let (sum, overflow) = a.overflowing_add(b);
                    let mut out = 42;
                    assert_eq!({name}(a, b, &mut out), u32::from(!overflow));
                    assert_eq!(out, if overflow {{ 42 }} else {{ sum }});
                }}
            }}
        }}"#
        ));
        let carrier = if ty == "i128" {
            "mk_u128".to_owned()
        } else {
            format!("uint{}_t", &ty[1..])
        };
        let mut source = bundle.source;
        source.push_str(&format!(
            "\ntypedef {carrier} word;\n#define TRY mk_fn{}\n",
            function(&p, "attempt").0
        ));
        source.push_str(
            r#"
static void check(word a, word b, uint32_t ok, word expected) {
    word out = 42;
    if (TRY(a,b,&out) != ok || out != (ok ? expected : 42)) abort();
}
int main(void) {
    word min = (word)1 << (sizeof(word)*8 - 1);
    word max = min - 1;
    check(min, -1, 0, 0);
    check(max, 1, 0, 0);
    check(min, min, 0, 0);
    check(max, max, 0, 0);
    check(min, max, 1, -1);
    check(max, 0, 1, max);
    check(min + 1, -1, 1, min);
    check(max - 1, 1, 1, max);
    if (sizeof(word) == 1) {
        for (int a = -128; a <= 127; a++)
            for (int b = -128; b <= 127; b++)
                check(a,b,a+b >= -128 && a+b <= 127,a+b);
    }
    return 0;
}
"#,
        );
        let result = native(&source, &[], cfg!(unix));
        assert!(
            result.status.success(),
            "{ty}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
    rust.push('}');
    super::rust_inline::run("signed-add", &rust);
}
