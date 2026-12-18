//! Emit complete translation units through the public Makoto 0.2 APIs.
//! These are compiler observations only. No generated program is run.
use makoto_cgen::{emit_c, Mode};
use makoto_front::{check_linked_package_as, LanguageProfile, Options};
use std::fs;

fn main() {
    let options = Options {
        package: "wide".into(),
        granted: None,
    };
    for ty in ["u128", "i128"] {
        for (name, expression) in [
            ("none", "a == b"),
            ("div", "a / b == a"),
            ("rem", "a % b == a"),
            ("pair", "a / b == a % b"),
        ] {
            let source = format!(
                "fn probe(a: {ty}, b: {ty}) -> bool {{ {expression} }}
                 fn main() -> u8 {{ if probe(17, 3) {{ 1 }} else {{ 0 }} }}"
            );
            let program = check_linked_package_as(
                LanguageProfile::V0_2,
                &[("src/main.mkt", source.as_bytes())],
                &options,
                &[],
            )
            .unwrap()
            .program;
            for mode in [Mode::Checked, Mode::Release] {
                let code = emit_c(&program, mode).unwrap();
                fs::write(format!("{ty}-{name}-{mode:?}.c"), code).unwrap();
            }
        }
    }
}
