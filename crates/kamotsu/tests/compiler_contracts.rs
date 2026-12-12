//! Compiler enforcement of the default public specification policy.

mod common;

use common::{kamotsu_without_lean as kamotsu, Dir};
use std::fs;

#[test]
fn public_contracts_need_proved_positive_and_negative_examples() {
    let dir = Dir::new("compiler-specification");
    let pkg = dir.path();
    fs::create_dir(pkg.join("src")).unwrap();
    fs::write(pkg.join("Kamotsu.toml"), "[package]\nname = \"contracts\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n[capabilities]\nio = true\n").unwrap();
    fs::write(
        pkg.join("src/main.mkt"),
        "mod values;\nfn main() uses io { print_str(\"ran\"); }\n",
    )
    .unwrap();
    fs::write(pkg.join("src/values.mkt"), "pub fn value() -> u8 { 7 }\nfn private_value() -> u8 { 8 }\n#[test]\npub fn smoke() { assert true; }\n").unwrap();

    let refused = kamotsu(pkg, &["run"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(
        refused.has_error("O0912") && refused.has_error("K0208"),
        "{}",
        refused.summary()
    );
    assert!(refused.stdout.is_empty());

    let release = kamotsu(pkg, &["build", "--release", "--unreviewed", "--native-proofs"]);
    assert_eq!(release.code, 1, "{}", release.summary());
    assert!(
        release.has_error("O0912") && release.has_error(kamotsu::codes::RELEASE_POLICY),
        "{}",
        release.summary()
    );
    assert!(!pkg.join("target/kamotsu/staging").exists());
    assert!(!pkg.join("Kamotsu.lock").exists());

    let spec = pkg.join("src/values.spec.mkt");
    let contract = "pub fn value() -> u8 ensures result == 7;\n";
    fs::write(&spec, contract).unwrap();
    let refused = kamotsu(pkg, &["check"]);
    assert!(
        refused.has_error("O0913") && refused.has_error("O0914"),
        "{}",
        refused.summary()
    );

    fs::write(
        &spec,
        "pub fn value() -> u8 ensures true;\nexample value() == 7;\nexample value() != 8;\n",
    )
    .unwrap();
    let refused = kamotsu(pkg, &["check"]);
    assert!(refused.has_error("K0201"), "{}", refused.summary());

    fs::write(
        &spec,
        format!("{contract}example value() == 7;\nexample value() != 8;\n"),
    )
    .unwrap();
    fs::write(
        pkg.join("Kotowari.toml"),
        "[specification]\nreview_attestations = 1\n[reproducibility]\nrebuild = true\n",
    )
    .unwrap();
    let accepted = kamotsu(pkg, &["run"]);
    assert_eq!(accepted.code, 0, "{}", accepted.summary());
    assert_eq!(accepted.stdout, b"ran");
    assert!(!pkg.join("Kamotsu.lock").exists());
    assert!(!pkg.join("target/release").exists());
}

#[test]
fn a_public_singleton_outcome_needs_only_a_positive_example() {
    let dir = Dir::new("compiler-singleton");
    let pkg = dir.path();
    fs::create_dir(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Kamotsu.toml"),
        kamotsu::commands::new::manifest("singleton"),
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.mkt"),
        "mod actions;\nfn main() { actions::reset(); }\n",
    )
    .unwrap();
    fs::write(pkg.join("src/actions.mkt"), "pub fn reset() {}\n").unwrap();
    let spec = pkg.join("src/actions.spec.mkt");
    fs::write(&spec, "pub fn reset();\n").unwrap();
    let refused = kamotsu(pkg, &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(
        refused.has_error("O0913") && !refused.has_error("O0914"),
        "{}",
        refused.summary()
    );
    fs::write(&spec, "pub fn reset();\nexample reset();\n").unwrap();
    let accepted = kamotsu(pkg, &["check"]);
    assert_eq!(accepted.code, 0, "{}", accepted.summary());
}

#[test]
fn positive_and_negative_examples_must_use_legal_inputs() {
    let dir = Dir::new("compiler-example-inputs");
    let pkg = dir.path();
    fs::create_dir(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Kamotsu.toml"),
        kamotsu::commands::new::manifest("example-inputs"),
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.mkt"),
        "mod values;\nfn main() uses io { print_str(\"ran\"); }\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/values.mkt"),
        "pub fn value(x: u8) -> u8 { x }\n",
    )
    .unwrap();
    let spec = pkg.join("src/values.spec.mkt");

    for (requires, positive, negative, open) in [
        ("false", 1, 1, &["@example1", "@example2"][..]),
        ("x > 0", 0, 1, &["@example1"][..]),
        ("x > 0", 1, 0, &["@example2"][..]),
    ] {
        fs::write(
            &spec,
            format!(
                "pub fn value(x: u8) -> u8 requires {requires} ensures result == x;\n\
                 example value({positive}) == {positive};\n\
                 example value({negative}) != 2;\n"
            ),
        )
        .unwrap();
        let refused = kamotsu(pkg, &["run"]);
        assert_eq!(refused.code, 1, "{}", refused.summary());
        assert!(refused.has_error("K0208"), "{}", refused.summary());
        assert!(refused.stdout.is_empty());
        let messages = refused.messages_of("K0201");
        assert_eq!(messages.len(), open.len(), "{}", refused.summary());
        for &example in open {
            assert!(
                messages.iter().any(|message| {
                    message.contains(example) && message.contains("requires clause 1 holds")
                }),
                "{}",
                refused.summary()
            );
        }
    }

    fs::write(
        &spec,
        "pub fn value(x: u8) -> u8 requires x > 0 ensures result == x;\n\
         example value(1) == 1;\n\
         example value(1) != 2;\n",
    )
    .unwrap();
    let accepted = kamotsu(pkg, &["run"]);
    assert_eq!(accepted.code, 0, "{}", accepted.summary());
    assert_eq!(accepted.stdout, b"ran");
}

#[test]
fn program_and_test_entries_cannot_assume_a_precondition() {
    let dir = Dir::new("compiler-entry-preconditions");
    let pkg = dir.path();
    fs::create_dir(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Kamotsu.toml"),
        kamotsu::commands::new::manifest("entry"),
    )
    .unwrap();
    let source = pkg.join("src/main.mkt");
    let spec = pkg.join("src/main.spec.mkt");
    for (body, declaration, diagnostic) in [
        ("fn main() requires false { assert false; }", "", "E0770"),
        (
            "fn main() { assert false; }",
            "fn main() requires false;",
            "E0770",
        ),
        (
            "fn main() {}\n#[test]\nfn smoke() requires false { assert false; }",
            "",
            "E0771",
        ),
        ("fn main() -> int { 0 }", "", "E0401"),
        ("fn main() {}\n#[test]\nfn smoke() -> u8 { 0 }", "", "E0771"),
    ] {
        fs::write(&source, body).unwrap();
        fs::write(&spec, declaration).unwrap();
        let refused = kamotsu(pkg, &["check"]);
        assert_eq!(refused.code, 1, "{}", refused.summary());
        assert!(refused.has_error(diagnostic), "{}", refused.summary());
    }
}
