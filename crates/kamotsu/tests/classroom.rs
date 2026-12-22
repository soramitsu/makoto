//! CLI diagnostics should teach without changing which programs pass.
mod common;
use common::{edit, kamotsu, Dir, Run};
use std::{fs, process::Command};

fn lesson(src: &str) -> Dir {
    let dir = Dir::new("classroom");
    fs::create_dir(dir.path().join("src")).unwrap();
    fs::write(
        dir.path().join("Kamotsu.toml"),
        "[package]\nname='lesson'\nversion='0.1.0'\nedition='2027'\n\
         [toolchain]\nmakoto='0.2.0'\nproof_profile='makoto-linear/4'\n\
         [library]\nmodules=['cats']\n",
    )
    .unwrap();
    fs::write(dir.path().join("src/cats.mkt"), src).unwrap();
    dir
}

fn notes(run: &Run) -> String {
    let lines = std::str::from_utf8(&run.stdout).unwrap().lines();
    assert_eq!(
        lines.count(),
        run.messages.len(),
        "unexpected non-JSON output"
    );
    run.messages_of("K0201").join("\n")
}

#[test]
fn classroom_keeps_the_diagnostic_and_adds_a_lesson_in_both_formats() {
    let dir = lesson("fn paws() -> u8 { true }\n");
    let p = dir.path();
    let plain = kamotsu(p, &["check"]);
    let guided = kamotsu(p, &["--classroom", "check"]);
    assert!(plain.has_error("E0500"), "{}", plain.summary());
    assert_eq!(plain.code, guided.code);
    assert_eq!(plain.errors(), guided.errors());
    let original = plain.record("diagnostic").unwrap();
    let explained = guided.record("diagnostic").unwrap();
    for field in [
        "code", "severity", "location", "labels", "message", "schema",
    ] {
        assert_eq!(original[field], explained[field]);
    }
    assert!(!original["notes"].to_string().contains("let paws: u8"));
    assert!(explained["notes"].to_string().contains("let paws: u8"));
    let human = Command::new(env!("CARGO_BIN_EXE_kamotsu"))
        .current_dir(p)
        .args(["check", "--classroom"])
        .output()
        .unwrap();
    let text = std::str::from_utf8(&human.stderr).unwrap();
    assert_eq!(human.status.code(), Some(plain.code));
    assert!(
        text.contains("src/cats.mkt:1:") && text.contains("E0500") && text.contains("let paws: u8"),
        "{text}"
    );
}

#[test]
fn index_lesson_uses_the_obligation_class_and_does_not_recommend_switching_profiles() {
    let dir = lesson("fn snack(bowl: &[u8]) -> u8 { bowl[0] }\n");
    let run = kamotsu(dir.path(), &["check", "--classroom"]);
    let hints = notes(&run);
    assert!(hints.contains("[ A ][ B ][ C ]"), "{}", run.summary());
    assert!(!hints.contains("makoto-linear/5"));
}

const TEST: &str = r#"
fn sample() -> u8 { 7 }
#[test]
fn count() {
    let x = sample();
    assert x > 0;
    assert x == 7;
}
"#;

#[test]
fn closed_test_hint_is_automatic_once_and_never_changes_the_profile() {
    let dir = lesson(TEST);
    let p = dir.path();
    let run = kamotsu(p, &["test"]);
    let hints = notes(&run);
    assert_eq!(run.messages_of("K0201").len(), 2, "{}", run.summary());
    assert_eq!(
        hints.matches("This assertion is in a closed test").count(),
        1
    );
    assert!(hints.contains("makoto-linear/5") && hints.contains("Kamotsu.toml"));
    assert!(!hints.contains("Pip"));
    let guided = kamotsu(p, &["test", "--classroom"]);
    assert_eq!(notes(&guided).matches("Pip needs a reason").count(), 1);
    assert_eq!(guided.code, run.code);
    assert_eq!(guided.errors(), run.errors());
    assert!(!p.join("Kamotsu.lock").exists());
    edit(
        &p.join("Kamotsu.toml"),
        "makoto-linear/4",
        "makoto-linear/5",
    );
    let exact = kamotsu(p, &["test", "--classroom"]);
    assert_eq!(exact.code, 0, "{}", exact.summary());
    edit(&p.join("src/cats.mkt"), "x == 7", "x == 9");
    let wrong = kamotsu(p, &["test", "--classroom"]);
    assert!(wrong.has_error("K0201"), "{}", wrong.summary());
    assert!(!notes(&wrong).contains("To opt in"));
}

#[test]
fn locked_modular_profile_is_explained_even_when_the_manifest_has_changed() {
    let dir = lesson(TEST);
    let p = dir.path();
    let first = kamotsu(p, &["prove"]);
    assert!(
        notes(&first).contains("makoto-linear/5"),
        "{}",
        first.summary()
    );
    let lock = fs::read(p.join("Kamotsu.lock")).unwrap();
    edit(
        &p.join("Kamotsu.toml"),
        "makoto-linear/4",
        "makoto-linear/5",
    );
    let checked = kamotsu(p, &["check"]);
    assert!(
        notes(&checked).contains("Kamotsu.lock still selects"),
        "{}",
        checked.summary()
    );
    assert_eq!(fs::read(p.join("Kamotsu.lock")).unwrap(), lock);
}

#[test]
fn helper_assertions_do_not_inherit_test_eligibility() {
    let dir = lesson(
        "fn check_count(x: u8) { assert x == 7; }\n#[test]\nfn visit() { check_count(7); }\n",
    );
    let run = kamotsu(dir.path(), &["check", "--classroom"]);
    assert!(run.has_error("K0201"), "{}", run.summary());
    assert!(!notes(&run).contains("makoto-linear/5"));
}

#[test]
fn constant_recipes_obey_limits_and_get_source_hints() {
    let too_many_steps = r#"
        const fn count() { for i in 0usize..1000001usize {} }
        const ANSWER: () = count();
    "#;
    let dir = lesson(too_many_steps);
    let run = kamotsu(dir.path(), &["check", "--classroom"]);
    assert!(run.has_error("E0471"), "{}", run.summary());
    let detail = run.record("diagnostic").unwrap();
    assert!(detail["message"].to_string().contains("step limit"));
    assert!(detail["notes"].to_string().contains("Pip"));
    assert!(!detail["notes"].to_string().contains("makoto-linear/5"));

    let mut chain = String::new();
    for i in 0..32 {
        chain.push_str(&format!("const fn paw{i}() -> u8 {{ paw{}() }}\n", i + 1));
    }
    chain.push_str("const fn paw32() -> u8 { 1 }\n");
    let dir = lesson(&chain);
    let run = kamotsu(dir.path(), &["check"]);
    assert!(run.has_error("E0402"), "{}", run.summary());
    assert!(run
        .messages_of("E0402")
        .join("")
        .contains("too deeply nested"));
}
