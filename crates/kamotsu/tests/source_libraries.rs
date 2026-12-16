//! Source ownership, local dependency closure and normal CLI entry points.

mod common;

use common::{kamotsu, Dir};
use std::{
    fs,
    path::{Path, PathBuf},
};

fn package(base: &Path, name: &str, extra: &str, module: &str, source: &str) -> PathBuf {
    let dir = base.join(name);
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("Kamotsu.toml"), format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n{extra}")).unwrap();
    fs::write(dir.join(format!("src/{module}.mkt")), source).unwrap();
    dir
}

const LIB: &str = "[library]\nmodules = [\"word\"]\n";
const DEP: &str = "[dependencies]\nword = { path = \"../word\" }\n";
const WORD: &str = "pub fn value() -> u8 { 12 }\n\
                    #[test]\nfn sample() { let x = value(); assert x == 12; }\n";
const WORD_SPEC: &str = "pub fn value() -> u8 ensures result == 12;\n\
                         example value() == 12;\nexample value() != 11;\n";
const NUMBER_SPEC: &str = "pub fn from_leaf() -> u8 ensures result == 12;\n\
                           example from_leaf() == 12;\nexample from_leaf() != 11;\n";

/// An application over a library and, through a second library, the same library again.
fn shared_leaf(base: &Path) -> (PathBuf, PathBuf, PathBuf) {
    let leaf = package(base, "word", LIB, "word", WORD);
    fs::write(leaf.join("src/word.spec.mkt"), WORD_SPEC).unwrap();
    let mid = "[library]\nmodules = [\"number\"]\n";
    let middle = package(
        base,
        "middle",
        &format!("{mid}{DEP}"),
        "number",
        "pub fn from_leaf() -> u8 { word::value() }\n",
    );
    fs::write(middle.join("src/number.spec.mkt"), NUMBER_SPEC).unwrap();
    let app = package(
        base,
        "app",
        &format!("{DEP}middle = {{ path = \"../middle\" }}\n"),
        "main",
        "mod number;\nfn main() -> u8 { number::from_leaf() }\n",
    );
    (leaf, middle, app)
}

/// Replace 12 by 13 in the leaf and in the contract that names it.
fn edit_shared_leaf(leaf: &Path, middle: &Path) {
    fs::write(leaf.join("src/word.mkt"), WORD.replace("12", "13")).unwrap();
    fs::write(leaf.join("src/word.spec.mkt"), WORD_SPEC.replace("12", "13")).unwrap();
    fs::write(middle.join("src/number.spec.mkt"), NUMBER_SPEC.replace("12", "13")).unwrap();
}

/// The tests that build an executable are reported as ignored or as failed on a host
/// without the native tools, and never as passed.
#[test]
fn native_qualifications_never_pass_without_the_native_tools() {
    common::assert_native_qualifications(&[
        "an_edited_transitive_source_is_rebuilt_and_tested_natively",
        "a_binary_consumer_proves_the_library_closure_and_produces_a_native_artifact",
    ]);
}

#[test]
fn shared_transitive_source_is_tested_once_and_rebuilt_on_edit() {
    let tmp = Dir::new("source-libraries");
    let (leaf, middle, app) = shared_leaf(tmp.path());
    for dir in [&leaf, &app] {
        let tests = kamotsu(dir, &["test"]);
        assert_eq!(tests.code, 0, "{}", tests.summary());
        assert_eq!(
            tests
                .messages
                .iter()
                .filter(|m| m["kind"] == "test" && m["name"] == "word::sample")
                .count(),
            1
        );
    }
    assert_eq!(kamotsu(&app, &["run"]).code, 12);
    assert!(kamotsu(&leaf, &["run"]).has_error("K0003"));
    assert_eq!(kamotsu(&leaf, &["build"]).code, 0);
    let before = kamotsu(&app, &["check"]).record("check").unwrap()["sources"].clone();
    edit_shared_leaf(&leaf, &middle);
    assert_eq!(kamotsu(&app, &["run"]).code, 13);
    assert_ne!(
        kamotsu(&app, &["check"]).record("check").unwrap()["sources"],
        before
    );

    // A linked dependency's invalid contract blocks the consumer before it runs.
    common::edit(&leaf.join("src/word.mkt"), "{ 13 }", "{ 14 }");
    let refused = kamotsu(&app, &["run"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(refused.messages_of("K0201").iter().any(|m| m.contains("word::value") && m.contains("postcondition")), "{}", refused.summary());
    assert!(refused.record("run").is_none());
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn an_edited_transitive_source_is_rebuilt_and_tested_natively() {
    common::require_native_tools();
    let tmp = Dir::new("source-libraries-native");
    let (leaf, middle, app) = shared_leaf(tmp.path());
    let build = kamotsu(&app, &["build"]);
    assert_eq!(build.code, 0, "{}", build.summary());
    let run = || std::process::Command::new(app.join("target/debug/app")).status().unwrap().code();
    assert_eq!(run(), Some(12));
    edit_shared_leaf(&leaf, &middle);
    let build = kamotsu(&app, &["build"]);
    assert_eq!(build.code, 0, "{}", build.summary());
    assert_eq!(run(), Some(13));
    let native = kamotsu(&app, &["test", "--native"]);
    assert_eq!(native.code, 0, "{}", native.summary());
}

#[test]
fn undeclared_authority_ambiguous_ownership_and_cycles_fail() {
    let tmp = Dir::new("source-libraries-reject");
    let leaf = package(tmp.path(), "word", LIB, "word", WORD);
    let app = package(
        tmp.path(),
        "app",
        &format!("{DEP}[capabilities]\nio = true\n"),
        "main",
        "fn main() {}\n",
    );
    fs::write(
        leaf.join("src/word.mkt"),
        "pub fn log() uses io { println(); }\n",
    )
    .unwrap();
    assert!(kamotsu(&app, &["check"]).has_error("E0701"));
    fs::write(leaf.join("src/word.mkt"), WORD).unwrap();
    fs::write(app.join("src/word.spec.mkt"), "pub fn value() -> u8;\n").unwrap();
    assert!(kamotsu(&app, &["check"]).messages_of("K0003")[0].contains("shadows"));
    fs::remove_file(app.join("src/word.spec.mkt")).unwrap();
    let manifest = leaf.join("Kamotsu.toml");
    let text = fs::read_to_string(&manifest).unwrap();
    fs::write(&manifest, format!("{text}{DEP}")).unwrap();
    assert!(kamotsu(&app, &["check"]).messages_of("K0003")[0].contains("cycle"));
    fs::write(
        &manifest,
        text.replace("name = \"word\"", "name = \"other\""),
    )
    .unwrap();
    assert!(kamotsu(&app, &["check"]).messages_of("K0003")[0].contains("with that name"));
}

#[test]
fn transitive_assurance_policy_is_enforced_during_compilation_and_release() {
    let tmp = Dir::new("source-policy");
    let leaf = package(
        tmp.path(),
        "word",
        &format!("{LIB}[verification]\nverified_codegen = true\n"),
        "word",
        WORD,
    );
    let mid = package(
        tmp.path(),
        "middle",
        &format!("[library]\nmodules = [\"number\"]\n{DEP}"),
        "number",
        "",
    );
    let app = package(
        tmp.path(),
        "app",
        "[dependencies]\nmiddle = { path = \"../middle\" }\n",
        "main",
        "fn main() {}",
    );
    for dir in [&leaf, &mid, &app] {
        for command in [&["check"][..], &["build"], &["build", "--release", "--unreviewed"]] {
            let refused = kamotsu(dir, command);
            assert!(refused.has_error(ofuda::codes::VERIFIED_CODEGEN), "{command:?}: {}", refused.summary());
        }
        assert!(!dir.join("target/release").exists());
    }
}

#[test]
fn downstream_examples_cannot_satisfy_dependency_compilation_policy() {
    let tmp = Dir::new("source-compiler-policy");
    let leaf = package(tmp.path(), "word", LIB, "word", "pub fn value(x: u8) -> u8 { x }\n");
    let contract = "pub fn value(x: u8) -> u8 ensures result == x;\n\
                    example value(1) == 1;\nexample value(1) != 2;\n";
    let spec = leaf.join("src/word.spec.mkt");
    fs::write(&spec, contract).unwrap();
    fs::write(leaf.join("Kotowari.toml"), "[specification]\npositive_examples = 2\n").unwrap();
    let middle = "[library]\nmodules = [\"number\"]\n";
    package(tmp.path(), "middle", &format!("{middle}{DEP}"), "number", "");
    let app = package(tmp.path(), "app", "[dependencies]\nmiddle = { path = \"../middle\" }\n", "main", "fn main() {}\n");
    fs::write(app.join("src/main.spec.mkt"), "example word::value(2) == 2;\n").unwrap();

    let refused = common::kamotsu_without_lean(&app, &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(refused.messages_of("O0913").iter().any(|message| message.contains("dependency `word`") && message.contains("word::value")), "{}", refused.summary());

    fs::write(&spec, format!("{contract}example value(3) == 3;\n")).unwrap();
    let accepted = common::kamotsu_without_lean(&app, &["check"]);
    assert_eq!(accepted.code, 0, "{}", accepted.summary());
}

/// A library with a contract and a second library that depends on it.
fn contract_leaf_and_middle(base: &Path) -> (PathBuf, PathBuf) {
    let leaf = package(
        base,
        "word",
        LIB,
        "word",
        "pub fn value() -> u8 { 12 }\n",
    );
    fs::write(leaf.join("src/word.spec.mkt"), "pub fn value() -> u8 ensures result == 12;\nexample value() == 12;\nexample value() != 11;\n").unwrap();
    let middle = package(
        base,
        "middle",
        &format!("[library]\nmodules = [\"number\"]\n{DEP}"),
        "number",
        "",
    );
    (leaf, middle)
}

#[test]
fn library_replay_pins_transitive_sources_and_regenerates_core_without_native_tools() {
    use kamotsu::{
        commands::Ctx,
        report::Reporter,
        verify::{verify, Outcome3, VerifyOptions},
    };
    use std::os::unix::fs::PermissionsExt;

    let tmp = Dir::new("source-release");
    let (leaf, middle) = contract_leaf_and_middle(tmp.path());
    let root = package(
        tmp.path(),
        "outer",
        "[library]\nmodules = [\"outer\"]\n[dependencies]\nmiddle = { path = \"../middle\" }\n",
        "outer",
        "",
    );
    let built = kamotsu(&root, &["build", "--release", "--unreviewed"]);
    assert_eq!(built.code, 0, "{}", built.summary());
    let lock = fs::read_to_string(root.join("Kamotsu.lock")).unwrap();
    assert!(lock.contains("[dependencies]\nmiddle = ") && lock.contains("\nword = "));
    let dir = root.join("target/release");
    let cert = dir.join("outer.ofuda");
    let artifact = dir.join("outer");
    let o = ofuda::read_ofuda(&fs::read(&cert).unwrap()).unwrap();
    assert_eq!(o.package.kind, ofuda::ofuda::PackageKind::Lib);
    assert!(o.entry_points.is_empty() && o.codegen.native.is_none() && o.codegen.reproducible);
    assert!(o
        .obligations
        .iter()
        .any(|ob| ob.id.as_str().starts_with("word::value#")));
    assert!(o
        .sources
        .files
        .iter()
        .any(|f| f.path == "dependencies/word/Kamotsu.toml"));
    assert_eq!(
        fs::metadata(&artifact).unwrap().permissions().mode() & 0o111,
        0
    );
    let bytes = fs::read(&artifact).unwrap();
    assert_eq!(
        makoto_base::digest(makoto_base::DigestKind::Core, &bytes),
        o.core
    );
    let reporter = Reporter::silent();
    let mut ctx = Ctx::new(root.clone(), &reporter);
    let options = VerifyOptions {
        no_native: true,
        jobs: Some(3),
    };
    // A local rehearsal needs explicit consent at verification as well as at build.
    assert_eq!(verify(&ctx, &cert, &artifact, None, &options), Outcome3::Refused { step: 6 });
    ctx.request.unreviewed = true;
    let replay = |a: &Path| verify(&ctx, &cert, a, None, &options);
    assert!(matches!(replay(&artifact), Outcome3::Accepted { .. }));
    let corrupt = root.join("wrong-core");
    fs::write(&corrupt, &bytes[1..]).unwrap();
    assert_eq!(replay(&corrupt), Outcome3::Refused { step: 7 });

    // An unused transitive policy change still invalidates the source identity and lock.
    fs::write(leaf.join("Kotowari.toml"), "# changed\n").unwrap();
    assert_eq!(replay(&artifact), Outcome3::Refused { step: 4 });
    let stale = kamotsu(&root, &["build", "--release", "--unreviewed", "--locked"]);
    assert!(
        stale.has_error(ofuda::codes::LOCKED_DEPENDENCY),
        "{}",
        stale.summary()
    );
    fs::remove_file(leaf.join("Kotowari.toml")).unwrap();
    assert!(!middle.join("Kamotsu.lock").exists());
}

/// A binary consumer proves the same closure and produces a native artifact.
#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn a_binary_consumer_proves_the_library_closure_and_produces_a_native_artifact() {
    common::require_native_tools();
    let tmp = Dir::new("source-release-consumer");
    let (_leaf, middle) = contract_leaf_and_middle(tmp.path());
    let app = package(
        tmp.path(),
        "app",
        "[dependencies]\nmiddle = { path = \"../middle\" }\n",
        "main",
        "fn main() -> u8 { word::value() }",
    );
    let release = kamotsu(&app, &["build", "--release", "--unreviewed"]);
    assert_eq!(release.code, 0, "{}", release.summary());
    let check = kamotsu(
        &app,
        &["verify", "--unreviewed", "target/release/app.ofuda", "target/release/app"],
    );
    assert_eq!(check.code, 0, "{}", check.summary());
    assert_eq!(
        std::process::Command::new(app.join("target/release/app"))
            .status()
            .unwrap()
            .code(),
        Some(12)
    );
    assert!(!middle.join("Kamotsu.lock").exists());
}
