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
const WORD: &str =
    "pub fn value() -> u8 { 12 }\n#[test]\nfn sample() { let x = value(); assert x == 12; }\n";

#[test]
fn shared_transitive_source_is_tested_once_and_rebuilt_on_edit() {
    let tmp = Dir::new("source-libraries");
    let leaf = package(tmp.path(), "word", LIB, "word", WORD);
    let mid = "[library]\nmodules = [\"number\"]\n";
    package(
        tmp.path(),
        "middle",
        &format!("{mid}{DEP}"),
        "number",
        "pub fn from_leaf() -> u8 { word::value() }\n",
    );
    let app = package(
        tmp.path(),
        "app",
        &format!("{DEP}middle = {{ path = \"../middle\" }}\n"),
        "main",
        "mod number;\nfn main() -> u8 { number::from_leaf() }\n",
    );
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
    fs::write(leaf.join("src/word.mkt"), WORD.replace("12", "13")).unwrap();
    assert_eq!(kamotsu(&app, &["run"]).code, 13);
    assert_ne!(
        kamotsu(&app, &["check"]).record("check").unwrap()["sources"],
        before
    );
    if common::missing_tools().is_none() {
        let build = kamotsu(&app, &["build"]);
        assert_eq!(build.code, 0, "{}", build.summary());
        assert_eq!(
            std::process::Command::new(app.join("target/debug/app"))
                .status()
                .unwrap()
                .code(),
            Some(13)
        );
        let native = kamotsu(&app, &["test", "--native"]);
        assert_eq!(native.code, 0, "{}", native.summary());
    }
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
fn transitive_policy_is_enforced_before_release() {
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
        let refused = kamotsu(dir, &["build", "--release"]);
        assert!(
            refused.has_error(ofuda::codes::VERIFIED_CODEGEN),
            "{}",
            refused.summary()
        );
        assert!(!dir.join("target/release").exists());
    }
}

#[test]
fn library_replay_pins_transitive_sources_and_regenerates_core_without_native_tools() {
    use kamotsu::{
        commands::Ctx,
        report::Reporter,
        verify::{verify, Outcome3, VerifyOptions},
    };
    use std::os::unix::fs::PermissionsExt;

    require_tools!();
    let tmp = Dir::new("source-release");
    let leaf = package(
        tmp.path(),
        "word",
        LIB,
        "word",
        "pub fn value() -> u8 { 12 }\n",
    );
    fs::write(leaf.join("src/word.spec.mkt"), "pub fn value() -> u8 ensures result == 12;\nexample value() == 12;\nexample value() != 11;\n").unwrap();
    let middle = package(
        tmp.path(),
        "middle",
        &format!("[library]\nmodules = [\"number\"]\n{DEP}"),
        "number",
        "",
    );
    let root = package(
        tmp.path(),
        "outer",
        "[library]\nmodules = [\"outer\"]\n[dependencies]\nmiddle = { path = \"../middle\" }\n",
        "outer",
        "",
    );
    let built = kamotsu(&root, &["build", "--release"]);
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
    let ctx = Ctx {
        root: root.clone(),
        reporter: &reporter,
    };
    let options = VerifyOptions {
        no_native: true,
        jobs: Some(3),
    };
    let replay = |a: &Path| verify(&ctx, &cert, a, None, &options);
    assert!(matches!(replay(&artifact), Outcome3::Accepted { .. }));
    let corrupt = root.join("wrong-core");
    fs::write(&corrupt, &bytes[1..]).unwrap();
    assert_eq!(replay(&corrupt), Outcome3::Refused { step: 7 });

    // An unused transitive policy change still invalidates the source identity and lock.
    fs::write(leaf.join("Kotowari.toml"), "# changed\n").unwrap();
    assert_eq!(replay(&artifact), Outcome3::Refused { step: 4 });
    let stale = kamotsu(&root, &["build", "--release", "--locked"]);
    assert!(
        stale.has_error(ofuda::codes::LOCKED_DEPENDENCY),
        "{}",
        stale.summary()
    );
    fs::remove_file(leaf.join("Kotowari.toml")).unwrap();

    // A binary consumer proves the same closure and produces a native artifact.
    let app = package(
        tmp.path(),
        "app",
        "[dependencies]\nmiddle = { path = \"../middle\" }\n",
        "main",
        "fn main() -> u8 { word::value() }",
    );
    let release = kamotsu(&app, &["build", "--release"]);
    assert_eq!(release.code, 0, "{}", release.summary());
    let check = kamotsu(
        &app,
        &["verify", "target/release/app.ofuda", "target/release/app"],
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
