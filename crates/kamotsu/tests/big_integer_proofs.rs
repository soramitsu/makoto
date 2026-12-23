//! A library whose contracts need `makoto-linear/4-big-integers/1` (A3 §5): release,
//! independent verification and a clean locked rebuild without Lean, and one open
//! obligation for each changed literal, sign or operation.
mod common;
mod services_common;

use common::*;
use num_bigint::BigInt;
use services_common::goals;
use std::{fs, path::Path};

const IDENTITY: &str = "makoto-linear/4-big-integers/1";
const MANIFEST: &str = r#"[package]
name = "objective"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[library]
modules = ["objective"]
"#;

/// Two literals past 4096 bits: a shift and a coefficient.
fn literals() -> (BigInt, BigInt) {
    let one = BigInt::from(1);
    ((&one << 4096) + 17, (one << 4100) - 189)
}

fn write_library(root: &Path) {
    let (c, a) = literals();
    let spec = format!(
        r#"/// The squared distance from the shift, plus 7.
pub fn quadratic(x: BigInt) -> BigInt
    ensures result >= 7
    ensures x == {c} ==> result == 7;
example quadratic({c}) admits 7;
example quadratic({}) forbids 6;

pub fn affine(x: BigInt) -> BigInt
    requires x >= 5
    ensures result >= {};
example affine(5) admits {};
example affine(5) forbids {};

/// Division truncates toward zero.
pub fn split(x: BigInt) -> (BigInt, BigInt)
    ensures result.0 * {c} + result.1 == x
    ensures x <= 0 ==> result.1 <= 0 && result.1 > -{c};
example split(-{}) admits (-1, -1);
example split(5) forbids (1, 5);

/// The digit of x at a place, below the next place.
pub fn digit(x: BigUint, place: BigUint) -> BigUint
    requires place > 0 && x < place * 10
    ensures result < 10;
example digit({}, {c}) admits 9;
example digit(5, 1) forbids 10;
"#,
        &c + 1,
        5 * &a + 3,
        5 * &a + 3,
        5 * &a + 2,
        &c + 1,
        &c * 9 + 1,
    );
    let body = format!(
        r#"pub fn quadratic(x: BigInt) -> BigInt {{
    (x - {c}) * (x - {c}) + 7
}}

pub fn affine(x: BigInt) -> BigInt {{
    {a} * x + 3
}}

pub fn split(x: BigInt) -> (BigInt, BigInt) {{
    (x / {c}, x % {c})
}}

pub fn digit(x: BigUint, place: BigUint) -> BigUint {{
    x / place
}}
"#
    );
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("Kamotsu.toml"), MANIFEST).unwrap();
    fs::write(root.join("src/objective.spec.mkt"), spec).unwrap();
    fs::write(root.join("src/objective.mkt"), body).unwrap();
}

#[test]
fn big_integer_contracts_release_verify_and_rebuild_without_lean() {
    let source = Dir::new("big-integers");
    let pkg = source.path();
    write_library(pkg);
    let build = kamotsu_without_lean(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(build.code, 0, "{}", build.summary());
    let release = release_directory(pkg);
    let find = |keep: &dyn Fn(&str) -> bool| {
        let mut found = fs::read_dir(&release)
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.is_file() && keep(p.file_name().unwrap().to_str().unwrap()));
        let path = found.next().unwrap();
        assert!(found.next().is_none());
        path
    };
    let ofuda = find(&|name| name.ends_with(".ofuda"));
    let library = find(&|name| name == "objective");
    let paths = [ofuda.to_str().unwrap(), library.to_str().unwrap()];
    let verify = kamotsu_without_lean(pkg, &["verify", "--unreviewed", paths[0], paths[1]]);
    assert_eq!(verify.code, 0, "{}", verify.summary());

    // Rebuild from sources and the lock alone. No previous release or evidence cache.
    let clean = Dir::new("big-integers-locked");
    copy_package(pkg, clean.path());
    let run = kamotsu_without_lean(
        clean.path(),
        &["build", "--locked", "--release", "--unreviewed"],
    );
    assert_eq!(run.code, 0, "{}", run.summary());
    let rebuilt = release_directory(clean.path());
    let same = |path: &Path| {
        let relative = path.strip_prefix(&release).unwrap();
        assert_eq!(
            fs::read(rebuilt.join(relative)).unwrap(),
            fs::read(path).unwrap(),
            "{path:?}"
        );
    };
    same(&ofuda);
    same(&library);
    assert_eq!(
        fs::read(pkg.join("Kamotsu.lock")).unwrap(),
        fs::read(clean.path().join("Kamotsu.lock")).unwrap()
    );
    let cert: serde_json::Value = serde_json::from_slice(&fs::read(&ofuda).unwrap()).unwrap();
    assert_eq!(cert["assumptions"], serde_json::json!([]));
    let mut identified = 0;
    for goal in cert["obligations"].as_array().unwrap() {
        assert_eq!(
            (&goal["status"], &goal["axioms"]),
            (&"proved".into(), &serde_json::json!([]))
        );
        let key = goal["evidence"]
            .as_str()
            .unwrap()
            .parse::<makoto_base::Digest>()
            .unwrap();
        let path = ofuda.with_extension("evidence").join(key.to_hex());
        same(&path);
        let evidence: serde_json::Value =
            serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        identified += usize::from(evidence["profile"] == IDENTITY);
    }
    assert!(identified >= 4, "{identified}");
}

#[test]
fn each_changed_literal_sign_or_operation_opens_its_own_contract() {
    let (c, a) = literals();
    let (low, off) = (5 * &a + 3, &c - 1);
    for (file, item, from, to, open) in [
        (
            "spec.mkt",
            "quadratic",
            "ensures result >= 7".into(),
            "ensures result >= 8".into(),
            1,
        ),
        (
            "spec.mkt",
            "quadratic",
            format!("x == {c}"),
            format!("x == {off}"),
            1,
        ),
        (
            "spec.mkt",
            "affine",
            format!("ensures result >= {low}"),
            format!("ensures result >= {}", &low + 1),
            1,
        ),
        (
            "spec.mkt",
            "affine",
            "requires x >= 5".into(),
            "requires x >= 4".into(),
            1,
        ),
        (
            "spec.mkt",
            "split",
            "result.1 <= 0 &&".into(),
            "result.1 >= 0 &&".into(),
            1,
        ),
        (
            "spec.mkt",
            "split",
            format!("result.1 > -{c}"),
            format!("result.1 > -{off}"),
            1,
        ),
        (
            "spec.mkt",
            "digit",
            "x < place * 10".into(),
            "x <= place * 10".into(),
            1,
        ),
        ("mkt", "digit", "x / place".into(), "x % place".into(), 1),
    ] {
        let d = Dir::new("big-integers-false");
        write_library(d.path());
        edit(
            &d.path().join("src").join(format!("objective.{file}")),
            &from,
            &to,
        );
        let item = format!("objective::{item}");
        let run = kamotsu_without_lean(d.path(), &["prove", "--native-proofs", "--item", &item]);
        let label = &to[..to.len().min(60)];
        assert_eq!(run.code, 1, "{label}: {}", run.summary());
        let all = goals(&run);
        let failed: Vec<_> = all.iter().filter(|g| g.status != "proved").collect();
        assert_eq!(failed.len(), open, "{label}: {all:?}");
        assert!(
            failed
                .iter()
                .all(|g| g.status == "open" && g.class == "postcondition"),
            "{label}: {failed:?}"
        );
    }
}
