mod common;

use common::Dir;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

const DEFAULT_REPORT: &str = "target/coverage/lcov.info";

fn write_package(path: &Path, name: &str, settings: &str, files: &[(&str, &str)]) {
    fs::create_dir_all(path.join("src")).unwrap();
    let manifest = format!(
        "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\
         [toolchain]\nmakoto = \"0.1.0\"\n[capabilities]\nio = true\n{settings}"
    );
    fs::write(path.join("Kamotsu.toml"), manifest).unwrap();
    for (file, text) in files {
        fs::write(path.join("src").join(file), text).unwrap();
    }
}

fn package(root: &Path, files: &[(&str, &str)]) {
    write_package(&root.join("pkg"), "probe", "", files);
}

// The CLI runs outside the package so package-relative and shell-relative paths differ.
fn cli(root: &Path, args: &[&str], expected_exit: i32) -> Output {
    let output = Command::new(env!("CARGO_BIN_EXE_kamotsu"))
        .current_dir(root)
        .env("KAMOTSU_EVIDENCE_CACHE", "off")
        .env("ELAN_HOME", root.join("absent-elan"))
        .args(["--package", "pkg"])
        .args(args)
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(expected_exit),
        "{args:?}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

fn line_counts(report: &str, filename: &str) -> BTreeMap<u32, u32> {
    let section = report
        .split("end_of_record")
        .find(|part| {
            part.lines().any(|line| {
                line.strip_prefix("SF:").is_some_and(|source| {
                    Path::new(source).ends_with(Path::new("src").join(filename))
                })
            })
        })
        .unwrap_or_else(|| panic!("missing {filename} in report:\n{report}"));
    let mut lines = BTreeMap::new();
    for row in section.lines().filter_map(|l| l.strip_prefix("DA:")) {
        let (line, hits) = row.split_once(',').unwrap();
        let hits: u32 = hits.parse().unwrap();
        assert!(hits <= 1, "non-binary hits in {row}");
        assert!(
            lines.insert(line.parse().unwrap(), hits).is_none(),
            "repeated {row}"
        );
    }
    assert!(section
        .lines()
        .any(|row| row == format!("LF:{}", lines.len())));
    assert!(section
        .lines()
        .any(|row| row == format!("LH:{}", lines.values().sum::<u32>())));
    lines
}

#[test]
fn tests_and_spec_examples_contribute_to_one_deterministic_report() {
    let dir = Dir::new("combined-test-coverage");
    let root = dir.path();
    package(
        root,
        &[
            (
                "main.mkt",
                "mod calc;
fn main() {
    let dormant = 99u8;
}
#[test]
fn takes_left() {
    let first = pick(true);
    let again = pick(true);
}
fn pick(left: bool) -> u8 {
    if left {
        return 10;
    }
    return 20;
}
",
            ),
            (
                "calc.mkt",
                "pub fn sample() -> u8 {
    return 42;
}
",
            ),
            (
                "calc.spec.mkt",
                "pub fn sample() -> u8
    ensures result == 42;
example sample() == 42;
example sample() != 43;
",
            ),
        ],
    );

    let default = root.join("pkg").join(DEFAULT_REPORT);
    cli(root, &["test"], 0);
    assert!(!default.exists());

    cli(root, &["test", "--coverage-report", "suite.info"], 0);
    let report = fs::read_to_string(root.join("suite.info")).unwrap();
    assert!(!default.exists());
    assert!(!report.contains("calc.spec.mkt"), "{report}");
    let main = line_counts(&report, "main.mkt");
    assert_eq!((main[&3], main[&7], main[&8]), (0, 1, 1));
    let calc = line_counts(&report, "calc.mkt");
    // pick(true) runs twice, pick(false) never runs, and only the example calls sample().
    assert_eq!((main[&12], main[&14], calc[&2]), (1, 0, 1));

    cli(root, &["test", "--coverage"], 0);
    assert_eq!(fs::read_to_string(default).unwrap(), report);
}

#[test]
fn an_empty_suite_has_no_hits_and_invalid_source_produces_no_report() {
    let dir = Dir::new("empty-test-coverage");
    let root = dir.path();
    package(
        root,
        &[(
            "main.mkt",
            "fn main() {
    let idle = 1u8;
}
",
        )],
    );
    cli(root, &["test", "--coverage"], 0);
    let report = fs::read_to_string(root.join("pkg").join(DEFAULT_REPORT)).unwrap();
    let main = line_counts(&report, "main.mkt");
    assert_eq!(main[&2], 0);
    assert!(main.values().all(|hits| *hits == 0));

    fs::write(root.join("ordinary-file"), b"preserve me").unwrap();
    let refused = cli(root, &["test", "--coverage-report", "ordinary-file/report.info"], 1);
    assert!(String::from_utf8_lossy(&refused.stderr).contains("K0002"));
    assert_eq!(fs::read(root.join("ordinary-file")).unwrap(), b"preserve me");

    fs::write(
        root.join("pkg/src/main.mkt"),
        "fn main() { let broken = ; }",
    )
    .unwrap();
    cli(root, &["test", "--coverage-report", "invalid.info"], 1);
    assert!(!root.join("invalid.info").exists());
    cli(root, &["test", "--coverage-report"], 2);
}

#[test]
fn a_runtime_failure_keeps_its_exit_status_and_writes_partial_coverage() {
    let dir = Dir::new("failed-test-coverage");
    let root = dir.path();
    // Legal to compile, but larger than the reference interpreter's workspace allowance.
    package(
        root,
        &[(
            "main.mkt",
            "fn main() {}
fn consume(bytes: &mut [u8]) {
    let size = bytes.len();
}
#[test]
fn oversized() uses io {
    consume(&mut scratch_bytes(3000000));
    let after = 1u8;
}
",
        )],
    );
    let output = cli(root, &["test", "--coverage"], 1);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("K0503"), "{stderr}");
    let report = fs::read_to_string(root.join("pkg").join(DEFAULT_REPORT)).unwrap();
    let main = line_counts(&report, "main.mkt");
    assert_eq!((main[&3], main[&7], main[&8]), (0, 1, 0));
}

#[test]
fn a_library_report_excludes_linked_code_and_uses_caller_relative_source_names() {
    let dir = Dir::new("library-test-coverage");
    let root = dir.path();
    let pkg = root.join("pkg");
    write_package(
        &root.join("dep"), "dep", "[library]\nmodules = [\"external\"]\n",
        &[
            ("external.mkt", "pub fn value() -> u8 { return 7; }\n"),
            ("external.spec.mkt", "pub fn value() -> u8 ensures result == 7;\nexample value() == 7;\nexample value() != 8;\n"),
        ],
    );
    write_package(
        &pkg,
        "probe",
        "[library]\nmodules = [\"owned\"]\n[dependencies]\ndep = { path = \"../dep\" }\n",
        &[(
            "owned.mkt",
            "#[test]\nfn calls_dependency() {\n    let observed = external::value();\n}\n",
        )],
    );
    cli(root, &["test", "--coverage"], 0);
    let report = fs::read_to_string(pkg.join(DEFAULT_REPORT)).unwrap();
    let sources: Vec<_> = report
        .lines()
        .filter_map(|row| row.strip_prefix("SF:"))
        .collect();
    assert_eq!(sources, ["pkg/src/owned.mkt"]);
    assert_eq!(line_counts(&report, "owned.mkt")[&3], 1);

    // The linked package still has executable code. The root now owns only a type.
    fs::write(pkg.join("src/owned.mkt"), "type Count = u8;\n").unwrap();
    let output = cli(root, &["--message-format", "json", "test", "--coverage"], 0);
    let summary = serde_json::Deserializer::from_slice(&output.stdout)
        .into_iter::<serde_json::Value>()
        .map(Result::unwrap)
        .find(|row| row["kind"] == "coverage")
        .expect("missing coverage summary");
    assert_eq!(summary["covered"], 0);
    assert_eq!(summary["total"], 0);
    assert!(fs::read(pkg.join(DEFAULT_REPORT)).unwrap().is_empty());
}
