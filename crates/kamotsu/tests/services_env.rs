//! Native counterpart to the S2-18b source and interpreter checks.
mod common;
mod services_common;

use common::{assert_qualifications, edit, require, NATIVE_RELEASE_TOOLS};
use services_common::{fixture_copy, k, released_and_verified, write_policy};
use std::fs;
use std::process::Command;

const PACKAGE: &str = "s2_18b_env_snapshot";

#[test]
fn importing_env_does_not_grant_environment_access() {
    let dir = fixture_copy(PACKAGE);
    edit(&dir.path().join("Kamotsu.toml"), "env = true", "env = false");
    let denied = k(dir.path(), &["check"]);
    assert_eq!(denied.code, 1, "{}", denied.summary());
    assert!(denied.has_error("E0701"), "{}", denied.summary());
}

#[test]
#[ignore = "requires the host native release tools"]
fn environment_release_verifies_and_reads_only_the_child_environment() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let dir = fixture_copy(PACKAGE);
    let pkg = dir.path();
    edit(&pkg.join("Kamotsu.toml"), "env = true", "env = true\nio = true");
    let source = pkg.join("src/main.mkt");
    edit(&source, "    uses env, alloc\n", "    uses env, alloc, io\n");
    edit(&source, "let mut a: [u8; 16] = [0u8; 16];", "let mut a: [u8; 2] = [46u8; 2];");
    edit(&source, "assert n1 == n2;", "assert n1 == n2; print_int(n1); print_bytes(&a);");
    let policy = write_policy(pkg, &["alloc", "env", "io"], None);
    let (ofuda, binary) = released_and_verified(pkg, PACKAGE, policy);
    for (value, expected) in [(Some("amber"), "5am"), (Some("a=b"), "3a="), (Some(""), "0.."), (None, "-2..")] {
        let mut cmd = Command::new(&binary);
        cmd.env_clear().env("HOME2", "other");
        if let Some(value) = value {
            cmd.env("HOME", value);
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, expected.as_bytes());
    }
    let lock = fs::read(pkg.join("Kamotsu.lock")).unwrap();
    let artifact = fs::read(binary).unwrap();
    let certificate = fs::read(ofuda).unwrap();
    fs::rename(pkg.join("target"), pkg.join("first")).unwrap();
    let rebuilt = k(pkg, &["build", "--release", "--unreviewed", "--locked"]);
    assert_eq!(rebuilt.code, 0, "{}", rebuilt.summary());
    assert_eq!(fs::read(pkg.join("Kamotsu.lock")).unwrap(), lock);
    let (ofuda, binary) = common::released_executable(pkg, PACKAGE);
    assert!(fs::read(binary).unwrap() == artifact, "environment executable changed");
    assert!(fs::read(ofuda).unwrap() == certificate, "environment receipt changed");
}

#[test]
#[ignore = "requires the host native release tools"]
fn snapshot_examples_run_natively_without_skipping_owned_values() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let dir = fixture_copy(PACKAGE);
    #[cfg(windows)]
    {
        // A harness selector and Windows' process architecture are not
        // inputs to the interpreter. Compare the direct calls as well as
        // the snapshot examples, including their exact output bytes.
        let root = dir.path();
        edit(&root.join("Kamotsu.toml"), "env = true", "env = true\nio = true");
        let path = root.join("src/main.mkt");
        let mut source = fs::read_to_string(&path).unwrap();
        source.push_str(r#"
#[test]
fn process_inputs() uses env, io {
    let mut bytes: [u8; 16] = [0u8; 16];
    let a = os_arg(1, &mut bytes);
    let b = os_env_get(b"PROCESSOR_ARCHITECTURE", &mut bytes);
    print_int(a);
    println();
    print_int(b);
    print_bytes(&bytes);
}
"#);
        fs::write(path, source).unwrap();
    }
    let mut args = vec!["test", "--native"];
    let mut modes = vec!["native"];
    if cfg!(all(target_arch = "aarch64", target_os = "macos")) {
        args.push("--sanitize");
        modes.extend(["asan", "tsan"]);
    }
    let run = k(dir.path(), &args);
    assert_eq!(run.code, 0, "{}", run.summary());
    #[cfg(windows)]
    assert!(run.messages.iter().any(|m| m["kind"] == "test" && m["mode"] == "native"
        && m["name"] == "main::process_inputs" && m["passed"] == true && m["skipped"] == false),
        "{}", run.summary());
    // Snapshot::value also brings in the examples of std::bytes. Require
    // the snapshot cases themselves and compare the full linked inventory.
    let examples = |mode: &str| {
        let mut names: Vec<_> = run.messages.iter()
            .filter(|m| m["kind"] == "example" && m["mode"] == mode)
            .map(|m| m["name"].as_str().expect("example name"))
            .collect();
        names.sort_unstable();
        names
    };
    let expected = examples("interpreter");
    for i in 1..=10 {
        let name = format!("env::@example{i}");
        assert!(expected.contains(&name.as_str()), "missing {name}: {}", run.summary());
    }
    for mode in modes {
        assert_eq!(examples(mode), expected, "{mode} {}", run.summary());
        for example in run.messages.iter().filter(|m| m["kind"] == "example" && m["mode"] == mode) {
            assert_eq!(example["skipped"], false, "{example}");
            assert_eq!(example["passed"], true, "{example}");
        }
    }
}

#[test]
fn environment_qualification_names_the_release_tools() {
    assert_qualifications(
        &["environment_release_verifies_and_reads_only_the_child_environment",
          "snapshot_examples_run_natively_without_skipping_owned_values"],
        &[&NATIVE_RELEASE_TOOLS],
    );
}
