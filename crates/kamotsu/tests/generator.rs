//! The real CLI grants exact paths and publishes only completed generator runs.
mod common;

use common::{kamotsu, Dir, Run};
use sha2::{Digest, Sha256};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::Path;

const PROBE: &[u8] = include_bytes!("fixtures/generator/copy.wasm");
const SOURCE: &[u8] = b"pub fn answer() -> u8 { 42 }\n";

fn input_pin(path: &str) -> String {
    let mut h = Sha256::new();
    h.update(b"kamotsu.generator.inputs.v1\0");
    h.update(path.as_bytes());
    h.update([0]);
    h.update(Sha256::digest(SOURCE));
    format!("{:x}", h.finalize())
}

fn fixture(root: &Path, input: &str, output: &str) {
    fs::create_dir_all(root.join("tools")).unwrap();
    fs::write(root.join("tools/copy.wasm"), PROBE).unwrap();
    fs::write(root.join(input), SOURCE).unwrap();
    let manifest = format!(
        r#"[package]
name = "generated"
version = "1.0.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[library]
modules = ["out"]
[generator]
tool = "tools/copy.wasm"
tool_sha256 = "{:x}"
inputs = ["{input}"]
inputs_sha256 = "{}"
outputs = ["{output}"]
"#,
        Sha256::digest(PROBE),
        input_pin(input)
    );
    fs::write(root.join("Kamotsu.toml"), manifest).unwrap();
}

fn refused(run: Run, reason: &str) {
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(run.summary().contains(reason), "{}", run.summary());
}

#[test]
fn undeclared_read_of_an_existing_file_is_denied() {
    let tmp = Dir::new("undeclared-read");
    let root = tmp.path();
    fixture(root, "allowed.txt", "src/out.mkt");
    fs::write(root.join("input.txt"), "private package data").unwrap();
    refused(kamotsu(root, &["generate"]), "undeclared generator read");
    assert!(!root.join("src").exists());
}

#[test]
fn write_outside_the_declared_outputs_is_denied() {
    let tmp = Dir::new("undeclared-write");
    let root = tmp.path();
    fixture(root, "input.txt", "src/allowed.mkt");
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join("src/allowed.mkt"), "allowed sentinel").unwrap();
    fs::write(root.join("src/out.mkt"), "other sentinel").unwrap();
    refused(kamotsu(root, &["generate"]), "undeclared generator write");
    assert_eq!(
        fs::read(root.join("src/out.mkt")).unwrap(),
        b"other sentinel"
    );
    assert_eq!(
        fs::read(root.join("src/allowed.mkt")).unwrap(),
        b"allowed sentinel"
    );
}

#[test]
fn generation_checks_both_pins_and_handles_missing_sources() {
    let tmp = Dir::new("generator-pins");
    let root = tmp.path();
    fixture(root, "input.txt", "src/out.mkt");
    let pin = kamotsu(root, &["generate", "--inputs-digest"]);
    assert_eq!(
        pin.record("generator-inputs").unwrap()["inputs_sha256"],
        input_pin("input.txt")
    );
    let generated = kamotsu(root, &["generate"]);
    assert_eq!(generated.code, 0, "{}", generated.summary());
    assert_eq!(generated.record("generator").unwrap()["updated"], 1);
    let check = kamotsu(root, &["generate", "--check"]);
    assert_eq!(check.code, 0, "{}", check.summary());
    let again = kamotsu(root, &["generate"]);
    assert_eq!(again.record("generator").unwrap()["updated"], 0);

    fs::write(root.join("input.txt"), b"changed input").unwrap();
    refused(kamotsu(root, &["generate"]), "input SHA-256 mismatch");
    fs::write(root.join("input.txt"), SOURCE).unwrap();
    fs::write(root.join("tools/copy.wasm"), b"changed tool").unwrap();
    refused(kamotsu(root, &["generate"]), "tool SHA-256 mismatch");
    assert_eq!(fs::read(root.join("src/out.mkt")).unwrap(), SOURCE);
}

#[test]
fn publishing_keeps_files_outside_the_package_untouched() {
    let tmp = Dir::new("generator-output-links");
    let root = tmp.path().join("package");
    fixture(&root, "input.txt", "src/out.mkt");
    let outside = tmp.path().join("outside");
    fs::create_dir(&outside).unwrap();
    let sentinel = outside.join("out.mkt");
    fs::write(&sentinel, b"original").unwrap();
    #[cfg(unix)]
    {
        symlink(&outside, root.join("src")).unwrap();
        refused(kamotsu(&root, &["generate"]), "cannot publish");
        fs::remove_file(root.join("src")).unwrap();
    }
    fs::create_dir(root.join("src")).unwrap();
    let output = root.join("src/out.mkt");
    #[cfg(unix)]
    {
        symlink(&sentinel, &output).unwrap();
        refused(kamotsu(&root, &["generate"]), "regular file");
        fs::remove_file(&output).unwrap();
    }
    fs::hard_link(&sentinel, &output).unwrap();
    let generated = kamotsu(&root, &["generate"]);
    assert_eq!(generated.code, 0, "{}", generated.summary());
    assert_eq!(fs::read(&output).unwrap(), SOURCE);
    assert_eq!(fs::read(&sentinel).unwrap(), b"original");
}

#[test]
fn guest_cannot_write_to_the_parent_of_the_package() {
    let tmp = Dir::new("generator-parent-path");
    let root = tmp.path().join("package");
    fixture(&root, "input.txt", "src/out.mkt");
    let sentinel = tmp.path().join("sentinel");
    fs::write(&sentinel, b"original").unwrap();

    // Only change the guest's requested filename in its Wasm data segment.
    // Both strings have the same length, so the ABI call and module layout stay equal.
    let original = b"src/out.mkt";
    let replacement = b"../sentinel";
    let offset = PROBE
        .windows(original.len())
        .position(|s| s == original)
        .unwrap();
    let mut probe = PROBE.to_vec();
    probe[offset..offset + original.len()].copy_from_slice(replacement);
    fs::write(root.join("tools/copy.wasm"), &probe).unwrap();
    let path = root.join("Kamotsu.toml");
    let manifest = fs::read_to_string(&path).unwrap().replace(
        &format!("{:x}", Sha256::digest(PROBE)),
        &format!("{:x}", Sha256::digest(&probe)),
    );
    fs::write(path, manifest).unwrap();

    let result = kamotsu(&root, &["generate"]);
    assert!(
        result
            .messages_of("K0003")
            .join(" ")
            .contains("../sentinel"),
        "{}",
        result.summary()
    );
    refused(result, "undeclared generator write");
    assert_eq!(fs::read(sentinel).unwrap(), b"original");
    assert!(!root.join("src").exists());
}
