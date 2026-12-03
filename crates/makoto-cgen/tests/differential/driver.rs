//! Compile the interoperability test in a temporary Cargo workspace so both producers
//! use the same Core crate and updating the test dependencies needs no workspace-lock edit.
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;

fn toml_path(path: &Path) -> String {
    let value = path.to_str().expect("UTF-8 checkout path");
    assert!(
        !value.chars().any(char::is_control),
        "invalid checkout path"
    );
    format!("\"{}\"", value.replace('\\', "\\\\").replace('"', "\\\""))
}

#[test]
fn interpreter_and_native_observations() {
    let package = Path::new(env!("CARGO_MANIFEST_DIR"));
    let crates = package.parent().unwrap();
    let root = crates.parent().unwrap();
    let exe = std::env::current_exe().unwrap();
    let target = exe
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("differential");
    let dir = super::Directory::new();
    let mut manifest = String::from(
        "[workspace]\n[package]\nname = \"cgen-differential\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[dependencies]\n"
    );
    for name in [
        "makoto-base",
        "makoto-core",
        "makoto-validate",
        "makoto-interp",
        "makoto-cgen",
    ] {
        writeln!(
            manifest,
            "{name} = {{ path = {} }}",
            toml_path(&crates.join(name))
        )
        .unwrap();
    }
    let suite = toml_path(&package.join("tests/differential/same_core.rs"));
    writeln!(manifest, "\n[[test]]\nname = \"same_core\"\npath = {suite}").unwrap();
    fs::write(dir.0.join("Cargo.toml"), manifest).unwrap();
    // Keep the versions already chosen by this checkout. Cargo updates only this copy
    // to account for the test driver's direct dependencies.
    fs::copy(root.join("Cargo.lock"), dir.0.join("Cargo.lock")).unwrap();
    let output = Command::new(env!("CARGO"))
        .current_dir(&dir.0)
        .args([
            "test",
            "--offline",
            "-p",
            "cgen-differential",
            "--test",
            "same_core",
        ])
        .env("RUSTC_WRAPPER", "")
        .env("CARGO_TARGET_DIR", target)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}
