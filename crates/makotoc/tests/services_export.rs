//! Fixture X-1 of the services profile (`kotowari/09-services.md` §7 item 11, ch. 05 §11.9):
//! for a package whose exported signatures use only 0.1 types and whose functions have
//! effects ⊆ {`io`}, the header that `makotoc emit-c --header` emits is byte-identical to
//! the header of the 0.1 toolchain. The golden headers under
//! `crates/kamotsu/tests/fixtures/services_x1/golden/` were produced by the 0.1 toolchain
//! (master's `makotoc`, Lean hidden). A toolchain that changed the 0.1 interface (symbol
//! names, aggregate namespace, parameter conventions) would break every kernel exported
//! today; this test catches it at the header.
//!
//! The export test package is the one of `cli.rs` (`a-b` and `a_b`, whose package components
//! differ only in `-` versus `_`). The C caller of that package is linked and run by
//! `cli.rs::public_library_abi_uses_manifest_ownership_and_preserves_c_layout`.

use std::path::{Path, PathBuf};
use std::process::Command;

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../kamotsu/tests/fixtures/services_x1")
}

fn header(package: &Path) -> Vec<u8> {
    let missing = Path::new(env!("CARGO_TARGET_TMPDIR")).join("services-export-absent-elan");
    assert!(!missing.exists());
    let out = Command::new(env!("CARGO_BIN_EXE_makotoc"))
        .env("ELAN_HOME", &missing)
        .env("KAMOTSU_EVIDENCE_CACHE", "off")
        .args(["emit-c", "--header", package.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "emit-c --header {}: {}", package.display(), String::from_utf8_lossy(&out.stderr));
    out.stdout
}

fn golden(name: &str) -> Vec<u8> {
    let path = fixtures().join("golden").join(format!("{name}.h"));
    std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}; generate it with the 0.1 toolchain's `makotoc emit-c --header`", path.display()))
}

/// A scratch copy, so that nothing is written beside the fixture.
fn scratch(name: &str, purpose: &str) -> PathBuf {
    let dest = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("services-x1-{purpose}-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dest);
    std::fs::create_dir_all(dest.join("src")).unwrap();
    let src = fixtures().join(name);
    std::fs::copy(src.join("Kamotsu.toml"), dest.join("Kamotsu.toml")).unwrap();
    for f in ["m.mkt", "m.spec.mkt"] {
        std::fs::copy(src.join("src").join(f), dest.join("src").join(f)).unwrap();
    }
    dest
}

#[test]
fn x1_export_test_package_headers_are_unchanged() {
    for name in ["a-b", "a_b"] {
        let got = header(&scratch(name, "header"));
        assert!(got == golden(name), "{name}: the header differs from the 0.1 header:\n{}", String::from_utf8_lossy(&got));
    }
}

/// Link both libraries into one program using declarations written against 0.1.
/// Deriving the caller from the candidate header could mask an ABI change.
#[test]
fn x1_rust_caller_links_both_library_names() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("services-x1-rust-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let caller = root.join("caller");
    let mut rustc = Command::new("rustc");
    rustc.args(["--edition=2021", "-Dwarnings"]).arg(fixtures().join("caller.rs")).arg("-o").arg(&caller);
    for name in ["a-b", "a_b"] {
        let package = scratch(name, "rust");
        let emitted = Command::new(env!("CARGO_BIN_EXE_makotoc"))
            .env("ELAN_HOME", root.join("absent-elan"))
            .env("KAMOTSU_EVIDENCE_CACHE", "off")
            .args(["emit-c", "--release", "--library"])
            .arg(&package)
            .output().unwrap();
        assert!(emitted.status.success(), "{name}: {}", String::from_utf8_lossy(&emitted.stderr));
        let source = root.join(format!("{name}.c"));
        let object = root.join(format!("{name}.o"));
        std::fs::write(&source, emitted.stdout).unwrap();
        assert!(Command::new("cc").args(["-std=c11", "-O2", "-c"]).arg(source)
            .arg("-o").arg(&object).status().unwrap().success());
        rustc.arg("-C").arg(format!("link-arg={}", object.display()));
        std::fs::remove_dir_all(package).unwrap();
    }
    assert!(rustc.status().unwrap().success());
    assert!(Command::new(caller).status().unwrap().success());
    std::fs::remove_dir_all(root).unwrap();
}

/// The 0.1 baseline was generated on the catalogue's checked release export,
/// including the two pinned SHA-2 examples. Never modify a linked repository.
#[test]
#[ignore = "requires the local Norito, SHA-2, SIMD UTF-8 Git objects and Python 3.11+"]
fn x1_native_string_header_is_unchanged() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let scratch = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("services-x1-string-{}", std::process::id()));
    let relative = "examples/norito/native_string";
    let package = scratch.join(relative);
    std::fs::create_dir_all(package.join("src")).unwrap();
    for file in ["Kamotsu.toml", "src/strings.mkt", "src/strings.spec.mkt"] {
        std::fs::copy(repo.join(relative).join(file), package.join(file)).unwrap();
    }
    // The example has moved to 0.2 with the library checkout. This baseline is the 0.1 header.
    let manifest = std::fs::read_to_string(package.join("Kamotsu.toml")).unwrap();
    let older = manifest.replace(
        "makoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"",
        "makoto = \"0.1.0\"\nproof_profile = \"makoto-linear/3\"",
    );
    assert_ne!(older, manifest);
    std::fs::write(package.join("Kamotsu.toml"), older).unwrap();
    let python = std::env::var_os("KAMOTSU_PYTHON").unwrap_or_else(|| "python3".into());
    let export = Command::new(python)
        .current_dir(&repo)
        .args(["-B", "libraries/checkout.py", "--export-release", "norito"])
        .arg(scratch.join("libraries"))
        .output().unwrap();
    assert!(export.status.success(), "Norito release export failed: {}", String::from_utf8_lossy(&export.stderr));
    let got = header(&package);
    std::fs::remove_dir_all(scratch).unwrap();
    assert!(got == golden("native_string"), "the header differs from the 0.1 header:\n{}", String::from_utf8_lossy(&got));
}
