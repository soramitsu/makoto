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
fn scratch(name: &str) -> PathBuf {
    let dest = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("services-x1-{name}-{}", std::process::id()));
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
        let got = header(&scratch(name));
        assert!(got == golden(name), "{name}: the header differs from the 0.1 header:\n{}", String::from_utf8_lossy(&got));
    }
}

/// `examples/norito/native_string` against the 0.1 header. Not yet generated: in this tree
/// the 0.1 toolchain refuses the package (`O0914`: dependency `sha2`'s `compress` has no
/// proved negative example under the strict example minima), so no 0.1 golden exists.
#[test]
#[ignore = "enabled by lane L14: libraries/sha2 meets the example minima, so the 0.1 golden of native_string can be generated"]
fn x1_native_string_header_is_unchanged() {
    let package = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/norito/native_string");
    let got = header(&package);
    assert!(got == golden("native_string"), "the header differs from the 0.1 header:\n{}", String::from_utf8_lossy(&got));
}
