//! The original generators' SHA-256 values pin the binary and text formats.
//! The graph source fixtures are checked out with LF on every host.
use super::*;
use sha2::{Digest, Sha256};

fn build(example: &str, name: &str) -> (Dir, PathBuf) {
    let pkg = package_copy(&repo().join("examples").join(example), name);
    let run = kamotsu_without_lean(pkg.path(), &["build"]);
    assert_eq!(run.code, 0, "{}", run.summary());
    let exe = format!("{name}{}", std::env::consts::EXE_SUFFIX);
    let binary = pkg.path().join("target/debug").join(exe);
    (pkg, binary)
}

fn invoke(binary: &Path, cwd: &Path, args: &[&str], success: bool) {
    let out = Command::new(binary)
        .current_dir(cwd)
        .args(args)
        .output()
        .unwrap();
    assert!(out.status.code().is_some(), "{args:?}: {out:?}");
    assert_eq!(out.status.success(), success, "{args:?}: {out:?}");
}

fn check(root: &Path, file: &str, expected: &str) {
    let hash = Sha256::digest(fs::read(root.join(file)).unwrap());
    assert_eq!(format!("{hash:x}"), expected, "{file}");
}

#[test]
#[ignore = "requires the host native release tools"]
fn pixel_records_match_the_original_stream() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let (pkg, exe) = build("metal-map/data", "pixel_data");
    let cwd = pkg.path();
    invoke(&exe, cwd, &["nested/data set", "extra"], false);
    assert!(!cwd.join("nested").exists());
    invoke(&exe, cwd, &["nested/data set"], true);
    let out = cwd.join("nested/data set");
    check_pixels(&out);
    fs::write(out.join("pixels.bin"), b"stale").unwrap();
    fs::write(out.join("expected.bin"), b"stale").unwrap();
    invoke(&exe, cwd, &["nested/data set/"], true);
    check_pixels(&out);
    invoke(&exe, cwd, &["nested/data set/pixels.bin"], false);
    check_pixels(&out);
}

fn check_pixels(out: &Path) {
    check(
        out,
        "pixels.bin",
        "3498910cf39f146430cccf9c139644622ff9d0028570ff2e24739475f35180b6",
    );
    check(
        out,
        "expected.bin",
        "5e7e317982117ec3e50fa72cd33a1987780ea17e22363537308d3040d0da7bb2",
    );
}

#[test]
#[ignore = "requires the host native release tools"]
fn graph_fixture_matches_the_original_package_and_refuses_ambiguous_inputs() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let (pkg, exe) = build("learn-function-table/fixture", "graph_fixture");
    let cwd = pkg.path();
    let graph = "examples/learn-function-graph";
    let source = cwd.join(graph);
    fs::create_dir_all(&source).unwrap();
    copy_package(&repo().join(graph), &source);
    let out = cwd.join("teacher");
    invoke(&exe, cwd, &["teacher", graph, "extra"], false);
    assert!(!out.exists());
    invoke(&exe, cwd, &["teacher"], true);
    invoke(&exe, cwd, &["teacher"], false);
    check(
        &out,
        "Kamotsu.toml",
        "99e1e6ac0a8c015c102d7684c1f0cbfc42c4d53a0d2145ff898f20f9feb9389f",
    );
    check(
        &out,
        "src/flow.mkt",
        "80bca32b148b3e2b01dba334d0bc4b71c0ba6346581e28e193d8964cc64e5486",
    );
    check(
        &out,
        "src/flow.spec.mkt",
        "0b3d4c14674c3b344576e80e7dda8ed7ec93af55895edfc4db8948496cc2bd8a",
    );
    check(
        &out,
        "inputs.json",
        "9ef0ad782647bad648e1b7a9256d65af7e5258d2f879383531cf53c210d1141e",
    );
    check(
        &out,
        "domain.json",
        "cf9bd445888dc2f041636e832e672d00a146ecf25df9de603c9ad49aa9bc13b4",
    );

    let flow = source.join("src/flow.mkt");
    let original = fs::read(&flow).unwrap();
    invoke(&exe, cwd, &[graph], false);
    assert_eq!(fs::read(&flow).unwrap(), original);
    invoke(&exe, cwd, &["copy", graph], true);
    let guard = "if a == 0u8 { true } else { k >= (total as usize) + 257usize }";
    edit(&flow, guard, &format!("{guard} /* {guard} */"));
    invoke(&exe, cwd, &["ambiguous", graph], false);
    assert!(!cwd.join("ambiguous").exists());

    // A full last read must probe for EOF. Never silently accept a prefix.
    let mut padded = original;
    padded.resize(1 << 20, b' ');
    fs::write(&flow, &padded).unwrap();
    invoke(&exe, cwd, &["exact", graph], true);
    padded.push(b' ');
    fs::write(&flow, padded).unwrap();
    invoke(&exe, cwd, &["oversized", graph], false);
    assert!(!cwd.join("oversized").exists());
}

#[test]
fn native_generators_require_the_host_toolchain() {
    assert_qualifications(
        &[
            "generators::pixel_records_match_the_original_stream",
            "generators::graph_fixture_matches_the_original_package_and_refuses_ambiguous_inputs",
        ],
        &[&NATIVE_RELEASE_TOOLS],
    );
}
