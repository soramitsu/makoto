//! Performance reports describe a build without changing its inputs or outputs.
mod common;

use common::{kamotsu, Dir};
use std::fs;

fn fixture(library: bool) -> Dir {
    let root = Dir::new("explain-performance");
    fs::create_dir(root.path().join("src")).unwrap();
    let mut manifest = "[package]\nname = \"pond\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\
                        [toolchain]\nmakoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"\n"
        .to_owned();
    let mut source = r#"#[inline(always)]
fn first(data: [u8; 16]) -> u8 {
    let copy = data;
    copy[0]
}

fn main() -> u8 {
    let data = [3u8; 16];
    first(data)
}
"#
    .to_owned();
    if library {
        manifest.push_str("[library]\nmodules = [\"pond\"]\n");
        source = source.replace("fn main()", "fn pick()");
    }
    fs::write(root.path().join("Kamotsu.toml"), manifest).unwrap();
    fs::write(
        root.path().join(if library { "src/pond.mkt" } else { "src/main.mkt" }),
        source,
    )
    .unwrap();
    root
}

#[test]
fn library_reports_source_copy_sites_and_hints_only_on_request() {
    let dir = fixture(true);
    let root = dir.path();
    let ordinary = kamotsu(root, &["build"]);
    assert_eq!(ordinary.code, 0, "{}", ordinary.summary());
    assert!(ordinary.record("performance").is_none());
    let explained = kamotsu(root, &["build", "--explain-performance"]);
    assert_eq!(explained.code, 0, "{}", explained.summary());
    let report = explained.record("performance").unwrap();
    assert_eq!(report["mode"], "checked");
    assert!(report["compiler"].is_null());
    let functions = report["functions"].as_array().unwrap();
    let first = functions.iter().find(|f| f["name"] == "pond::first").unwrap();
    assert_eq!(first["inline_requested"], true);
    assert_eq!(first["array_copies"][0]["bytes"], 16);
    assert_eq!(first["array_copies"][0]["location"], "src/pond.mkt:3:5");
    let caller = functions.iter().find(|f| f["name"] == "pond::pick").unwrap();
    assert_eq!(caller["array_copies"][0]["operation"], "by-value argument");
    assert_eq!(kamotsu(root, &["plan", "--explain-performance"]).code, 2);
}

#[test]
fn requires_the_native_tools() {
    common::assert_native_qualifications(&["native_diagnostics_leave_release_bytes_unchanged"]);
}

#[test]
#[ignore = "requires the Xcode tools on arm64 macOS"]
fn native_diagnostics_leave_release_bytes_unchanged() {
    common::require_native_tools();
    let dir = fixture(false);
    let root = dir.path();
    let ordinary = kamotsu(root, &["build", "--release", "--unreviewed"]);
    assert_eq!(ordinary.code, 0, "{}", ordinary.summary());
    let (ofuda, binary) = common::released_executable(root, "pond");
    let before = (fs::read(ofuda).unwrap(), fs::read(binary).unwrap());
    let explained = kamotsu(root, &["build", "--release", "--unreviewed", "--explain-performance"]);
    assert_eq!(explained.code, 0, "{}", explained.summary());
    let report = explained.record("performance").unwrap();
    assert_eq!(report["mode"], "release");
    let compiler = &report["compiler"];
    assert!(
        compiler["frames"].as_array().is_some_and(|frames| !frames.is_empty()),
        "{report}"
    );
    assert!(compiler["inlined_into"]["main::first"].is_object(), "{report}");
    let (ofuda, binary) = common::released_executable(root, "pond");
    assert_eq!((fs::read(ofuda).unwrap(), fs::read(binary).unwrap()), before);
}
