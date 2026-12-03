//! Shared helpers of the front end's tests.
#![allow(dead_code)]

use makoto_base::Diagnostics;
use makoto_core::Program;
use makoto_front::{check_package, FrontOutput, Options};
use std::collections::BTreeSet;
use std::path::Path;

pub fn options() -> Options {
    Options { package: "test".into(), granted: Some(BTreeSet::from([makoto_core::Effect::Io])) }
}

/// Check a package given as `(path, text)` pairs.
pub fn check_files(files: &[(&str, &str)]) -> Result<FrontOutput, Diagnostics> {
    let inputs: Vec<(&str, &[u8])> = files.iter().map(|(p, t)| (*p, t.as_bytes())).collect();
    check_package(&inputs, &options())
}

/// Check a one-file package (`src/main.mkt`).
pub fn check_main(src: &str) -> Result<FrontOutput, Diagnostics> {
    check_files(&[("src/main.mkt", src)])
}

/// The rendered diagnostics, for failure messages.
pub fn render(files: &[(&str, &str)], d: &Diagnostics) -> String {
    let inputs: Vec<(&str, &[u8])> = files.iter().map(|(p, t)| (*p, t.as_bytes())).collect();
    d.render(&makoto_front::source_map(&inputs))
}

#[track_caller]
pub fn ok_files(files: &[(&str, &str)]) -> FrontOutput {
    match check_files(files) {
        Ok(o) => o,
        Err(d) => panic!("expected success, got:\n{}", render(files, &d)),
    }
}

#[track_caller]
pub fn ok(src: &str) -> FrontOutput {
    ok_files(&[("src/main.mkt", src)])
}

/// The codes of the diagnostics of a rejected program.
#[track_caller]
pub fn err_codes_files(files: &[(&str, &str)]) -> Vec<String> {
    match check_files(files) {
        Ok(_) => panic!("expected the program to be rejected"),
        Err(d) => d.iter().map(|x| x.code.clone()).collect(),
    }
}

/// Assert that the program is rejected with (at least) the given code.
#[track_caller]
pub fn rejects(src: &str, code: &str) {
    rejects_files(&[("src/main.mkt", src)], code);
}

#[track_caller]
pub fn rejects_files(files: &[(&str, &str)], code: &str) {
    match check_files(files) {
        Ok(_) => panic!("expected rejection with {code}, but the program was accepted"),
        Err(d) => {
            if !d.iter().any(|x| x.code == code) {
                panic!("expected {code}, got:\n{}", render(files, &d));
            }
        }
    }
}

/// Load a package directory: every file under it, with package-relative paths.
pub fn load_dir(dir: &Path) -> Vec<(String, Vec<u8>)> {
    let mut out = Vec::new();
    fn walk(base: &Path, dir: &Path, out: &mut Vec<(String, Vec<u8>)>) {
        let mut entries: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
        entries.sort();
        for p in entries {
            if p.is_dir() {
                walk(base, &p, out);
            } else {
                let rel = p.strip_prefix(base).unwrap().to_string_lossy().replace('\\', "/");
                out.push((rel, std::fs::read(&p).unwrap()));
            }
        }
    }
    walk(dir, dir, &mut out);
    out
}

pub fn package_dir(name: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/packages").join(name)
}

/// Check one of the acceptance packages under `tests/packages/`.
pub fn check_package_dir(name: &str) -> Result<FrontOutput, (Diagnostics, makoto_base::SourceMap)> {
    let files = load_dir(&package_dir(name));
    let inputs: Vec<(&str, &[u8])> = files.iter().map(|(p, b)| (p.as_str(), b.as_slice())).collect();
    let mut opts = options();
    opts.package = name.into();
    check_package(&inputs, &opts).map_err(|d| (d, makoto_front::source_map(&inputs)))
}

/// The pretty rendering of one function of a program (from its header to the next item).
pub fn pretty_fn(p: &Program, qname: &str) -> String {
    let all = makoto_validate::pretty(p);
    let mut out = String::new();
    let mut on = false;
    for line in all.lines() {
        if line.starts_with("fn ") || line.starts_with("pub fn ") || line.starts_with("#[test]") {
            on = line.contains(&format!(" {qname}("));
        } else if line.is_empty() {
            if on {
                break;
            }
            continue;
        }
        if on {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}
