//! Computes the toolchain *source inventory* that identifies this bootstrap build
//! (`crates/kamotsu/NOTES.md`, "Toolchain identity").
//!
//! The inventory is the canonical JSON array, sorted by path bytes, of
//! `[workspace-relative path, lower-case SHA-256 of the file's bytes]` for every file that the
//! toolchain is built from: the workspace and crate manifests, `Cargo.lock`, every file under
//! each crate's `src/` (and its `build.rs`), the tool-owned Lean sources and build inputs under
//! `formal/lean` and `formal/saniwa`, followed by one record `["rustc", "<rustc -vV output>"]`.
//! `kamotsu` hashes it with domain `tool` at run time; that is `toolchain.build`.
//!
//! Test files, documentation, generated output and editor or OS litter are not part of it.
//! Nothing depends on the absolute checkout path, the clock or directory iteration order.

use sha2::{Digest as _, Sha256};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn main() {
    let manifest = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR"));
    let root = manifest.join("../..").canonicalize().expect("workspace root");
    let mut records: Vec<(String, String)> = Vec::new();

    for name in ["Cargo.toml", "Cargo.lock"] {
        add_file(&root, &root.join(name), &mut records);
    }
    let crates = root.join("crates");
    println!("cargo:rerun-if-changed={}", crates.display());
    for krate in sorted_entries(&crates) {
        if !krate.is_dir() {
            continue;
        }
        add_file(&root, &krate.join("Cargo.toml"), &mut records);
        let build = krate.join("build.rs");
        if build.is_file() {
            add_file(&root, &build, &mut records);
        }
        walk(&root, &krate.join("src"), &|_| true, &mut records);
    }
    let lean = root.join("formal/lean");
    for name in ["lean-toolchain", "lean-toolchain.sha256", "Makoto.lean", "lakefile.toml", "lake-manifest.json"] {
        let path = lean.join(name);
        println!("cargo:rerun-if-changed={}", path.display());
        add_file(&root, &path, &mut records);
    }
    walk(&root, &lean.join("Makoto"), &|p| p.extension().is_some_and(|e| e == "lean"), &mut records);
    let saniwa = root.join("formal/saniwa");
    for e in sorted_entries(&saniwa) {
        let is_source = e.extension().is_some_and(|x| x == "lean")
            || e.file_name().and_then(|n| n.to_str()).is_some_and(|n| {
                matches!(n, "lakefile.toml" | "lake-manifest.json" | "lean-toolchain")
            });
        if e.is_file() && is_source {
            add_file(&root, &e, &mut records);
        }
    }
    walk(&root, &saniwa.join("Saniwa"), &|p| p.extension().is_some_and(|e| e == "lean"), &mut records);
    for dir in [root.join("formal/lean/Makoto"), saniwa.clone(), root.join("Cargo.lock"), root.join("Cargo.toml")] {
        println!("cargo:rerun-if-changed={}", dir.display());
    }

    records.sort();
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let version = Command::new(rustc)
        .arg("-vV")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim_end().to_string())
        .unwrap_or_else(|| "unknown".to_string());
    records.push(("rustc".to_string(), version));

    let mut json = String::from("[");
    for (i, (a, b)) in records.iter().enumerate() {
        if i > 0 {
            json.push(',');
        }
        json.push('[');
        json.push_str(&quote(a));
        json.push(',');
        json.push_str(&quote(b));
        json.push(']');
    }
    json.push(']');
    let out_dir = PathBuf::from(std::env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    fs::write(out_dir.join("toolchain_sources.json"), json).expect("write the toolchain source inventory");
    std_identity(&root, &out_dir);
}

/// [0.2] The identity inputs of the `std` library the toolchain carries (ch. 05 §11.4): the
/// inventory of `std/` (`std_sources.json`, the same canonical record shape as the toolchain
/// inventory, without the `rustc` record) and the bytes of `std/intrinsics.spec.mkt`
/// (`std_intrinsics.spec.mkt`). Both are empty while the tree has no `std/` directory.
fn std_identity(root: &Path, out_dir: &Path) {
    let std_dir = root.join("std");
    println!("cargo:rerun-if-changed={}", std_dir.display());
    let mut records = Vec::new();
    walk(root, &std_dir, &|p| p.extension().is_some_and(|e| e == "mkt"), &mut records);
    records.sort();
    let mut json = String::from("[");
    for (i, (a, b)) in records.iter().enumerate() {
        if i > 0 {
            json.push(',');
        }
        json.push('[');
        json.push_str(&quote(a));
        json.push(',');
        json.push_str(&quote(b));
        json.push(']');
    }
    json.push(']');
    fs::write(out_dir.join("std_sources.json"), json).expect("write the std inventory");
    let intrinsics = fs::read(std_dir.join("intrinsics.spec.mkt")).unwrap_or_default();
    fs::write(out_dir.join("std_intrinsics.spec.mkt"), intrinsics).expect("write the intrinsic contract module");
}

fn sorted_entries(dir: &Path) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = match fs::read_dir(dir) {
        Ok(rd) => rd.filter_map(|e| e.ok().map(|e| e.path())).collect(),
        Err(_) => Vec::new(),
    };
    out.sort();
    out
}

fn walk(root: &Path, dir: &Path, keep: &dyn Fn(&Path) -> bool, out: &mut Vec<(String, String)>) {
    for e in sorted_entries(dir) {
        let hidden = e.file_name().and_then(|n| n.to_str()).is_none_or(|n| n.starts_with('.'));
        if hidden {
            continue;
        }
        let Ok(meta) = fs::symlink_metadata(&e) else { continue };
        if meta.is_dir() {
            walk(root, &e, keep, out);
        } else if meta.is_file() && keep(&e) {
            add_file(root, &e, out);
        }
    }
}

fn add_file(root: &Path, path: &Path, out: &mut Vec<(String, String)>) {
    let Ok(bytes) = fs::read(path) else { return };
    let rel = path.strip_prefix(root).unwrap_or(path);
    let rel: Vec<String> = rel.components().map(|c| c.as_os_str().to_string_lossy().into_owned()).collect();
    let mut h = Sha256::new();
    h.update(&bytes);
    let hex: String = h.finalize().iter().map(|b| format!("{b:02x}")).collect();
    out.push((rel.join("/"), hex));
}

/// A JSON string in Makoto canonical form (only `"`, `\` and control characters escaped).
fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{8}' => out.push_str("\\b"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\u{c}' => out.push_str("\\f"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
