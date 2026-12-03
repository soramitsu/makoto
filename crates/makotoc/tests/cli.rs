//! `makotoc` on `examples/transfer`: every component command, offline, without the kernel or
//! the native tools.

use std::path::{Path, PathBuf};
use std::process::Command;

fn transfer() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/transfer").canonicalize().unwrap()
}

fn makotoc(args: &[&str]) -> (i32, Vec<u8>, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_makotoc")).args(args).output().unwrap();
    (out.status.code().unwrap_or(-1), out.stdout, String::from_utf8_lossy(&out.stderr).into_owned())
}

#[test]
fn check_emit_obligations_and_run() {
    let pkg = transfer();
    let p = pkg.to_str().unwrap();
    let (code, _, err) = makotoc(&["check", p]);
    assert_eq!(code, 0, "{err}");

    let (code, core, err) = makotoc(&["emit-core", p]);
    assert_eq!(code, 0, "{err}");
    let text = String::from_utf8(core).unwrap();
    let v = makoto_base::from_canonical(text.trim_end_matches('\n')).expect("canonical Core JSON");
    assert_eq!(v["package"], "transfer");
    let (code, again, _) = makotoc(&["emit-core", p]);
    assert_eq!(code, 0);
    assert_eq!(again, text.as_bytes(), "Core is deterministic");
    let (code, pretty, _) = makotoc(&["emit-core", "--pretty", p]);
    assert_eq!(code, 0);
    assert!(String::from_utf8_lossy(&pretty).contains("transfer"));

    let (code, checked, err) = makotoc(&["emit-c", p]);
    assert_eq!(code, 0, "{err}");
    let (code, release, _) = makotoc(&["emit-c", "--release", p]);
    assert_eq!(code, 0);
    assert_ne!(checked, release, "release C erases the runtime checks");
    assert!(err.contains("generated"), "{err}");

    let (code, list, err) = makotoc(&["obligations", p]);
    assert_eq!(code, 0, "{err}");
    let list = String::from_utf8(list).unwrap();
    assert!(list.lines().count() >= 20);
    assert!(list.lines().next().unwrap().starts_with("G1 "));
    assert!(list.contains("bank::transfer#") && list.contains(" postcondition "));
    let (code, json, _) = makotoc(&["--message-format", "json", "obligations", p]);
    assert_eq!(code, 0);
    let records = String::from_utf8(json).unwrap().lines().filter(|l| l.contains("\"kind\":\"obligation\"")).count();
    assert_eq!(records, list.lines().count());

    let (code, out, err) = makotoc(&["run", p]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(out, b"true 70 50\nfalse 70 50\nfalse 70 18446744073709551614\n");
}

#[test]
fn usage_errors() {
    assert_eq!(makotoc(&[]).0, 2);
    assert_eq!(makotoc(&["frobnicate"]).0, 2);
    assert_eq!(makotoc(&["emit-c", "--pretty"]).0, 2);
    let (code, _, err) = makotoc(&["check", "/nonexistent/package"]);
    assert_eq!(code, 1, "{err}");
}
