//! The gate-level tampering tests of the services profile (`kotowari/09-services.md` §4,
//! "Gate-level tests", in addition to those of ch. 06 §4 in `gate.rs`), run against one
//! release of `tests/fixtures/services_gate/gate`, whose certificate carries every 0.2 field
//! of ch. 05 §11.5 (`intrinsics`, `partial`, `runtime`). Every tampering must be refused at
//! the stated point:
//!
//! | Tampering | refused by |
//! | --- | --- |
//! | an entry removed from or added to `intrinsics`, or a contract digest edited | verify step 4 |
//! | a runtime component digest edited, or `[runtime]` changed after release | step 4, and step 7 for the artifact |
//! | a function removed from `partial` | step 4 |
//! | a 0.2 certificate given to a 0.1 reader | strict decoder (unknown field) |
//! | a 0.2 package with `proof_profile = "makoto-linear/3"` | `O0920` before any build step |
//!
//! All of them wait for lane L11 (manifest, policy, Ofuda); the release also needs the
//! native tools.

mod common;
mod services_common;

use common::*;
use makoto_base::{digest, to_canonical, DigestKind};
use serde_json::{json, Value};
use services_common::k;
use std::path::{Path, PathBuf};

fn gate_src() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/services_gate/gate")
}

/// A fresh release of the gate package: (scratch dir, package, Ofuda, artifact).
fn released(name: &str) -> (Dir, PathBuf, PathBuf, PathBuf) {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let d = Dir::new(name);
    copy_package(&gate_src(), d.path());
    std::fs::copy(gate_src().join("Kotowari.toml"), d.path().join("Kotowari.toml")).unwrap();
    let pkg = d.path().to_path_buf();
    let r = k(&pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 0, "build --release: {}", r.summary());
    let (ofuda, artifact) = released_executable(&pkg, "gate");
    (d, pkg, ofuda, artifact)
}

fn verify(pkg: &Path, ofuda: &Path, artifact: &Path) -> Run {
    k(pkg, &["verify", "--unreviewed", "--policy", "Kotowari.toml", ofuda.to_str().unwrap(), artifact.to_str().unwrap()])
}

fn ofuda_json(p: &Path) -> Value {
    serde_json::from_slice(&std::fs::read(p).unwrap()).unwrap()
}

fn write_canonical(p: &Path, v: &Value) {
    std::fs::write(p, to_canonical(v).unwrap()).unwrap();
}

/// The refusal comes from verification step `step` (every refusal diagnostic names it).
fn refused_at(r: &Run, step: u8) {
    assert_eq!(r.code, 1, "expected a refusal: {}", r.summary());
    let steps: Vec<String> = r
        .messages
        .iter()
        .filter(|m| m["kind"] == "diagnostic" && m["severity"] == "error")
        .filter_map(|m| m["notes"].as_array().and_then(|n| n.iter().find_map(|x| x.as_str().and_then(|s| s.strip_prefix("refused at verification step ")).map(str::to_string))))
        .collect();
    assert_eq!(steps.first().map(String::as_str), Some(step.to_string().as_str()), "{}", r.summary());
}

/// Edit a copy of the certificate, verify it with the untouched artifact, and expect a
/// refusal at step 4 (the regenerated certificate differs).
fn tampered_at_4(what: &str, ofuda: &Path, pkg: &Path, artifact: &Path, edit: impl Fn(&mut Value)) {
    let original = std::fs::read(ofuda).unwrap();
    let mut v = ofuda_json(ofuda);
    edit(&mut v);
    write_canonical(ofuda, &v);
    let r = verify(pkg, ofuda, artifact);
    refused_at(&r, 4);
    assert!(r.messages.iter().any(|m| m["kind"] == "diagnostic" && m["severity"] == "error"), "{what}: {}", r.summary());
    std::fs::write(ofuda, original).unwrap();
}

#[test]
#[ignore = "enabled by lane L11: 0.2 Ofuda fields and their verification (also L10b, L12)"]
fn an_unmodified_release_carries_the_02_fields_and_verifies() {
    let (_d, pkg, o, a) = released("svc-gate-accept");
    let v = ofuda_json(&o);
    assert_eq!(v["toolchain"]["makoto"], "0.2.0", "{v}");
    assert_eq!(v["toolchain"]["ukehi_rules"], 2, "{v}");
    assert!(v["intrinsics"].as_array().is_some_and(|i| i.iter().any(|e| e["name"] == "os_random")), "{v}");
    let partial: Vec<&str> = v["partial"].as_array().unwrap().iter().filter_map(Value::as_str).collect();
    assert!(partial.contains(&"main::main") && partial.contains(&"main::draw"), "{v}");
    assert!(v["runtime"]["components"].as_array().is_some_and(|c| !c.is_empty()), "{v}");
    let r = verify(&pkg, &o, &a);
    assert_eq!(r.code, 0, "{}", r.summary());
}

#[test]
#[ignore = "enabled by lane L11: the intrinsics field of the Ofuda (also L10b, L12)"]
fn intrinsics_entries_and_contract_digests_edited() {
    let (_d, pkg, o, a) = released("svc-gate-intrinsics");
    tampered_at_4("an entry removed", &o, &pkg, &a, |v| {
        v["intrinsics"].as_array_mut().unwrap().retain(|e| e["name"] != "os_random");
    });
    tampered_at_4("an entry added", &o, &pkg, &a, |v| {
        let c = json!(digest(DigestKind::Tool, b"os_wipe").to_string());
        let list = v["intrinsics"].as_array_mut().unwrap();
        list.push(json!({ "name": "os_wipe", "contract": c }));
        list.sort_by(|x, y| x["name"].as_str().cmp(&y["name"].as_str()));
    });
    tampered_at_4("a contract digest edited", &o, &pkg, &a, |v| {
        let e = v["intrinsics"].as_array_mut().unwrap().iter_mut().find(|e| e["name"] == "os_random").unwrap();
        e["contract"] = json!(digest(DigestKind::Tool, b"another contract").to_string());
    });
}

#[test]
#[ignore = "enabled by lane L11: the runtime field of the Ofuda (also L10b)"]
fn a_runtime_component_digest_edited() {
    let (_d, pkg, o, a) = released("svc-gate-runtime");
    tampered_at_4("a runtime component digest", &o, &pkg, &a, |v| {
        let c = &mut v["runtime"]["components"][0];
        c["digest"] = json!(digest(DigestKind::Tool, b"another runtime").to_string());
    });
}

#[test]
#[ignore = "enabled by lane L11: [runtime] in the manifest and the certificate (also L10b)"]
fn the_runtime_table_changed_after_release() {
    let (_d, pkg, o, a) = released("svc-gate-runtime-table");
    let old_artifact = pkg.join("gate.workers0");
    std::fs::copy(&a, &old_artifact).unwrap();
    // The manifest changes after the release: the regenerated certificate differs.
    edit(&pkg.join("Kamotsu.toml"), "task_stack_kib = 256\n", "task_stack_kib = 512\n");
    let r = verify(&pkg, &o, &a);
    refused_at(&r, 4);
    // Rebuilt under the new table, the certificate is consistent with the manifest, and the
    // old artifact no longer matches it: step 7.
    let b = k(&pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(b.code, 0, "build --release: {}", b.summary());
    let (rebuilt, _) = released_executable(&pkg, "gate");
    let r = verify(&pkg, &rebuilt, &old_artifact);
    refused_at(&r, 7);
}

#[test]
#[ignore = "enabled by lane L11: the partial field of the Ofuda (also L4 partial, L10b)"]
fn a_function_removed_from_partial() {
    let (_d, pkg, o, a) = released("svc-gate-partial");
    tampered_at_4("main::draw removed from partial", &o, &pkg, &a, |v| {
        v["partial"].as_array_mut().unwrap().retain(|f| f != "main::draw");
    });
}

/// A 0.1 reader refuses a 0.2 certificate in its strict decoder (an unknown field, step 1,
/// `O0603`). The 0.1 `kamotsu` is named by `KAMOTSU_01` (the release build of the 0.1
/// toolchain); the test fails, naming the variable, when it is not set.
#[test]
#[ignore = "enabled by lane L11: 0.2 certificates (also L10b); set KAMOTSU_01 to a 0.1 kamotsu"]
fn a_02_certificate_given_to_a_01_reader() {
    let old = std::env::var("KAMOTSU_01").expect("KAMOTSU_01 must name the 0.1 kamotsu");
    let (_d, pkg, o, a) = released("svc-gate-01-reader");
    let out = std::process::Command::new(old)
        .current_dir(&pkg)
        .args(["--message-format", "json", "verify", o.to_str().unwrap(), a.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{}", String::from_utf8_lossy(&out.stdout));
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("O0603"), "the strict decoder must refuse the unknown 0.2 fields: {text}");
    assert!(text.contains("refused at verification step 1"), "{text}");
}

/// ch. 05 §11.1 and D-193: a 0.2 package that asks for the 0.1 proof profile is refused
/// with `O0920` before any build step (no target directory appears).
#[test]
fn a_02_package_with_the_01_profile() {
    let d = Dir::new("svc-gate-o0920");
    copy_package(&gate_src(), d.path());
    edit(&d.path().join("Kamotsu.toml"), "proof_profile = \"makoto-linear/4\"", "proof_profile = \"makoto-linear/3\"");
    for args in [&["check"][..], &["build"], &["build", "--release", "--unreviewed"]] {
        let r = k(d.path(), args);
        assert_eq!(r.code, 1, "{args:?}: {}", r.summary());
        assert!(r.has_error("O0920"), "{args:?}: {}", r.summary());
        assert!(!d.path().join("target").exists(), "{args:?}: O0920 must precede every build step");
    }
}

#[test]
fn ignored_tests_name_their_lane() {
    let lanes = services_common::assert_lane_reasons(include_str!("services_gate.rs"));
    assert!(lanes.contains("L11"), "{lanes:?}");
}

/// Use the strict services manifest, granting just the effects of this fixture.
fn host_package(name: &str, source: &str, effects: &[&str]) -> Dir {
    let d = Dir::new(name);
    let pkg = d.path();
    std::fs::create_dir(pkg.join("src")).unwrap();
    std::fs::write(pkg.join("src/main.mkt"), source).unwrap();
    let gate = std::fs::read_to_string(gate_src().join("Kamotsu.toml")).unwrap();
    let (header, _) = gate.split_once("[capabilities]").unwrap();
    let mut manifest = format!("{header}[capabilities]\n");
    for effect in effects {
        manifest.push_str(&format!("{effect} = true\n"));
    }
    std::fs::write(pkg.join("Kamotsu.toml"), manifest).unwrap();
    std::fs::write(pkg.join("Kotowari.toml"), format!("[capabilities]\nallow = {effects:?}\n")).unwrap();
    d
}

const FILES: &str = include_str!("fixtures/services_gate/files.mkt");

#[test]
fn host_ranges_and_write_windows_do_not_guarantee_success() {
    use services_common::{open_anywhere, open_exactly, Item};
    for (name, source, grants) in [
        ("svc-ranges", include_str!("fixtures/services_gate/host_contracts.mkt"), &["fs", "net"][..]),
        ("svc-files", FILES, &["fs"][..]),
    ] {
        let d = host_package(name, source, grants);
        let r = k(d.path(), &["check"]);
        assert_eq!(r.code, 0, "{}", r.summary());
    }

    // A status contract permits a failed handshake even on a valid stream.
    let tls = include_str!("fixtures/services_gate/host_contracts.mkt")
        .replace("assert -4095 <= server && server <= 0;", "assert server == 0;");
    let server = host_package("svc-tls-failure", &tls, &["fs", "net"]);
    open_exactly(server.path(), &[open_anywhere(Item::Is("tls_calls"), "assert")]);

    // The valid window promises neither a full write nor the value returned by a read.
    let changed = FILES.replace("assert h != 0;", "assert h > 0;")
        .replace("assert w <= 1;", "assert w == 1;")
        .replace("assert b[0] == 7 && b[2] == 7;", "assert b[1] == 37;");
    let d = host_package("svc-false", &changed, &["fs"]);
    let failure = open_anywhere(Item::Is("main"), "assert");
    open_exactly(d.path(), &[failure.clone(), failure.clone(), failure]);
}

#[test]
#[ignore = "enabled by lane L10b: file window contracts and the host release tools"]
fn file_window_release_and_independent_replay() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let d = host_package("svc-file-release", FILES, &["fs"]);
    let pkg = d.path();
    let r = k(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 0, "{}", r.summary());
    let (o, a) = released_executable(pkg, "gate");
    let r = verify(pkg, &o, &a);
    assert_eq!(r.code, 0, "{}", r.summary());
    assert!(std::process::Command::new(&a).status().unwrap().success());
    let original = std::fs::read(&o).unwrap();
    let binary = std::fs::read(&a).unwrap();
    let lock = std::fs::read(pkg.join("Kamotsu.lock")).unwrap();
    let evidence = |path: &Path| {
        std::fs::read_dir(path).unwrap().map(|entry| {
            let file = entry.unwrap();
            (file.file_name(), std::fs::read(file.path()).unwrap())
        }).collect::<std::collections::BTreeMap<_, _>>()
    };
    let witnesses = evidence(&o.with_extension("evidence"));
    assert_eq!(witnesses.len(), 8);
    std::fs::rename(pkg.join("target"), pkg.join("first-build")).unwrap();
    let r = k(pkg, &["build", "--release", "--locked", "--unreviewed"]);
    assert_eq!(r.code, 0, "{}", r.summary());
    let (o, a) = released_executable(pkg, "gate");
    assert_eq!(original, std::fs::read(&o).unwrap());
    assert_eq!(binary, std::fs::read(&a).unwrap());
    assert_eq!(lock, std::fs::read(pkg.join("Kamotsu.lock")).unwrap());
    assert_eq!(witnesses, evidence(&o.with_extension("evidence")));
    tampered_at_4("changed read window", &o, pkg, &a, |v| {
        let entries = v["intrinsics"].as_array_mut().unwrap();
        let write = entries.iter().find(|e| e["name"] == "os_write").unwrap()["contract"].clone();
        let read = entries.iter_mut().find(|e| e["name"] == "os_read_at").unwrap();
        assert_ne!(read["contract"], write);
        read["contract"] = write;
    });

    // Rehash the altered witness so verification must check the arithmetic itself.
    let mut receipt = ofuda_json(&o);
    let entry = &mut receipt["obligations"][0];
    assert_eq!(entry["class"], "assert");
    let old: makoto_base::Digest = entry["evidence"].as_str().unwrap().parse().unwrap();
    let bundle = o.with_extension("evidence");
    let mut witness = ofuda_json(&bundle.join(old.to_hex()));
    assert!(!witness["weights"].as_array().unwrap().is_empty());
    witness["weights"] = json!([]);
    let bytes = to_canonical(&witness).unwrap();
    let changed = digest(DigestKind::Evidence, bytes.as_bytes());
    std::fs::write(bundle.join(changed.to_hex()), bytes).unwrap();
    std::fs::remove_file(bundle.join(old.to_hex())).unwrap();
    entry["evidence"] = json!(changed.to_string());
    write_canonical(&o, &receipt);
    refused_at(&verify(pkg, &o, &a), 5);
}

#[test]
#[ignore = "enabled by lane L10b: deterministic checked suites with native host tools"]
fn world_inputs_restart_for_each_checked_case() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let source = include_str!("fixtures/services_gate/world.mkt");
    let d = host_package("svc-world", source, &["rand", "time", "env", "io", "alloc", "thread"]);
    let path = d.path().join("world.json");
    let args = ["test", "--native", "--world", path.to_str().unwrap()];
    let mut world = json!({
        "env": {"MODE": "aébc", "A": "#"}, "args": ["x\0#", "oversize"],
        "steady_ms": [1234, 1], "unix_ms": [6543, 8765], "random_hex": "0001ff0203"
    });
    for invalid_environment in [false, true] {
        if invalid_environment {
            world["env"]["MODE"] = json!("a\0ébc");
        }
        write_canonical(&path, &world);
        let r = k(d.path(), &args);
        assert_eq!(r.code, 0, "{}", r.summary());
        let native: Vec<_> = r.messages.iter().filter(|m| m["kind"] == "test" && m["mode"] == "native").collect();
        assert_eq!(native.len(), 2, "{}", r.summary());
        assert!(native.iter().all(|m| m["passed"] == true && m["skipped"] == false));
    }
    world["random_hex"] = json!("0001ff02");
    write_canonical(&path, &world);
    let r = k(d.path(), &args);
    assert_eq!(r.code, 3, "{}", r.summary());
    assert!(!r.messages.iter().any(|m| m["mode"] == "native"));
}
