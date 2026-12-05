use super::certificate::{pair_dir, Evidence};
use super::decision::Pair;
use super::{label, proof, surface, Label};
use crate::native::WorkDir;
use crate::package::frozen::{freeze, Frozen};
use serde_json::json;
use std::fs;
use std::path::Path;

fn library(dir: &Path, source: &str) -> Frozen {
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("Kamotsu.toml"), "[package]\nname='sample'\nversion='1.0.0'\nedition='2027'\n[toolchain]\nmakoto='0.1.0'\n[library]\nmodules=['api']\n").unwrap();
    fs::write(dir.join("src/api.mkt"), source).unwrap();
    freeze(dir, None).unwrap()
}

fn prepare<'a>(old: &'a Frozen, new: &'a Frozen, control: &Path) -> Pair<'a> {
    Pair::new(old, new, old.compile(control).unwrap(), new.compile(control).unwrap()).unwrap()
}

#[test]
fn missing_rejected_and_overfull_directories() {
    let d = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = d.path().join("certificates");
    let old = library(&d.path().join("old"), "pub const K: u8 = 1;");
    let new = library(&d.path().join("new"), "pub const K: u8 = 1; // edit");
    assert_eq!(label(&old, &new, &root).unwrap().label, Label::Unchecked);
    let dir = pair_dir(&root, old.id, new.id);
    let invalid = dir.join("0".repeat(64));
    fs::create_dir_all(&invalid).unwrap();
    fs::write(invalid.join("record.json"), b"{}").unwrap();
    let got = label(&old, &new, &root).unwrap();
    assert_eq!((got.label, got.certificate), (Label::Unchecked, None));

    let cert = prepare(&old, &new, d.path()).issue().unwrap_or_else(|_| panic!("green failed"));
    cert.publish(&root, old.id, new.id).unwrap();
    fs::write(dir.join(".DS_Store"), []).unwrap();
    for i in 0..40 {
        // These are 64 hex digits, but the upper-case F rules them out.
        fs::write(dir.join(format!("F{i:063x}")), []).unwrap();
    }
    let got = label(&old, &new, &root).unwrap();
    assert_eq!((got.label, got.certificate), (Label::CertifiedCompatible, Some(cert.id())));
    assert_eq!(label(&new, &old, &root).unwrap().label, Label::Unchecked);
    for i in 1..=14 {
        fs::create_dir(dir.join(format!("{i:064x}"))).unwrap();
    }
    assert_eq!(label(&old, &new, &root).unwrap().certificate, Some(cert.id()));
    fs::create_dir(dir.join(format!("{:064x}", 15))).unwrap();
    let got = label(&old, &new, &root).unwrap();
    assert_eq!((got.label, got.certificate, got.reason.as_deref()),
        (Label::Unchecked, None, Some("too many certificates")));
}

#[test]
fn pair_directory_scan_limit_counts_stray_entries() {
    let d = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = d.path().join("certificates");
    let old = library(&d.path().join("old"), "pub const K: u8 = 1;");
    let new = library(&d.path().join("new"), "pub const K: u8 = 1; // edit");
    let dir = pair_dir(&root, old.id, new.id);
    fs::create_dir_all(&dir).unwrap();
    for i in 0..super::MAX_PAIR_ENTRIES {
        fs::write(dir.join(i.to_string()), []).unwrap();
    }
    assert_eq!(label(&old, &new, &root).unwrap().reason.as_deref(), Some("no certificate"));
    fs::write(dir.join(".DS_Store"), []).unwrap();
    let got = label(&old, &new, &root).unwrap();
    assert_eq!((got.label, got.certificate, got.reason.as_deref()),
        (Label::Unchecked, None, Some("too many directory entries")));
}

#[test]
fn smallest_valid_digest_among_replayed_public_counterexamples() {
    let d = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = d.path().join("certificates");
    let old = library(&d.path().join("old"), "pub spec fn rate(x: int) -> int { x }");
    let new = library(&d.path().join("new"), "pub spec fn rate(x: int) -> int { x + 1 }");
    let a = old.compile(d.path()).unwrap();
    let b = new.compile(d.path()).unwrap();
    let delta = surface::compare(&old, &a, &new, &b).unwrap();
    let ctx = proof::context(&a, &surface::owners(&old), &b, &surface::owners(&new), &delta).unwrap();
    let pair = Pair::new(&old, &new, a, b).unwrap();
    let mut cert = pair.issue().unwrap_or_else(|_| panic!("red failed"));
    pair.verify(&cert).unwrap();
    let first = cert.id();
    cert.publish(&root, old.id, new.id).unwrap();
    // The same universal equality also fails at a different, checked integer.
    let goal = cert.record.finding["goal"].as_str().unwrap();
    let witness = if cert.record.finding["bindings"] == json!(["1"]) { json!("2") } else { json!("1") };
    let closed = proof::refutation(&ctx, goal, std::slice::from_ref(&witness)).unwrap();
    let phase = proof::Phase::comparison(&closed).unwrap();
    let mut ev = Evidence::default();
    ev.append("refutation", &phase, 0, phase.produce(0).unwrap());
    let old_refutation = cert.record.goals.pop().unwrap();
    assert_eq!(old_refutation.0, "refutation");
    cert.objects.remove(&old_refutation.3);
    cert.record.goals.extend(ev.rows);
    cert.objects.extend(ev.objects);
    cert.record.finding["bindings"] = json!([witness]);
    cert.record.bases.insert("refutation".into(), phase.base);
    pair.verify(&cert).unwrap();
    let second = cert.id();
    assert_ne!(first, second);
    cert.publish(&root, old.id, new.id).unwrap();
    let got = label(&old, &new, &root).unwrap();
    assert_eq!((got.label, got.certificate), (Label::CertifiedIncompatible, Some(first.min(second))));
}

#[test]
fn replay_and_label_reject_green_below_the_clients_example_floor() {
    let d = WorkDir::create(&std::env::temp_dir()).unwrap();
    let with_spec = |name: &str, body: &str, spec: &str| {
        let dir = d.path().join(name);
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(dir.join("src/api.spec.mkt"), spec).unwrap();
        library(&dir, body)
    };
    let body = "pub fn f() -> u8 { 1 }";
    let spec = "pub fn f() -> u8 ensures result >= 1; example f() == 1; example f() == 2; example f() != 0;";
    let old = with_spec("old", body, spec);
    let new = with_spec("new", &format!("{body}\npub fn g() -> u8 {{ 2 }}"),
        &format!("{spec}\npub fn g() -> u8 ensures result == 2; example g() == 2; example g() != 3;"));

    // Reconstruct the previously accepted green with this build's proof bytes.
    // Start with OLD's genuine baseline, toolchain and ordinary evidence.
    let mut cert = prepare(&old, &old, d.path()).issue().unwrap();
    cert.record.goals.retain(|r| r.0 == "old");
    cert.objects.retain(|id, _| cert.record.goals.iter().any(|r| r.3 == *id));
    let a = old.compile(d.path()).unwrap();
    let b = new.compile(d.path()).unwrap();
    let delta = surface::compare(&old, &a, &new, &b).unwrap();
    let ctx = proof::context(&a, &surface::owners(&old), &b, &surface::owners(&new), &delta).unwrap();
    let ordinary = proof::Phase::new(b.program(), crate::prove::generate_goals(&b).unwrap()).unwrap();
    let mut evidence = Evidence::default();
    for (name, phase) in [("new", ordinary), ("comparison", proof::Phase::comparison(&ctx).unwrap())] {
        cert.record.bases.insert(name.into(), phase.base);
        for i in 0..phase.generated.obligations.list.len() {
            evidence.append(name, &phase, i, phase.produce(i).unwrap());
        }
    }
    cert.record.goals.extend(evidence.rows);
    cert.objects.extend(evidence.objects);
    cert.record.to = json!(new.closure);
    let root = d.path().join("certificates");
    cert.publish(&root, old.id, new.id).unwrap();
    let record = pair_dir(&root, old.id, new.id).join(cert.id().to_hex()).join("record.json");
    let stored = super::Certificate::read(&record, old.id, new.id).unwrap();
    let pair = Pair::new(&old, &new, a, b).unwrap();
    let err = pair.verify(&stored).unwrap_err();
    assert!(matches!(&err, super::VerifyError::Rejected(reason) if
        reason.contains("api::g") && reason.contains("the policy requires 2")), "{err:?}");
    let got = label(&old, &new, &root).unwrap();
    assert_eq!((got.label, got.certificate, got.reason.as_deref()),
        (Label::Unchecked, None, Some("no valid certificate")));
}
