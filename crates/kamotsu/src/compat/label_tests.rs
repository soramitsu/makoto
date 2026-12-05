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
    let got = label(&old, &new, &root).unwrap();
    assert_eq!((got.label, got.certificate), (Label::CertifiedCompatible, Some(cert.id())));
    assert_eq!(label(&new, &old, &root).unwrap().label, Label::Unchecked);
    for i in 1..=15 {
        fs::create_dir(dir.join(format!("{i:064x}"))).unwrap();
    }
    let got = label(&old, &new, &root).unwrap();
    assert_eq!((got.label, got.certificate, got.reason.as_deref()),
        (Label::Unchecked, None, Some("too many certificates")));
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
