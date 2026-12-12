//! End-to-end qualification of a well-founded native certificate, including
//! mutations which retain a valid hash, bundle and Ofuda reference.
mod common;
use common::{kamotsu_without_lean, Dir};
use makoto_base::{digest, to_canonical, Digest, DigestKind};
use serde_json::{json, Value};
use std::{fs, path::Path};

const ARTIFACT: &str = "target/release/arrayinduction";
const OFUDA: &str = "target/release/arrayinduction.ofuda";
const ID: &str = "arrays::a#d.refinement.1";

fn package(d: &Path, decrement: i64) {
    fs::create_dir(d.join("src")).unwrap();
    fs::write(
        d.join("Kamotsu.toml"),
        r#"[package]
name = "arrayinduction"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["arrays"]
"#,
    )
    .unwrap();
    fs::write(
        d.join("src/arrays.mkt"),
        r#"pub fn check(n: u32) -> u32 {
    assert a(n as int).len() == 3;
    n
}
"#,
    )
    .unwrap();
    fs::write(
        d.join("src/arrays.spec.mkt"),
        format!(
            r#"spec fn a(n: int) -> [u8; 3] requires n >= 0 decreases n {{
    if n == 0 {{ [0u8; 3] }} else {{ a(n - {decrement}).update(0, 0) }}
}}

pub fn check(n: u32) -> u32 ensures result == n;
example check(1) == 1;
example check(1) != 2;
"#
        ),
    )
    .unwrap();
}

#[test]
fn independently_replayed_induction_requires_every_nonrecursive_leaf_and_its_weights() {
    let dir = Dir::new("induction");
    let d = dir.path();
    package(d, 1);
    let build = kamotsu_without_lean(d, &["build", "--release", "--unreviewed", "--native-proofs"]);
    assert_eq!(build.code, 0, "{}", build.summary());
    let verify = || kamotsu_without_lean(d, &["verify", "--unreviewed", OFUDA, ARTIFACT]);
    let run = verify();
    assert_eq!(run.code, 0, "{}", run.summary());

    let cert = d.join(OFUDA);
    let bytes = fs::read(&cert).unwrap();
    let original: Value = serde_json::from_slice(&bytes).unwrap();
    let obligations = original["obligations"].as_array().unwrap();
    let i = obligations.iter().position(|o| o["id"] == ID).unwrap();
    let key: Digest = obligations[i]["evidence"]
        .as_str()
        .unwrap()
        .parse()
        .unwrap();
    let bundle = d.join("target/release/arrayinduction.evidence");
    let entry = bundle.join(key.to_hex());
    let evidence = fs::read(&entry).unwrap();
    let selected: Value = serde_json::from_slice(&evidence).unwrap();
    assert_eq!(selected["translation"], "induction");
    assert!(selected["components"].as_array().unwrap().len() > 2);
    fs::remove_file(&entry).unwrap();
    for mutation in ["missing component", "circular component", "missing witness"] {
        let mut changed = selected.clone();
        match mutation {
            "missing component" => {
                changed["components"].as_array_mut().unwrap().pop();
            }
            "circular component" => changed["components"][0] = json!("induction"),
            "missing witness" => {
                changed["weights"].as_array_mut().unwrap().pop();
            }
            _ => unreachable!(),
        }
        let encoded = to_canonical(&changed).unwrap().into_bytes();
        let hash = digest(DigestKind::Evidence, &encoded);
        let file = bundle.join(hash.to_hex());
        fs::write(&file, encoded).unwrap();
        let mut envelope = original.clone();
        envelope["obligations"][i]["evidence"] = json!(hash.to_string());
        fs::write(&cert, to_canonical(&envelope).unwrap()).unwrap();
        let refused = verify();
        assert_eq!(refused.code, 1, "{mutation}: {}", refused.summary());
        assert!(
            refused.messages_of("K0402").iter().any(|m| m.contains(ID)),
            "{mutation}: {}",
            refused.summary()
        );
        fs::remove_file(file).unwrap();
    }
}

#[test]
fn termination_alone_does_not_establish_the_smaller_calls_domain_or_result_wellformedness() {
    let dir = Dir::new("induction-domain");
    package(dir.path(), 2);
    // At n=1 the model executes a(-1), whose canonical default is [].
    let refused = kamotsu_without_lean(dir.path(), &["build", "--release", "--unreviewed", "--native-proofs"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    let open = refused.messages_of("K0201");
    assert!(open.iter().any(|m| m.contains(ID)), "{}", refused.summary());
    assert!(
        open.iter().any(|m| m.contains("arrays::check#s0.assert.1")),
        "{}",
        refused.summary()
    );
    assert!(!dir.path().join(OFUDA).exists());
}
