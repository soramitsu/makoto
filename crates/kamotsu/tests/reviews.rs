//! End-to-end human approval, including a change that preserves every goal ID.
mod common;
#[cfg(windows)]
#[path = "reviews/windows.rs"]
mod windows_review;

use common::{copy_package, edit, kamotsu_without_lean as k, transfer, Dir, Run};
use ed25519_dalek::{Signer, SigningKey};
use makoto_base::Digest;
use std::{fs, path::Path};

fn ok(r: Run) -> Run {
    assert_eq!(r.code, 0, "{}", r.summary());
    r
}

fn refused(r: Run) {
    assert_eq!(r.code, 1, "{}", r.summary());
    assert!(r.has_error("O0915"), "{}", r.summary());
}

fn review(pkg: &Path) -> String {
    ok(k(pkg, &["review"])).record("review").unwrap()["digest"]
        .as_str()
        .unwrap()
        .to_string()
}

fn example() -> Dir {
    let d = Dir::new("review-transfer");
    copy_package(&transfer(), d.path());
    d
}

#[test]
fn store_review_covers_the_linked_table_and_string_contracts() {
    let dir = Dir::new("review-kvstore");
    let pkg = dir.path();
    copy_package(&common::repo().join("examples/0.2/kvstore"), pkg);
    let pin = review(pkg);
    let run = ok(k(pkg, &["review", "--expect-review", &pin]));
    let interfaces = run.record("review").unwrap()["subject"]["interfaces"]
        .as_array()
        .unwrap();
    for module in ["kvstore", "collections", "string"] {
        assert!(
            interfaces.iter().any(|i| i["module"] == module),
            "{interfaces:?}"
        );
    }
    // The same API is independently reviewable in its own checkout.
    let lib = Dir::new("review-text");
    copy_package(&common::repo().join("std/text"), lib.path());
    let original = review(lib.path());
    edit(
        &lib.path().join("src/string.spec.mkt"),
        "ensures result == bytes(self).len()",
        "ensures result <= bytes(self).len()",
    );
    refused(k(lib.path(), &["review", "--expect-review", &original]));
    assert_ne!(original, review(lib.path()));
}

#[test]
fn the_review_pin_survives_implementation_edits_and_rejects_changed_behavior() {
    let old = example();
    let candidate = example();
    let pkg = candidate.path();
    let pin = review(old.path());
    let check = ["check", "--expect-review", &pin];
    let code = pkg.join("src/bank.mkt");
    edit(
        &code,
        "return false;\n    }\n    from",
        "return false;\n    }\n    // implementation only\n    from",
    );
    assert_eq!(
        ok(k(pkg, &check)).record("check").unwrap()["review_digest"],
        pin
    );
    assert_eq!(review(pkg), pin);
    edit(&code, "from < amount", "from <= amount");
    let bad = k(pkg, &check);
    assert!(bad.has_error("K0201"), "{}", bad.summary());
    edit(
        &pkg.join("src/bank.spec.mkt"),
        "old(from) >= amount",
        "old(from) > amount",
    );
    ok(k(pkg, &["test"]));
    let coverage = |dir| {
        let run = ok(k(dir, &["proof-coverage"]));
        let c = run.record("proof-coverage").unwrap();
        let count: u64 = c["translation_counts"]
            .as_object()
            .unwrap()
            .values()
            .map(|n| n.as_u64().unwrap())
            .sum();
        assert_eq!(count, 28);
        c["obligations"].as_array().unwrap().clone()
    };
    let (before, after) = (coverage(old.path()), coverage(pkg));
    assert_eq!(before.len(), after.len());
    let mut changed = 0;
    for (a, b) in before.iter().zip(&after) {
        assert_eq!(a["id"], b["id"]);
        assert_eq!(a["replayed"], b["replayed"]);
        assert!(a["goal_digest"].is_string());
        changed += usize::from(a["goal_digest"] != b["goal_digest"]);
    }
    assert_eq!(changed, 24);
    assert_ne!(review(pkg), pin);
    refused(k(pkg, &check));
    refused(k(
        pkg,
        &[
            "build",
            "--release",
            "--native-proofs",
            "--expect-review",
            &pin,
        ],
    ));
    let compare = k(
        pkg,
        &[
            "compat",
            "--from",
            old.path().to_str().unwrap(),
            "--to",
            ".",
        ],
    );
    assert_eq!(compare.code, 1, "{}", compare.summary());
    let record = compare.record("compat").unwrap();
    assert_eq!(record["verdict"], "incompatible");
    assert_eq!(record["interface_changes"][0]["module"], "bank");
    let ex = &record["counterexample"];
    assert_eq!(ex["values"][0]["name"], "from");
    assert_eq!(ex["values"][2]["name"], "amount");
    assert_eq!(ex["values"][3]["role"], "result");
    assert_eq!(ex["values"][4]["role"], "output");
    assert!(ex["old_clause"]
        .as_str()
        .unwrap()
        .contains("old(from) >= amount"));
}

fn library() -> Dir {
    let d = Dir::new("review-lib");
    let p = d.path();
    fs::create_dir(p.join("src")).unwrap();
    fs::write(p.join("Kamotsu.toml"),"[package]\nname='rates'\nversion='1.0.0'\nedition='2027'\n[toolchain]\nmakoto='0.1.0'\n[library]\nmodules=['api']\n").unwrap();
    fs::write(p.join("src/api.mkt"), "pub fn value() -> u8 { 7 }\n").unwrap();
    fs::write(
        p.join("src/api.spec.mkt"),
        "pub fn value() -> u8 ensures result == 7;\nexample value() == 7;\nexample value() != 8;\n",
    )
    .unwrap();
    fs::write(
        p.join("Kotowari.toml"),
        "[specification]\nreview_attestations = 1\n",
    )
    .unwrap();
    d
}

#[test]
fn release_and_verification_each_check_their_own_quorum_on_regenerated_bytes() {
    let d = library();
    let p = d.path();
    let approvals = p.join("approvals");
    fs::create_dir(&approvals).unwrap();
    // Deterministic test keys, never accepted by default.
    let keys = [
        SigningKey::from_bytes(&[7; 32]),
        SigningKey::from_bytes(&[8; 32]),
    ];
    let [a, b] = keys
        .each_ref()
        .map(|k| Digest(k.verifying_key().to_bytes()).to_hex());
    let policy = d.path().join("verifier.toml");
    fs::write(
        &policy,
        format!(
            "[specification]\nreview_attestations = 2\nreviewers = ['ed25519:{a}','ed25519:{b}']\n"
        ),
    )
    .unwrap();
    let write = ["review", "--write", "payload.json"];
    ok(k(p, &write));
    let bytes = fs::read(p.join("payload.json")).unwrap();
    refused(k(p, &write));
    let sig_a = approvals.join(format!("{a}.sig"));
    let sig_b = approvals.join(format!("{b}.sig"));
    let release = [
        "build",
        "--release",
        "--policy",
        "verifier.toml",
        "--reviews",
        "approvals",
    ];
    refused(k(p, &["build", "--release"]));
    refused(k(p, &["build", "--release", "--unreviewed"]));
    fs::write(&sig_a, keys[0].sign(&bytes).to_bytes()).unwrap();
    refused(k(p, &release));
    fs::copy(&sig_a, &sig_b).unwrap();
    refused(k(p, &release));
    assert!(!p.join("Kamotsu.lock").exists());
    fs::write(&sig_b, keys[1].sign(&bytes).to_bytes()).unwrap();
    let approved = ok(k(p, &release));
    assert_eq!(approved.record("review-verified").unwrap()["required"], 2);
    let path = p.join("target/release");
    let dir = if path.is_dir() {
        path
    } else {
        p.join("target/releases")
            .join(fs::read_to_string(path).unwrap().trim())
    };
    let artifact = dir.join("rates");
    let certificate = dir.join("rates.ofuda");
    let verify = [
        "verify",
        certificate.to_str().unwrap(),
        artifact.to_str().unwrap(),
        "--policy",
        "verifier.toml",
        "--reviews",
        "approvals",
    ];
    ok(k(p, &verify));
    refused(k(p, &verify[..5]));
    refused(k(p, &verify[..3]));
    refused(k(p, &[&verify[..3], &["--unreviewed"]].concat()));
    let before = fs::read(&certificate).unwrap();
    ok(k(p, &[&release[..], &["--locked"]].concat()));
    assert_eq!(before, fs::read(&certificate).unwrap());
    ok(k(p, &verify));
    fs::write(&sig_a, [0; 65]).unwrap();
    refused(k(p, &verify));
    fs::write(&sig_a, keys[0].sign(&bytes).to_bytes()).unwrap();
    edit(&p.join("src/api.mkt"), "{ 7 }", "{ 3 + 4 }");
    ok(k(p, &release));
    edit(
        &p.join("src/api.spec.mkt"),
        "ensures result == 7",
        "ensures result <= 7",
    );
    refused(k(p, &release));
    assert_ne!(
        review(p),
        makoto_base::digest(makoto_base::DigestKind::Review, &bytes).to_string()
    );
}

#[test]
fn review_is_never_vacuous_and_binds_the_policy() {
    let d = library();
    let p = d.path();
    let pin = review(p);
    edit(&p.join("Kotowari.toml"), "= 1", "= 0");
    refused(k(p, &["review", "--expect-review", &pin]));
    let spec = p.join("src/api.spec.mkt");
    fs::remove_file(spec).unwrap();
    refused(k(p, &["review"]));
    assert_eq!(k(p, &["check", "--reviews", "bogus"]).code, 2);
}

#[test]
fn removing_a_release_review_requirement_is_a_compatibility_break() {
    let approved = library();
    let proposed = library();
    edit(&proposed.path().join("Kotowari.toml"), "= 1", "= 0");
    let result = k(
        proposed.path(),
        &[
            "compat",
            "--from",
            approved.path().to_str().unwrap(),
            "--to",
            ".",
        ],
    );
    assert_eq!(result.code, 1, "{}", result.summary());
    let record = result.record("compat").unwrap();
    assert_eq!(
        record["break"]["rule"], "policy/review_attestations",
        "{record}"
    );
}

#[test]
fn inherent_method_review_binds_the_contract_and_survives_a_body_edit() {
    let dir = library();
    let p = dir.path();
    edit(&p.join("Kamotsu.toml"), "0.1.0", "0.2.0");
    let spec = p.join("src/api.spec.mkt");
    let implementation = p.join("src/api.mkt");
    fs::write(
        &spec,
        "pub struct Rate { pub n: u8 }\n\
         impl Rate { pub fn value(&self) -> u8 ensures result == self.n; }\n\
         example Rate::value(Rate { n: 7 }) == 7;\n\
         example Rate::value(Rate { n: 7 }) != 8;\n",
    )
    .unwrap();
    fs::write(
        &implementation,
        "impl Rate { pub fn value(&self) -> u8 { self.n } }\n",
    )
    .unwrap();
    let original = review(p);
    ok(k(p, &["check", "--expect-review", &original]));
    edit(&implementation, "{ self.n }", "{ let n = self.n; n }");
    assert_eq!(review(p), original);
    edit(&spec, "result == self.n", "result <= self.n");
    assert_ne!(review(p), original);
    refused(k(p, &["check", "--expect-review", &original]));
}

#[test]
fn trait_review_binds_specialized_contracts_and_their_logical_dependencies() {
    // Includes the default Clone, inherited u64 comparison, explicitly
    // restated Key comparison and generic clients of both implementations.
    let dir = Dir::new("trait-review");
    let p = dir.path();
    copy_package(&common::repo().join("examples/0.2/sorted"), p);
    let implementation = p.join("src/key.mkt");
    let original = review(p);
    let record = ok(k(p, &["review", "--expect-review", &original]));
    assert!(record.record("review").unwrap()["subject"]["trait_implementations"].is_string());
    edit(&implementation, "if self.major < other.major", "let a = self.major; if a < other.major");
    let body = fs::read_to_string(&implementation).unwrap();
    fs::write(&implementation, format!("spec fn minor(a: u32, b: u32) -> bool {{ a <= b }}\n{body}")).unwrap();
    assert_eq!(review(p), original, "executable edits and unrelated logical definitions");

    edit(&implementation, "a.minor <= b.minor", "minor(a.minor, b.minor)");
    let helper = review(p);
    assert_ne!(original, helper);
    edit(&implementation, "{ a <= b }", "{ a >= b }");
    assert_ne!(review(p), helper);
    refused(k(p, &["review", "--expect-review", &helper]));

    // Even a type-correct inline clause is not the declared contract.
    edit(&implementation, "== (self == other)", "== (self != other)");
    refused(k(p, &["review"]));
}

#[test]
fn a_trait_defined_only_in_an_implementation_is_not_a_sealed_declaration() {
    let dir = library();
    let p = dir.path();
    edit(&p.join("Kamotsu.toml"), "0.1.0", "0.2.0");
    let implementation = p.join("src/api.mkt");
    let spec = p.join("src/api.spec.mkt");
    let declaration = "pub trait Amount { fn read(&self) -> u8 ensures result == 7; }";
    let code = "pub fn value() -> u8 { 7 }\nimpl Amount for u8 { fn read(&self) -> u8 { 7 } }\n";
    fs::write(&implementation, format!("{declaration}\n{code}")).unwrap();
    refused(k(p, &["review"]));
    fs::write(&implementation, code).unwrap();
    let original = fs::read_to_string(&spec).unwrap();
    fs::write(&spec, format!("{declaration}\n{original}")).unwrap();
    let pin = review(p);
    edit(&spec, "read(&self) -> u8 ensures result == 7", "read(&self) -> u8 ensures result <= 7");
    assert_ne!(review(p), pin);
}

#[test]
fn a_comment_only_file_or_uninstantiated_unsealed_api_cannot_be_reviewed() {
    let dir = library();
    let p = dir.path();
    edit(&p.join("Kamotsu.toml"), "0.1.0", "0.2.0");
    let implementation = p.join("src/api.mkt");
    let spec = p.join("src/api.spec.mkt");
    let sealed = fs::read(&spec).unwrap();
    fs::write(&spec, "// no contract\n").unwrap();
    fs::write(&implementation, "fn value() -> u8 { 7 }\n").unwrap();
    refused(k(p, &["review"]));
    fs::write(&spec, sealed).unwrap();
    fs::write(&implementation, "pub fn value() -> u8 { 7 }\n").unwrap();
    let pin = review(p);
    fs::write(
        &implementation,
        "pub fn value() -> u8 { 7 }\npub fn spare<T>(x: T) -> T { x }\n",
    )
    .unwrap();
    refused(k(p, &["review"]));
    refused(k(p, &["check", "--expect-review", &pin]));
}

// Exercise the actual application requirement on disposable copies. These
// assertions are independent of both the edited spec and its review digest.
#[test]
fn transferring_the_exact_balance_including_zero_succeeds() {
    let package = example();
    let p = package.path();
    let path = p.join("src/main.mkt");
    let mut program = fs::read_to_string(&path).unwrap();
    program.push_str(
        r#"
#[test]
fn exact_balance() {
    let mut a: u64 = 3;
    let mut b: u64 = 5;
    let ok = transfer(&mut a, &mut b, 3);
    assert ok && a == 0 && b == 8;
    let zero = transfer(&mut a, &mut b, 0);
    assert zero && a == 0 && b == 8;
}
"#,
    );
    fs::write(path, program).unwrap();
    ok(k(p, &["test"]));
    edit(&p.join("src/bank.mkt"), "from < amount", "from <= amount");
    edit(
        &p.join("src/bank.spec.mkt"),
        "old(from) >= amount",
        "old(from) > amount",
    );
    let changed = k(p, &["test"]);
    assert_eq!(changed.code, 1, "{}", changed.summary());
    assert!(
        changed.has_error("K0201") && changed.summary().contains("exact_balance"),
        "{}",
        changed.summary()
    );
}

#[test]
fn ordinary_releases_and_verification_require_external_approval_even_at_zero() {
    let d = library();
    let p = d.path();
    edit(&p.join("Kotowari.toml"), "= 1", "= 0");
    let pin = review(p);
    refused(k(p, &["build", "--release"]));
    refused(k(p, &["build", "--release", "--expect-review", &pin]));
    assert!(!p.join("Kamotsu.lock").exists());
    assert!(!p.join("target/release").exists());
    let local = ok(k(p, &["build", "--release", "--unreviewed"]));
    assert_eq!(local.record("release").unwrap()["reviewed"], false);
    let dir = Path::new(
        local.record("release").unwrap()["generation"]
            .as_str()
            .unwrap(),
    );
    let (cert, artifact) = (dir.join("rates.ofuda"), dir.join("rates"));
    let verify = ["verify", cert.to_str().unwrap(), artifact.to_str().unwrap()];
    refused(k(p, &verify));
    let result = ok(k(p, &[&verify[..], &["--unreviewed"]].concat()));
    assert_eq!(result.record("verify").unwrap()["reviewed"], false);
    let key = SigningKey::from_bytes(&[12; 32]);
    let id = Digest(key.verifying_key().to_bytes()).to_hex();
    fs::write(
        p.join("trusted.toml"),
        format!("[specification]\nreviewers = ['ed25519:{id}']\n"),
    )
    .unwrap();
    ok(k(p, &["review", "--write", "payload.json"]));
    let sig = key.sign(&fs::read(p.join("payload.json")).unwrap());
    fs::write(p.join(format!("{id}.sig")), sig.to_bytes()).unwrap();
    let trust = ["--policy", "trusted.toml", "--reviews", "."];
    let release = [&["build", "--release"][..], &trust].concat();
    let signed = ok(k(p, &release));
    assert_eq!(signed.record("review-verified").unwrap()["required"], 1);
    assert_eq!(signed.record("release").unwrap()["reviewed"], true);
    let checked = ok(k(p, &[&verify[..], &trust].concat()));
    assert_eq!(checked.record("verify").unwrap()["reviewed"], true);
    assert_eq!(k(p, &[&release[..], &["--unreviewed"]].concat()).code, 2);
    assert_eq!(k(p, &["check", "--unreviewed"]).code, 2);
    edit(&p.join("src/api.mkt"), "{ 7 }", "{ 6 }");
    edit(&p.join("src/api.spec.mkt"), "result == 7", "result == 6");
    edit(&p.join("src/api.spec.mkt"), "value() == 7", "value() == 6");
    ok(k(p, &["check"]));
    refused(k(p, &release));
    refused(k(p, &["build", "--release"]));
}

#[test]
fn workspace_releases_require_independent_signatures_for_distinct_subjects() {
    let ws = Dir::new("review-workspace");
    let root = ws.path();
    fs::write(
        root.join("Kamotsu.workspace.toml"),
        "[workspace]\nmembers = ['one', 'two']\n",
    )
    .unwrap();
    let key = SigningKey::from_bytes(&[21; 32]);
    let id = Digest(key.verifying_key().to_bytes()).to_hex();
    fs::write(
        root.join("trusted.toml"),
        format!("[specification]\nreviewers = ['ed25519:{id}']\n"),
    )
    .unwrap();
    let mut signatures = Vec::new();
    for member in ["one", "two"] {
        let pkg = root.join(member);
        fs::create_dir(&pkg).unwrap();
        copy_package(library().path(), &pkg);
        edit(&pkg.join("Kamotsu.toml"), "'rates'", &format!("'{member}'"));
        let r = ok(k(&pkg, &["review", "--write", "payload.json"]));
        let pin: Digest = r.record("review").unwrap()["digest"]
            .as_str()
            .unwrap()
            .parse()
            .unwrap();
        let dir = root.join("approvals").join(pin.to_hex());
        fs::create_dir_all(&dir).unwrap();
        let sig = key.sign(&fs::read(pkg.join("payload.json")).unwrap());
        signatures.push((dir.join(format!("{id}.sig")), sig.to_bytes()));
    }
    let args = [
        "build",
        "--release",
        "--workspace",
        "--policy",
        "trusted.toml",
        "--reviews",
        "approvals",
    ];
    refused(k(
        root,
        &["build", "--release", "--workspace", "--unreviewed"],
    ));
    fs::write(&signatures[0].0, signatures[1].1).unwrap();
    fs::write(&signatures[1].0, signatures[0].1).unwrap();
    refused(k(root, &args));
    for (file, sig) in signatures {
        fs::write(file, sig).unwrap();
    }
    let result = ok(k(root, &args));
    assert_eq!(
        result
            .messages
            .iter()
            .filter(|r| r["kind"] == "review-verified")
            .count(),
        2
    );
    ok(k(root, &[&args[..], &["--locked"]].concat()));
}
