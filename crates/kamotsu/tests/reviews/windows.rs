//! Exercise detached reviews on disposable PE releases. Neither these test keys nor the
//! stricter package policies belong to the fixtures exported for the machine audit.
use super::*;

#[test]
fn qualification_requires_llvm() {
    common::assert_qualifications(
        &["windows_review::executable_review_quorum"],
        &[&common::NATIVE_RELEASE_TOOLS],
    );
}

fn fixture(name: &str) -> std::path::PathBuf {
    let parent = if matches!(name, "octet" | "pair" | "workspace") {
        "formal/native/windows/fixtures"
    } else {
        "examples"
    };
    common::repo().join(parent).join(name)
}

#[test]
fn input_and_scratch_contracts_are_sealed() {
    for name in ["octet", "workspace", "pair"] {
        let tmp = Dir::new(name);
        copy_package(&fixture(name), tmp.path());
        let pin = review(tmp.path());
        let spec = tmp.path().join("src/main.spec.mkt");
        let mut bytes = fs::read(&spec).unwrap();
        bytes.extend_from_slice(b"\n// Changed review subject\n");
        fs::write(&spec, bytes).unwrap();
        refused(k(tmp.path(), &["review", "--expect-review", &pin]));

        // A private entry alone still has no subject to sign.
        fs::remove_file(spec).unwrap();
        fs::write(tmp.path().join("src/main.mkt"), "fn main() {}\n").unwrap();
        let run = k(tmp.path(), &["review", "--write", "payload.json"]);
        assert!(run
            .summary()
            .contains("requires a sealed public executable declaration"));
        refused(run);
        assert!(!tmp.path().join("payload.json").exists());
    }
}

#[test]
fn workspace_cannot_discard_a_byte_during_recursion() {
    let tmp = Dir::new("workspace");
    copy_package(&fixture("workspace"), tmp.path());
    let pin = review(tmp.path());
    let check = ["check", "--expect-review", &pin];
    ok(k(tmp.path(), &check));
    // The zero-filled entry still returns 36 and all writes are unchanged.
    edit(
        &tmp.path().join("src/main.mkt"),
        "accumulate(prior, subtotal)",
        "accumulate(0, subtotal)",
    );
    let changed = k(tmp.path(), &check);
    assert_eq!(changed.code, 1, "{}", changed.summary());
    assert!(
        changed.has_error("K0201") && changed.summary().contains("main::visit#"),
        "{}",
        changed.summary()
    );
}

#[test]
#[ignore = "requires the host native release tools"]
fn executable_review_quorum() {
    common::require(&[&common::NATIVE_RELEASE_TOOLS]);
    for (name, count) in [
        ("transfer", 28),
        ("search", 53),
        ("divrem", 42),
        ("mask", 11),
        ("codec", 52),
        ("fill", 54),
        ("ledger", 77),
        ("octet", 11),
        ("pair", 20),
        ("workspace", 80),
    ] {
        qualify(name, count);
    }
}

fn qualify(name: &str, count: usize) {
    // Raising the threshold changes the signed subject. A signature created here
    // cannot authorize the original package, even under this test verifier policy.
    let snapshot = Dir::new("review-snapshot");
    let source = snapshot.path();
    copy_package(&fixture(name), source);
    let policy = source.join("Kotowari.toml");
    if name == "transfer" {
        edit(
            &policy,
            "review_attestations = 0",
            "review_attestations = 2",
        );
    } else {
        fs::write(&policy, "[specification]\nreview_attestations = 2\n").unwrap();
    }
    let subject = ok(k(source, &["review", "--write", "payload.json"]));
    let pin = &subject.record("review").unwrap()["digest"];
    let bytes = fs::read(source.join("payload.json")).unwrap();
    assert_eq!(
        pin,
        &makoto_base::digest(makoto_base::DigestKind::Review, &bytes).to_string()
    );

    let candidate = Dir::new(name);
    let pkg = candidate.path();
    copy_package(source, pkg);
    let run = |args: &[&str]| {
        common::kamotsu_env(
            pkg,
            args,
            &[("PATH", ""), ("KAMOTSU_EVIDENCE_CACHE", "off")],
        )
    };
    let keys = [
        SigningKey::from_bytes(&[7; 32]),
        SigningKey::from_bytes(&[8; 32]),
    ];
    let [a, b] = keys
        .each_ref()
        .map(|key| Digest(key.verifying_key().to_bytes()).to_hex());
    let trust = Dir::new("test-reviewers");
    let verifier = trust.path().join("verifier.toml");
    fs::write(
        &verifier,
        format!("[specification]\nreviewers = ['ed25519:{a}', 'ed25519:{b}']\n"),
    )
    .unwrap();
    let approvals = [
        "--policy",
        verifier.to_str().unwrap(),
        "--reviews",
        trust.path().to_str().unwrap(),
    ];
    let signed = |args: &[&str]| run(&[args, &approvals].concat());
    let checked = |run: Run, kind: &str| {
        let result = ok(run);
        let review = result.record("review-verified").unwrap();
        assert_eq!(&review["digest"], pin);
        assert_eq!(review["required"], 2);
        let reviewers = review["reviewers"].as_array().unwrap();
        assert_eq!(reviewers.len(), 2);
        for key in [&a, &b] {
            assert!(reviewers.iter().any(|r| r == &format!("ed25519:{key}")));
        }
        let published = result.record(kind).unwrap();
        assert_eq!(published["reviewed"], true);
        published.clone()
    };
    let build = ["build", "--release", "--native-proofs"];
    let locked = ["build", "--release", "--locked"];
    let sig_a = trust.path().join(format!("{a}.sig"));
    let sig_b = trust.path().join(format!("{b}.sig"));
    refused(run(&[
        "build",
        "--release",
        "--native-proofs",
        "--unreviewed",
    ]));
    fs::write(&sig_a, keys[0].sign(&bytes).to_bytes()).unwrap();
    refused(signed(&build));
    fs::copy(&sig_a, &sig_b).unwrap();
    refused(signed(&build));
    assert!(!pkg.join("target/release").exists());

    let second = keys[1].sign(&bytes).to_bytes();
    fs::write(&sig_b, second).unwrap();
    let release = checked(signed(&build), "release");
    assert_eq!(release["obligations"], count);
    let dir = Path::new(release["generation"].as_str().unwrap());
    let cert = dir.join(format!("{name}.ofuda"));
    let exe = dir.join(format!("{name}.exe"));
    let verify = ["verify", cert.to_str().unwrap(), exe.to_str().unwrap()];
    let accepted = checked(signed(&verify), "verify");
    assert_eq!(accepted["outcome"], "accepted");
    for field in ["ofuda", "artifact"] {
        assert_eq!(release[field], accepted[field]);
    }

    fs::remove_file(&sig_b).unwrap();
    refused(signed(&verify));
    refused(signed(&locked));
    refused(run(&[&verify[..], &["--unreviewed"]].concat()));
    let mut changed = bytes;
    changed.push(b'\n');
    fs::write(&sig_b, keys[1].sign(&changed).to_bytes()).unwrap();
    refused(signed(&verify));
    fs::write(&sig_b, second).unwrap();
    let lock = fs::read(pkg.join("Kamotsu.lock")).unwrap();
    fs::rename(pkg.join("target"), pkg.join("first-build")).unwrap();
    assert_eq!(release, checked(signed(&locked), "release"));
    assert_eq!(accepted, checked(signed(&verify), "verify"));
    assert_eq!(lock, fs::read(pkg.join("Kamotsu.lock")).unwrap());
}
