mod common;

use common::{copy_package, edit, kamotsu_without_lean as without_lean, release_directory, transfer, Dir, Run};
use makoto_base::{digest, to_canonical, Digest, DigestKind};
use serde_json::{json, Value};
use std::{
    fs,
    path::{Path, PathBuf},
};

const PROFILE: &str = "makoto-linear/3";

fn success(run: Run) -> Run {
    assert_eq!(run.code, 0, "{}", run.summary());
    run
}

fn compiler_refuses(run: Run, expected: &str) {
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(run.has_error("K0208"), "{}", run.summary());
    assert!(run.summary().contains(expected), "{}", run.summary());
}

fn read_json(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

/// The artifact a release test publishes. The goals, the lock, the Ofuda and the replay of
/// `kamotsu verify` take the same route for both, so each release test has two forms, and
/// each form is a test of its own with the artifact in its name. The library release needs
/// no native tool and runs on every host. The executable release is a qualification of the
/// host’s native release recipe: ignored by default, and a failure where the recipe does not resolve. Neither
/// stands in for the other on any host.
#[derive(Clone, Copy)]
enum Artifact {
    /// The example as it is: `src/main.mkt` built by the host’s C-to-Clang recipe.
    Executable,
    /// The example without `src/main.mkt`, as a source library of these modules. Its
    /// artifact is canonical Core. A library declares every module that has a file under
    /// `src/` or `proofs/`, so this lists all of the example's modules but `main`.
    Library(&'static [&'static str]),
}

impl Artifact {
    /// Turn the copy of an example at `pkg` into the package that releases this artifact.
    fn select(self, pkg: &Path) {
        let Artifact::Library(modules) = self else {
            return;
        };
        fs::remove_file(pkg.join("src/main.mkt")).unwrap();
        let manifest = pkg.join("Kamotsu.toml");
        let mut text = fs::read_to_string(&manifest).unwrap();
        let modules: Vec<String> = modules.iter().map(|module| format!("{module:?}")).collect();
        text.push_str(&format!(
            "\n[library]\nmodules = [{}]\n",
            modules.join(", ")
        ));
        fs::write(manifest, text).unwrap();
    }

    /// Release the package at `pkg` and return its Ofuda. The Ofuda says how the artifact
    /// is rebuilt, which differs between the two, so no test passes on the other artifact.
    fn release(self, pkg: &Path, name: &str) -> (Value, String, String) {
        success(without_lean(
            pkg,
            &["build", "--release", "--unreviewed", "--native-proofs"],
        ));
        let directory = release_directory(pkg);
        let cert = directory.join(format!("{name}.ofuda"));
        let artifact = if cfg!(windows) && matches!(self, Artifact::Executable) {
            directory.join(format!("{name}.exe"))
        } else {
            directory.join(name)
        };
        let ofuda = read_json(&cert);
        let codegen = &ofuda["codegen"];
        match self {
            Artifact::Executable => {
                assert_eq!(codegen["evidence_kind"], "trusted-native-rebuild");
                assert_eq!(codegen["recipe"]["id"], makoto_cgen::recipe::RECIPE_ID);
                assert_eq!(codegen["target"], makoto_cgen::recipe::TARGET_NAME);
            }
            Artifact::Library(_) => {
                assert_eq!(codegen["evidence_kind"], "canonical-core-rebuild");
            }
        }
        (ofuda, cert.to_str().unwrap().to_owned(), artifact.to_str().unwrap().to_owned())
    }
}

/// The modules of the transfer example as a library.
const TRANSFER_LIBRARY: Artifact = Artifact::Library(&["bank"]);

#[test]
fn native_qualifications_never_pass_without_the_native_tools() {
    common::assert_qualifications(&[
        "an_executable_release_binds_the_bytes_of_orphaned_lean_scripts",
        "an_executable_release_replays_witnesses_and_enforces_the_artifact_and_policy_gates",
        "search_executable_releases_and_rebuilds_without_lean",
        "divrem_executable_releases_and_rebuilds_without_lean",
        "mask_executable_releases_and_rebuilds_without_lean",
        "codec_executable_releases_and_rebuilds_without_lean",
        "fill_executable_releases_and_rebuilds_without_lean",
        "ledger_executable_releases_and_rebuilds_without_lean",
        "settlement_executable_replays_wide_products_without_lean",
        "trait_executable_rechecks_the_refinement_witness_without_lean",
    ], &[&common::NATIVE_RELEASE_TOOLS]);
}

const MAX_TOTAL: &str = "main::max_total#s2.assert.1";

#[test]
#[ignore = "requires the host native release tools; run with `-- --ignored`"]
fn trait_executable_rechecks_the_refinement_witness_without_lean() {
    common::require(&[&common::NATIVE_RELEASE_TOOLS]);
    let dir = Dir::new("trait-executable");
    let pkg = dir.path();
    let name = "s2_07_impl_requires_stronger";
    copy_package(&common::repo().join("crates/kamotsu/tests/fixtures/services").join(name), pkg);
    edit(&pkg.join("src/main.mkt"), "requires scale <= 10 // <- impl_contract", "requires scale <= 1000");
    let (ofuda, cert, artifact) = Artifact::Executable.release(pkg, name);
    assert_eq!(ofuda["toolchain"]["saniwa_profile"], "makoto-linear/4");
    let verify = success(without_lean(pkg, &["verify", "--unreviewed", &cert, &artifact]));
    assert_eq!(verify.record("verify").unwrap()["outcome"], "accepted");
    assert_locked_rebuild(pkg, &cert, &artifact);
    let id = "main::<main::Gauge as main::Meter>::reading#d.impl_contract.1";
    let obligations = ofuda["obligations"].as_array().unwrap();
    let index = obligations.iter().position(|o| o["id"] == id).unwrap();
    let changed = verify_changed_evidence_at(pkg, &cert, &artifact, index, |evidence| {
        assert_eq!(evidence["id"], id);
        let weights = evidence["weights"][0].as_array_mut().unwrap();
        assert!(weights.iter().any(|weight| weight.as_u64().unwrap() > 0));
        weights.fill(json!(0));
    });
    assert_evidence_refused(&changed, "rejected the arithmetic witness");
}

/// S2-32a as a library. Use a copied key, so establishing equal inputs
/// requires the H4 preparation instead of syntactic identity.
#[test]
fn x25519_library_anchors_the_generated_obligation_and_rechecks_the_guard() {
    let dir = Dir::new("x25519-library");
    let pkg = dir.path();
    let name = "s2_32a_x25519_deterministic";
    copy_package(&common::repo().join("crates/kamotsu/tests/fixtures/services").join(name), pkg);
    let body = r#"pub fn derive_twice(sk: [u8; 32]) -> i64 {
    let mut a: [u8; 32] = [0u8; 32];
    let mut b: [u8; 32] = [20u8; 32];
    let alias = sk;
    let r1: i64 = os_x25519_public(&sk, &mut a);
    let r2: i64 = os_x25519_public(&alias, &mut b);
    if r1 >= 0 && r2 >= 0 {
        assert a == b;
    }
    r1
}
"#;
    let first = body.lines().position(|line| line.contains("let r1:")).unwrap() + 1;
    fs::write(pkg.join("src/repeated.mkt"), body).unwrap();
    fs::write(pkg.join("src/repeated.spec.mkt"), r#"pub fn derive_twice(sk: [u8; 32]) -> i64
    ensures (-4095 <= result && result <= -1) || result == 32;

example derive_twice([1u8; 32]) == 32;
example derive_twice([1u8; 32]) != 31;
"#).unwrap();
    let library = Artifact::Library(&["repeated"]);
    library.select(pkg);
    let (ofuda, cert, artifact) = library.release(pkg, name);
    let obligations = ofuda["obligations"].as_array().unwrap();
    let helper = obligations.iter().find(|o| o["id"] == "__makoto_intrinsics::x25519_public_input#d.refinement.1").unwrap();
    assert!(helper["span"].as_str().unwrap().starts_with(&format!("src/repeated.mkt:{first}:")), "{helper}");
    let index = obligations.iter().position(|o| o["id"].as_str().unwrap().contains(".assert.")).unwrap();
    success(without_lean(pkg, &["verify", "--unreviewed", &cert, &artifact]));
    assert_locked_rebuild(pkg, &cert, &artifact);
    let changed = verify_changed_evidence_at(pkg, &cert, &artifact, index, |ev| {
        assert_eq!(ev["profile"], "makoto-linear/4-host-equality/1");
        assert_eq!(ev.as_object_mut().unwrap().remove("prepared"), Some(json!(true)));
    });
    assert_evidence_refused(&changed, "native evidence does not match the regenerated profile");
}

/// Exercise H2 and H3 for the other seven H4 operations. A source library
/// needs neither a cryptographic provider nor a native executable recipe.
#[test]
fn h4_library_replays_status_windows_and_invalid_buffer_refusals() {
    const CALLS: [(&str, usize); 7] = [
        ("argon2id", 32),
        ("bls_sign", 96),
        ("chacha_open", 5),
        ("chacha_seal", 21),
        ("mlkem768_decap", 32),
        ("mlkem768_public", 1184),
        ("x25519_shared", 32),
    ];
    let fixture = common::repo().join("crates/kamotsu/tests/fixtures/h4_contracts");
    let dir = Dir::new("h4-library");
    let pkg = dir.path();
    copy_package(&fixture, pkg);
    let (ofuda, cert, artifact) = Artifact::Library(&["windows"]).release(pkg, "h4_contracts");
    assert_eq!(ofuda["toolchain"]["saniwa_profile"], "makoto-linear/4");
    assert_eq!(ofuda["assumptions"], json!([]));
    assert_eq!(ofuda["capabilities"]["used"], json!([]));
    let intrinsics = ofuda["intrinsics"].as_array().unwrap();
    let obligations = ofuda["obligations"].as_array().unwrap();
    assert_eq!(intrinsics.len(), CALLS.len());
    assert_eq!(obligations.len(), 94);
    for (record, (op, _)) in intrinsics.iter().zip(CALLS) {
        assert_eq!(record["name"], format!("os_{op}"));
        let helper = format!("__makoto_intrinsics::{op}_input#d.refinement.1");
        assert!(obligations.iter().any(|o| o["id"] == helper), "{helper}");
    }
    let verify = success(without_lean(pkg, &["verify", "--unreviewed", &cert, &artifact]));
    assert_eq!(verify.record("verify").unwrap()["outcome"], "accepted");
    let evidence = || {
        fs::read_dir(Path::new(&cert).with_extension("evidence")).unwrap()
            .map(|entry| {
                let file = entry.unwrap();
                (file.file_name(), fs::read(file.path()).unwrap())
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let before = evidence();
    assert_eq!(before.len(), obligations.len());
    assert_locked_rebuild(pkg, &cert, &artifact);
    assert_eq!(before, evidence(), "locked rebuild changed the H4 evidence");

    let equality = obligations.iter().position(|o|
        o["id"].as_str().unwrap().starts_with("windows::repeated_sign#")
    ).unwrap();
    let changed = verify_changed_evidence_at(pkg, &cert, &artifact, equality, |ev| {
        assert_eq!(ev["profile"], "makoto-linear/4-crypto-equality/1");
        assert_eq!(ev.as_object_mut().unwrap().remove("prepared"), Some(json!(true)));
    });
    assert_evidence_refused(&changed, "native evidence does not match the regenerated profile");

    let id = "windows::bls_sign#s3.assert.1";
    let index = obligations.iter().position(|o| o["id"] == id).unwrap();
    let changed = verify_changed_evidence_at(pkg, &cert, &artifact, index, |ev| {
        assert_eq!(ev["id"], id);
        let row = ev["weights"][0].as_array_mut().unwrap();
        assert!(row.iter().any(|w| w.as_u64().unwrap() > 0));
        row.fill(json!(0));
    });
    assert_evidence_refused(&changed, "rejected the arithmetic witness");

    // On a fresh package, claim a wrong success count, preservation of the
    // last writable byte, and success with an undersized output. Every
    // operation must fail at exactly those assertions.
    let mutant = Dir::new("h4-false");
    let pkg = mutant.path();
    copy_package(&fixture, pkg);
    let file = pkg.join("src/windows.mkt");
    let mut source = fs::read_to_string(&file).unwrap()
        .replace("assert refused < 0;", "assert refused >= 0;");
    let mut expected = Vec::new();
    for (op, n) in CALLS {
        source = source.replace(&format!("status == {n};"), "status == 0;")
            .replace(&format!("assert out[{n}]"), &format!("assert out[{}]", n - 1));
        for statement in [3, 4, 8] {
            expected.push(format!("windows::{op}#s{statement}.assert.1"));
        }
    }
    fs::write(file, source).unwrap();
    let rejected = without_lean(pkg, &["build", "--release", "--unreviewed", "--native-proofs"]);
    assert_eq!(rejected.code, 1, "{}", rejected.summary());
    assert!(rejected.has_error("K0301"), "{}", rejected.summary());
    let mut open: Vec<_> = rejected.messages_of("K0201").iter()
        .map(|m| m.split('`').nth(1).unwrap().to_owned())
        .collect();
    open.sort();
    assert_eq!(open, expected, "{}", rejected.summary());
    assert!(!pkg.join("target/release").exists());
}

#[test]
fn settlement_rejects_an_off_by_one_product() {
    let dir = Dir::new("settlement-false");
    let pkg = dir.path();
    copy_package(&common::repo().join("examples/0.2/settlement"), pkg);
    let measured = success(without_lean(pkg, &["proof-coverage"]));
    let obligations = measured.record("proof-coverage").unwrap()["obligations"].as_array().unwrap();
    assert_eq!(obligations.len(), 6);
    assert!(obligations.iter().all(|o| o["replayed"] == true));
    edit(&pkg.join("src/main.mkt"),
        "assert v == 340282366920938463426481119284349108225u128;",
        "assert v == 340282366920938463426481119284349108224u128;");
    compiler_refuses(without_lean(pkg, &["check"]), MAX_TOTAL);
    let release = without_lean(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(release.code, 1, "{}", release.summary());
    assert!(release.has_error("K0301") && release.summary().contains(MAX_TOTAL), "{}", release.summary());
    assert!(!pkg.join("target/release").exists());
}

#[test]
#[ignore = "requires the host native release tools; run with `-- --ignored`"]
fn settlement_executable_replays_wide_products_without_lean() {
    common::require(&[&common::NATIVE_RELEASE_TOOLS]);
    let dir = Dir::new("settlement-executable");
    let pkg = dir.path();
    copy_package(&common::repo().join("examples/0.2/settlement"), pkg);
    let (ofuda, cert, artifact) = Artifact::Executable.release(pkg, "settlement");
    assert_eq!(ofuda["toolchain"]["saniwa_profile"], "makoto-linear/4");
    let verify = success(without_lean(pkg, &["verify", "--unreviewed", &cert, &artifact]));
    assert_eq!(verify.record("verify").unwrap()["outcome"], "accepted");
    assert_locked_rebuild(pkg, &cert, &artifact);
    assert!(std::process::Command::new(&artifact).current_dir(pkg).status().unwrap().success());
    let index = ofuda["obligations"].as_array().unwrap().iter().position(|o| o["id"] == MAX_TOTAL).unwrap();
    let changed = verify_changed_evidence_at(pkg, &cert, &artifact, index, |evidence| {
        assert_eq!(evidence["prepared"], true);
        let weights = evidence["weights"][0].as_array_mut().unwrap();
        assert!(weights.iter().any(|weight| weight.as_u64().unwrap() > 0));
        weights.fill(json!(0));
    });
    assert_evidence_refused(&changed, "rejected the arithmetic witness");
}

#[test]
fn ordinary_commands_verify_before_publishing_or_running_code() {
    let dir = Dir::new("compiler-proof-gate");
    let pkg = dir.path();
    fs::create_dir(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Kamotsu.toml"),
        "[package]\nname = \"correctness\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\
         [toolchain]\nmakoto = \"0.1.0\"\n[capabilities]\nio = true\n",
    )
    .unwrap();
    let main = pkg.join("src/main.mkt");
    fs::write(
        &main,
        "fn wrong() -> u8 ensures result == 7 { 8 }\n\n\
         fn main() uses io { print_str(\"started\"); }\n\n\
         #[test]\nfn smoke() { assert true; }\n",
    )
    .unwrap();

    for args in [
        &["check"][..],
        &["build"],
        &["run"],
        &["test"],
        &["test", "--native"],
    ] {
        let run = without_lean(pkg, args);
        assert_eq!(run.code, 1, "{args:?}: {}", run.summary());
        assert!(
            run.messages_of("K0201")
                .iter()
                .any(|m| m.contains("main::wrong") && m.contains("postcondition")),
            "{args:?}: {}",
            run.summary()
        );
        assert!(run.record("run").is_none() && run.record("test").is_none());
        if args == ["run"] {
            assert!(run.stdout.is_empty());
        }
        assert!(!pkg.join("target/debug/correctness").exists());
        assert!(!pkg.join("target/release").exists());
        assert!(!pkg.join("Kamotsu.lock").exists());
    }

    edit(&main, "{ 8 }", "{ 7 }");
    success(without_lean(pkg, &["check"]));
    let run = success(without_lean(pkg, &["run"]));
    assert_eq!(run.stdout, b"started");
    let tests = success(without_lean(pkg, &["test"]));
    assert_eq!(tests.record("test").unwrap()["passed"], true);
    assert!(!pkg.join("Kamotsu.lock").exists());
    assert!(!pkg.join("target/release").exists());

    // An unlocked release records the open goal in its lock and publishes no artifact.
    edit(&main, "{ 7 }", "{ 8 }");
    let refused = without_lean(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(refused.has_error("K0301") && refused.has_error("K0201"));
    let text = fs::read_to_string(pkg.join("Kamotsu.lock")).unwrap();
    let lock = ofuda::Lock::parse(&text, makoto_base::FileId(0)).unwrap();
    assert_eq!(lock.toolchain.saniwa_profile, PROFILE);
    assert!(lock
        .entries()
        .iter()
        .any(|e| e.id.as_str().starts_with("main::wrong#") && e.proof.is_none()));
    assert!(!pkg.join("target/release").exists());
}

#[test]
fn the_compiler_refuses_an_unused_assumption_without_lean() {
    let dir = Dir::new("compiler-assumption-ledger");
    let pkg = dir.path();
    copy_package(&transfer(), pkg);
    fs::remove_file(pkg.join("Kamotsu.lock")).unwrap();
    edit(
        &pkg.join("Kamotsu.toml"),
        "allow_unproven_assumptions = false",
        "allow_unproven_assumptions = true",
    );
    edit(
        &pkg.join("src/main.mkt"),
        "mod bank;\n",
        "mod bank;\n\nfn unused() { assume true; }\n",
    );

    for args in [&["check"][..], &["build"], &["run"], &["test"]] {
        let run = without_lean(pkg, args);
        assert_eq!(run.code, 1, "{args:?}: {}", run.summary());
        assert!(
            run.has_error("K0203") && run.has_error("K0208"),
            "{args:?}: {}",
            run.summary()
        );
        if args == ["run"] {
            assert!(run.stdout.is_empty());
        }
    }
    assert!(!pkg.join("target/debug/transfer").exists());
    assert!(!pkg.join("Kamotsu.lock").exists());
}

#[test]
fn prove_and_measure_the_transfer_without_lean() {
    let dir = Dir::new("native-proof-coverage");
    let pkg = dir.path();
    copy_package(&transfer(), pkg);
    let lock = pkg.join("Kamotsu.lock");
    let original = fs::read(&lock).unwrap();
    let run = success(without_lean(
        pkg,
        &["proof-coverage", "--report", "coverage.json"],
    ));
    let report = read_json(&pkg.join("coverage.json"));
    assert_eq!(report["profile"], PROFILE);
    assert!(report["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .all(|goal| goal["translation"].is_string()));
    assert_eq!(report["replayed"], 28);
    assert_eq!(report["total"], 28);
    assert_eq!(report["open"], 0);
    assert!(report["definition_admission_error"].is_null());
    success(without_lean(pkg, &["check"]));
    assert_eq!(
        run.record("proof-coverage").unwrap()["obligations"],
        report["obligations"]
    );
    assert_eq!(
        fs::read(lock).unwrap(),
        original,
        "coverage changed the package lock"
    );
    assert!(!pkg.join("target/release").exists());

    let run = success(without_lean(pkg, &["prove", "--native-proofs"]));
    let obligations: Vec<_> = run
        .messages
        .iter()
        .filter(|m| m["kind"] == "obligation")
        .collect();
    let native_lock = fs::read(pkg.join("Kamotsu.lock")).unwrap();
    let lean = without_lean(pkg, &["prove", "--lean-proofs"]);
    assert_eq!(lean.code, 3, "{}", lean.summary());
    assert!(lean.has_error("K0101"), "{}", lean.summary());
    assert_eq!(fs::read(pkg.join("Kamotsu.lock")).unwrap(), native_lock);
    let ambiguous = without_lean(
        pkg,
        &["build", "--release", "--unreviewed", "--lean-proofs", "--native-proofs"],
    );
    assert_eq!(ambiguous.code, 2, "{}", ambiguous.summary());
    assert_eq!(obligations.len(), 28);
    assert!(
        obligations.iter().all(|m| m["status"] == "proved"),
        "{}",
        run.summary()
    );
}

/// Copy the transfer example to `pkg` and add a Lean script that no goal of it uses.
fn transfer_with_an_orphaned_script(pkg: &Path) -> PathBuf {
    copy_package(&transfer(), pkg);
    let scripts = pkg.join("proofs/bank");
    fs::create_dir_all(&scripts).unwrap();
    let script = scripts.join("transfer.proof");
    fs::write(
        &script,
        format!(
            "-- @goal bank::transfer#s999.postcondition.1 sha256:{}\nukehi_auto\n",
            "0".repeat(64),
        ),
    )
    .unwrap();
    script
}

/// The native profile does not read the orphaned script, and the release still binds its
/// bytes: a verifier refuses the Ofuda once the script changes.
fn a_release_binds_the_bytes_of_the_orphaned_script(pkg: &Path, script: &Path, released: Artifact) {
    released.select(pkg);
    success(without_lean(pkg, &["prove", "--native-proofs"]));
    let (_, cert, artifact) = released.release(pkg, "transfer");
    let (cert, artifact) = (cert.as_str(), artifact.as_str());
    success(without_lean(pkg, &["verify", "--unreviewed", cert, artifact]));

    edit(script, "ukehi_auto", "ukehi_arith");
    let changed = without_lean(pkg, &["verify", "--unreviewed", cert, artifact]);
    assert_eq!(changed.code, 1, "{}", changed.summary());
    assert!(
        changed
            .messages_of("O0701")
            .iter()
            .any(|m| m.contains("sources")),
        "{}",
        changed.summary()
    );
}

#[test]
fn native_proof_workflows_ignore_orphaned_lean_scripts_and_a_library_release_binds_their_bytes() {
    let dir = Dir::new("native-with-orphaned-script");
    let pkg = dir.path();
    let script = transfer_with_an_orphaned_script(pkg);
    let lock = fs::read(pkg.join("Kamotsu.lock")).unwrap();
    let coverage = success(without_lean(pkg, &["proof-coverage"]));
    let report = coverage.record("proof-coverage").unwrap();
    assert_eq!(report["replayed"], 28);
    assert_eq!(report["total"], 28);
    success(without_lean(pkg, &["audit"]));
    let explained = success(without_lean(
        pkg,
        &["explain", "bank::transfer#s3.overflow.1"],
    ));
    assert_eq!(
        explained.record("explain").unwrap()["id"],
        "bank::transfer#s3.overflow.1"
    );
    assert_eq!(fs::read(pkg.join("Kamotsu.lock")).unwrap(), lock);

    for args in [
        &["prove", "--lean-proofs"][..],
        &["build", "--release", "--unreviewed", "--lean-proofs"],
    ] {
        let refused = without_lean(pkg, args);
        assert_eq!(refused.code, 1, "{}", refused.summary());
        assert!(refused.has_error("U0104"), "{}", refused.summary());
    }

    a_release_binds_the_bytes_of_the_orphaned_script(pkg, &script, TRANSFER_LIBRARY);
}

#[test]
#[ignore = "requires the host native release tools; run with `-- --ignored`"]
fn an_executable_release_binds_the_bytes_of_orphaned_lean_scripts() {
    common::require(&[&common::NATIVE_RELEASE_TOOLS]);
    let dir = Dir::new("native-executable-with-orphaned-script");
    let pkg = dir.path();
    let script = transfer_with_an_orphaned_script(pkg);
    a_release_binds_the_bytes_of_the_orphaned_script(pkg, &script, Artifact::Executable);
}

#[test]
fn a_library_release_replays_witnesses_and_enforces_the_artifact_and_policy_gates() {
    replays_witnesses_and_enforces_the_artifact_and_policy_gates(TRANSFER_LIBRARY);
}

#[test]
#[ignore = "requires the host native release tools; run with `-- --ignored`"]
fn an_executable_release_replays_witnesses_and_enforces_the_artifact_and_policy_gates() {
    common::require(&[&common::NATIVE_RELEASE_TOOLS]);
    replays_witnesses_and_enforces_the_artifact_and_policy_gates(Artifact::Executable);
}

fn replays_witnesses_and_enforces_the_artifact_and_policy_gates(released: Artifact) {
    let dir = Dir::new("native-proof-gates");
    let pkg = dir.path();
    copy_package(&transfer(), pkg);
    released.select(pkg);
    let (ofuda, cert, executable) = released.release(pkg, "transfer");
    let (cert, executable) = (cert.as_str(), executable.as_str());
    assert_eq!(ofuda["toolchain"]["saniwa_profile"], PROFILE);
    assert_eq!(ofuda["toolchain"]["kernel"]["name"], "makoto-linear");
    assert_eq!(ofuda["toolchain"]["kernel"]["version"], "3");
    assert!(ofuda["environment"]
        .as_array()
        .unwrap()
        .iter()
        .all(|a| a != "E-INPUT"));
    let check = success(without_lean(pkg, &["verify", "--unreviewed", cert, executable]));
    assert_eq!(check.record("verify").unwrap()["outcome"], "accepted");
    let accepted = format!("{PROFILE} accepted every goal");
    assert!(check.messages.iter().any(|m| m["component"] == "Kotowari"
        && m["message"].as_str().is_some_and(|s| s.contains(&accepted))));
    assert_locked_rebuild(pkg, cert, executable);

    fs::write(
        pkg.join("stricter.toml"),
        "[specification]\npositive_examples = 3\n",
    )
    .unwrap();
    let strict = without_lean(
        pkg,
        &["verify", "--unreviewed", cert, executable, "--policy", "stricter.toml"],
    );
    assert_eq!(strict.code, 1, "{}", strict.summary());
    assert!(strict.has_error("O0913"), "{}", strict.summary());

    let mut artifact = fs::read(pkg.join(executable)).unwrap();
    if matches!(released, Artifact::Library(_)) {
        assert_eq!(ofuda["core"], json!(digest(DigestKind::Core, &artifact)));
    }
    artifact.push(0);
    fs::write(pkg.join("changed-artifact"), &artifact).unwrap();
    let changed = without_lean(pkg, &["verify", "--unreviewed", cert, "changed-artifact"]);
    assert_eq!(changed.code, 1, "{}", changed.summary());
    assert!(changed.has_error("K0403"), "{}", changed.summary());

    if matches!(released, Artifact::Library(_)) {
        // A receipt and artifact agreeing with one another must still match the source Core.
        let mut forged = ofuda.clone();
        forged["core"] = json!(digest(DigestKind::Core, &artifact));
        forged["artifact"]["digest"] = json!(digest(DigestKind::Artifact, &artifact));
        forged["artifact"]["size"] = json!(artifact.len());
        fs::write(pkg.join("forged.ofuda"), to_canonical(&forged).unwrap()).unwrap();
        let refused = without_lean(pkg, &["verify", "--unreviewed", "forged.ofuda", "changed-artifact"]);
        assert_eq!(refused.code, 1, "{}", refused.summary());
        assert!(refused.has_error("O0701"), "{}", refused.summary());
        assert!(refused.summary().contains("field `core` differs"), "{}", refused.summary());
    } else {
        let output = std::process::Command::new(executable).output().unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"true 70 50\nfalse 70 50\nfalse 70 18446744073709551614\n");

        let mut changed_target = ofuda.clone();
        changed_target["codegen"]["target"] = if ofuda["codegen"]["target"] == "x86_64-unknown-linux-musl" {
            json!("aarch64-unknown-linux-musl")
        } else {
            json!("x86_64-unknown-linux-musl")
        };
        fs::write(pkg.join("foreign.ofuda"), to_canonical(&changed_target).unwrap()).unwrap();
        let refused = without_lean(pkg, &["verify", "--unreviewed", "foreign.ofuda", executable]);
        assert_eq!(refused.code, 1, "{}", refused.summary());
        assert!(refused.summary().contains("field `codegen.target` differs"), "{}", refused.summary());

        let original = fs::read(pkg.join(cert)).unwrap();
        let mut changed_recipe = ofuda.clone();
        changed_recipe["codegen"]["recipe"]["id"] = json!("changed-recipe/1");
        fs::write(pkg.join(cert), to_canonical(&changed_recipe).unwrap()).unwrap();
        let refused = without_lean(pkg, &["verify", "--unreviewed", cert, executable]);
        fs::write(pkg.join(cert), original).unwrap();
        assert_eq!(refused.code, 1, "{}", refused.summary());
        assert!(refused.summary().contains("field `codegen.recipe.id` differs"), "{}", refused.summary());
    }

    for profile in ["makoto-linear/1", "makoto-linear/2"] {
        let mut legacy = ofuda.clone();
        legacy["toolchain"]["saniwa_profile"] = json!(profile);
        fs::write(pkg.join("legacy.ofuda"), to_canonical(&legacy).unwrap()).unwrap();
        let changed = without_lean(pkg, &["verify", "--unreviewed", "legacy.ofuda", executable]);
        assert_eq!(changed.code, 1, "{}", changed.summary());
        assert!(changed
            .summary()
            .contains(&format!("unsupported replay profile `{profile}`")));

        let changed = verify_changed_evidence(pkg, cert, executable, |evidence| {
            assert_eq!(evidence["profile"], PROFILE);
            evidence["profile"] = json!(profile);
        });
        assert_evidence_refused(&changed, "does not match the regenerated profile");
    }
    rejects_zero_weight_evidence(pkg, cert, executable);
}

fn rejects_zero_weight_evidence(pkg: &Path, cert_path: &str, artifact: &str) {
    let changed = verify_changed_evidence(pkg, cert_path, artifact, |evidence| {
        let weights = evidence["weights"][0].as_array_mut().unwrap();
        assert!(weights.iter().any(|weight| weight.as_u64().unwrap() > 0));
        weights.fill(json!(0));
    });
    assert_evidence_refused(&changed, "rejected the arithmetic witness");
}

fn verify_changed_evidence(
    pkg: &Path,
    cert_path: &str,
    artifact: &str,
    mutation: impl FnOnce(&mut Value),
) -> Run {
    verify_changed_evidence_at(pkg, cert_path, artifact, 0, mutation)
}

fn verify_changed_evidence_at(
    pkg: &Path,
    cert_path: &str,
    artifact: &str,
    index: usize,
    mutation: impl FnOnce(&mut Value),
) -> Run {
    let cert = pkg.join(cert_path);
    let original_cert = fs::read(&cert).unwrap();
    let mut ofuda: Value = serde_json::from_slice(&original_cert).unwrap();
    // Keep the Ofuda and bundle digests consistent so the verifier reaches replay.
    let obligation = &mut ofuda["obligations"][index];
    let old: Digest = obligation["evidence"].as_str().unwrap().parse().unwrap();
    let bundle = cert.with_extension("evidence");
    let previous = bundle.join(old.to_hex());
    let original_evidence = fs::read(&previous).unwrap();
    let mut evidence = serde_json::from_slice(&original_evidence).unwrap();
    mutation(&mut evidence);
    let encoded = to_canonical(&evidence).unwrap().into_bytes();
    let digest = digest(DigestKind::Evidence, &encoded);
    let replacement = bundle.join(digest.to_hex());
    fs::write(&replacement, encoded).unwrap();
    fs::remove_file(&previous).unwrap();
    obligation["evidence"] = json!(digest.to_string());
    fs::write(&cert, to_canonical(&ofuda).unwrap()).unwrap();
    let changed = without_lean(pkg, &["verify", "--unreviewed", cert_path, artifact]);
    fs::write(&cert, original_cert).unwrap();
    fs::write(previous, original_evidence).unwrap();
    fs::remove_file(replacement).unwrap();
    changed
}

fn assert_evidence_refused(changed: &Run, expected: &str) {
    assert_eq!(changed.code, 1, "{}", changed.summary());
    let messages = changed.messages_of("K0402");
    assert!(
        messages.iter().any(|m| m.contains(expected)),
        "{}",
        changed.summary()
    );
}

/// The example proves all `count` of its goals as it ships, on every host, and its
/// `modules` release as a library that a verifier accepts and a locked build reproduces.
fn proves_and_releases_its_library(example: &str, modules: &'static [&'static str], count: usize) {
    let fixture = common::repo().join("examples").join(example);
    let dir = Dir::new(&format!("native-release-{example}"));
    let pkg = dir.path();
    copy_package(&fixture, pkg);
    let measured = success(without_lean(pkg, &["proof-coverage"]));
    let coverage = measured.record("proof-coverage").unwrap();
    assert_eq!(coverage["total"], count);
    assert_eq!(coverage["replayed"], count);
    assert!(coverage["definition_admission_error"].is_null());
    success(without_lean(pkg, &["check"]));

    releases_and_rebuilds(pkg, example, Artifact::Library(modules));
}

/// The qualification beside `proves_and_releases_its_library`: the example as it ships
/// releases its executable, a verifier rebuilds and accepts it, and a locked build
/// reproduces it.
fn releases_its_executable(example: &str) {
    let fixture = common::repo().join("examples").join(example);
    let dir = Dir::new(&format!("native-release-{example}-executable"));
    let pkg = dir.path();
    copy_package(&fixture, pkg);
    releases_and_rebuilds(pkg, example, Artifact::Executable);
}

fn releases_and_rebuilds(pkg: &Path, example: &str, released: Artifact) {
    released.select(pkg);
    let (ofuda, cert, artifact) = released.release(pkg, example);
    assert_eq!(ofuda["toolchain"]["saniwa_profile"], PROFILE);
    let accepted = success(without_lean(pkg, &["verify", "--unreviewed", &cert, &artifact]));
    assert_eq!(accepted.record("verify").unwrap()["outcome"], "accepted");

    assert_locked_rebuild(pkg, &cert, &artifact);
}

fn assert_locked_rebuild(pkg: &Path, cert: &str, artifact: &str) {
    let release_files =
        || [cert, artifact, "Kamotsu.lock"].map(|name| fs::read(pkg.join(name)).unwrap());
    let before = release_files();
    let generation = release_directory(pkg);
    success(without_lean(pkg, &["build", "--release", "--unreviewed", "--locked"]));
    assert_eq!(release_directory(pkg), generation);
    let after = release_files();
    assert_eq!(
        before, after,
        "locked proof profile did not reproduce the release"
    );
}

// A release with an open goal is refused before any artifact is built, so the mutations
// below use each example as it ships and need no native tool.
fn rejects_mutation(example: &str, module: &str, from: &str, to: &str, expected_open: &[&str]) {
    let mutant = Dir::new(&format!("native-{example}-mutation"));
    let pkg = mutant.path();
    copy_package(&common::repo().join("examples").join(example), pkg);
    edit(&pkg.join(format!("src/{module}.mkt")), from, to);
    compiler_refuses(without_lean(pkg, &["check"]), expected_open[0]);

    let lock = pkg.join("Kamotsu.lock");
    let original = fs::read(&lock).unwrap();
    let rejected = without_lean(pkg, &["build", "--release", "--unreviewed", "--native-proofs"]);
    assert_eq!(rejected.code, 1, "{}", rejected.summary());
    assert!(rejected.has_error("K0301"), "{}", rejected.summary());
    let diagnostics = rejected.messages_of("K0201");
    for expected in expected_open {
        assert!(
            diagnostics
                .iter()
                .any(|m| m.split('`').nth(1) == Some(*expected)),
            "missing open obligation {expected}: {}",
            rejected.summary()
        );
    }
    assert_eq!(fs::read(lock).unwrap(), original);
    assert!(!pkg.join("target/release").exists());
}

#[test]
fn search_library_releases_rebuilds_and_rejects_a_stalled_loop_without_lean() {
    proves_and_releases_its_library("search", &["search"], 53);
    rejects_mutation(
        "search",
        "search",
        "lo = mid + 1;",
        "lo = mid;",
        &["search::binary_search#s2.termination.1"],
    );
}

#[test]
#[ignore = "requires the host native release tools; run with `-- --ignored`"]
fn search_executable_releases_and_rebuilds_without_lean() {
    common::require(&[&common::NATIVE_RELEASE_TOOLS]);
    releases_its_executable("search");
}

#[test]
fn divrem_library_releases_rebuilds_and_rejects_an_unguarded_quotient_without_lean() {
    proves_and_releases_its_library("divrem", &["divrem"], 42);
    rejects_mutation(
        "divrem",
        "divrem",
        "    if x == i32::MIN && y == -1 {\n        return None;\n    }\n",
        "",
        &["divrem::quot#s4.div_zero.1"],
    );
}

#[test]
#[ignore = "requires the host native release tools; run with `-- --ignored`"]
fn divrem_executable_releases_and_rebuilds_without_lean() {
    common::require(&[&common::NATIVE_RELEASE_TOOLS]);
    releases_its_executable("divrem");
}

#[test]
fn mask_library_releases_rebuilds_and_rejects_the_or_mutation_without_lean() {
    proves_and_releases_its_library("mask", &["mask"], 11);
    let fixture = common::repo().join("examples/mask");
    let mutant = Dir::new("native-mask-or");
    let pkg = mutant.path();
    copy_package(&fixture, pkg);
    edit(&pkg.join("src/mask.mkt"), "x ^ m", "x | m");
    compiler_refuses(without_lean(pkg, &["check"]), "mask::toggle");
    let original = fs::read(pkg.join("Kamotsu.lock")).unwrap();
    let rejected = without_lean(pkg, &["build", "--release", "--unreviewed", "--native-proofs"]);
    assert_eq!(rejected.code, 1, "{}", rejected.summary());
    assert!(
        rejected
            .messages_of("K0201")
            .iter()
            .any(|m| m.contains("mask::toggle") && m.contains(".postcondition.")),
        "{}",
        rejected.summary()
    );
    assert_eq!(fs::read(pkg.join("Kamotsu.lock")).unwrap(), original);
    assert!(!pkg.join("target/release").exists());
}

#[test]
#[ignore = "requires the host native release tools; run with `-- --ignored`"]
fn mask_executable_releases_and_rebuilds_without_lean() {
    common::require(&[&common::NATIVE_RELEASE_TOOLS]);
    releases_its_executable("mask");
}

#[test]
fn codec_library_releases_rebuilds_and_rejects_swapped_bytes_without_lean() {
    // `wire` is the second module of this example: a library that left it out would be
    // refused for the undeclared `src/wire.mkt` (K0003).
    proves_and_releases_its_library("codec", &["codec", "wire"], 52);
    let mutant = Dir::new("native-codec-byte-order");
    let pkg = mutant.path();
    copy_package(&common::repo().join("examples/codec"), pkg);
    edit(
        &pkg.join("src/codec.mkt"),
        "(b[0] as u16) | ((b[1] as u16) << 8)",
        "(b[1] as u16) | ((b[0] as u16) << 8)",
    );
    compiler_refuses(
        without_lean(pkg, &["check"]),
        "codec::decode#s8.postcondition.1",
    );
    let rejected = without_lean(pkg, &["build", "--release", "--unreviewed", "--native-proofs"]);
    assert_eq!(rejected.code, 1, "{}", rejected.summary());
    assert!(
        rejected
            .messages_of("K0201")
            .iter()
            .any(|m| m.contains("codec::decode#s8.postcondition.1")),
        "{}",
        rejected.summary()
    );
    assert!(!pkg.join("target/release").exists());
}

#[test]
#[ignore = "requires the host native release tools; run with `-- --ignored`"]
fn codec_executable_releases_and_rebuilds_without_lean() {
    common::require(&[&common::NATIVE_RELEASE_TOOLS]);
    releases_its_executable("codec");
}

#[test]
fn fill_library_releases_rebuilds_and_rejects_one_extra_write_without_lean() {
    proves_and_releases_its_library("fill", &["buffer"], 54);
    let mutant = Dir::new("native-fill-one-more");
    let pkg = mutant.path();
    copy_package(&common::repo().join("examples/fill"), pkg);
    edit(
        &pkg.join("src/buffer.mkt"),
        "while i < hi\n",
        "while i <= hi\n",
    );
    compiler_refuses(without_lean(pkg, &["check"]), "buffer::fill#s3.bounds.1");
    let original = fs::read(pkg.join("Kamotsu.lock")).unwrap();
    let rejected = without_lean(pkg, &["build", "--release", "--unreviewed", "--native-proofs"]);
    assert_eq!(rejected.code, 1, "{}", rejected.summary());
    assert!(
        rejected
            .messages_of("K0201")
            .iter()
            .any(|m| m.contains("buffer::fill#s3.bounds.1") && m.contains("(bounds)")),
        "{}",
        rejected.summary()
    );
    assert_eq!(fs::read(pkg.join("Kamotsu.lock")).unwrap(), original);
    assert!(!pkg.join("target/release").exists());
}

#[test]
#[ignore = "requires the host native release tools; run with `-- --ignored`"]
fn fill_executable_releases_and_rebuilds_without_lean() {
    common::require(&[&common::NATIVE_RELEASE_TOOLS]);
    releases_its_executable("fill");
}

#[test]
fn removing_the_credit_guard_leaves_an_overflow_open() {
    let dir = Dir::new("native-proof-overflow");
    let pkg = dir.path();
    copy_package(&transfer(), pkg);
    edit(
        &pkg.join("src/bank.mkt"),
        "    if to > u64::MAX - amount {\n        return false;\n    }\n",
        "",
    );
    let coverage = success(without_lean(pkg, &["proof-coverage"]));
    let report = coverage.record("proof-coverage").unwrap();
    assert!(report["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .any(|o| o["class"] == "overflow" && o["replayed"] == false));
    compiler_refuses(without_lean(pkg, &["check"]), ".overflow.");
    let original_lock = fs::read(pkg.join("Kamotsu.lock")).unwrap();
    let build = without_lean(pkg, &["build", "--release", "--unreviewed", "--native-proofs"]);
    assert_eq!(fs::read(pkg.join("Kamotsu.lock")).unwrap(), original_lock);
    assert_eq!(build.code, 1, "{}", build.summary());
    assert!(
        build
            .messages_of("K0201")
            .iter()
            .any(|m| m.contains(".overflow.")),
        "{}",
        build.summary()
    );
    assert!(!pkg.join("target/release").exists());
}

#[test]
fn fully_covered_goals_cannot_admit_an_unsupported_recursive_measure() {
    let dir = Dir::new("native-proof-recursion");
    let pkg = dir.path();
    fs::create_dir(pkg.join("src")).unwrap();
    fs::copy(transfer().join("Kamotsu.toml"), pkg.join("Kamotsu.toml")).unwrap();
    fs::write(pkg.join("src/main.mkt"), "spec fn down(n: int) -> int\n    decreases n + 1\n{\n    if n > 0 { down(n - 1) } else { 0 }\n}\n\nfn main() { assert 1 == 1; }\n").unwrap();
    compiler_refuses(
        without_lean(pkg, &["check"]),
        "recursive specification definition",
    );
    let coverage = success(without_lean(pkg, &["proof-coverage"]));
    let report = coverage.record("proof-coverage").unwrap();
    assert!(report["total"].as_u64().unwrap() > 0);
    assert_eq!(report["total"], report["replayed"]);
    assert!(report["definition_admission_error"]
        .as_str()
        .unwrap()
        .contains("main::down"));
    let build = without_lean(pkg, &["build", "--release", "--unreviewed", "--native-proofs"]);
    assert_eq!(build.code, 1, "{}", build.summary());
    assert!(
        build
            .summary()
            .contains("recursive specification definition"),
        "{}",
        build.summary()
    );
    assert!(!pkg.join("target/release").exists());
}

#[test]
fn ledger_library_releases_rebuilds_and_rejects_extra_credit_without_lean() {
    proves_and_releases_its_library("ledger", &["ledger"], 77);
    rejects_mutation(
        "ledger",
        "ledger",
        "    ledger[to] += amount;\n",
        "    ledger[to] += amount + 1;\n",
        &[
            "ledger::transfer#s19.overflow.1",
            "ledger::transfer#s20.overflow.1",
            "ledger::transfer#s24.postcondition.2",
            "ledger::transfer#s24.postcondition.6",
        ],
    );
}

#[test]
#[ignore = "requires the host native release tools; run with `-- --ignored`"]
fn ledger_executable_releases_and_rebuilds_without_lean() {
    common::require(&[&common::NATIVE_RELEASE_TOOLS]);
    releases_its_executable("ledger");
}

/// This gate uses archived historical sources from three independent local Git repositories.
/// Normal proof tests use the seven self-contained example packages.
#[test]
#[ignore = "full signed Norito corpus; requires the local pinned library Git objects"]
fn signed_norito_release_replay_locked_rebuild_and_mutations() {
    qualify_signed_norito(
        "5d44e69281dcc1b52056e0fe1913ba0489f5c8ad",
        "c73c4b95582a65b002f4da47168ea0c6725b7fe8",
        "sha256:96f72271f72daf68df85f85274468884a716c06266a41fbafa200ba87a462f23",
        2747,
    );
}

#[test]
#[ignore = "updated signed Norito corpus; requires the local pinned library Git objects"]
fn signed_norito_with_declaration_examples_rebuilds_and_rejects_mutations() {
    qualify_signed_norito(
        "00df954352c51397df1f71b945fa8a89d22876c5",
        "cd075577ea22a764a9f4b30b2224db24146948c1",
        "sha256:8f584e38e9aaf70288fbe113d5ff4b922bbc6639e466fb33bd27d4d62d638a5d",
        2804,
    );
}

fn qualify_signed_norito(norito: &str, sha2: &str, source_tree: &str, expected_goals: usize) {
    use std::process::Command;
    let work = Dir::new("signed-norito-release");
    for (name, rev) in [
        ("norito", norito),
        ("sha2", sha2),
        ("simdutf8", "09845600b07faa44e04d6ef9d793fef046bf02f1"),
    ] {
        let dest = work.path().join(name);
        fs::create_dir(&dest).unwrap();
        // Finish the export before tar reads it. A streaming reader can close
        // the pipe at the end marker while git is still writing padding.
        let archive = work.path().join(format!("{name}.tar"));
        let exported = Command::new("git")
            .current_dir(common::repo().join("libraries").join(name))
            .args(["archive", rev])
            .stdout(fs::File::create(&archive).unwrap())
            .status()
            .unwrap();
        assert!(
            exported.success(),
            "git archive {name} at {rev}: {exported}"
        );
        let extracted = Command::new("tar")
            .arg("-xf")
            .arg(&archive)
            .current_dir(&dest)
            .status()
            .unwrap();
        assert!(extracted.success(), "extract {name} at {rev}: {extracted}");
        fs::remove_file(archive).unwrap();
    }
    let pkg = work.path().join("norito");
    let pkg = pkg.as_path();
    let audit = success(without_lean(pkg, &["audit"]));
    assert_eq!(audit.record("audit").unwrap()["ledger"], json!([]));
    let coverage = success(without_lean(pkg, &["proof-coverage"]));
    let report = coverage.record("proof-coverage").unwrap();
    assert_eq!(report["source_tree"], source_tree);
    assert_eq!(report["total"], expected_goals);
    assert_eq!(report["definition_admission_error"], Value::Null);
    assert_eq!(
        report["open"], 0,
        "{} of {} obligations replayed",
        report["replayed"], report["total"]
    );
    success(without_lean(pkg, &["check"]));
    success(without_lean(
        pkg,
        &["build", "--release", "--unreviewed", "--native-proofs"],
    ));
    let published = release_directory(pkg);
    let cert = published.join("norito.ofuda");
    let artifact = published.join("norito");
    let (cert, artifact) = (cert.to_str().unwrap(), artifact.to_str().unwrap());
    let verify = || {
        let result = success(without_lean(pkg, &["verify", "--unreviewed", cert, artifact]));
        assert_eq!(result.record("verify").unwrap()["outcome"], "accepted");
    };
    verify();
    let inventory = || {
        let mut files = std::collections::BTreeMap::new();
        for file in fs::read_dir(published.join("norito.evidence")).unwrap() {
            let f = file.unwrap();
            files.insert(f.file_name(), fs::read(f.path()).unwrap());
        }
        files
    };
    let original = inventory();
    assert_locked_rebuild(pkg, cert, artifact);
    assert_eq!(
        original,
        inventory(),
        "locked rebuild changed the evidence bundle"
    );
    verify();
    rejects_zero_weight_evidence(pkg, cert, artifact);
    for (file, item, old, new, goal) in [
        (
            "frame",
            "frame::payload_start",
            "alignment == 16 { 48 }",
            "alignment == 16 { 47 }",
            "frame::payload_start#s25.postcondition.2",
        ),
        (
            "text",
            "text::write",
            "copy(&mut out, start,",
            "copy(&mut out, at,",
            "text::write#s35.postcondition.1",
        ),
    ] {
        let path = pkg.join(format!("src/{file}.mkt"));
        edit(&path, old, new);
        let result = without_lean(pkg, &["prove", "--native-proofs", "--item", item]);
        assert_eq!(result.code, 1, "{}", result.summary());
        assert!(
            result
                .messages
                .iter()
                .any(|m| m["kind"] == "obligation" && m["id"] == goal && m["status"] == "open"),
            "{}",
            result.summary()
        );
        edit(&path, new, old);
    }
}

const ADJACENT_PROFILE: &str = "makoto-linear/4-contiguous/1";

fn adjacent_package() -> Dir {
    let dir = Dir::new("contiguous-slices");
    let p = dir.path();
    fs::create_dir(p.join("src")).unwrap();
    fs::write(p.join("Kamotsu.toml"),
        "[package]\nname='halves'\nversion='0.1.0'\nedition='2027'\n[toolchain]\nmakoto='0.2.0'\nproof_profile='makoto-linear/4'\n[library]\nmodules=['window']\n"
    ).unwrap();
    fs::write(
        p.join("src/window.mkt"),
        r#"
fn keep(l: &mut [u8], r: &mut [u8])
    ensures l@ == old(l)@ && r@ == old(r)@
{}
fn check_halves(v: &mut [u8], m: usize)
    requires m <= v.len()
    ensures v@.subrange(0, m) == old(v)@.subrange(0, m)
    ensures v@.subrange(m, v.len()) == old(v)@.subrange(m, old(v).len())
{
    keep(&mut v[0..m], &mut v[m..v.len()]);
}
"#,
    )
    .unwrap();
    dir
}

#[test]
fn contiguous_receipts_are_separately_tagged_and_replayed_without_lean() {
    let d = adjacent_package();
    let p = d.path();
    let run = success(without_lean(p, &["proof-coverage"]));
    let rows = run.record("proof-coverage").unwrap()["obligations"]
        .as_array()
        .unwrap();
    let indices: Vec<_> = rows
        .iter()
        .enumerate()
        .filter(|(_, r)| r["evidence_profile"] == ADJACENT_PROFILE)
        .map(|(i, _)| i)
        .collect();
    assert_eq!(indices.len(), 2);
    let (ofuda, cert, artifact) = Artifact::Library(&["window"]).release(p, "halves");
    assert_eq!(ofuda["toolchain"]["saniwa_profile"], "makoto-linear/4");
    success(without_lean(p, &["verify", "--unreviewed", &cert, &artifact]));
    assert_locked_rebuild(p, &cert, &artifact);
    for &index in &indices {
        let changed = verify_changed_evidence_at(p, &cert, &artifact, index, |ev| {
            assert_eq!(ev["profile"], ADJACENT_PROFILE);
            assert_eq!(ev["prepared"], true);
            ev.as_object_mut().unwrap().remove("prepared");
        });
        assert_evidence_refused(&changed, "does not match the regenerated profile");
        let changed = verify_changed_evidence_at(p, &cert, &artifact, index, |ev| {
            ev["profile"] = json!("makoto-linear/4-contiguous/2");
        });
        assert_evidence_refused(&changed, "does not match the regenerated profile");
        let changed = verify_changed_evidence_at(p, &cert, &artifact, index, |ev| {
            ev["weights"][0].as_array_mut().unwrap().fill(json!(0));
        });
        assert_evidence_refused(&changed, "rejected the arithmetic witness");
    }
    // A valid projection of the left half is not the right half.
    edit(
        &p.join("src/window.mkt"),
        "== old(v)@.subrange(0, m)",
        "== old(v)@.subrange(m, old(v).len())",
    );
    compiler_refuses(without_lean(p, &["check"]), "window::check_halves");
    assert_eq!(without_lean(p, &["build", "--release", "--unreviewed"]).code, 1);
}

#[test]
fn contiguous_projection_is_unavailable_across_a_gap_or_a_missing_endpoint() {
    for replacement in [
        "v[0..m], &mut v[m+1..v.len()]",
        "v[1..m], &mut v[m..v.len()]",
        "v[0..m], &mut v[m..v.len()-1]",
    ] {
        let d = adjacent_package();
        let p = d.path();
        let source = p.join("src/window.mkt");
        edit(&source, "m <= v.len()", "1 <= m && m < v.len()");
        edit(&source, "v[0..m], &mut v[m..v.len()]", replacement);
        let report = success(without_lean(p, &["proof-coverage"]));
        let rows = report.record("proof-coverage").unwrap()["obligations"]
            .as_array()
            .unwrap();
        assert!(
            rows.iter()
                .all(|r| r["evidence_profile"] != ADJACENT_PROFILE),
            "{replacement}"
        );
    }
}

#[test]
fn large_array_writes_replay_with_projected_guards_without_lean() {
    let dir = Dir::new("large-array-writes");
    let p = dir.path();
    fs::create_dir(p.join("src")).unwrap();
    fs::write(p.join("Kamotsu.toml"),
        "[package]\nname='buffers'\nversion='0.1.0'\nedition='2027'\n[toolchain]\nmakoto='0.2.0'\n[library]\nmodules=['window']\n"
    ).unwrap();
    let src = p.join("src/window.mkt");
    fs::write(
        &src,
        r#"#[derive(Copy)]
struct Buffer { bytes: [u8; 65535] }

spec fn last_byte(s: Buffer, left: int) -> int
    requires 0 <= left && left <= 3
    decreases left
{
    if left == 0 { s.bytes[65534] as int }
    else {
        last_byte(Buffer { bytes: s.bytes.update(65535 - left, 17u8) }, left - 1)
    }
}
fn check_bytes() {
    assert last_byte(Buffer { bytes: [5u8; 65535] }, 3) == 17;
}
"#,
    )
    .unwrap();
    let (ofuda, cert, artifact) = Artifact::Library(&["window"]).release(p, "buffers");
    assert_eq!(ofuda["toolchain"]["saniwa_profile"], "makoto-linear/4");
    success(without_lean(p, &["verify", "--unreviewed", &cert, &artifact]));
    assert_locked_rebuild(p, &cert, &artifact);
    let index = ofuda["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .position(|o| o["id"] == "window::check_bytes#s0.assert.1")
        .unwrap();
    let changed = verify_changed_evidence_at(p, &cert, &artifact, index, |ev| {
        assert_eq!(ev["translation"], "computed");
        ev["weights"].as_array_mut().unwrap().push(json!([1]));
    });
    assert_evidence_refused(&changed, "wrong number of branches");
    edit(&src, "}, 3) == 17", "}, 3) == 5");
    compiler_refuses(without_lean(p, &["check"]), "window::check_bytes");
}
#[test]
fn closed_test_reduction_is_opt_in_replayed_and_bound_to_the_callee_body() {
    let dir = Dir::new("closed-test-proof");
    let p = dir.path();
    fs::create_dir(p.join("src")).unwrap();
    let manifest = p.join("Kamotsu.toml");
    fs::write(
        &manifest,
        "[package]\nname='finite'\nversion='0.1.0'\nedition='2027'\n\
         [toolchain]\nmakoto='0.2.0'\nproof_profile='makoto-linear/4'\n\
         [library]\nmodules=['window']\n",
    )
    .unwrap();
    let src = p.join("src/window.mkt");
    fs::write(
        &src,
        r#"
fn sample() -> u8 { 7 }
fn flag() -> bool { false }
#[test]
fn check_sample() {
    let x = sample();
    assert x == 7;
    let b = flag();
    if b { assert false; }
    assert true;
}
"#,
    )
    .unwrap();
    let coverage = || {
        let run = success(without_lean(p, &["proof-coverage"]));
        run.record("proof-coverage").unwrap().clone()
    };
    let modular = coverage();
    assert_eq!(modular["profile"], "makoto-linear/4");
    assert_eq!(modular["open"], 2);
    edit(&manifest, "makoto-linear/4", "makoto-linear/5");
    let exact = coverage();
    assert_eq!(exact["profile"], "makoto-linear/5");
    assert_eq!(exact["total"], modular["total"]);
    assert_eq!(exact["open"], 0);
    let rows = exact["obligations"].as_array().unwrap();
    let mut counts = vec![];
    for (i, row) in rows.iter().enumerate() {
        let old = &modular["obligations"][i];
        assert_eq!(old["id"], row["id"]);
        assert_eq!(old["goal_digest"], row["modular_goal_digest"]);
        assert_ne!(old["goal_digest"], row["goal_digest"]);
        if row["translation"] == "closed_test" {
            counts.push(row["test_reduction"]["visits"].as_u64().unwrap());
        }
    }
    assert_eq!(counts, [1, 0]);
    success(without_lean(p, &["check"]));
    let (ofuda, cert, artifact) = Artifact::Library(&["window"]).release(p, "finite");
    assert_eq!(ofuda["toolchain"]["saniwa_profile"], "makoto-linear/5");
    assert_eq!(ofuda["toolchain"]["ukehi_rules"], 3);
    let verified = success(without_lean(
        p,
        &["verify", "--unreviewed", &cert, &artifact],
    ));
    assert!(verified.messages.iter().any(|m| m["message"].as_str().is_some_and(|s| s.contains("Ukehi rules 3"))));
    // A local producer lock does not select the reader for a presented release.
    let lock = p.join("Kamotsu.lock");
    let original = fs::read_to_string(&lock).unwrap();
    fs::write(&lock, original.replace("makoto-linear/5", "makoto-linear/4")).unwrap();
    assert_eq!(coverage()["profile"], "makoto-linear/4");
    success(without_lean(p, &["verify", "--unreviewed", &cert, &artifact]));
    fs::write(lock, original).unwrap();
    assert_locked_rebuild(p, &cert, &artifact);
    for field in ["visits", "steps"] {
        let changed = verify_changed_evidence_at(p, &cert, &artifact, 0, |ev| {
            assert_eq!(ev["translation"], "closed_test");
            ev["test_reduction"][field] = json!(0);
        });
        assert_evidence_refused(&changed, "differs from the checked execution");
    }
    let mixed = verify_changed_evidence_at(p, &cert, &artifact, 0, |ev| {
        ev["weights"] = json!([[1]]);
    });
    assert_evidence_refused(&mixed, "invalid native evidence");
    let wrong_profile = verify_changed_evidence_at(p, &cert, &artifact, 0, |ev| {
        ev["profile"] = json!("makoto-linear/4");
    });
    assert_evidence_refused(&wrong_profile, "does not match the regenerated profile");
    edit(&src, "u8 { 7 }", "u8 { 6 }");
    let changed = coverage();
    assert_eq!(changed["open"], 2);
    assert_ne!(
        changed["obligations"][0]["goal_digest"],
        rows[0]["goal_digest"]
    );
    assert_eq!(
        changed["obligations"][0]["modular_goal_digest"],
        rows[0]["modular_goal_digest"]
    );
    compiler_refuses(without_lean(p, &["check"]), "window::check_sample");
    assert_eq!(
        without_lean(p, &["build", "--release", "--unreviewed"]).code,
        1
    );
    assert_eq!(
        without_lean(p, &["verify", "--unreviewed", &cert, &artifact]).code,
        1
    );
}

#[test]
fn finite_contract_cases_require_the_equation_and_preserve_the_modular_claim() {
    let dir = Dir::new("case-contracts");
    let p = dir.path();
    fs::create_dir(p.join("src")).unwrap();
    fs::write(
        p.join("Kamotsu.toml"),
        "[package]\nname='finite'\nversion='0.1.0'\nedition='2027'\n\
         [toolchain]\nmakoto='0.2.0'\nproof_profile='makoto-linear/4'\n\
         [library]\nmodules=['window']\n",
    ).unwrap();
    let src = p.join("src/window.mkt");
    let original = r#"
#[contract_cases("(2) => (7)", "(3) => (7)")]
fn sample(x: u8) -> u8 { 7 }
#[contract_cases("(0) => ((),1)", "(1) => ((),2)")]
fn advance(x: &mut u8) { if x < 2 { x = x + 1; } }
#[test]
fn check_sample() {
    let x = sample(2);
    assert x == 7;
    if x != 7 { assert false; }
    let mut y: u8 = 0;
    let mut i: u8 = 0;
    while i < 2
        invariant i <= 2
        decreases 2 - i
    {
        advance(&mut y);
        assert y == 1 || y == 2;
        i = i + 1;
    }
}
"#;
    let coverage = |text: &str| {
        fs::write(&src, text).unwrap();
        success(without_lean(p, &["proof-coverage"])).record("proof-coverage").unwrap().clone()
    };
    let report = coverage(original);
    assert_eq!(report["profile"], "makoto-linear/4");
    assert_eq!(report["open"], 0);
    let selected: Vec<_> = report["obligations"].as_array().unwrap().iter().enumerate()
        .filter(|(_, o)| o["evidence_profile"] == "makoto-linear/4-finite-contracts/1")
        .map(|(i, o)| {
            assert_eq!(o["class"], "assert");
            assert!(o.get("test_reduction").is_none());
            i
        }).collect();
    assert_eq!(selected.len(), 3);
    let i = selected[0];
    // A different implementation is free to disagree outside the declared inputs.
    let equivalent = coverage(&original.replace("{ 7 }", "{ if x == 4 { return 0; } 7 }"));
    assert_eq!(equivalent["open"], 0);
    assert_eq!(equivalent["obligations"][i]["goal_digest"], report["obligations"][i]["goal_digest"]);
    for (from, to) in [
        ("assert x == 7", "assert x == 6"),
        ("y == 1 || y == 2", "y == 2"),
        ("y == 1 || y == 2", "y == 1"),
        ("if x != 7", "if x == 7"),
        ("\"(2) => (7)\", ", ""),
        (", \"(1) => ((),2)\"", ""),
        ("-> u8 { 7 }", "-> u8 requires x != 2 { 7 }"),
    ] {
        let changed = coverage(&original.replace(from, to));
        assert_ne!(changed["open"], 0, "{from} -> {to}");
    }
    for wrong in ["(3) => (8)", "(2) => (7)", "(256) => (7)", "(-1) => (7)", "(03) => (7)", "(3) => (7,0)"] {
        fs::write(&src, original.replace("(3) => (7)", wrong)).unwrap();
        let failed = without_lean(p, &["proof-coverage"]);
        assert_eq!(failed.code, 1, "{wrong}");
        assert!(failed.has_error("U0009"), "{}", failed.summary());
        assert!(!failed.summary().contains("internal error"));
        assert!(failed.summary().contains("contract case 2 of window::sample"), "{}", failed.summary());
    }
    let array = r#"#[contract_cases("([1;2]) => (1)")]
fn read(data: [u8; 2]) -> u8 { data[0] }
#[test] fn reads() { let x = read([1, 1]); assert x == 1; }
"#;
    assert_eq!(coverage(array)["open"], 0);
    for input in ["[1,1]", "[1;0]", "[1;1]", "[1;3]", "[1;999999999999999999999]", "[1;65536]"] {
        fs::write(&src, array.replace("[1;2]", input)).unwrap();
        let run = without_lean(p, &["proof-coverage"]);
        assert!(run.has_error("U0009"), "{input}: {}", run.summary());
    }
    fs::write(&src, original).unwrap();
    success(without_lean(p, &["check"]));
    let (ofuda, cert, artifact) = Artifact::Library(&["window"]).release(p, "finite");
    assert_eq!(ofuda["toolchain"]["saniwa_profile"], "makoto-linear/4");
    assert_eq!(ofuda["toolchain"]["ukehi_rules"], 2);
    let result = success(without_lean(p, &["verify", "--unreviewed", &cert, &artifact]));
    assert!(result.messages.iter().any(|m| m["message"].as_str().is_some_and(|s| s.contains("4 equations on 2 functions"))));
    assert_locked_rebuild(p, &cert, &artifact);
    let changed = verify_changed_evidence_at(p, &cert, &artifact, i, |ev| ev["weights"] = json!([]));
    assert_evidence_refused(&changed, "wrong number of branches");
    let changed = verify_changed_evidence_at(p, &cert, &artifact, i, |ev| ev["profile"] = json!("makoto-linear/4"));
    assert_evidence_refused(&changed, "does not match the regenerated profile");
    edit(&src, "u8 { 7 }", "u8 { 6 }");
    assert_eq!(without_lean(p, &["verify", "--unreviewed", &cert, &artifact]).code, 1);
    assert_eq!(without_lean(p, &["build", "--release", "--unreviewed"]).code, 1);
}

#[test]
fn contract_models_bind_unseen_inputs_and_mutable_outputs_to_the_entire_definition() {
    use makoto_core::{contract_model_digest, FnId};
    let dir = Dir::new("contract-models");
    let p = dir.path();
    fs::create_dir(p.join("src")).unwrap();
    fs::write(
        p.join("Kamotsu.toml"),
        "[package]\nname='models'\nversion='0.1.0'\nedition='2027'\n\
         [toolchain]\nmakoto='0.2.0'\nproof_profile='makoto-linear/4'\n\
         [library]\nmodules=['window']\n",
    ).unwrap();
    let src = p.join("src/window.mkt");
    let reference = r#"
fn choose(x: u8) -> u8 { if x == 254 { return 1; } x }
fn apply(x: &mut u8) -> u8 {
    let v = choose(x);
    x = v;
    9
}
"#;
    // Commit before adding any caller. A new call needs no new contract.
    fs::write(&src, reference).unwrap();
    let pkg = kamotsu::load(p).unwrap();
    let program = pkg.program();
    let i = program.fns.iter().position(|f| f.name.to_string() == "window::apply").unwrap();
    let pin = contract_model_digest(program, FnId(i as u32)).unwrap();
    let declaration = format!("#[contract_model(\"sha256:{pin}\")]\n");
    let declared = reference.replace("fn apply", &format!("{declaration}fn apply"));
    let source = declared.clone() + r#"
#[test]
fn sample() {
    let mut x: u8 = 42;
    let y = apply(&mut x);
    assert x == 42 && y == 9;
}
"#;
    let coverage = |text: &str| {
        fs::write(&src, text).unwrap();
        success(without_lean(p, &["proof-coverage"])).record("proof-coverage").unwrap().clone()
    };
    let report = coverage(&source);
    assert_eq!(report["open"], 0);
    let index = report["obligations"].as_array().unwrap().iter().position(|o| {
        o["class"] == "assert" && o["evidence_profile"] == "makoto-linear/4-contract-models/1"
    }).unwrap();
    assert_eq!(coverage(&source.replace("= 42;", "= 254;").replace("x == 42", "x == 1"))["open"], 0);
    for changed in [
        source.replace("x == 42", "x == 1"),
        source.replace("y == 9", "y == 8"),
        source.replace(&declaration, ""),
        source.replace("-> u8 {\n    let v", "-> u8 requires x != 42 {\n    let v"),
    ] {
        assert_ne!(coverage(&changed)["open"], 0, "{changed}");
    }
    // Even a change in an unused helper branch or unused declaration fails.
    for changed in [
        source.replace("return 1;", "return 2;"),
        declared.replace("x = v;", "x = 3;"),
        declared.replace(&pin, &"0".repeat(64)),
    ] {
        fs::write(&src, changed).unwrap();
        let run = without_lean(p, &["proof-coverage"]);
        assert!(run.has_error("U0009") && run.summary().contains("contract model mismatch"), "{}", run.summary());
    }
    fs::write(&src, &source).unwrap();
    let (_, cert, artifact) = Artifact::Library(&["window"]).release(p, "models");
    let result = success(without_lean(p, &["verify", "--unreviewed", &cert, &artifact]));
    assert!(result.messages.iter().any(|m| m["message"].as_str().is_some_and(|s| s.contains("1 pure contract model"))));
    assert_locked_rebuild(p, &cert, &artifact);
    for profile in ["makoto-linear/4", "makoto-linear/4-finite-contracts/1"] {
        let run = verify_changed_evidence_at(p, &cert, &artifact, index, |ev| ev["profile"] = json!(profile));
        assert_evidence_refused(&run, "does not match the regenerated profile");
    }
    let run = verify_changed_evidence_at(p, &cert, &artifact, index, |ev| { ev.as_object_mut().unwrap().remove("prepared"); });
    assert_evidence_refused(&run, "does not match the regenerated profile");
    let run = verify_changed_evidence_at(p, &cert, &artifact, index, |ev| ev["weights"] = json!([]));
    assert_evidence_refused(&run, "wrong number of branches");
    edit(&src, "return 1;", "return 2;");
    assert_eq!(without_lean(p, &["verify", "--unreviewed", &cert, &artifact]).code, 1);
}

const SYMBOLIC_MODELS: &str = "makoto-linear/4-symbolic-models/1";

fn symbolic_model_package(p: &Path, reference: &str, function: &str) -> (PathBuf, String) {
    use makoto_core::{contract_model_digest, FnId};
    fs::create_dir(p.join("src")).unwrap();
    fs::write(
        p.join("Kamotsu.toml"),
        "[package]\nname='symbolic'\nversion='0.1.0'\nedition='2027'\n\
         [toolchain]\nmakoto='0.2.0'\nproof_profile='makoto-linear/4'\n\
         [library]\nmodules=['window']\n",
    ).unwrap();
    let src = p.join("src/window.mkt");
    fs::write(&src, reference).unwrap();
    let pkg = kamotsu::load(p).unwrap();
    let program = pkg.program();
    let name = format!("window::{function}");
    let i = program.fns.iter().position(|f| f.name.to_string() == name).unwrap();
    let pin = contract_model_digest(program, FnId(i as u32)).unwrap();
    (src, format!("#[contract_model(\"sha256:{pin}\")]\n"))
}

#[test]
fn symbolic_models_replay_open_calls_with_guards_and_mutable_results() {
    let dir = Dir::new("symbolic-models");
    let p = dir.path();
    // Only the outer definition is pinned. Neither it nor its helper
    // provides any explicit postcondition to the callers.
    let reference = r#"
fn inc(x: u32) -> u32 requires x < 1000 { x + 1 }
fn advance(x: &mut u32) -> u32 requires x < 1000 {
    if x == 0 { x = 17; return 9; }
    let before = x;
    x = inc(x);
    before
}
"#;
    let (src, declaration) = symbolic_model_package(p, reference, "advance");
    let callers = r#"
fn wrapper(x: &mut u32) -> u32
    requires x < 1000
    ensures old(x) == 0 ==> result == 9 && x == 17
    ensures old(x) != 0 ==> result == old(x) && x == old(x) + 1
{
    advance(&mut x)
}
fn inspect(x: u32) requires x < 1000 {
    let mut v = x;
    let y = advance(&mut v);
    if x > 0 {
        assert y == x;
        assert v == x + 1;
    }
}
fn chain(x: u32) requires x > 0 && x < 999 {
    let mut v = x;
    advance(&mut v);
    let again = advance(&mut v);
    assert again == x + 1 && v == x + 2;
}
fn guarded(x: u32, active: bool) requires active ==> (x > 0 && x < 1000) {
    let mut v = x;
    if active { advance(&mut v); }
    assert (active ==> v == x + 1) && (!active ==> v == x);
}
"#;
    let source = reference.replace("fn advance", &format!("{declaration}fn advance")) + callers;
    let coverage = |text: &str| {
        fs::write(&src, text).unwrap();
        success(without_lean(p, &["proof-coverage"])).record("proof-coverage").unwrap().clone()
    };
    let plain = coverage(&source.replace(&declaration, ""));
    assert_eq!(plain["open"], 7);
    let report = coverage(&source);
    assert_eq!(report["open"], 0, "{report}");
    assert_eq!(report["total"], plain["total"]);
    let rows = report["obligations"].as_array().unwrap();
    for (i, row) in rows.iter().enumerate() {
        let before = &plain["obligations"][i];
        assert_eq!(row["id"], before["id"]);
        let modeled = row["evidence_profile"] == SYMBOLIC_MODELS;
        assert_eq!(modeled, before["replayed"] == false, "{row}");
        assert_eq!(row["goal_digest"] != before["goal_digest"], modeled, "{row}");
    }

    // Require both exits, both sides of the caller join, the previous
    // referent at each call and the entry obligation of the call itself.
    for (from, to, id) in [
        ("result == 9", "result == 8", "window::wrapper#s1.postcondition.1"),
        ("x == old(x) + 1", "x == old(x)", "window::wrapper#s1.postcondition.2"),
        ("assert y == x;", "assert y == v;", "window::inspect#s5.assert.1"),
        ("again == x + 1", "again == x", "window::chain#s4.assert.1"),
        ("x < 999", "x < 1000", "window::chain#s2.precondition.1"),
        // The inactive arm may see u32::MAX, for which inc would overflow.
        ("!active ==> v == x", "!active ==> v < 4294967295", "window::guarded#s3.assert.1"),
        ("requires x < 1000\n    ensures", "requires x <= 1000\n    ensures", "window::wrapper#s0.precondition.1"),
    ] {
        let changed = coverage(&source.replace(from, to));
        let open: Vec<_> = changed["obligations"].as_array().unwrap().iter()
            .filter(|o| o["replayed"] == false).map(|o| o["id"].as_str().unwrap()).collect();
        assert_eq!(open, [id], "{from} -> {to}");
    }
    fs::write(&src, &source).unwrap();
    let (ofuda, cert, artifact) = Artifact::Library(&["window"]).release(p, "symbolic");
    assert_eq!(ofuda["assumptions"], json!([]));
    success(without_lean(p, &["verify", "--unreviewed", &cert, &artifact]));
    assert_locked_rebuild(p, &cert, &artifact);
    let index = rows.iter().position(|o| o["id"] == "window::inspect#s6.assert.1").unwrap();
    let changed = verify_changed_evidence_at(p, &cert, &artifact, index, |ev| {
        assert_eq!(ev["profile"], SYMBOLIC_MODELS);
        assert_eq!(ev.as_object_mut().unwrap().remove("prepared"), Some(json!(true)));
    });
    assert_evidence_refused(&changed, "does not match the regenerated profile");
    for profile in ["makoto-linear/4", "makoto-linear/4-contract-models/1"] {
        let changed = verify_changed_evidence_at(p, &cert, &artifact, index, |ev| ev["profile"] = json!(profile));
        assert_eq!(changed.code, 1, "{}", changed.summary());
        assert!(changed.has_error("K0402"), "{}", changed.summary());
    }
    let entry = rows.iter().position(|o| o["id"] == "window::wrapper#s0.precondition.1").unwrap();
    let changed = verify_changed_evidence_at(p, &cert, &artifact, entry, |ev| {
        ev["profile"] = json!(SYMBOLIC_MODELS);
        ev["prepared"] = json!(true);
    });
    assert_evidence_refused(&changed, "no symbolic contract application");
    let changed = verify_changed_evidence_at(p, &cert, &artifact, index, |ev| {
        let weights = ev["weights"][0].as_array_mut().unwrap();
        assert!(weights.iter().any(|weight| weight.as_u64().unwrap() > 0));
        weights.fill(json!(0));
    });
    assert_evidence_refused(&changed, "rejected the arithmetic witness");
    edit(&src, "{ x + 1 }", "{ x + 2 }");
    let changed = without_lean(p, &["proof-coverage"]);
    assert!(changed.has_error("U0009"), "{}", changed.summary());
    assert_eq!(without_lean(p, &["verify", "--unreviewed", &cert, &artifact]).code, 1);
}

#[test]
fn symbolic_models_discard_partial_returns_but_preserve_congruence() {
    let dir = Dir::new("symbolic-limits");
    let p = dir.path();
    let mut body = String::from("fn many(x: u8, dst: &mut u8) -> u8 {\n");
    for n in 0..16 {
        body.push_str(&format!("    if x == {n} {{ dst = 2; return 1; }}\n"));
    }
    body.push_str("    dst\n}\n");
    let (src, declaration) = symbolic_model_package(p, &body, "many");
    let source = declaration + &body + r#"
fn incomplete(x: u8, slot: &mut u8) -> u8
    ensures result == 1 || result == old(slot)
{
    many(x, &mut slot)
}
fn compare(x: u8, y: u8, a: &mut u8, b: &mut u8)
    requires x == y && a == b
{
    let u = many(x, &mut a);
    let v = many(y, &mut b);
    assert u == v && a == b;
}
"#;
    let coverage = |text: &str| {
        fs::write(&src, text).unwrap();
        success(without_lean(p, &["proof-coverage"])).record("proof-coverage").unwrap().clone()
    };
    // Exit 17 exceeds the expansion bound. Neither the correct disjunction
    // nor a claim that would follow from the first 16 exits is established.
    for text in [source.clone(), source.replace(" || result == old(slot)", "")] {
        let report = coverage(&text);
        assert_eq!(report["total"], 2);
        assert_eq!(report["open"], 1, "{report}");
        assert_eq!(report["obligations"][0]["replayed"], false);
        assert_eq!(report["obligations"][1]["evidence_profile"], SYMBOLIC_MODELS);
    }
    // Both the value argument and the initial mutable argument must agree.
    for weaker in ["x == y", "a == b"] {
        let report = coverage(&source.replace("x == y && a == b", weaker));
        assert_eq!(report["open"], 2, "{weaker}: {report}");
    }
}

#[test]
fn contract_models_follow_the_linked_root_rules_for_a_legacy_dependency() {
    use makoto_core::{contract_model_digest, FnId};
    let dir = Dir::new("linked-model");
    let dep = dir.path().join("legacy");
    let app = dir.path().join("client");
    for pkg in [&dep, &app] {
        fs::create_dir_all(pkg.join("src")).unwrap();
    }
    fs::write(dep.join("Kamotsu.toml"),
        "[package]\nname='legacy'\nversion='0.1.0'\nedition='2027'\n\
         [toolchain]\nmakoto='0.1.0'\n[library]\nmodules=['window']\n").unwrap();
    fs::write(app.join("Kamotsu.toml"),
        "[package]\nname='client'\nversion='0.1.0'\nedition='2027'\n\
         [toolchain]\nmakoto='0.2.0'\nproof_profile='makoto-linear/4'\n\
         [library]\nmodules=['caller']\n[dependencies]\nlegacy={path='../legacy'}\n").unwrap();
    let src = dep.join("src/window.mkt");
    let body = "pub fn echo(x: u8) -> u8 { x }\n";
    fs::write(&src, body).unwrap();
    let pkg = kamotsu::load(&dep).unwrap();
    let p = pkg.program();
    let i = p.fns.iter().position(|f| f.name.to_string() == "window::echo").unwrap();
    let pin = contract_model_digest(p, FnId(i as u32)).unwrap();
    fs::write(&src, format!("#[contract_model(\"sha256:{pin}\")]\n{body}")).unwrap();
    // A 0.1 root cannot use the new proof rule.
    let standalone = without_lean(&dep, &["proof-coverage"]);
    assert!(standalone.has_error("U0009"), "{}", standalone.summary());
    fs::write(app.join("src/caller.mkt"),
        "#[test] fn checks() { let x = window::echo(211); assert x == 211; }\n").unwrap();
    let run = success(without_lean(&app, &["proof-coverage"]));
    let report = run.record("proof-coverage").unwrap();
    assert_eq!(report["open"], 0);
    assert!(report["obligations"].as_array().unwrap().iter()
        .any(|o| o["evidence_profile"] == "makoto-linear/4-contract-models/1"));
    edit(&src, "{ x }", "{ 0 }");
    let changed = without_lean(&app, &["proof-coverage"]);
    assert!(changed.has_error("U0009"), "{}", changed.summary());
}

#[test]
fn vector_slice_releases_and_replays_the_original_goal_without_lean() {
    const PROFILE: &str = "makoto-linear/4-vector-slice/1";
    let d = Dir::new("vector-window");
    let p = d.path();
    fs::create_dir(p.join("src")).unwrap();
    fs::write(
        p.join("Kamotsu.toml"),
        "[package]\nname='slices'\nversion='0.1.0'\nedition='2027'\n[toolchain]\nmakoto='0.2.0'\nproof_profile='makoto-linear/4'\n[library]\nmodules=['window']\n",
    )
    .unwrap();
    let source = p.join("src/window.mkt");
    fs::write(
        &source,
        r#"
fn take(a: &mut [u8]) requires a.len() > 0 {}
fn test(q: &mut Vec<u8>) requires q.len() == 6 { take(&mut q[2..4]); }
"#,
    )
    .unwrap();
    let run = success(without_lean(p, &["proof-coverage"]));
    let rows = run.record("proof-coverage").unwrap()["obligations"]
        .as_array()
        .unwrap();
    let mut selected = rows.iter().enumerate().filter(|(_, r)| r["evidence_profile"] == PROFILE);
    let (i, goal) = selected.next().expect("positive vector window precondition");
    assert!(selected.next().is_none());
    let (ofuda, cert, artifact) = Artifact::Library(&["window"]).release(p, "slices");
    assert_eq!(ofuda["toolchain"]["saniwa_profile"], "makoto-linear/4");
    assert_eq!(ofuda["obligations"][i]["id"], goal["id"]);
    success(without_lean(p, &["verify", "--unreviewed", &cert, &artifact]));
    assert_locked_rebuild(p, &cert, &artifact);
    for field in ["prepared", "profile", "id"] {
        let changed = verify_changed_evidence_at(p, &cert, &artifact, i, |ev| {
            assert_eq!(ev["profile"], PROFILE);
            assert_eq!(ev["prepared"], true);
            assert_eq!(ev["id"], goal["id"]);
            if field == "prepared" {
                ev.as_object_mut().unwrap().remove(field);
            } else {
                ev[field] = json!(format!("{}x", ev[field].as_str().unwrap()));
            }
        });
        assert_evidence_refused(&changed, "does not match the regenerated profile");
    }
    let changed = verify_changed_evidence_at(p, &cert, &artifact, i, |ev| {
        ev["weights"][0].as_array_mut().unwrap().fill(json!(0));
    });
    assert_evidence_refused(&changed, "rejected the arithmetic witness");
    edit(&source, "q[2..4]", "q[2..2]");
    let report = success(without_lean(p, &["proof-coverage"]));
    let changed = &report.record("proof-coverage").unwrap()["obligations"][i];
    assert_eq!(changed["id"], goal["id"]);
    assert_eq!(changed["replayed"], false);
    assert!(changed["open_reason"].is_string());
    assert_ne!(changed["goal_digest"], goal["goal_digest"]);
    assert_eq!(without_lean(p, &["build", "--release", "--unreviewed"]).code, 1);
}

#[test]
fn nested_field_slices_verify_both_sides_and_refuse_each_empty_window_without_lean() {
    const PROFILE: &str = "makoto-linear/4-field-slice/1";
    let d = Dir::new("field-window");
    let p = d.path();
    fs::create_dir(p.join("src")).unwrap();
    fs::write(
        p.join("Kamotsu.toml"),
        "[package]\nname='fields'\nversion='0.1.0'\nedition='2027'\n[toolchain]\nmakoto='0.2.0'\nproof_profile='makoto-linear/4'\n[library]\nmodules=['window']\n",
    )
    .unwrap();
    let source = p.join("src/window.mkt");
    let full = r#"
struct Row { bytes: [u8; 6], flag: u8 }
struct Pair { left: Row, right: Row }
fn put(a: &mut [u8], b: &mut u8, c: &mut u8, d: &[u8])
    requires a.len() > 0
    requires d.len() > 0
{
    a[0] = d[0];
    b = 8;
    c = 9;
}
fn fan(p: &mut Pair) {
    put(&mut p.left.bytes[0..2], &mut p.left.bytes[2], &mut p.right.flag, &p.right.bytes[0..2]);
}
"#;
    fs::write(&source, full).unwrap();
    let baseline = success(without_lean(p, &["proof-coverage"]));
    let rows = baseline.record("proof-coverage").unwrap()["obligations"].as_array().unwrap();
    assert_eq!(rows.len(), 10);
    assert!(rows.iter().all(|r| r["replayed"] == true));
    let (ofuda, cert, artifact) = Artifact::Library(&["window"]).release(p, "fields");
    success(without_lean(p, &["verify", "--unreviewed", &cert, &artifact]));
    assert_locked_rebuild(p, &cert, &artifact);
    for (i, side) in [(8, "left"), (9, "right")] {
        assert_eq!(rows[i]["id"], format!("window::fan#s3.precondition.{}", i - 7));
        assert_eq!(rows[i]["evidence_profile"], PROFILE);
        assert_eq!(ofuda["obligations"][i]["id"], rows[i]["id"]);
        for key in ["profile", "prepared", "weights"] {
            let bad = verify_changed_evidence_at(p, &cert, &artifact, i, |ev| {
                assert_eq!(ev["profile"], PROFILE);
                assert_eq!(ev["prepared"], true);
                match key {
                    "profile" => ev[key] = json!("makoto-linear/4-vector-slice/1"),
                    "prepared" => { ev.as_object_mut().unwrap().remove(key); }
                    _ => ev[key][0].as_array_mut().unwrap().fill(json!(0)),
                }
            });
            let reason = match key {
                "profile" => "no direct nonempty vector slice claim",
                "prepared" => "does not match the regenerated profile",
                _ => "rejected the arithmetic witness",
            };
            assert_evidence_refused(&bad, reason);
        }
        let empty = full.replace(&format!("{side}.bytes[0..2]"), &format!("{side}.bytes[0..0]"));
        fs::write(&source, empty).unwrap();
        let changed = success(without_lean(p, &["proof-coverage"]));
        let edited = changed.record("proof-coverage").unwrap()["obligations"].as_array().unwrap();
        assert_eq!(edited.len(), rows.len());
        for (j, row) in edited.iter().enumerate() {
            assert_eq!(row["id"], rows[j]["id"]);
            assert_eq!(row["replayed"], i != j);
        }
        assert_ne!(edited[i]["goal_digest"], rows[i]["goal_digest"]);
        assert_eq!(without_lean(p, &["build", "--release", "--unreviewed"]).code, 1);
        fs::write(&source, full).unwrap();
    }
}
