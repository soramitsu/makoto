mod common;

use common::{copy_package, edit, kamotsu_without_lean as without_lean, transfer, Dir, Run};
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

fn release_directory(pkg: &Path) -> PathBuf {
    let pointer = pkg.join("target/release");
    #[cfg(unix)]
    { fs::canonicalize(pointer).unwrap() }
    #[cfg(windows)]
    {
        let generation = fs::read_to_string(pointer).unwrap();
        let id = generation.strip_suffix('\n').unwrap();
        assert_eq!(id.len(), 64);
        assert!(id.bytes().all(|c| c.is_ascii_hexdigit()));
        pkg.join("target/releases").join(id)
    }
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
            &["build", "--release", "--native-proofs"],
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
    ], &[&common::NATIVE_RELEASE_TOOLS]);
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
    let refused = without_lean(pkg, &["build", "--release"]);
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
        &["build", "--release", "--lean-proofs", "--native-proofs"],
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
    success(without_lean(pkg, &["verify", cert, artifact]));

    edit(script, "ukehi_auto", "ukehi_arith");
    let changed = without_lean(pkg, &["verify", cert, artifact]);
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
        &["build", "--release", "--lean-proofs"],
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
    let check = success(without_lean(pkg, &["verify", cert, executable]));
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
        &["verify", cert, executable, "--policy", "stricter.toml"],
    );
    assert_eq!(strict.code, 1, "{}", strict.summary());
    assert!(strict.has_error("O0913"), "{}", strict.summary());

    let mut artifact = fs::read(pkg.join(executable)).unwrap();
    if matches!(released, Artifact::Library(_)) {
        assert_eq!(ofuda["core"], json!(digest(DigestKind::Core, &artifact)));
    }
    artifact.push(0);
    fs::write(pkg.join("changed-artifact"), &artifact).unwrap();
    let changed = without_lean(pkg, &["verify", cert, "changed-artifact"]);
    assert_eq!(changed.code, 1, "{}", changed.summary());
    assert!(changed.has_error("K0403"), "{}", changed.summary());

    if matches!(released, Artifact::Library(_)) {
        // A receipt and artifact agreeing with one another must still match the source Core.
        let mut forged = ofuda.clone();
        forged["core"] = json!(digest(DigestKind::Core, &artifact));
        forged["artifact"]["digest"] = json!(digest(DigestKind::Artifact, &artifact));
        forged["artifact"]["size"] = json!(artifact.len());
        fs::write(pkg.join("forged.ofuda"), to_canonical(&forged).unwrap()).unwrap();
        let refused = without_lean(pkg, &["verify", "forged.ofuda", "changed-artifact"]);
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
        let refused = without_lean(pkg, &["verify", "foreign.ofuda", executable]);
        assert_eq!(refused.code, 1, "{}", refused.summary());
        assert!(refused.summary().contains("field `codegen.target` differs"), "{}", refused.summary());

        let original = fs::read(pkg.join(cert)).unwrap();
        let mut changed_recipe = ofuda.clone();
        changed_recipe["codegen"]["recipe"]["id"] = json!("changed-recipe/1");
        fs::write(pkg.join(cert), to_canonical(&changed_recipe).unwrap()).unwrap();
        let refused = without_lean(pkg, &["verify", cert, executable]);
        fs::write(pkg.join(cert), original).unwrap();
        assert_eq!(refused.code, 1, "{}", refused.summary());
        assert!(refused.summary().contains("field `codegen.recipe.id` differs"), "{}", refused.summary());
    }

    for profile in ["makoto-linear/1", "makoto-linear/2"] {
        let mut legacy = ofuda.clone();
        legacy["toolchain"]["saniwa_profile"] = json!(profile);
        fs::write(pkg.join("legacy.ofuda"), to_canonical(&legacy).unwrap()).unwrap();
        let changed = without_lean(pkg, &["verify", "legacy.ofuda", executable]);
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
    let cert = pkg.join(cert_path);
    let original_cert = fs::read(&cert).unwrap();
    let mut ofuda: Value = serde_json::from_slice(&original_cert).unwrap();
    // Keep the Ofuda and bundle digests consistent so the verifier reaches replay.
    let obligation = &mut ofuda["obligations"][0];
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
    let changed = without_lean(pkg, &["verify", cert_path, artifact]);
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
    let accepted = success(without_lean(pkg, &["verify", &cert, &artifact]));
    assert_eq!(accepted.record("verify").unwrap()["outcome"], "accepted");

    assert_locked_rebuild(pkg, &cert, &artifact);
}

fn assert_locked_rebuild(pkg: &Path, cert: &str, artifact: &str) {
    let release_files =
        || [cert, artifact, "Kamotsu.lock"].map(|name| fs::read(pkg.join(name)).unwrap());
    let before = release_files();
    let generation = release_directory(pkg);
    success(without_lean(pkg, &["build", "--release", "--locked"]));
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
    let rejected = without_lean(pkg, &["build", "--release", "--native-proofs"]);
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
    let rejected = without_lean(pkg, &["build", "--release", "--native-proofs"]);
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
    let rejected = without_lean(pkg, &["build", "--release", "--native-proofs"]);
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
    let rejected = without_lean(pkg, &["build", "--release", "--native-proofs"]);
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
    let build = without_lean(pkg, &["build", "--release", "--native-proofs"]);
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
    let build = without_lean(pkg, &["build", "--release", "--native-proofs"]);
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
    use std::process::{Command, Stdio};
    let work = Dir::new("signed-norito-release");
    for (name, rev) in [
        ("norito", norito),
        ("sha2", sha2),
        ("simdutf8", "09845600b07faa44e04d6ef9d793fef046bf02f1"),
    ] {
        let dest = work.path().join(name);
        fs::create_dir(&dest).unwrap();
        let mut git = Command::new("git")
            .current_dir(common::repo().join("libraries").join(name))
            .args(["archive", rev])
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let extracted = Command::new("tar")
            .args(["-xf", "-"])
            .current_dir(&dest)
            .stdin(git.stdout.take().unwrap())
            .status()
            .unwrap();
        assert!(
            git.wait().unwrap().success() && extracted.success(),
            "export {name} at {rev}"
        );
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
        &["build", "--release", "--native-proofs"],
    ));
    let published = release_directory(pkg);
    let cert = published.join("norito.ofuda");
    let artifact = published.join("norito");
    let (cert, artifact) = (cert.to_str().unwrap(), artifact.to_str().unwrap());
    let verify = || {
        let result = success(without_lean(pkg, &["verify", cert, artifact]));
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
