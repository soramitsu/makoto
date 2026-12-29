//! What a release plan names for a program whose sources name a TLS operation it never calls,
//! what `--expect-plan` answers, and what the release does without a plan, on a host with no
//! static OpenSSL provider.
//!
//! A plan reads its needs from the words of the sources (ch. 05 §2.2). A build reads them
//! from the compiled program, which holds every function of every linked module.
#![cfg(unix)]
mod common;

use common::{assert_qualifications, copy_package, kamotsu_env, repo, require, Dir, Run, NATIVE_RELEASE_TOOLS};
use serde_json::Value;
use std::fs;
use std::path::Path;

/// Whether this file runs on the compiler before that provider. It named the console
/// recipe for each of these programs, a recipe that builds none of them.
const BEFORE: bool = false;

const OPERATION: &str = "fn alpn(h: i64) -> i64
    uses net
{
    let mut b: [u8; 8] = [0u8; 8];
    let n: i64 = os_tls_alpn(h, &mut b);
    n
}
";

const SIGNATURE: &str = "fn sign() -> i64
{
    let key: [u8; 32] = [1u8; 32];
    let message: [u8; 3] = [97u8, 98, 99];
    let mut out: [u8; 96] = [0u8; 96];
    let n: i64 = os_bls_sign(&key, &message, 3, b\"domain\", b\"aug\", &mut out);
    n
}
";

fn main_of(local: &str) -> String {
    format!("fn main() -> u8\n    uses time\n{{\n    let {local}: i64 = os_steady_ms();\n    if {local} < 0 {{ 1 }} else {{ 0 }}\n}}\n")
}

/// A binary package `app` in `base/app`.
fn app(base: &Path, main: &str, dependency: &str) -> std::path::PathBuf {
    let root = base.join("app");
    fs::create_dir_all(root.join("src")).unwrap();
    let manifest = format!(
        r#"[package]
name = "app"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[capabilities]
io = true
alloc = true
net = true
time = true
thread = true
{dependency}"#
    );
    fs::write(root.join("Kamotsu.toml"), manifest).unwrap();
    fs::write(root.join("src/main.mkt"), main).unwrap();
    root
}

/// Without a provider, whatever the environment of the test names.
fn k(root: &Path, args: &[&str]) -> Run {
    let absent = root.join("absent-elan");
    kamotsu_env(root, args, &[("MAKOTO_UNIX_CRYPTO", ""), ("ELAN_HOME", absent.to_str().unwrap())])
}

/// The recipe a successful release recorded in its certificate.
fn released(root: &Path, run: &Run) -> String {
    assert_eq!(run.code, 0, "{}", run.summary());
    let (ofuda, _) = common::released_executable(root, "app");
    let ofuda: Value = serde_json::from_slice(&fs::read(ofuda).unwrap()).unwrap();
    fn find(value: &Value) -> Option<&Value> {
        match value {
            Value::Object(map) => map.get("recipe").filter(|r| r["id"].is_string()).or_else(|| map.values().find_map(find)),
            Value::Array(items) => items.iter().find_map(find),
            _ => None,
        }
    }
    find(&ofuda).expect("the certificate names no recipe")["id"].as_str().unwrap().to_owned()
}

/// The recipe the release plan names, and the approval digest of the release if every
/// identity it binds could be measured.
fn plan(root: &Path) -> (String, Option<String>) {
    let run = k(root, &["plan", "--release", "--resolve-tools"]);
    let plan = run.record("plan").unwrap_or_else(|| panic!("no plan\n{}", run.summary()));
    let digest = plan["approvals"]
        .as_array()
        .unwrap()
        .iter()
        .find(|class| class["commands"].as_array().unwrap().iter().any(|c| c == "build --release"))
        .and_then(|class| class["approval_digest"].as_str())
        .map(str::to_owned);
    (plan["recipe"]["id"].as_str().unwrap().to_owned(), digest)
}

/// The release under the approval of its own plan. Without a complete plan there is no
/// digest to give, and any digest must be refused.
fn approved(root: &Path, digest: Option<&str>) -> Run {
    let none = format!("sha256:{}", "0".repeat(64));
    let run = k(root, &["build", "--release", "--unreviewed", "--expect-plan", digest.unwrap_or(&none)]);
    assert_ne!(run.code, 0, "{}", run.summary());
    assert!(!root.join("target/release").exists(), "a refused release was published");
    run
}

/// `refusal` is the code of the release without a plan, or `None` for a program that needs
/// no provider.
fn check(name: &str, root: &Path, refusal: Option<&str>) {
    let base = makoto_cgen::recipe::RECIPE_ID;
    let services = makoto_cgen::recipe::SERVICES_RECIPE_ID;
    let provider = format!("{}/3", services.strip_suffix("/2").unwrap());

    let (recipe, digest) = plan(root);
    let with_plan = approved(root, digest.as_deref());
    let without_plan = k(root, &["build", "--release", "--unreviewed"]);
    println!(
        "{name}: plan {recipe}, approval {}, release under it {:?}, release without a plan {:?}",
        if digest.is_some() { "complete" } else { "incomplete" },
        with_plan.errors(),
        without_plan.errors()
    );

    assert_eq!(recipe, if BEFORE { base } else { provider.as_str() }, "{name}");
    assert_eq!(digest.is_some(), BEFORE, "{name}: only the provider is missing on this host");
    // The earlier compiler approved a plan for the console recipe, then found at the
    // build that the program needs more than the plan bound.
    let unapproved = if BEFORE && refusal.is_some() { "K0102" } else { "K0007" };
    assert!(with_plan.has_error(unapproved), "{name}: {}", with_plan.summary());
    if let Some(refusal) = refusal {
        let refusal = if BEFORE { "K0102" } else { refusal };
        assert!(without_plan.has_error(refusal), "{name}: {}", without_plan.summary());
        assert!(!root.join("target/release").exists());
    } else {
        // No TLS in the program: the recipe of the embedded runtime, provider or none.
        assert_eq!(released(root, &without_plan), services, "{name}");
    }
}

#[test]
#[ignore = "requires the host native release tools"]
fn a_name_is_not_an_operation_and_an_uncalled_function_is_one() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let dir = Dir::new("plan-recipe-word");
    check("a local variable named os_tls_alpn", &app(dir.path(), &main_of("os_tls_alpn"), ""), None);
    let dir = Dir::new("plan-recipe-uncalled");
    let main = format!("{OPERATION}\n{}", main_of("t"));
    check("an uncalled function that calls os_tls_alpn", &app(dir.path(), &main, ""), Some("C0721"));
}

/// `tokio` has one module with TLS. A program links every module of its dependencies, so it
/// links that one too, whatever it calls.
#[test]
#[ignore = "requires the host native release tools and proves all of libraries/tokio"]
fn a_program_that_depends_on_tokio_links_tls() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let dir = Dir::new("plan-recipe-tokio");
    let tokio = dir.path().join("tokio");
    fs::create_dir_all(&tokio).unwrap();
    copy_package(&repo().join("libraries/tokio"), &tokio);
    let root = app(dir.path(), &main_of("t"), "\n[dependencies]\ntokio = { path = \"../tokio\" }\n");
    check("a program that depends on tokio and calls none of it", &root, Some("C0721"));
}

/// The provider holds no blst, so a program that signs with BLS has no release here.
#[test]
#[ignore = "requires the host native release tools"]
fn a_release_that_signs_with_bls_is_refused() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let dir = Dir::new("plan-recipe-bls");
    let main = format!("{SIGNATURE}\n{}", main_of("t"));
    check("a function that calls os_bls_sign", &app(dir.path(), &main, ""), Some("K0102"));
}

#[test]
fn plan_recipe_qualifications_name_the_release_tools() {
    assert_qualifications(
        &[
            "a_name_is_not_an_operation_and_an_uncalled_function_is_one",
            "a_release_that_signs_with_bls_is_refused",
            "a_program_that_depends_on_tokio_links_tls",
        ],
        &[&NATIVE_RELEASE_TOOLS],
    );
}
