//! Exercise the binary's argument dispatch, exit codes and machine-readable output.
//! Run the same unit-test executable in a fresh working directory so relative paths,
//! caches and standard streams are isolated even when the test runner is parallel.
use crate::cli_fixture::{library, streams, word, Scratch};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;

#[test]
fn version_identifies_this_build() {
    let tmp = Scratch::new();
    let output = invoke(&tmp.0, &["--version"], 0);
    assert!(output.contains(kamotsu::identity::MAKOTO_VERSION));
    assert!(output.contains(&kamotsu::identity::build_digest().to_string()));
}

fn invoke(root: &Path, args: &[&str], code: i32) -> String {
    let (stdout, stderr) = streams(root, args, code);
    format!("{stdout}\n{stderr}")
}

struct Messages(Vec<Value>);
impl Messages {
    fn get(&self, kind: &str) -> &Value {
        self.0
            .iter()
            .find(|v| v["kind"] == kind)
            .unwrap_or_else(|| panic!("missing {kind} in {:?}", self.0))
    }
}

fn run(root: &Path, args: &[&str], code: i32) -> Messages {
    let mut flags = vec!["--message-format", "json"];
    flags.extend_from_slice(args);
    let output = invoke(root, &flags, code);
    Messages(
        output
            .lines()
            .filter(|s| s.starts_with('{'))
            .map(|line| {
                let v: Value = serde_json::from_str(line).unwrap();
                assert_eq!(v["schema"], kamotsu::report::SCHEMA);
                v
            })
            .collect(),
    )
}

#[test]
fn incompatible_options_are_usage_errors_before_loading_a_package() {
    let tmp = Scratch::new();
    for args in [
        "plan --emit out --for release",
        "plan --workspace --emit out",
        "plan --for check",
        "build --locked",
        "build --member a",
        "build --release --lean-proofs --native-proofs",
        "build --release --replace a=local",
        "prove --item",
        "prove --lean-proofs --native-proofs",
        "test --bounds --native",
        "test --bounds --pin bad",
        "test --coverage --coverage-report out",
        "generate --check --inputs-digest",
        "why --all-paths",
        "check --plan-file missing",
        "lint --deny-division extra",
        "fetch --version ^1",
        "fetch --catalog x --index y",
        "fetch --index x --expect-index bad",
        "update a --index x --preview --apply digest",
        "bundle verify x --expect-source-lock bad",
        "compat --from a --to b --replay c --cert-dir d",
        "verify a b --expect-source-lock bad",
        "registry diff only-one",
        "audit --expect-index bad",
        "proof-coverage --report",
    ] {
        let args: Vec<_> = args.split_whitespace().collect();
        let message = invoke(&tmp.0, &args, super::USAGE);
        assert!(message.contains("error[K000"), "{args:?}: {message}");
    }
    assert_eq!(fs::read_dir(&tmp.0).unwrap().count(), 0);
}

#[test]
fn item_proof_report_and_explanation_agree_and_failed_proofs_clear_stale_evidence() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    word(root);
    let id = "word::value#s0.postcondition.1";
    let measured = run(root, &["proof-coverage", "--report", "coverage.json"], 0);
    let saved: Value =
        serde_json::from_slice(&fs::read(root.join("coverage.json")).unwrap()).unwrap();
    assert_eq!(
        saved["obligations"],
        measured.get("proof-coverage")["obligations"]
    );
    assert!(saved["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .any(|o| o["id"] == id && o["replayed"] == true));
    assert_eq!(run(root, &["explain", id], 0).get("explain")["id"], id);
    assert!(!root.join("Kamotsu.lock").exists());

    let proved = run(
        root,
        &[
            "prove",
            "--native-proofs",
            "--item",
            "word::value",
            "--report",
            "proof.json",
        ],
        0,
    );
    assert_eq!(proved.get("obligation")["id"], id);
    let report: Value =
        serde_json::from_slice(&fs::read(root.join("proof.json")).unwrap()).unwrap();
    assert_eq!(
        report["obligations"].as_array().unwrap().len(),
        saved["obligations"].as_array().unwrap().len()
    );
    let proved_ids: Vec<_> = report["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|o| o["status"] == "proved")
        .map(|o| o["id"].as_str().unwrap())
        .collect();
    assert_eq!(proved_ids, [id]);
    let locked = || {
        ofuda::Lock::parse(
            &fs::read_to_string(root.join("Kamotsu.lock")).unwrap(),
            makoto_base::FileId(0),
        )
        .unwrap()
    };
    assert!(locked().get(id).unwrap().proof.is_some());
    let status = || {
        run(root, &["explain", id], 0).get("explain")["status"]
            .as_str()
            .unwrap()
            .to_owned()
    };
    assert!(status().contains("records a proof"));
    run(root, &["prove", "--item", "word::missing"], 1);
    fs::write(root.join("src/word.mkt"), "pub fn value() -> u8 { 10 }\n").unwrap();
    assert!(status().contains("stale"));
    let failed = run(root, &["prove", "--item", "word::value"], 1);
    assert_ne!(failed.get("obligation")["status"], "proved");
    assert!(locked().get(id).unwrap().proof.is_none());
    assert!(status().contains("open"));
}

#[test]
fn locked_library_rebuild_reuses_generation_and_verifier_rejects_changed_core() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    word(root);
    let built = run(root, &["build", "--release", "--unreviewed"], 0);
    let release = built.get("release");
    let dir = Path::new(release["generation"].as_str().unwrap());
    let cert = dir.join("word.ofuda");
    let core = dir.join("word");
    let verify = |path: &Path, code| {
        run(
            root,
            &["verify", "--unreviewed", cert.to_str().unwrap(), path.to_str().unwrap()],
            code,
        )
    };
    assert_eq!(verify(&core, 0).get("verify")["outcome"], "accepted");
    let rebuilt = run(root, &["build", "--release", "--unreviewed", "--locked"], 0);
    assert_eq!(rebuilt.get("release")["generation"], release["generation"]);
    let replay = run(root, &["why", "--rebuild", "replay"], 0);
    assert_eq!(replay.get("rebuild")["required_replay"], true);
    assert_eq!(
        replay.get("rebuild")["native_proof_work"]["replays"],
        release["obligations"]
    );

    let changed = root.join("changed");
    let mut bytes = fs::read(&core).unwrap();
    bytes.push(b' ');
    fs::write(&changed, bytes).unwrap();
    assert_ne!(verify(&changed, 1).get("verify")["outcome"], "accepted");
    fs::write(
        root.join("src/word.mkt"),
        "pub fn value() -> u8 { 12 } // edited\n",
    )
    .unwrap();
    let edited = run(root, &["build", "--release", "--unreviewed", "--locked"], 0);
    assert_ne!(edited.get("release")["generation"], release["generation"]);
    assert_eq!(edited.get("release")["artifact"], release["artifact"]);
    let history = run(root, &["why", "--rebuild", "publish"], 0);
    let changes = history.get("rebuild")["changes"].as_array().unwrap();
    let change = changes
        .iter()
        .find(|c| c["input"] == "src/word.mkt")
        .unwrap();
    assert_ne!(change["old"], change["new"]);
    assert_eq!(change["first_affected_step"], "check");
    assert!(invoke(root, &["why", "--rebuild", "check"], 0).contains("src/word.mkt"));
    assert_eq!(verify(&core, 1).get("diagnostic")["code"], "O0701");
    fs::write(root.join("src/word.mkt"), "pub fn value() -> u8 { 12 }\n").unwrap();
    assert_eq!(verify(&core, 0).get("verify")["outcome"], "accepted");
}

#[test]
fn replacement_approval_tracks_both_paths_and_rejects_a_changed_dependency() {
    let tmp = Scratch::new();
    let base = &tmp.0;
    let root = base.join("app");
    for dir in ["original", "local"] {
        library(&base.join(dir), "leaf", "", "");
    }
    for name in ["left", "right"] {
        library(&base.join(name), name, "leaf={path='../original'}", "");
    }
    library(
        &root,
        "app",
        "left={path='../left'}\nright={path='../right'}",
        "",
    );
    let replacement = "leaf=../local";
    let paths = run(
        &root,
        &["why", "leaf", "--all-paths", "--replace", replacement],
        0,
    );
    assert_eq!(paths.get("why")["replaced"], true);
    assert_eq!(
        paths.get("why")["paths"],
        json!([["app", "left", "leaf"], ["app", "right", "leaf"]])
    );
    let plan = run(
        &root,
        &[
            "plan",
            "--replace",
            replacement,
            "--emit",
            "approved",
            "--for",
            "check",
        ],
        0,
    );
    let approval = approval(plan.get("plan"), "check");
    let check = [
        "check",
        "--replace",
        replacement,
        "--plan-file",
        "approved",
        "--expect-plan",
        approval["approval_digest"].as_str().unwrap(),
    ];
    run(&root, &check, 0);
    fs::write(
        base.join("local/src/leaf.mkt"),
        "// edited after approval\n",
    )
    .unwrap();
    let refused = run(&root, &check, 1);
    assert_eq!(refused.get("diagnostic")["code"], "K0007");
    assert!(refused
        .get("diagnostic")
        .to_string()
        .contains("dependencies/leaf/src/leaf.mkt"));
    assert!(!root.join("Kamotsu.lock").exists());
    assert!(!root.join("Kamotsu.sources.lock").exists());
}

#[test]
fn strict_measurement_identifies_the_transitive_type_and_the_exposing_member() {
    let tmp = Scratch::new();
    let base = &tmp.0;
    library(
        &base.join("leaf"),
        "leaf",
        "",
        "pub struct Item { pub n: u8 }\n",
    );
    library(
        &base.join("middle"),
        "middle",
        "leaf={path='../leaf'}",
        "pub struct Boxed { pub item: leaf::Item }\n",
    );
    let app = base.join("app");
    library(
        &app,
        "app",
        "middle={path='../middle'}",
        "struct Local { item: leaf::Item }\n",
    );
    let result = run(&app, &["check", "--strict-dependencies"], 1);
    assert_eq!(
        result.get("undeclared-reference")["route"],
        json!(["app", "middle", "leaf"])
    );
    assert_eq!(
        result.get("private-exposure")["route"],
        json!(["middle::Boxed", "leaf::Item"])
    );
    assert_eq!(result.get("strict-dependencies")["packages_measured"], 3);
    let text = invoke(&app, &["check", "--strict-dependencies"], 1);
    assert!(text.contains("1 undeclared-reference and 1 private-exposure"));
    fs::write(
        base.join("Kamotsu.workspace.toml"),
        "[workspace]\nmembers=['middle','app']\n",
    )
    .unwrap();
    let selected = run(base, &["plan", "--workspace", "--member", "middle"], 0);
    assert_eq!(selected.get("workspace-member")["member"], "middle");
    let plans = invoke(base, &["plan", "--workspace"], 0);
    assert!(plans.contains("middle") && plans.contains("app"));
    assert!(invoke(&app, &["why", "leaf"], 0).contains("middle"));
}

#[test]
fn generator_repair_restores_the_pinned_output_and_rejects_changed_inputs() {
    use sha2::{Digest, Sha256};
    let tmp = Scratch::new();
    let root = &tmp.0;
    let wasm = include_bytes!("../tests/fixtures/generator/copy.wasm");
    let input = b"pub struct Item { pub n: u8 }\n";
    library(root, "out", "", "stale");
    fs::write(root.join("copy.wasm"), wasm).unwrap();
    fs::write(root.join("input.txt"), input).unwrap();
    let manifest = root.join("Kamotsu.toml");
    let config = format!("{}\n[generator]\ntool='copy.wasm'\ntool_sha256='{:x}'\ninputs=['input.txt']\ninputs_sha256='{}'\noutputs=['src/out.mkt']\n",
        fs::read_to_string(&manifest).unwrap(), Sha256::digest(wasm), "0".repeat(64));
    fs::write(&manifest, &config).unwrap();
    let pin = run(root, &["generate", "--inputs-digest"], 0);
    let hash = pin.get("generator-inputs")["inputs_sha256"]
        .as_str()
        .unwrap();
    fs::write(&manifest, config.replace(&"0".repeat(64), hash)).unwrap();
    let output = root.join("src/out.mkt");
    run(root, &["generate", "--check"], 1);
    assert_eq!(fs::read(&output).unwrap(), b"stale");
    assert_eq!(run(root, &["generate"], 0).get("generator")["updated"], 1);
    assert_eq!(fs::read(&output).unwrap(), input);
    assert_eq!(run(root, &["generate"], 0).get("generator")["updated"], 0);

    // A fresh checkout can have policy and proof files but no generated src/ yet.
    fs::remove_dir_all(root.join("src")).unwrap();
    fs::write(root.join("Kotowari.toml"), "[specification]\npositive_examples = 1\n").unwrap();
    let proofs = root.join("proofs/out");
    fs::create_dir_all(&proofs).unwrap();
    let script = proofs.join("unused.proof");
    fs::write(&script, "existing script").unwrap();
    assert_eq!(run(root, &["generate"], 0).get("generator")["updated"], 1);
    assert_eq!(fs::read(&script).unwrap(), b"existing script");
    fs::remove_file(script).unwrap();
    run(root, &["generate", "--check"], 0);
    run(root, &["check"], 0);
    let planned = run(root, &["plan"], 0);
    let plan = planned.get("plan");
    assert!(plan["steps"][0].as_str().unwrap().contains("generated sources"));
    let generator = &plan["packages"][0]["generator"];
    assert_eq!(generator["inputs_sha256"], hash);
    assert_eq!(generator["actual_inputs_sha256"], hash);
    assert_eq!(generator["actual_tool_sha256"], format!("{:x}", Sha256::digest(wasm)));
    let human = invoke(root, &["plan"], 0);
    assert!(human.contains("copy.wasm") && human.contains(hash) && human.contains("src/out.mkt"));
    fs::write(root.join("input.txt"), b"changed").unwrap();
    let refused = run(root, &["generate"], 1);
    assert!(refused
        .get("diagnostic")
        .to_string()
        .contains("input SHA-256 mismatch"));
    assert_eq!(fs::read(output).unwrap(), input);
}

#[test]
fn deny_division_checks_wide_operations_and_linked_private_helpers() {
    let tmp = Scratch::new();
    let dep = tmp.0.join("word");
    word(&dep);
    let root = tmp.0.join("app");
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("Kamotsu.toml"),
        "[package]\nname='app'\nversion='1.0.0'\nedition='2027'\n[toolchain]\nmakoto='0.2.0'\n[dependencies]\nword={path='../word'}\n",
    )
    .unwrap();
    let main = root.join("src/main.mkt");
    let deny = ["lint", "--deny-division"];
    fs::write(&main, "fn main() { let _v = word::value(); }\n").unwrap();
    run(&root, &deny, 0);

    fs::write(
        dep.join("src/word.mkt"),
        "fn half(x: u8) -> u8 { x / 2 }\npub fn value() -> u8 { half(24) }\n",
    )
    .unwrap();
    run(&root, &["lint"], 0);
    let rejected = run(&root, &deny, 1);
    let d = rejected.get("diagnostic");
    assert_eq!(d["code"], "H0007");
    assert_eq!(d["location"]["file"], "src/word.mkt");
    assert!(d["message"].as_str().unwrap().contains("word::half"));

    word(&dep);
    fs::write(&main, r#"fn wide(n: i128, d: i128) -> i128 {
    if d == 0 { return 0; }
    n % d
}
fn main() { let _v = wide(word::value() as i128, 3); }
"#).unwrap();
    run(&root, &["lint"], 0);
    let rejected = run(&root, &deny, 1);
    let d = rejected.get("diagnostic");
    assert_eq!(d["code"], "H0007");
    assert_eq!(d["location"]["file"], "src/main.mkt");
    assert_eq!(d["location"]["line"], 3);
    assert!(d["message"].as_str().unwrap().contains("`%`"));
}

#[test]
fn scaffold_runs_and_reports_an_empty_bounds_selection_without_a_registry() {
    let tmp = Scratch::new();
    run(&tmp.0, &["new", "demo"], 0);
    let root = tmp.0.join("demo");
    let manifest = fs::read(root.join("Kamotsu.toml")).unwrap();
    run(&tmp.0, &["new", "demo"], 1);
    assert_eq!(fs::read(root.join("Kamotsu.toml")).unwrap(), manifest);
    assert!(invoke(&tmp.0, &["--package", "demo", "run"], 0).contains("hello, world"));
    assert!(run(&root, &["audit"], 0).get("audit")["reachable"]
        .as_array()
        .unwrap()
        .contains(&json!("io")));
    run(&root, &["fmt", "--check"], 0);
    run(&root, &["lint"], 0);
    let bounds = run(&root, &["test", "--bounds"], 0);
    assert_eq!(bounds.get("bounds")["cases"], 1);
    assert_eq!(bounds.get("bounds_case")["case"], "joint");
    assert_eq!(bounds.get("bounds_case")["lock"], Value::Null);
}

#[test]
fn compatibility_replay_binds_the_ordered_source_pair_and_detects_a_removed_type() {
    let tmp = Scratch::new();
    let root = &tmp.0;
    let original = "pub struct Item { pub n: u8 }\n";
    library(&root.join("old"), "api", "", original);
    library(
        &root.join("new"),
        "api",
        "",
        &format!("{original}// comment\n"),
    );
    let compare = [
        "compat",
        "--from",
        "old",
        "--to",
        "new",
        "--cert-dir",
        "records",
    ];
    let issued = run(root, &compare, 0);
    let result = issued.get("compat");
    assert_eq!(result["verdict"], "compatible");
    let record = compatibility::record(root.join("records"), result);
    let replay = [
        "compat",
        "--from",
        "old",
        "--to",
        "new",
        "--replay",
        record.to_str().unwrap(),
    ];
    assert_eq!(run(root, &replay, 0).get("compat")["replayed"], true);
    let mut reversed = replay;
    reversed.swap(2, 4);
    assert_eq!(run(root, &reversed, 1).get("diagnostic")["code"], "K0211");
    fs::write(root.join("new/src/api.mkt"), "").unwrap();
    assert_eq!(run(root, &replay, 1).get("diagnostic")["code"], "K0211");
    let removed = run(root, &compare, 1);
    assert_eq!(removed.get("compat")["verdict"], "incompatible");
    assert!(removed.get("compat")["break"].is_object());
}

#[test]
fn package_diagnostic_help_is_available_outside_a_project() {
    let tmp = Scratch::new();
    for (code, subject) in [
        ("K0008", "undeclared reference"),
        ("K0009", "private exposure"),
        ("K0010", "compatibility input"),
        ("K0011", "different packages"),
        ("K0012", "certified compatibility"),
        ("K0209", "compatibility break"),
        ("K0210", "compatibility unknown"),
        ("K0211", "certificate rejected"),
        ("K0508", "no usable floor"),
        ("K0509", "without a selection"),
        ("K0510", "bounds case failed"),
    ] {
        let help = run(&tmp.0, &["explain", code], 0);
        let record = help.get("explain");
        assert_eq!(record["id"], code);
        let text = record["explanation"].as_str().unwrap();
        assert!(text.starts_with(code) && text.contains(subject), "{text}");
    }
}

fn approval<'a>(plan: &'a Value, class: &str) -> &'a Value {
    plan["approvals"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["for"].as_array().unwrap().contains(&json!(class)))
        .unwrap()
}

mod compatibility;
mod diagnostics;
mod native_build;
mod selection;
mod services;
