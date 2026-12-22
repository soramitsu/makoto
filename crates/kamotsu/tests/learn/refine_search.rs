//! Search must find an improvement, replay the exact policy and keep all
//! observations separate. A fast or example-correct proposal is insufficient.
use super::{copy_package, edit, kamotsu, learn, repo, report, same_file, success, Dir};
use serde_json::Value;
use std::{fs, path::Path};

const LOOKUP: &[&str] = &[
    "--item",
    "lookup::original",
    "--as",
    "lookup::indexed",
    "--prove-refinement",
    "strict",
    "--predicate",
    "lookup::at_least_as_good",
];

fn read(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

#[test]
fn repairs_a_timeout_without_relaxing_the_claim_or_editing_the_source() {
    let tmp = Dir::new("refinement-search");
    let input = tmp.path().join("lookup");
    fs::create_dir(&input).unwrap();
    let example = repo().join("examples/learn-refinement");
    copy_package(&example, &input);
    let src = input.join("src/lookup.mkt");
    edit(&src, "Outcome::Found(key)", "Outcome::Timeout");
    let original = fs::read(&src).unwrap();
    let out = tmp.path().join("learned");
    let search = [&["--synthesize"][..], LOOKUP].concat();
    success(learn(&input, &search, &out));
    assert_eq!(fs::read(&src).unwrap(), original);
    same_file(&example, &out, "src/lookup.spec.mkt");
    assert!(fs::read_to_string(out.join("src/lookup.mkt"))
        .unwrap()
        .contains("Outcome::Found(key)"));
    let claim = report(&out, "lookup::original", "lookup::indexed");
    let attempts = read(&out.join("synthesis.json"));
    let index = attempts["selected_attempt"].as_u64().unwrap() as usize;
    let chosen = &attempts["attempts"][index];
    assert_eq!(chosen["family"], "replace-result");
    assert_eq!(chosen["refinement"], claim["refinement"]);
    assert_eq!(chosen["output_sources"], claim["output_sources"]);
    assert_eq!(claim["proof"]["assumptions"], 0);
    assert_ne!(attempts["input_sources"], claim["output_sources"]);
    assert!(attempts["attempts"]
        .as_array()
        .unwrap()
        .iter()
        .any(|v| v["accepted"] == false));
    fs::remove_file(out.join("synthesis.json")).unwrap();
    success(kamotsu(&out, &["test"]));
    success(kamotsu(
        &out,
        &[
            "learn",
            "--check-refinement",
            "--prove-refinement",
            "strict",
            "--predicate",
            "lookup::at_least_as_good",
            "--expect-policy",
            claim["refinement"]["policy_digest"].as_str().unwrap(),
        ],
    ));
    assert_ne!(kamotsu(&out, &["learn", "--check-equivalence"]).code, 0);
    // All examples are still satisfied by the improved source, yet this
    // preorder treats every pair as a tie. No strict gain can be proved.
    let mut policy = fs::read_to_string(&src).unwrap();
    policy.push_str("\nfn tie(a: Outcome, b: Outcome) -> bool { true }\n");
    fs::write(&src, policy).unwrap();
    let rejected = tmp.path().join("rejected");
    let mut other = search;
    *other.last_mut().unwrap() = "lookup::tie";
    let run = learn(&input, &other, &rejected);
    assert!(run.code != 0 && run.has_error("K0603"), "{}", run.summary());
    assert!(!rejected.exists());
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn checks_each_implementations_own_answers_and_binds_the_rows_separately() {
    let tmp = Dir::new("refinement-native");
    let input = tmp.path().join("input");
    fs::create_dir(&input).unwrap();
    copy_package(&repo().join("examples/learn-refinement"), &input);
    let rows = tmp.path().join("rows.json");
    fs::write(&rows, "[[0],[1],[42],[255]]").unwrap();
    let options = [
        "--selection",
        "native",
        "--optimize",
        "latency",
        "--inputs",
        rows.to_str().unwrap(),
        "--max-ns",
        "100000000",
        "--max-call-ns",
        "1000000000",
        "--max-allocations",
        "0",
        "--max-memory-bytes",
        "0",
        "--max-io-bytes",
        "0",
    ];
    let args = [&["--compare"][..], LOOKUP, &options].concat();
    let out = tmp.path().join("measured");
    success(learn(&input, &args, &out));
    let claim = report(&out, "lookup::original", "lookup::indexed");
    let results = read(&out.join("latency.json"));
    let timing = &results["attempts"][0]["native"];
    assert!(results["inputs_digest"].is_string());
    assert_eq!(results["attempts"][0]["refinement"], claim["refinement"]);
    assert_eq!(timing["rows"], 4);
    assert_eq!(timing["max_ns"], 100000000);
    let calls = &timing["individual_calls"];
    assert_eq!(calls["passes"], 4);
    let samples = calls["candidate_ns"].as_array().unwrap();
    assert_eq!(samples.len(), 4);
    assert!(samples.iter().all(|s| s.as_array().unwrap().len() == 4));
    let max = samples
        .iter()
        .flat_map(|s| s.as_array().unwrap())
        .map(|n| n.as_u64().unwrap())
        .max()
        .unwrap();
    assert_eq!(calls["candidate_max_ns"], max);
    assert!(max <= 1000000000);
    assert_eq!(
        timing["resources"]["candidate"]["max_per_call"]["allocation_calls"],
        0
    );
    assert_eq!(results["ceilings"]["memory_bytes"], 0);
    assert!(
        timing["max_candidate_ns"].as_f64().unwrap() >= timing["candidate_ns"].as_f64().unwrap()
    );
    assert_eq!(timing["paired_batch_ns"].as_array().unwrap().len(), 16);
    for side in ["teacher", "candidate"] {
        assert_eq!(timing["resources"][side]["requested_bytes"], 0);
        assert_eq!(timing["resources"][side]["fwrite_bytes"], 0);
    }
    assert!(!claim.to_string().contains("candidate_ns"));
    fs::remove_file(out.join("latency.json")).unwrap();
    success(kamotsu(&out, &["learn", "--check-refinement"]));
    fs::write(&rows, "[[256]]").unwrap();
    let rejected = tmp.path().join("bad-input");
    let run = learn(&input, &args, &rejected);
    assert!(run.code != 0 && run.has_error("K0603"), "{}", run.summary());
    assert!(!rejected.exists());
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn measures_fresh_mutable_transitions_under_a_state_predicate() {
    let tmp = Dir::new("refinement-state-native");
    let input = tmp.path().join("source");
    fs::create_dir_all(input.join("src")).unwrap();
    fs::write(
        input.join("Kamotsu.toml"),
        r#"[package]
name = "transition"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[library]
modules = ["step"]
"#,
    )
    .unwrap();
    fs::write(
        input.join("src/step.mkt"),
        r#"
pub fn clear(x: &mut u8) -> u8 { x = 0; 0 }
pub fn preserve(x: &mut u8) -> u8 { x = 0; 0 }
fn retained(before: u8, after: u8) -> bool { after >= before }
"#,
    )
    .unwrap();
    fs::write(
        input.join("src/step.spec.mkt"),
        r#"
pub fn clear(x: &mut u8) -> u8 ensures result == 0;
example clear(0 => 0) == 0;
example clear(0 => 0) != 1;
pub fn preserve(x: &mut u8) -> u8 ensures result == 0;
example preserve(0 => 0) == 0;
example preserve(0 => 0) != 1;
"#,
    )
    .unwrap();
    let rows = tmp.path().join("inputs.json");
    fs::write(&rows, "[[0],[17],[255]]").unwrap();
    let out = tmp.path().join("checked");
    let flags = [
        "--synthesize",
        "--item",
        "step::clear",
        "--as",
        "step::preserve",
        "--prove-refinement",
        "strict",
        "--state-predicate",
        "0=step::retained",
        "--inputs",
        rows.to_str().unwrap(),
        "--optimize",
        "latency",
        "--selection",
        "native",
    ];
    success(learn(&input, &flags, &out));
    let claim = report(&out, "step::clear", "step::preserve");
    assert_eq!(claim["refinement"]["state_predicates"][0]["parameter"], 0);
    let search = read(&out.join("synthesis.json"));
    let index = search["selected_attempt"].as_u64().unwrap() as usize;
    // Omitting the write and explicitly preserving the old value are
    // both valid. The faster body may differ between runs.
    let attempts = search["attempts"].as_array().unwrap();
    assert!(attempts
        .iter()
        .any(|a| a["family"] == "replace-write" && a["accepted"] == true));
    let selected = &attempts[index];
    assert_eq!(selected["refinement"], claim["refinement"]);
    assert_eq!(selected["output_sources"], claim["output_sources"]);
    let best = selected["score"].as_f64().unwrap();
    assert!(attempts
        .iter()
        .filter(|a| a["accepted"] == true)
        .all(|a| a["score"].as_f64().unwrap() >= best));
    assert_eq!(search["attempts"][index]["native"]["rows"], 3);
    success(kamotsu(&out, &["learn", "--check-refinement"]));
}
