//! The sealed contracts constrain only the idle case. The semantic proof
//! must also account for every post-state and payload after the opaque call.
use super::{kamotsu, learn, report, success, Dir};
use serde_json::json;
use std::fs;

const MANIFEST: &str = r#"[package]
name = "transitions"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[library]
modules = ["step"]
"#;

const SPEC: &str = r#"
#[derive(Copy)]
pub struct State { count: u8, ready: bool }
#[derive(Copy)]
pub enum Event { Idle, Miss, Wrote(u8) }

pub fn exact(s: &mut State) -> Event
    ensures old(s).count >= 9 ==> result == Event::Idle;
pub fn preview(s: &mut State) -> Event
    ensures old(s).count >= 9 ==> result == Event::Idle;

example exact(State {count: 9, ready: true} => State {count: 9, ready: true}) == Event::Idle;
example exact(State {count: 9, ready: true} => State {count: 9, ready: true}) != Event::Miss;
example preview(State {count: 9, ready: true} => State {count: 9, ready: true}) == Event::Idle;
example preview(State {count: 9, ready: true} => State {count: 9, ready: true}) != Event::Miss;
"#;

const SOURCE: &str = r#"
fn update(s: &mut State) -> bool { s.count = 7; s.ready }
fn other(s: &mut State) -> bool { s.count = 7; s.ready }

pub fn exact(s: &mut State) -> Event {
    if s.count >= 9 { return Event::Idle; }
    let ok = update(&mut s);
    s.ready = false;
    if ok { return Event::Wrote(s.count ^ 3); }
    Event::Miss
}

pub fn preview(s: &mut State) -> Event {
    if s.count > 8 { return Event::Idle; }
    let changed = update(&mut s);
    if !changed { s.ready = false; return Event::Miss; }
    s.ready = false;
    Event::Wrote(3 ^ s.count)
}
"#;

const COMPARE: &[&str] = &[
    "--compare",
    "--semantic",
    "--item",
    "step::exact",
    "--as",
    "step::preview",
    "--prove-equivalent",
    "all",
];
const NATIVE: &[&str] = &[
    "--inputs",
    "inputs.json",
    "--optimize",
    "latency",
    "--selection",
    "native",
];
#[cfg(any(target_os = "macos", target_os = "linux"))]
const DEFAULT_FLAGS: [&str; 5] = [
    "-std=c11",
    "-O3",
    "-fPIC",
    "-fwrapv",
    "-fno-strict-aliasing",
];

fn fixture(tmp: &Dir) -> std::path::PathBuf {
    let pkg = tmp.path().join("source");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(pkg.join("Kamotsu.toml"), MANIFEST).unwrap();
    fs::write(pkg.join("src/step.spec.mkt"), SPEC).unwrap();
    fs::write(pkg.join("src/step.mkt"), SOURCE).unwrap();
    pkg
}

fn synthesis_args() -> Vec<&'static str> {
    let mut args = [COMPARE, NATIVE].concat();
    args[0] = "--synthesize";
    args
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn synthesis_replaces_a_wrong_mutable_body_and_publishes_a_replayable_proof() {
    let tmp = Dir::new("semantic-synthesis");
    let pkg = fixture(&tmp);
    let out = tmp.path().join("synthesized");
    let plain = tmp.path().join("comparison");
    let src = pkg.join("src/step.mkt");
    let (unchanged, _) = SOURCE.split_once("pub fn preview").unwrap();
    let placeholder =
        format!("{unchanged}pub fn preview(s: &mut State) -> Event {{ Event::Idle }}\n");
    fs::write(&src, &placeholder).unwrap();
    // The placeholder meets the seal and all examples. It misses the update
    // on every non-idle input, including the unmeasured Wrote case.
    fs::write(pkg.join("inputs.json"), "[[9,1],[0,0]]").unwrap();
    success(kamotsu(&pkg, &["test"]));
    assert_ne!(learn(&pkg, COMPARE, &plain).code, 0);
    assert!(!plain.exists());

    fs::write(pkg.join("tie.json"), "[[5,0]]").unwrap();
    let mut args = synthesis_args();
    args.extend(["--tie-inputs", "tie.json"]);
    success(learn(&pkg, &args, &out));
    assert_eq!(fs::read_to_string(&src).unwrap(), placeholder);
    for file in ["Kamotsu.toml", "src/step.spec.mkt"] {
        super::same_file(&pkg, &out, file);
    }
    let generated = fs::read_to_string(out.join("src/step.mkt")).unwrap();
    let body = generated.strip_prefix(unchanged).unwrap();
    assert_ne!(generated, placeholder);
    assert!(body.contains("update("));
    assert!(!body.contains("exact("));
    let info = report(&out, "step::exact", "step::preview");
    assert_eq!(info["proof"]["assumptions"], 0);
    let proof = &info["equivalence"];
    assert_eq!(proof["method"], "core-state-semantic-v1");
    assert_eq!(proof["domain"], "all");
    assert_eq!(proof["mutable_parameters"], json!([0]));
    assert_eq!(proof["opaque_helpers"], json!(["step::update"]));

    let path = out.join("synthesis.json");
    let search: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    assert_eq!(search["selection"], "native");
    let attempts = search["attempts"].as_array().unwrap();
    let selected = search["selected_attempt"].as_u64().unwrap() as usize;
    assert!(selected < attempts.len());
    assert_eq!(attempts[selected]["accepted"], true);
    let flags = &attempts[selected]["native"]["flags"];
    assert_eq!(flags, &json!(DEFAULT_FLAGS));
    for attempt in attempts.iter().filter(|a| a["accepted"] == true) {
        assert_eq!(&attempt["native"]["flags"], flags);
        assert_eq!(attempt["native"]["clock"], "thread-cpu");
        let timing = &attempt["native"];
        assert_eq!(timing["measurement"], "external-abi");
        let runs = timing["runs"].as_array().unwrap();
        assert_eq!(runs.len(), 3);
        for run in runs {
            assert_eq!(&run["flags"], flags);
            assert_eq!(run["rows"], search["rows"]);
            assert_eq!(run["paired_batch_ns"].as_array().unwrap().len(), 16);
        }
        let mut ratios: Vec<_> = runs
            .iter()
            .map(|r| r["speedup"].as_f64().unwrap())
            .collect();
        ratios.sort_by(f64::total_cmp);
        assert!(ratios[0] > 0.);
        assert_eq!(timing["speedup"].as_f64(), Some(ratios[1]));
        let middle = timing["median_run"].as_u64().unwrap() as usize;
        assert_eq!(timing["paired_batch_ns"], runs[middle]["paired_batch_ns"]);
        let proof = &attempt["report"];
        assert_eq!(proof["equivalence"]["method"], "core-state-semantic-v1");
        assert_eq!(
            proof["equivalence"]["candidate_digest"],
            attempt["candidate_digest"]
        );
        assert_eq!(proof["output_sources"], attempt["output_sources"]);
        assert_eq!(proof["proof"]["assumptions"], 0);
        assert!(attempt["body"].as_str().unwrap().starts_with('{'));
    }
    check_paired_selection(&search, 2, 1);
    assert_eq!(attempts[selected]["report"], info);
    assert!(body.ends_with(&format!(
        "{}\n",
        attempts[selected]["body"].as_str().unwrap()
    )));
    // Recompute the identical certificate without any search measurements.
    fs::remove_file(path).unwrap();
    success(kamotsu(&out, &["learn", "--check-equivalence"]));
    success(learn(&out, COMPARE, &plain));
    super::same_file(&out, &plain, "learn.json");
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
fn check_paired_selection(search: &serde_json::Value, rows: usize, tie_rows: usize) {
    let attempts = search["attempts"].as_array().unwrap();
    assert_eq!(search["rows"], rows);
    let rule = &search["selection_rule"];
    let band = if tie_rows == 0 { 1.0025 } else { 1.005 };
    assert_eq!(rule["method"], "native-paired-v2");
    assert_eq!(rule["screen_runs"], 3);
    assert_eq!(rule["screen_band"], 1.02);
    assert_eq!(rule["confirmation_runs"], 9);
    assert_eq!(rule["confirmation_band"], band);
    assert_eq!(rule["tie_rows"], tie_rows);
    let mut representatives = std::collections::BTreeMap::new();
    let mut indices = Vec::new();
    for (i, attempt) in attempts.iter().enumerate() {
        if attempt["accepted"] == false {
            assert!(attempt.get("native").is_none());
            continue;
        }
        let artifact = attempt["native"]["candidate_artifact"].as_str().unwrap();
        let first = *representatives.entry(artifact).or_insert(i);
        assert_eq!(attempt["representative"], first);
        assert_eq!(attempt["native"], attempts[first]["native"]);
        if first == i {
            indices.push(i);
        }
    }
    let baseline = &attempts[indices[0]]["native"];
    let teacher = &baseline["candidate_artifact"];
    assert!(baseline["caller_digest"].is_string());
    // Replay every decision from the raw batches, independent of the ratios
    // or the selected attempt. Every process may calibrate separately.
    let narrow = |ids: &[usize], stage: &str, count: usize, band: f64, rows: usize| {
        let mut scores = Vec::new();
        let caller = if stage == "tie_break" {
            &attempts[ids[0]][stage]["caller_digest"]
        } else {
            &baseline["caller_digest"]
        };
        for &i in ids {
            let data = &attempts[i][stage];
            let mut ns = vec![];
            let mut paired = vec![];
            let runs = data["runs"].as_array().unwrap();
            assert_eq!(runs.len(), count);
            for (j, run) in runs.iter().enumerate() {
                assert_eq!(run["flags"], attempts[i]["native"]["flags"]);
                assert_eq!(run["clock"], "thread-cpu");
                assert_eq!(run["measurement"], "external-abi");
                assert_eq!(&run["teacher_artifact"], teacher);
                assert_eq!(
                    run["candidate_artifact"],
                    attempts[i]["native"]["candidate_artifact"]
                );
                assert_eq!(&run["caller_digest"], caller);
                assert_eq!(run["rows"], rows);
                assert_eq!(run["candidate_loaded_first"], j % 2 == 1);
                let calls = run["calls_per_batch"].as_u64().unwrap() as f64;
                let pairs = run["paired_batch_ns"].as_array().unwrap();
                assert_eq!(pairs.len(), 16);
                for pair in pairs {
                    ns.push(pair[1].as_u64().unwrap() as f64 / calls);
                    paired.push(pair[0].as_f64().unwrap() / pair[1].as_f64().unwrap());
                }
            }
            ns.sort_by(f64::total_cmp);
            let cost = ns[(ns.len() - 1) / 20];
            assert!((data["p05_ns"].as_f64().unwrap() - cost).abs() < 1e-9);
            paired.sort_by(f64::total_cmp);
            let mid = paired.len() / 2;
            let score = (paired[mid - 1] + paired[mid]) / 2.;
            assert!((data["pooled_speedup"].as_f64().unwrap() - score).abs() < 1e-9);
            scores.push((i, if stage == "native" { cost } else { 1. / score }));
        }
        let best = scores.iter().map(|s| s.1).reduce(f64::min).unwrap();
        scores
            .into_iter()
            .filter_map(|(i, v)| (v <= best * band).then_some(i))
            .collect::<Vec<_>>()
    };
    let finalists = narrow(&indices, "native", 3, 1.02, rows);
    assert_eq!(rule["finalists"], json!(finalists));
    let contenders = narrow(&finalists, "confirmation", 9, band, rows);
    assert_eq!(rule["contenders"], json!(contenders));
    let tied = tie_rows > 0 && contenders.len() > 1;
    for (i, a) in attempts.iter().enumerate() {
        assert_eq!(a.get("confirmation").is_some(), finalists.contains(&i));
        assert_eq!(
            a.get("tie_break").is_some(),
            tied && contenders.contains(&i)
        );
    }
    let expected = if tied {
        narrow(&contenders, "tie_break", 9, 1.005, tie_rows)[0]
    } else {
        contenders[0]
    };
    assert_eq!(search["selected_attempt"], expected);
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn focused_search_requires_each_family_and_replays_the_winner() {
    let tmp = Dir::new("focused-synthesis");
    let pkg = fixture(&tmp);
    let out = tmp.path().join("focused");
    fs::write(pkg.join("inputs.json"), "[[9,1],[0,0]]").unwrap();
    let mut args = synthesis_args();
    args.extend(["--schedule-families", "invert-exit,missing"]);
    assert_ne!(learn(&pkg, &args, &out).code, 0);
    assert!(!out.exists());
    *args.last_mut().unwrap() = "invert-exit";
    success(learn(&pkg, &args, &out));
    let search: serde_json::Value =
        serde_json::from_slice(&fs::read(out.join("synthesis.json")).unwrap()).unwrap();
    assert_eq!(search["schedule_families"], json!(["invert-exit"]));
    let attempts = search["attempts"].as_array().unwrap();
    assert!(!attempts.is_empty());
    assert!(attempts.iter().all(|a| a["family"] == "invert-exit"));
    success(kamotsu(&out, &["learn", "--check-equivalence"]));
}
